module

import Mathlib.MeasureTheory.Measure.Hausdorff

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Shell costs and localization (helpers)

We often prove an integral or counting estimate by taking a patch whose cost violates
the target, passing to a smaller (still violating) patch using discretization, then
proving a sharper bound using the localization. Counts and outer integrals use the same
argument. Every patch is an internal set; measurability is not required.

* `Mass M A`: M (a cost) is finitely subadditive on subsets of A.
* `Heavy β M p A` (NSA): the cost exceeds target p by more than the budget β.
* `Heavy.pick`, `.label`, `.snap`, `.focus`: retain a violation with additional
  localization. `focus` even gives a little-oh, since instead of specifying a grid
  mesh in advance we may use one extracted from the size of the violation.
* Volume bounds by coordinates with Lipschitz inverse on the patch.

Used for Ml shell estimates and optical bounds.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Shell

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open scoped Ultra.Grow

open Set Filter Ultra MeasureTheory Gauge
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {α ι : Type*}

structure Mass (M : Set α → ℝ) (A : Set α) : Prop where
  empty : M ∅ = 0
  mono {s t} (hs : s ⊆ t) (ht : t ⊆ A) : M s ≤ M t
  union {s t} (hs : s ⊆ A) (ht : t ⊆ A) : M (s ∪ t) ≤ M s + M t

namespace Mass

variable {A : Set α} {M : Set α → ℝ}

lemma subset {s : Set α} (h : Mass M A) (hs : s ⊆ A) : Mass M s :=
  ⟨h.empty, fun hx hy => h.mono hx (hy.trans hs), fun hx hy => h.union (hx.trans hs) (hy.trans hs)⟩

lemma nonneg (h : Mass M A) : 0 ≤ M A :=
  h.empty ▸ h.mono (empty_subset A) Subset.rfl

lemma biUnion (h : Mass M A) (S : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ S, f i ⊆ A) :
    M (⋃ i ∈ S, f i) ≤ ∑ i ∈ S, M (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h.empty]
  | @insert i S hS ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    have hf t ht := hf t (Finset.mem_insert_of_mem ht)
    rw [Finset.sum_insert hS, Finset.set_biUnion_insert]
    exact (h.union hi (iUnion₂_subset hf)).trans (add_le_add_right (ih hf) _)

lemma pick (h : Mass M A) (ha : M A ≠ 0) (S : Finset ι) (f : ι → Set α)
    (hf : ∀ x ∈ A, ∃ i ∈ S, x ∈ f i) :
    ∃ i ∈ S, M A ≤ S.card * M (A ∩ f i) := by
  have hn : A.Nonempty := nonempty_iff_ne_empty.mpr (fun e => ha (e ▸ h.empty))
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi,hM⟩ := S.exists_max_image (fun i => M (A ∩ f i))
    (by obtain ⟨i,hi,-⟩ := hf x hx; exact ⟨i,hi⟩)
  have he : (⋃ i ∈ S, A ∩ f i) = A := Subset.antisymm
    (iUnion₂_subset fun _ _ => inter_subset_left)
    (fun x hx => by obtain ⟨i,hi,hf⟩ := hf x hx; exact mem_iUnion₂_of_mem hi ⟨hx, hf⟩)
  have hU := h.biUnion S (fun i => A ∩ f i) (fun _ _ => inter_subset_left)
  rw [he] at hU
  exact ⟨i,hi,hU.trans ((Finset.sum_le_sum hM).trans (by simp))⟩

lemma count (ha : A.Finite) : Mass (fun s => s.ncard) A where
  empty := by simp
  mono hs ht := by exact_mod_cast ncard_le_ncard hs (ha.subset ht)
  union _ _ := by exact_mod_cast ncard_union_le _ _

lemma measure [MeasurableSpace α] {μ : Measure α}
    (ha : μ A < ⊤) : Mass μ.real A where
  empty := measureReal_empty
  mono hs ht := measureReal_mono hs ((measure_mono ht).trans_lt ha).ne
  union _ _ := measureReal_union_le ..

end Mass

section

variable [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E]

def piece (p : OneTwo) (μ : Measure α) (f : α → E) (A : Set α) :=
  (L p μ).norm (A.indicator f)

lemma Mass.piece [NormedSpace ℝ E] {p : OneTwo} {μ : Measure α} {f : α → E} {A : Set α}
    (hf : (L p μ).mem (A.indicator f)) :
    Mass (Shell.piece p μ f) A := by
  have dom {s t : Set α} (hs : s ⊆ t) (x : α) : ‖s.indicator f x‖ ≤ ‖t.indicator f x‖ := by
    by_cases hx : x ∈ s
    · simp [hx,hs hx]
    · simp [hx]
  have ball {s : Set α} (hs : s ⊆ A) :
      L p μ (s.indicator f) (Shell.piece p μ f s) :=
    L_valid.self ⟨_, (L_valid.self hf).ldom (dom hs)⟩
  refine ⟨by simp [Shell.piece]; exact L_valid.norm_zero, ?_, ?_⟩
  · exact fun hs ht => L_valid.norm_le ((ball ht).ldom (dom hs))
  · intro s t hs ht
    refine L_valid.norm_le ((ball hs).lpair (ball ht) ?_)
    intro x
    by_cases hxs : x ∈ s
    · simp [hxs]
    by_cases hxt : x ∈ t <;> simp [hxs,hxt]

end

/-! ## Violation witness -/

structure Heavy (β : Budget) (M : Hy (Set α → ℝ)) (p : Hy ℝ) (A : Hy (Set α)) : Prop where
  mass : Ev (Mass M A)
  high : p ≺[β] M A

def Part (A B : Hy (Set α)) : Prop :=
  ∀ {x : Hy α}, Ev (x ∈ A) → Ev (x ∈ B)
scoped notation:50 A:51 " ⊏ " B:51 => Part A B

variable {A D F : Hy (Set α)}

lemma Part.refl : A ⊏ A := fun h => h
lemma Part.trans (h : A ⊏ D) (k : D ⊏ F) : A ⊏ F := fun hx => k (h hx)
lemma Part.sub (h : A ⊏ D) : Ev (A ⊆ D) :=
  ev_forall.mpr fun _ => ev_imp.mpr h
lemma Part.of (h : Ev (A ⊆ D)) : A ⊏ D :=
  fun hx => (h.and hx).mono fun ⟨h,k⟩ => h k

variable {β : Budget} {M : Hy (Set α → ℝ)} {p R : Hy ℝ}

namespace Heavy

lemma nonempty (h : Heavy β M p A) : Ev A.Nonempty :=
  (h.mass.and h.high.nz).mono fun ⟨hm,hp⟩ =>
    nonempty_iff_ne_empty.mpr fun e => hp (e ▸ hm.empty)
lemma point (h : Heavy β M p A) : ∃ x : Hy α, Ev (x ∈ A) :=
  ev_exists.mp h.nonempty
lemma false (h : Heavy β M p A) (hf : M A ≲[β] p) : False := h.high hf
lemma pos (h : Heavy β M p A) : Ev (0 < M A) :=
  (h.mass.and h.high.nz).mono fun ⟨hm,hp⟩ => lt_of_le_of_ne hm.nonneg hp.symm

section
open scoped RealArith

lemma take (h : Heavy β M p A)
    (S : Hy (Finset ι)) (f : Hy (ι → Set α))
    (hf : ∀ x : Hy α, Ev (x ∈ A) → ∃ i : Hy ι, Ev (i ∈ S) ∧ Ev (x ∈ f i)) :
    ∃ (i : Hy ι) (D : Hy (Set α)), Ev (i ∈ S) ∧ D ⊏ A ∧ D ⊏ f i ∧
      (∀ q : Hy ℝ, S.card * q ≺[β] M A → Heavy β M q D) := by
  have hc : Ev (∀ x ∈ A, ∃ i ∈ S, x ∈ f i) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_exists.mpr <| by
      obtain ⟨i,hi,hy⟩ := hf x hx
      exact ⟨i,hi.and hy⟩
  have hp : Ev (∃ i ∈ S, M A ≤ S.card * M (A ∩ f i)) := by
    filter_upwards [h.mass,h.high.nz,hc] with _ hm h0 hc
    exact hm.pick h0 S f hc
  obtain ⟨i,hi⟩ := ev_exists.mp hp
  refine ⟨i,A ∩ f i,hi.left,fun hx => hx.left,
    fun hx => hx.right, fun q hq =>
      ⟨h.mass.mono (fun m => m.subset inter_subset_left), ?_⟩⟩
  ugrow [hq,h.pos,hi.right]

lemma pick (h : Heavy β M p A)
    (S : Hy (Finset ι)) (hc : ↑S.card ≲[β] 1) (f : Hy (ι → Set α))
    (hf : ∀ x : Hy α, Ev (x ∈ A) → ∃ i : Hy ι, Ev (i ∈ S) ∧ Ev (x ∈ f i)) :
    ∃ (i : Hy ι) (D : Hy (Set α)), Ev (i ∈ S) ∧ D ⊏ A ∧ Heavy β M p D ∧ D ⊏ f i := by
  obtain ⟨i,D,hi,hd,he,hq⟩ := h.take S f hf
  exact ⟨i,D,hi,hd,hq p (by ugrow [hc,h.high]),he⟩

lemma label (h : Heavy β M p A)
    (S : Hy (Finset ι)) (hc : ↑S.card ≲[β] 1) (f : Hy (α → ι))
    (hf : ∀ x : Hy α, Ev (x ∈ A) → Ev (f x ∈ S)) :
    ∃ (i : Hy ι) (D : Hy (Set α)), Ev (i ∈ S) ∧ D ⊏ A ∧ Heavy β M p D ∧
      ∀ x : Hy α, Ev (x ∈ D) → Ev (f x = i) :=
  let ⟨i,D,hi,hd,hD,hf⟩ := h.pick S hc (fun i => {x | f x = i}) fun x hx =>
    ⟨f x,hf x hx,.of_forall rfl⟩
  ⟨i,D,hi,hd,hD,fun _ hx => hf hx⟩

lemma grid [Nonempty α] (h : Heavy β M p A) (f : Hy (α → ℝ))
    (hf : ∀ x : Hy α, Ev (x ∈ A) → f x ≲[β] 1)
    {s q : Hy ℝ} (hs : s ≲[β] 1 ∧ Ev (0 < s) ∧ q ≺[β] s * M A) :
    ∃ D : Hy (Set α), D ⊏ A ∧ Heavy β M q D ∧
      ∀ x y : Hy α, Ev (x ∈ D) → Ev (y ∈ D) → Ev (|f x - f y| ≤ s) := by
  obtain ⟨C,hc,hp,hf⟩ := β.uniform (· ∈ A) f (fun _ => 1) hf
  let W : Hy ℕ := ⌊(2*C)/s⌋₊ + 1
  have hw : Ev ((W : ℝ) ≤ 2*C/s + 1) := by
    filter_upwards [hp,hs.2.1] with _ hp hpos
    rw [show (W : ℝ) = (⌊(2*C)/s⌋₊ : ℝ) + 1 by unfold W; push_cast; rfl]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  let F : Hy (α → ℕ) := fun x => ⌊(f x + C)/s⌋₊
  have hbox (x : Hy α) (hx : Ev (x ∈ A)) :
      Ev (F x ∈ Finset.range W ∧ F x * s ≤ f x + C ∧ f x + C < (F x+1) * s) := by
    filter_upwards [hs.2.1,hx,hf] with _ hpos hx hf
    specialize hf x hx
    rw [abs_one,mul_one,abs_le] at hf
    have hn : 0 ≤ f x + C := by rarith [hf.1]
    rw [Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ?_ hpos.le)),
      (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hn hpos.le)),
      (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)⟩
    rarith [hf.2]
  obtain ⟨i,D,_,hd,he,hD⟩ := h.take (Finset.range W) (fun i => {x | F x = i})
    fun x hx => ⟨F x,(hbox x hx).left,.of_forall rfl⟩
  refine ⟨D,hd,hD q ?_,fun x y hx hy => ?_⟩
  · simp only [Finset.card_range]
    have h0 : Ev (0 ≤ (W : ℝ)) := .of_forall (Nat.cast_nonneg _)
    ugrow [hs,hc,hp,h0,hw]
  · have hi : Ev (F x = F y) := (he hx).and (he hy) |>.mono fun ⟨hx,hy⟩ => Eq.trans hx (Eq.symm hy)
    have hb : Ev (|f x - f y| ≤ s) := by
      filter_upwards [hi,(hbox x (hd hx)).right,(hbox y (hd hy)).right] with _ hi hx hy
      rw [hi] at hx
      rw [abs_le]
      constructor
      · rarith [hx.1,hy.2]
      · rarith [hy.1,hx.2]
    exact hb

lemma shrink [Nonempty α] (h : Heavy β M p A) (f : Hy (α → ℝ))
    (hf : ∀ x : Hy α, Ev (x ∈ A) → f x ≲[β] 1) :
    ∃ D : Hy (Set α), D ⊏ A ∧ Heavy β M p D ∧
      ∀ x y : Hy α, Ev (x ∈ D) → Ev (y ∈ D) → f x - f y ≺[β] 1 := by
  obtain ⟨e,he,he'⟩ := β.exists_eps
  let s : Hy ℝ := √(|p| / M A) + e
  have hs : s ≺[β] 1 ∧ Ev (0 < s) ∧ p ≺[β] s * M A := by
    unfold s; ugrow [he,he',h.high,h.pos]
  obtain ⟨D,hd,hD,hb⟩ := h.grid f hf ⟨hs.1.bound,hs.2⟩
  exact ⟨D,hd,hD,fun x y hx hy => by ugrow [hb x y hx hy,hs.1]⟩

lemma shrink_many [Nonempty α] (h : Heavy β M p A) (S : Finset ι)
    (f : ι → Hy (α → ℝ))
    (hf : ∀ i ∈ S, ∀ x : Hy α, Ev (x ∈ A) → f i x ≲[β] 1) :
    ∃ D : Hy (Set α), D ⊏ A ∧ Heavy β M p D ∧
      ∀ i ∈ S, ∀ x y : Hy α, Ev (x ∈ D) → Ev (y ∈ D) → f i x - f i y ≺[β] 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨A,Part.refl,h,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨D,hd,hD,g⟩ := ih fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    obtain ⟨F,hf,hF,b⟩ := hD.shrink (f i) fun x hx => hf i (Finset.mem_insert_self ..) x (hd hx)
    refine ⟨F,hf.trans hd,hF,?_⟩
    intro j hj x y hx hy
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact b _ _ hx hy
    exact g j hj x y (hf hx) (hf hy)

lemma coord_max [Fintype ι] [Nonempty ι] (x : Hy (ι → ℝ)) :
    ∃ i : ι, Ev (‖x‖ ≤ |x i|) := by
  by_contra! hh
  have he : Ev (∀ i, ¬‖x‖ ≤ |x i|) := eventually_all.mpr fun i => ev_not.mpr (hh i)
  obtain ⟨u,hu⟩ := he.exists_point
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => |@x u i|) Finset.univ_nonempty
  exact hu i ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => hi j (Finset.mem_univ j))

lemma focus [Nonempty α] [Fintype ι] [Nonempty ι] (h : Heavy β M p A)
    (f : Hy (α → (ι → ℝ))) (hR : Ev (0 < R))
    (hf : ∀ x y : Hy α, Ev (x ∈ A) → Ev (y ∈ A) → ‖f x - f y‖ ≲[β] R) :
    ∃ D : Hy (Set α), D ⊏ A ∧ Heavy β M p D ∧
      ∀ x y : Hy α, Ev (x ∈ D) → Ev (y ∈ D) → ‖f x - f y‖ ≺[β] R := by
  obtain ⟨z,hz⟩ := h.point
  obtain ⟨D,hd,hD,b⟩ := h.shrink_many Finset.univ (fun i => fun x => (f x i - f z i) / R)
    (fun i _ x hx => by
      have hm : Ev (|f x i - f z i| ≤ ‖f x - f z‖) := .of_forall (norm_le_pi_norm (f x - f z) i)
      ugrow [hR,hf x z hx hz,hm])
  refine ⟨D,hd,hD,fun x y hx hy => ?_⟩
  obtain ⟨i,hi⟩ := coord_max (f x - f y)
  specialize b i (Finset.mem_univ i) x y hx hy
  simp only [← sub_div, sub_sub_sub_cancel_right] at b
  simp only [Pi.sub_apply] at hi
  ugrow [hi,hR,b]

/-- Fixing logarithmic scale. -/
lemma snap [Nonempty α] (h : Heavy β M p A) (f : Hy (α → ℝ))
    (hf : ∀ x : Hy α, Ev (x ∈ A) → Ev (0 < f x) ∧ Real.log (f x) ≲[β] 1) :
    ∃ D : Hy (Set α), D ⊏ A ∧ Heavy β M p D ∧
      ∀ x y : Hy α, Ev (x ∈ D) → Ev (y ∈ D) → Ev (f x ≤ 2 * f y) := by
  obtain ⟨D,hd,hD,b⟩ := h.shrink (Real.log ∘ f) (fun x hx => (hf x hx).2)
  refine ⟨D,hd,hD,fun x y hx hy => ?_⟩
  have hm : Ev (Real.log (f x) - Real.log (f y) ≤ Real.log 2) := by
    have bb : Real.log (f x) - Real.log (f y) ≺[β] 1 := b x y hx hy
    ugrow [bb, Real.log_pos (show 1 < (2:ℝ) by norm_num)]
  filter_upwards [(hf x (hd hx)).1,(hf y (hd hy)).1,hm] with _ hx hy hm
  rw [← Real.log_le_log_iff hx (by positivity), Real.log_mul (by norm_num) hy.ne']
  exact sub_le_iff_le_add.mp hm

end

end Heavy

section Lp

variable [MeasurableSpace α] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F]
variable {t : OneTwo} {μ : Hy (Measure α)} {f : Hy (α → E)}

lemma Heavy.ban (h : Heavy β (piece t μ f) p A)
    (g : A.indicator f ≲g[β, L t μ] p) : False :=
  h.high (L_ev.norm g)

lemma l_of_heavy_on (hin : Ev ((L t μ).mem (A.indicator f)))
    (h : Heavy β (piece t μ f) p A → False) :
    A.indicator f ≲g[β, L t μ] p :=
  L_ev.iff.mpr ⟨hin, by_contra fun hn => h ⟨hin.mono Mass.piece,hn⟩⟩

lemma piece_pay [Nonempty α] {S : Hy ℝ} (hs : A ⊏ D) (hd : Ev (MeasurableSet D))
    {g : Hy (α → F)}
    (hg : g ≲g[β, L t (μ.restrict D)] R)
    (hf : ∀ x : Hy α, Ev (x ∈ A) → ‖f x‖ ≲[β] S * ‖g x‖) :
    piece t μ f A ≲[β] S * R := by
  show (L t μ).norm (A.indicator f) ≲[β] _
  refine L_ev.norm ((hg.lindicator hd).lscale ?_)
  intro x
  by_cases hx : Ev (x ∈ A)
  · have ha : Ev (‖A.indicator f x‖ = ‖f x‖) :=
      hx.mono fun e => congrArg _ (indicator_of_mem e _)
    have hb : Ev (‖D.indicator g x‖ = ‖g x‖) :=
      (hs hx).mono fun e => congrArg _ (indicator_of_mem e _)
    ugrow [ha,hb,hf x hx]
  · have ha : Ev (‖A.indicator f x‖ = 0) :=
      (ev_not.mpr hx).mono fun e => by rw [indicator_of_notMem e, norm_zero]
    ugrow [ha]

lemma piece_size [Nonempty α] (ha : Ev (μ A < ⊤))
    (hf : ∀ x : Hy α, Ev (x ∈ A) → ‖f x‖ ≲[β] R) :
    piece t μ f A ≲[β] R * t.root (μ.real A) := by
  let D : Hy (Set α) := toMeasurable μ A
  refine piece_pay (Part.of (D := D) ?_) ?_ (g := fun _ => (1:ℝ)) ?_ ?_
  · exact .of_forall (fun h => subset_toMeasurable μ A h)
  · exact .of_forall (measurableSet_toMeasurable ..)
  · refine .of_ball ?_
    filter_upwards [ha] with _ ha
    have : IsFiniteMeasure (μ.restrict (toMeasurable μ A)) := ⟨by simpa⟩
    simpa [Measure.real] using (Gauge.ball.lunit (μ := μ.restrict (toMeasurable μ A)) (p := t))
  · simpa using hf

lemma integral_of_heavy {g : Hy (α → ℝ)} (ha : Ev (MeasurableSet A))
    (h : Heavy β (piece .one μ g) p A → False) :
    (∫ x in A, g x ∂μ) ≲[β] p := by
  have he : Ev ((∫ x, A.indicator g x ∂μ) = ∫ x in A, g x ∂μ) := ha.mono integral_indicator
  by_cases hi : Ev (Integrable (A.indicator g) μ)
  · have hm := l_of_heavy_on (hi.mono (fun i => ⟨_,Gauge.ball.lof_integrable i.norm⟩)) h
    have hb := hm.lintegral
    simp only [Real.norm_eq_abs] at hb
    ugrow [he,hb]
  · have hz : Ev ((∫ x, A.indicator g x ∂μ) = 0) := (ev_not.mpr hi).mono integral_undef
    ugrow [he,hz]

end Lp

/-! ## Volume bounds -/

lemma volume_le_box {n : ℕ} {A : Set (V n)} (f : V n → V n)
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ A, ∀ y ∈ A, ‖x-y‖ ≤ C * ‖f x - f y‖)
    (w : V n) (hw : ∀ x ∈ A, ∀ i, |f x i| ≤ w i) :
    volume.real A ≤ C^n * ∏ i, (2 * |w i|) := by
  let K : NNReal := ⟨C,hC⟩
  let g := Function.invFunOn f A
  let p : V n := fun i => |w i|
  have hi : InjOn f A := by
    intro x hx y hy h
    have := hf x hx y hy
    rw [h,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at this
    exact this
  have hig : LeftInvOn g f A := hi.leftInvOn_invFunOn
  have hg : LipschitzOnWith K g (f '' A) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hig hx,hig hy,dist_eq_norm,dist_eq_norm]
    exact hf _ hx _ hy
  have hs : A ⊆ g '' f '' A :=
    fun x hx => ⟨_,⟨x,hx,rfl⟩,hig hx⟩
  have hb : f '' A ⊆ Icc (-p) p := by
    rintro _ ⟨x,hx,rfl⟩
    have hm i := abs_le.mp ((hw x hx i).trans (le_abs_self _))
    exact ⟨fun i => (hm i).1, fun i => (hm i).2⟩
  have hv := hg.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card (Fin n)))
  rw [hausdorffMeasure_pi_real,Fintype.card_fin,ENNReal.rpow_natCast] at hv
  have hu : volume A ≤ K^n * volume (Icc (-p) p) :=
    (measure_mono hs).trans (hv.trans (mul_le_mul' le_rfl (measure_mono hb)))
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by rw [← ENNReal.coe_pow]; exact ENNReal.coe_ne_top)
    isCompact_Icc.measure_lt_top.ne) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal, Real.volume_Icc_pi] at this
  simp only [p,Pi.neg_apply,sub_neg_eq_add,← two_mul,ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _))] at this
  exact this

variable {U : Hy (Set (V 4))}

/-- Four-dimensional box test on a patch. -/
lemma volume_box4 (f : Hy (V 4 → V 4)) (w : Hy (V 4))
    (hf : ∀ x y : Hy (V 4), Ev (x ∈ U) → Ev (y ∈ U) → ‖x-y‖ ≲[β] ‖f x - f y‖)
    (hw : ∀ i : Fin 4, ∀ x : Hy (V 4), Ev (x ∈ U) → f x i ≲[β] w i) :
    volume.real U ≲[β] w 0 * w 1 * w 2 * w 3 := by
  obtain ⟨C,hC,hp,hf⟩ := β.uniform (fun z : V 4 × V 4 => z.1 ∈ U ∧ z.2 ∈ U)
    (fun z => ‖z.1-z.2‖) (fun z => ‖f z.1 - f z.2‖) (fun z h => hf _ _ h.left h.right)
  obtain ⟨D,hD,hq,hw⟩ := β.uniform (fun z : V 4 × Fin 4 => z.1 ∈ U)
    (fun z => f z.1 z.2) (fun z => w z.2) (by
      intro z h
      have he : ∃ i : Fin 4, Ev (z.2 = i) := by
        by_contra! hn
        have hall : Ev (∀ i, z.2 ≠ i) := eventually_all.mpr fun i => ev_not.mpr (hn i)
        obtain ⟨_,hh⟩ := hall.exists_point
        exact hh _ rfl
      obtain ⟨i,he⟩ := he
      have e : Ev (f z.1 z.2 = f z.1 i ∧ w z.2 = w i) := he.mono fun he => by rw [he]; exact ⟨rfl,rfl⟩
      ugrow [e,hw i z.1 h])
  have hb : Ev (volume.real U ≤ C^4 * ∏ i, (2 * |D * (|w i|)|)) := by
    filter_upwards [hp,hf,hw] with _ hp hf hw
    refine volume_le_box f hp.le (fun x hx y hy => ?_) _ fun x hx i => hw (x,i) hx
    simpa using hf (x,y) ⟨hx,hy⟩
  simp only [Fin.prod_univ_four] at hb
  have hn : Ev (0 ≤ volume.real U) := .of_forall measureReal_nonneg
  ugrow [hn,hb,hC,hD]

/-- A system of n scalar labels on a patch. They are small and their secants
can be modeled by a fixed linear surjection with controlled right inverse. -/
structure Tray (β : Budget) (U : Hy (Set (V 4))) {n : ℕ} (w : Hy (V n))
    (L : Hy (V 4 →ₗ[ℝ] V n)) : Prop where
  fill : ∀ y : Hy (V n), ∃ x : Hy (V 4), Ev (L x = y) ∧ ‖x‖ ≲[β] ‖y‖
  labels : ∃ f : Hy (V 4 → V n),
    (∀ i : Fin n, ∀ x : Hy (V 4), Ev (x ∈ U) → f x i ≲[β] w i) ∧
    (∀ i : Fin n, ∀ x y : Hy (V 4), Ev (x ∈ U) → Ev (y ∈ U) →
      f x i - f y i - L (x-y) i ≺₀[β] ‖x-y‖)

namespace Tray

lemma nil : Tray β U ![] 0 where
  fill y := ⟨0,.of_forall (Subsingleton.elim ..),by simp; ugrow []⟩
  labels := ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

variable {n : ℕ} {w : Hy (V n)} {L : Hy (V 4 →ₗ[ℝ] V n)}

def push (g : V 4 →ₗ[ℝ] ℝ) (L : V 4 →ₗ[ℝ] V n) : V 4 →ₗ[ℝ] V (n+1) where
  toFun x := Matrix.vecCons (g x) (L x)
  map_add' := by intros; ext i; cases i using Fin.cases <;> simp
  map_smul' := by intros; ext i; cases i using Fin.cases <;> simp

lemma add (h : Tray β U w L) {d : Hy ℝ} {G : Hy (V 4 →ₗ[ℝ] ℝ)}
    {v : Hy (V 4)} (hv : ‖v‖ ≲[β] 1) (hl : Ev (L v = 0)) (hg : 1 ≲[β] G v)
    (hG : ∀ x : Hy (V 4), G x ≲[β] ‖x‖) (g : Hy (V 4 → ℝ))
    (hd : ∀ x : Hy (V 4), Ev (x ∈ U) → g x ≲[β] d)
    (he : ∀ x y : Hy (V 4), Ev (x ∈ U) → Ev (y ∈ U) →
      g x - g y - G (x-y) ≺₀[β] ‖x-y‖) :
    Tray β U (Matrix.vecCons d w) (push G L) where
  fill y := by
    obtain ⟨x,hx,hb⟩ := h.fill (fun i => y i.succ)
    refine ⟨x + ((y 0 - G x) / G v) • v, ?_, ?_⟩
    · filter_upwards [hx,hl,hg.nz (.of_forall one_ne_zero)] with _ hx hl hn
      ext i
      cases i using Fin.cases
      · simp [push,div_mul_cancel₀ _ hn]
      · simp [push,hx,hl]
    · have hw : Ev (‖(fun i : Fin n => y i.succ)‖ ≤ ‖y‖) :=
        .of_forall ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm y _)
      have hz : Ev (|y 0| ≤ ‖y‖) := .of_forall (norm_le_pi_norm y 0)
      have hm : Ev (‖x + ((y 0 - G x) / G v) • v‖ ≤ ‖x‖ + |(y 0 - G x) / G v| * ‖v‖) :=
        .of_forall ((norm_add_le ..).trans (by rw [norm_smul, Real.norm_eq_abs]))
      ugrow [hm,hz,hw,hb,hG x,hg,hv]
  labels := by
    obtain ⟨f,hf,ht⟩ := h.labels
    refine ⟨fun x => Matrix.vecCons (g x) (f x), ?_, ?_⟩
    · intro i
      cases i using Fin.cases
      · exact hd
      · simpa using hf _
    · intro i
      cases i using Fin.cases
      · exact he
      · simpa [push] using ht _

lemma extend (h : Tray β U w L) (hn : n < 4) {z : Hy (V 4)}
    (hz : ∀ x : Hy (V 4), Ev (x ∈ U) → ‖x-z‖ ≲[β] R) :
    ∃ L' : Hy (V 4 →ₗ[ℝ] V (n+1)), Tray β U (Matrix.vecCons R w) L' := by
  have hm : Ev (∃ v, ‖v‖ = 1 ∧ L v = 0) := .of_forall <| by
    intro _
    have hK : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa [V] using hn)
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    refine ⟨‖x‖⁻¹ • x, ?_, (LinearMap.ker L).smul_mem _ hx⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  obtain ⟨v,hv⟩ := ev_exists.mp hm
  obtain ⟨i,hi⟩ := Heavy.coord_max v
  have hg (x : Hy (V 4)) : x i ≲[β] ‖x‖ := by
    have e : Ev (|x i| ≤ ‖x‖) := .of_forall (norm_le_pi_norm x i)
    ugrow [e]
  refine ⟨push (LinearMap.proj i) L, h.add (by ugrow [hv.left]) hv.right ?_ hg
    (fun x => x i - z i) (fun x hx => (hg (x-z)).trans (hz x hx)) ?_⟩
  · change 1 ≲[β] v i
    ugrow [hi,hv.left]
  · intro x y _ _
    left; exact .of_forall (by simp)

lemma volume4 {w : Hy (V 4)} {L : Hy (V 4 →ₗ[ℝ] V 4)}
    (h : Tray β U w L) :
    volume.real U ≲[β] w 0 * w 1 * w 2 * w 3 := by
  obtain ⟨f,hf,he⟩ := h.labels
  have hinj : Ev (Function.Injective L) := by
    have hs : Ev (Function.Surjective L) :=
      ev_forall.mpr fun y => ev_exists.mpr <| by obtain ⟨x,g,-⟩ := h.fill y; exact ⟨x,g⟩
    exact hs.mono LinearMap.injective_iff_surjective.mpr
  refine volume_box4 f w (fun x y hx hy => ?_) hf
  obtain ⟨v,hv,hb⟩ := h.fill (L (x-y))
  obtain ⟨i,hi⟩ := Heavy.coord_max (L (x-y))
  have e : Ev (‖v‖ = ‖x-y‖) := (hinj.and hv).mono fun ⟨hg,he⟩ => congrArg _ (hg he)
  have hm : Ev (|f x i - f y i| ≤ ‖f x - f y‖) := .of_forall (norm_le_pi_norm (f x - f y) i)
  ugrow [e,hb,hi,hm,he i x y hx hy]

lemma volume2 {w : Hy (V 2)} {L : Hy (V 4 →ₗ[ℝ] V 2)} {z : Hy (V 4)}
    (h : Tray β U w L) (hz : ∀ x : Hy (V 4), Ev (x ∈ U) → ‖x-z‖ ≲[β] R) :
    volume.real U ≲[β] R * R * w 0 * w 1 := by
  obtain ⟨_,h⟩ := h.extend (by decide) hz
  obtain ⟨_,h⟩ := h.extend (by decide) hz
  exact h.volume4

lemma volume1 {w : Hy (V 1)} {L : Hy (V 4 →ₗ[ℝ] V 1)} {z : Hy (V 4)}
    (h : Tray β U w L) (hz : ∀ x : Hy (V 4), Ev (x ∈ U) → ‖x-z‖ ≲[β] R) :
    volume.real U ≲[β] R * R * R * w 0 := by
  obtain ⟨_,h⟩ := h.extend (by decide) hz
  exact h.volume2 hz

end Tray

lemma volume0 {z : Hy (V 4)}
    (hz : ∀ x : Hy (V 4), Ev (x ∈ U) → ‖x-z‖ ≲[β] R) :
    volume.real U ≲[β] R * R * R * R := by
  obtain ⟨_,h⟩ := Tray.nil.extend (by decide) hz
  exact h.volume1 hz

lemma volume_span {U : Hy (Set ℝ)} {x : Hy ℝ}
    (hx : ∀ y : Hy ℝ, Ev (y ∈ U) → y - x ≲[β] R) :
    volume.real U ≲[β] R := by
  obtain ⟨C,hc,hp,hx⟩ := β.uniform (· ∈ U) (· - x) (fun _ => R) hx
  have hb : Ev (0 ≤ volume.real U ∧ volume.real U ≤ 2 * (C * |R|)) := by
    filter_upwards [hp,hx] with _ hp hx
    rw [← Real.volume_real_closedBall (a := x) (by positivity)]
    refine ⟨measureReal_nonneg, measureReal_mono ?_ (isCompact_closedBall ..).measure_lt_top.ne⟩
    intro y hy
    simpa [Metric.mem_closedBall, Real.dist_eq] using hx y hy
  ugrow [hb,hc]

lemma Heavy.spread {U : Hy (Set ℝ)} (h : Heavy β volume.real p U)
    (x : Hy ℝ) : ∃ y : Hy ℝ, Ev (y ∈ U) ∧ p ≺[β] y - x := by
  by_contra! hn
  exact h.high (volume_span (x := x) (fun y hy => by ugrow [hn y hy]))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Shell
