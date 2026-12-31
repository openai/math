module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LoomChoir
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Campaign

/-!
# Coherent rounding on a table

One rounding threshold can be used over a whole table, preserving
liftability. This is useful to get perfect coherence across
repeated inputs, even if those coincidences are not represented by
a liftable relation.

We apply this to the interface, proving
the simultaneous ping result in its form for tables (`makeChoir`).

1. For the cut choices: cover the possible standard parts
   of shapes by countably many neighborhoods, each with a
   good cut working through the closure.
2. Choose one such neighborhood index per score, consistently
   on repeated scores. The technique for doing this liftably
   is coherent rounding on a fine grid, so we can make choices
   on representatives, and get a standard index.
3. With cuts fixed, perform a liftable search for the chirps.
   Here we use a liftable approximate test for a large enough ping.
   Existence follows by the sounding result in each (finite) group.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
public section

section
namespace Ext.J
open ZoomCalc Ultra

private theorem avoid_grid {R : Type} (s : Finset R) (f : R → ℝ) :
    ∃ t : ℝ, 1/4 ≤ t ∧ t ≤ 3/4 ∧
      ∀ x ∈ s, ∀ k : ℤ, 1/(4*(s.card+1 : ℝ)) ≤ |f x + t - k| := by
  classical
  let N := s.card+1
  let h := 1 / (4 * (N : ℝ))
  have posN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_pos s.card
  have hp : 0 < h := by unfold h; positivity
  have last : 2*h*N = 1/2 := by
    unfold h
    field_simp
    norm_num
  have hs : 2*h ≤ 1/2 := last ▸ le_mul_of_one_le_right (by positivity) posN
  let t (i : Fin N) := 1/4 + 2*h*i.val
  have lo (i) : 1/4 ≤ t i := le_add_of_nonneg_right (by positivity)
  have hi (i : Fin N) : t i ≤ 3/4 := by
    have q : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    unfold t
    linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ 2*h by positivity)]
  rw [← Nat.cast_add_one]
  by_contra! bad
  have ex (i : Fin N) : ∃ x : s, ∃ k : ℤ, |f x + t i - k| < h := by
    obtain ⟨x,hx,k,hk⟩ := bad (t i) (lo i) (hi i)
    exact ⟨⟨x,hx⟩, k,hk⟩
  choose x k hk using ex
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt x (by simp [N])
  wlog o : i < j generalizing i j
  · exact this _ _ ne.symm eq.symm (lt_of_le_of_ne (le_of_not_gt o) ne.symm)
  have I := abs_lt.mp (hk i)
  have J := abs_lt.mp (hk j)
  rw [eq] at I
  have far : t i + 2*h ≤ t j := by
    have q : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt o
    unfold t
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ 2*h by positivity)]
  have strict : k i < k j := by
    have q : (k i : ℝ) < k j := by linarith only [I.1,J.2,far]
    exact_mod_cast q
  have gap : (k i : ℝ)+1 ≤ k j := by exact_mod_cast Int.add_one_le_of_lt strict
  linarith only [gap,I.2,J.1,lo i,hi j,hs]

variable [Zoom] {A R : Type} [Reps A R] {f : A → K}

/-- Floor lifts away from its walls. -/
theorem liftsOn_zed_floor {U : Set A} (hf : LiftsOn f U)
    (h : ∀ x ∈ U, ¬ IntK (f x)) :
    LiftsOn (fun x => Zed.floor (f x)) U := by
  rcases hf with ⟨g,hg⟩
  refine ⟨fun y => ⌊g y⌋, ?_⟩
  intro x hx y hy
  obtain ⟨i,hi⟩ := exists_reads (Zed.floor (f x))
  have lower : (Zed.floor (f x)).val < f x :=
    lt_of_le_of_ne (f x).floor_le fun e => h x hx (e ▸ (Zed.floor (f x)).int)
  have hr := Zed.reads.mp hi
  have r := hg hx hy
  exact hi.congr (((hr.ev_lt r lower).and (r.ev_lt (hr.add .one) (f x).lt_floor_add_one)).mono
    fun z => (Int.floor_eq_iff.mpr ⟨z.1.le,z.2⟩).symm)

variable [Tabular A]
/-- Avoid all walls over a table by a common shift. -/
theorem exists_grid_offset (hf : Lifts f) :
    ∃ t : K, 1/4 ≤ t ∧ t ≤ 3/4 ∧
      ∀ x i, IntK i → 1/(4*(tabCard A+1)) ≤ |f x+t-i| := by
  have four : Reads (4:K) 4 := .ofNat _
  have one : Reads (1:K) 1 := .one
  rcases hf with ⟨g,hg⟩
  obtain ⟨u,hu⟩ := ev_exists.mp (.of_forall (avoid_grid (tableZ A) g))
  have m : Moderate u :=
    one.moderate.of_bound (.of_abs_le (hu.mono fun z => by
      rw [abs_one,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans z.1)]
      exact z.2.1.trans (by norm_num)))
  refine ⟨_, (one.div four (by norm_num)).le m.reads (hu.mono fun z => z.1),
    m.reads.le ((Reads.ofNat _).div four (by norm_num)) (hu.mono fun z => z.2.1), ?_⟩
  intro x i hi
  obtain ⟨j,hj⟩ := hi
  obtain ⟨y,hy⟩ := exists_reads x
  have hn : 4*(tabCard A+1) ≠ 0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (add_pos_of_nonneg_of_pos tabCard_nonneg one_pos))
  exact (one.div (four.mul ((reads_tabCard A).add one)) hn).le
    (((hg (Set.mem_univ x) hy).add m.reads).sub hj).abs
    ((hu.and hy.mem_tableZ).mono fun z => z.1.2.2 _ z.2 _)

/-- Round coherently over the table, by a common choice of threshold. -/
theorem round_table (hf : Lifts f) :
    ∃ t : K, 1/4 ≤ t ∧ t ≤ 3/4 ∧ Lifts (fun x => Zed.floor (f x+t)) := by
  obtain ⟨t,ht,ht',h⟩ := exists_grid_offset hf
  refine ⟨t,ht,ht', liftsOn_zed_floor (hf.add (.const _)) ?_⟩
  intro x _ hx
  have q := h x _ hx
  rw [sub_self,abs_zero] at q
  have hn : 0 ≤ tabCard A := tabCard_nonneg
  exact (not_lt_of_ge q) (by positivity)

end Ext.J
end

/-! ## Coherent choices on the shadow -/

section
namespace ZoomCalc
open Ultra Filter Ext.J
open scoped Topology

variable {A R B S D : Type} [Reps A R] [Reps B S]

/-- Split on a standard value. -/
theorem LiftsOn.split_standard [Reps D D] [StandardZ D]
    {f : A → B} {g : A → D} {U : Set A}
    (hg : LiftsOn g U) (h : ∀ d, LiftsOn f {a | a ∈ U ∧ g a = d}) :
    LiftsOn f U :=
  ⟨fun x => (h (hg.model x)).model x, fun a ha x hx =>
    ((h (g a)).models ⟨ha,rfl⟩ hx).congr
      ((hg.models ha hx).ev_standard.mono fun e => by dsimp only at *; rw [e])⟩

variable [TopologicalSpace S]

/-- A coherent shadowing lift: shadow accuracy and exact raw
repetition across copies. -/
def Coherent (f : A → B) : Prop :=
  ∃ g : Hy (R → S),
    (∀ a x, Reads a x → ∀ s, Shadows (f a) s → Tendsto (fun i => @g i (@x i)) uf (𝓝 s)) ∧
    (∀ a a' (x y : Hy R), Reads a x → Reads a' y → f a = f a' → Ev (g x = g y))

namespace Coherent

theorem prod [ShadowReps B S] {C T : Type} [TopologicalSpace T] [Reps C T]
    [ShadowReps C T] {f : A → B × C}
    (h : Coherent (fun a => (f a).1)) (k : Coherent (fun a => (f a).2)) :
    Coherent f := by
  obtain ⟨g,h₁,h₂⟩ := h
  obtain ⟨j,k₁,k₂⟩ := k
  exact ⟨fun x => (g x,j x),
    fun a x hx s hs => (h₁ a x hx _ hs.fst).prodMk_nhds (k₁ a x hx _ hs.snd),
    fun a b x y hx hy he => (h₂ a b x y hx hy (congrArg _ he)).mp
      ((k₂ a b x y hx hy (congrArg _ he)).mono fun e₂ e₁ => Prod.ext e₁ e₂)⟩

theorem pi [ShadowReps B S] {ι : Type} [Finite ι] {f : A → ι → B}
    (h : ∀ i, Coherent (fun a => f a i)) : Coherent f := by
  choose g h k using h
  refine ⟨fun x i => g i x, fun a x hx s hs =>
    tendsto_pi_nhds.mpr fun i => h i a x hx _ (hs.apply i), ?_⟩
  intro a b x y hx hy he
  exact (eventually_all.mpr fun i => k i a b x y hx hy (congrFun he i)).mono
    fun _ hi => funext hi

theorem scalar [Zoom] [Tabular A] {f : A → K} (hf : Lifts f) : Coherent f := by
  let ε : K := mon 1
  obtain ⟨t,ht,ht',p⟩ := round_table (hf.mul (.const ε⁻¹))
  let q (a) := Zed.floor (f a * ε⁻¹ + t)
  have hp : 0 < ε := mon_pos _
  have approx (a) : Shadows ((q a).val * ε - f a) 0 := by
    apply (show High 0 ε from (Price.mon _).high (by norm_num)).shadows.of_abs_le
    have e := mul_inv_cancel_right₀ hp.ne' (f a)
    have lo : (q a).val ≤ f a * ε⁻¹ + t := K.floor_le _
    have hi : f a * ε⁻¹ + t < (q a).val + 1 := K.lt_floor_add_one _
    have u := mul_le_mul_of_nonneg_right (le_of_lt hi) hp.le
    have v := mul_le_mul_of_nonneg_right lo hp.le
    apply abs_le.mpr
    constructor <;> linarith only [hp,e,u,v,
      mul_le_mul_of_nonneg_right ht hp.le, mul_le_mul_of_nonneg_right ht' hp.le]
  obtain ⟨g,h⟩ := p
  have r := Reads.rep ε
  refine ⟨fun x => g x * rep ε, ?_, ?_⟩
  · intro a x hx s hs
    have j : Shadows ((q a).val * ε) s := by simpa using (approx a).add hs
    exact j ((Zed.reads.mp (h (Set.mem_univ a) hx)).mul r)
  · intro a b x y hx hy he
    have ex : Reads (q a) (g x) := h (Set.mem_univ a) hx
    have ey : Reads (q b) (g y) := h (Set.mem_univ b) hy
    have hab : q a = q b := by unfold q; rw [he]
    rw [hab] at ex
    exact (ex.ev_eq ey).mono fun e => congrArg (fun k : ℤ => (k:ℝ) * rep ε) e

/-- Coherently choose the first member of a countable cover, up to closure. -/
theorem cover {f : A → B} (hf : Coherent f) (v : ℕ → Set S)
    (h : ∀ a, ∃ s, Shadows (f a) s ∧ ∃ n, v n ∈ 𝓝 s) :
    ∃ k : A → ℕ, Lifts k ∧
      (∀ a b, f a = f b → k a = k b) ∧
      (∀ a s, Shadows (f a) s → s ∈ closure (v (k a))) := by
  classical
  obtain ⟨g,p,r⟩ := hf
  let k (x : S) := if hx : ∃ n, x ∈ v n then Nat.find hx else 0
  have ex (a : A) : ∃ n, Ev (k (g (rep a)) = n ∧ g (rep a) ∈ v n) := by
    obtain ⟨s,hs,n,hv⟩ := h a
    have q : Ev (g (rep a) ∈ v n) := (p a _ (.rep a) s hs) hv
    by_contra e
    have z (i : Fin (n+1)) : Ev (¬(k (g (rep a)) = i ∧ g (rep a) ∈ v i)) :=
      ev_not.mpr fun he => e ⟨_,he⟩
    obtain ⟨w,hw,hn⟩ := ((eventually_all.mpr z).and q).exists
    let y := @g w (@rep _ _ _ a w)
    have j : ∃ i, y ∈ v i := ⟨n,hn⟩
    exact hw ⟨Nat.find j, Nat.lt_succ_iff.mpr (Nat.find_min' j hn)⟩
      ⟨dite_eq_left j, Nat.find_spec j⟩
  choose n hn using ex
  have reads (a b : A) (e : f a = f b) (x : Hy R) (hx : Reads a x) :
      Reads (n b) (k (g x)) :=
    StandardZ.reads_iff.mpr
      (((r a b x (rep b) hx (.rep b) e).and (hn b).left).mono fun h =>
        (congrArg k h.1).trans h.2)
  exact ⟨n, ⟨fun x => k (g x), fun a _ x hx => reads a a rfl x hx⟩,
    fun a b e => Reps.unique (reads a a rfl _ (.rep a)) (reads a b e _ (.rep a)),
    fun a s hs => mem_closure_of_tendsto (p a _ (.rep a) s hs) (hn a).right⟩

end Coherent
end ZoomCalc
end

/-! ## Application to chirps -/

section
namespace Ext.J.Fab
open ZoomCalc Det Filter
open scoped Topology ZoomCalc.Tablet

set_option genSizeOf false
set_option genInjectivity false
noncomputable section

open TopologicalSpace in
private theorem paint_cover {S : Type} [MetricSpace S]
    [SecondCountableTopology S]
    {u : Set S} {P : S → ℝ → Prop}
    (h : ∀ x ∈ u, ∃ c, ∀ᶠ y in 𝓝 x, P y c) :
    ∃ (v : ℕ → Set S) (c : ℕ → ℝ),
      (∀ x ∈ u, ∃ n, v n ∈ 𝓝 x) ∧
      ∀ n, ∀ x ∈ closure (v n), P x (c n) := by
  classical
  let Good (w : Set S) := ∃ c, closure w ⊆ {x | P x c}
  let b := insert ∅ (countableBasis S ∩ {w | Good w})
  have hc : b.Countable :=
    ((countable_countableBasis S).mono Set.inter_subset_left).insert _
  obtain ⟨v,hv⟩ := hc.exists_eq_range (Set.insert_nonempty _ _)
  have g (n) : Good (v n) := by
    have z : v n ∈ b := hv.symm ▸ Set.mem_range_self _
    rcases z with z|z
    · rw [z]; exact ⟨0, by simp⟩
    exact z.2
  choose c k using g
  refine ⟨v,c, ?_, fun n _ hx => k n hx⟩
  intro x hx
  obtain ⟨d,hd⟩ := h x hx
  obtain ⟨w,hw,hc,he⟩ := exists_mem_nhds_isClosed_subset hd
  have bas := isBasis_countableBasis S
  obtain ⟨j,hj,hxj,hle⟩ := bas.mem_nhds_iff.mp hw
  have q : j ∈ b := Or.inr ⟨hj,d, (closure_minimal hle hc).trans he⟩
  obtain ⟨n,rfl⟩ := hv.subset q
  exact ⟨n,(bas.isOpen hj).mem_nhds hxj⟩

namespace Conductor

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage}

private theorem cuts [Stencil] [StencilLaw] {n : ℕ}
    {I R : Type} [Reps I R] [Tabular I] {a : I → Score n}
    (hs : s.Valid) (ha : Lifts a) (p : ∀ i, (a i).Playable s) :
    ∃ c : I → K, Lifts c ∧
      (∀ i j, a i = a j → c i = c j) ∧
      ∀ i, (a i).Plays s (c i) := by
  obtain ⟨v,C,hv,k⟩ := paint_cover
    (u := {w : Shape ℝ n | Template s.model w}) (P := Cut s.model) (by
      intro w hw
      obtain ⟨c,hc⟩ := ((patterns hs).cut_dense hw).nonempty
      exact ⟨c, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        ((patterns hs).cut_persist hw hc)⟩)
  have q : Coherent (fun i => (a i).shape s) := by
    apply Coherent.pi
    intro j
    have l := ha.apply j
    have q0 i := ((p i).tall hs j).q_ne
    refine Coherent.prod (Coherent.prod (Coherent.scalar ?_) (Coherent.prod
      (Coherent.scalar ?_) (Coherent.scalar ?_))) (Coherent.scalar ?_)
    · exact l.fst.snd.div (.const s.n) (fun _ _ => (n_pos s).ne')
    · exact l.fst.fst.div l.fst.snd (fun i _ => q0 i)
    · exact l.snd.fst
    · exact (l.snd.snd.add (.const _)).div l.fst.snd.abs (fun i _ => abs_ne_zero.mpr (q0 i))
  obtain ⟨r,lr,e,z⟩ := q.cover v (by
    intro i; obtain ⟨w,hw,h⟩ := (p i).2; exact ⟨w,h,hv w hw⟩)
  refine ⟨_,lr.standard (fun n => K.real (C n)), fun i j h => ?_, fun i => ?_⟩
  · rw [e i j (congrArg (·.shape s) h)]
  · obtain ⟨w,-,iw⟩ := (p i).2
    exact ⟨p i, w, _, iw, .real _, k _ _ (z i _ iw)⟩

variable {I G : Tablet} {J : Type} {t : Choir I G J}

private theorem allCuts [Stencil] [StencilLaw] (hs : s.Valid) (h : t.Valid s) :
    ∃ cut : I → K, Lifts cut ∧
      (∀ n i, t.length i = n → (t.score n i).Plays s (cut i)) ∧
      (∀ n i j, t.length i = n → t.length j = n →
        t.score n i = t.score n j → cut i = cut j) := by
  have cmd (n) :
      ∃ c : I → K, LiftsOn c {i | t.length i = n} ∧
        (∀ i j, t.length i = n → t.length j = n → t.score n i = t.score n j → c i = c j) ∧
        ∀ i, t.length i = n → (t.score n i).Plays s (c i) := by
    let : Tabular {i | t.length i = n} := Tabular.subtype (h.length.eq (.const n))
    obtain ⟨c,l,e,p⟩ := cuts hs (liftsOn_iff_restrict.mp (h.score n)) (fun i => h.playable i.2)
    refine ⟨fun i => if h : t.length i = n then c ⟨i,h⟩ else 0,
      liftsOn_iff_restrict.mpr (l.congr (fun i _ => by rw [dite_eq_left (show t.length i = n from i.2)])),
      ?_, ?_⟩
    · intro i j hi hj hk
      dsimp only; rw [dite_eq_left hi,dite_eq_left hj]
      exact e _ _ hk
    · intro i hi
      dsimp only; rw [dite_eq_left hi]
      exact p ⟨i,hi⟩
  choose c l e p using cmd
  refine ⟨fun i => c (t.length i) i, h.length.split_standard (fun n => ?_), ?_, ?_⟩
  · exact ((l n).mono (fun _ h => h.2)).congr (fun i hi => by rw [hi.2])
  · rintro n i rfl
    exact p _ i rfl
  · rintro n i j hi hj hk
    dsimp only; rw [hi,hj]
    exact e n i j hi hj hk

/-- Table of steps. -/
private abbrev Dial (s : Stage) := ↥(Zed.floor (s.n.sqrt / s.Q)).set

private def turn (z : Dial s) : K := z.val.val * s.Q

private theorem turn_lifts : Lifts (turn (s:=s)) :=
  (Zed.lifts_val_iff.mpr LiftsOn.id.val).mul (.const _)

private theorem dial (hs : s.Valid) (z : Zed) :
    z ∈ (Zed.floor (s.n.sqrt / s.Q)).set ↔ |z.val * s.Q| ≤ s.n.sqrt := by
  rw [Zed.mem_set,Zed.le_floor,Zed.val_abs, le_div_iff₀ hs.Q_pos,
    abs_mul, abs_of_pos hs.Q_pos]

private theorem turn_step (hs : s.Valid) (z : Dial s) :
    Step s (turn z) :=
  ⟨by unfold turn; rw [mul_div_cancel_right₀ _ hs.Q_pos.ne']; exact z.val.int,
    (dial hs z).mp z.property⟩

private def on (hs : s.Valid) (x : K) (h : Step s x) : Dial s :=
  ⟨⟨x/s.Q,h.1⟩, (dial hs _).mpr (by
    change |x / s.Q * s.Q| ≤ _
    rw [div_mul_cancel₀ x hs.Q_pos.ne']
    exact h.2)⟩

private theorem turn_on (hs : s.Valid) (x) (h) : turn (on hs x h) = x :=
  div_mul_cancel₀ x hs.Q_pos.ne'

omit [Request] [Design] [Forecast] in
private theorem rough {A R : Type} [Reps A R] [Tabular A]
    {f : A → KC} (l : Lifts f) {p : ℝ} (pos : 0 < p) :
    ∃ P, Lifts P ∧ (∀ i, Low 0 (f i) → P i) ∧ ∀ i, P i → Low p (f i) := by
  obtain ⟨u,ul,uh,h⟩ := round_table (l.norm.div (.const (mon p)) (fun _ _ => (mon_pos p).ne'))
  refine ⟨_,Zed.lifts_le (.const 2) h, ?_, ?_⟩
  · intro i lo
    rw [Zed.le_floor]
    change (2:K) ≤ _
    have q : High 0 ((2:K) * mon p) :=
      ((Price.ofNat 2).mul (Price.mon p)).high (by simpa)
    have j : (2:K) ≤ (f i).abs / mon p :=
      (le_div_iff₀ (mon_pos p)).mpr ((le_abs_self _).trans (by
        simpa [abs_of_nonneg (f i).abs_nonneg] using (q.abs_lt lo.norm).le))
    exact j.trans (le_add_of_nonneg_right ((by norm_num : (0:K) ≤ 1/4).trans ul))
  · intro i hi
    have j : (2:K) ≤ (f i).abs / mon p + u := Zed.le_floor.mp hi
    have e : (1:K) ≤ (f i).abs / mon p := by linarith
    have q := (le_div_iff₀ (mon_pos p)).mp e
    rw [one_mul] at q
    exact low_norm_iff.mp ((ExactPrice.mon p).low.of_abs_le (by
      rwa [abs_of_pos (mon_pos p),abs_of_nonneg (f i).abs_nonneg]))

omit [Request] [Design] [Forecast] [Zoom] in
private theorem selector {A R B S : Type} [Reps A R] [Reps B S] [Nonempty B] [Finite J]
    {k : A → J} (hk : ∀ j, Lifts (fun a => k a = j))
    {f : J → A → B} (hf : ∀ j, Lifts (f j)) :
    Lifts fun a => f (k a) a := by
  classical
  let := Fintype.ofFinite J
  suffices ∀ s : Finset J, LiftsOn (fun a => f (k a) a) {a | k a ∈ s} from
    (this Finset.univ).mono (fun _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.induction with
  | empty => exact (LiftsOn.const Classical.ofNonempty).congr (fun a h => (Finset.notMem_empty _ h).elim)
  | @insert j s _ ih =>
    refine ((hk j).mono (Set.subset_univ _)).split
      (((hf j).mono (Set.subset_univ _)).congr (fun a h => by rw [h.2]))
      (ih.mono (fun a h => (Finset.mem_insert.mp h.1).resolve_left h.2))

variable [Stencil] [StencilLaw] [Chime] [ChimeLaw] [Finite J]

private def answer (t : Choir I G J) (s : Stage) (cut : I → K)
    (i : I) (z : J → Dial s) : KC :=
  ping s ((t.score (t.length i) i).chirp (turn ∘ z ∘ t.key i)) (cut i)

private theorem answer_lifts (hs : s.Valid) (h : t.Valid s)
    {cut : I → K} (l : Lifts cut)
    (p : ∀ n i, t.length i = n → (t.score n i).Plays s (cut i)) :
    Lifts (Function.uncurry (answer t s cut)) := by
  let A := I × (J → Dial s)
  have d : Lifts (fun x : A => turn ∘ x.2 ∘ t.key x.1) := by
    refine LiftsOn.pi (fun i => selector (k := fun x : A => t.key x.1 i)
      (f := fun j x => turn (x.2 j))
      (fun j => (h.key i j).comp LiftsOn.id.fst (Set.mapsTo_univ ..))
      (fun j => turn_lifts.comp (LiftsOn.id.snd.apply j) (Set.mapsTo_univ ..)))
  have len : Lifts (fun x : A => t.length x.1) :=
    h.length.comp LiftsOn.id.fst (Set.mapsTo_univ ..)
  refine len.split_standard ?_
  intro n
  let U := {x : A | x ∈ Set.univ ∧ t.length x.1 = n}
  have a : LiftsOn (fun x => t.score n x.1) U :=
    (h.score n).comp LiftsOn.id.fst (fun _ h => h.2)
  have b : LiftsOn (fun x => (t.score n x.1).chirp (turn ∘ x.2 ∘ t.key x.1)) U := by
    apply LiftsOn.pi
    rintro (i|j)
    · exact (a.apply _).add ((LiftsOn.const _).pair
        ((LiftsOn.const _).pair ((d.apply i).mono (Set.subset_univ _))))
    · exact a.apply _
  refine (((ChimeLaw.kit hs).ping_lifts n).comp
    (b.pair (l.comp LiftsOn.id.fst (Set.mapsTo_univ ..)))
    (fun x hx => (p n x.1 hx.2).chirp hs (fun _ => turn_step hs _))).congr ?_
  intro x hx
  rw [←hx.2]; rfl

private theorem perform (hs : s.Valid) (h : t.Valid s) :
    ∃ cut u, t.Performance s cut u := by
  classical
  obtain ⟨cut,l,p,e⟩ := allCuts hs h
  let A := J → Dial s
  obtain ⟨P,L,V,W⟩ := rough (answer_lifts hs h l p) (ny_pos (p:=0.00001) s (by norm_num))
  let good (x : G × A) := ∀ i, t.group i = x.1 → P (i,x.2)
  have lift : LiftsOn good (Set.univ ×ˢ Set.univ) :=
    LiftsOn.all_tab <|
      ((h.group.comp LiftsOn.id.snd (Set.mapsTo_univ ..)).eq LiftsOn.id.fst.fst).imp
        (L.comp (LiftsOn.id.snd.pair LiftsOn.id.fst.snd) (Set.mapsTo_univ ..))
  have ex (g) : ∃ z, good (g,z) := by
    let S := { i | t.group i = g }
    let : Finite S := (h.finite g).to_subtype
    obtain ⟨u,d,hp⟩ := (ChimeLaw.kit hs).sound
      (fun i : S => t.score (t.length i) i) (fun i => cut i) (fun i => t.key i)
      (fun i => p _ _ rfl) (fun i => h.injective i)
    refine ⟨fun j => on hs _ (d j), fun i hi => V _ ?_⟩
    simp only [Function.uncurry, answer, Function.comp_def, turn_on]
    exact hp ⟨i,hi⟩
  have wd : Step s 0 := ⟨by rw [zero_div]; exact .zero,
    by rw [abs_zero]; exact K.sqrt_nonneg _⟩
  let : Nonempty (Dial s) := ⟨on hs _ wd⟩
  obtain ⟨z,lz,pz⟩ := lift.skolem_tab
  let c (g : G) : A := fun j => on hs _ (h.step g j)
  have lc : Lifts c := by
    refine LiftsOn.pi (fun j => ?_)
    change Lifts (fun g => ((c g j).val))
    exact Zed.lifts_val_iff.mp ((h.nominate j).div (.const _) (fun _ _ => hs.Q_pos.ne'))
  let y (g) := if good (g,c g) then c g else z g
  have ly : Lifts y :=
    (lift.comp (LiftsOn.id.pair lc) (fun _ _ => ⟨trivial,trivial⟩)).if_then_else lc lz
  have vy (g) : good (g,y g) := by
    unfold y; split
    · assumption
    · exact pz g trivial (ex g)
  refine ⟨cut,fun g => turn ∘ y g,{
    lifts := fun j => turn_lifts.comp (ly.apply j) (Set.mapsTo_univ ..)
    step := fun _ _ => turn_step hs _
    prefer := ?_
    plays := p _ _
    same := e _ _ _
    ping := ?_ }⟩
  · intro g hg
    have b : good (g,c g) := by
      intro i hi
      apply V
      simp only [Function.uncurry, answer, Function.comp_def, c, turn_on]
      exact hg _ i hi rfl
    exact funext (fun j => by simp only [Function.comp_apply, y, ite_eq_left b, c, turn_on])
  · rintro n i rfl
    exact W _ (vy _ i rfl)

end Conductor

theorem makeChoir [Request] [Design] [Forecast] [Stencil] [StencilLaw] [Chime] [ChimeLaw] :
    ChoirTheory where
  perform _ := Conductor.perform
  sounded a c v b hs h vstep lo bv close := by
    have r : (a.chirp v).Rings _ c :=
      ⟨h.chirp hs vstep, lo.mono (ny_mono _ (by norm_num)).le⟩
    exact (r.move hs bv close.sub_symm).sounded

end
end Ext.J.Fab
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.makeChoir

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
