module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Lambda

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {D : Market Op d}

open Ops Space Layer
variable {X : Space M D} {Y : Layer X}


/-!
# Paying for algebraic transfer

For a fixed frame, procurement except for survival. Shell, tail
and sliver prices jointly o(1). Test prices ≤ radial mass each,
using a small part of the slope slack.
-/

variable {P : Shifts d} {p : Test P} {S : Finset P.Letter}
  {K q n : ℕ} {C h b : ℝ} {x : X.A} {u : Dir d}

def stripCost (C : ℝ) (n : ℕ) : ℝ :=
  2*C*(margin n + fee n)^2*slab n/(rho n)^3
def paidCost (C : ℝ) (K n : ℕ) : ℝ :=
  (K+400 : ℕ) * (C * (6*angle n*n)^2)

@[mk_iff] structure PayScale (K n : ℕ) (h b : ℝ) : Prop where
  pos : 0 < h
  reach : h/2 ≤ roof K n
  tilt : b ≤ angle n * (h/2)
  shells : roof K n ≤ h/2 * (n:ℝ)^(K+400)

theorem payScale_basic : ∀ᶠ n in atTop, PayScale K n (tiny n / 2) (fee n) := by
  simp only [payScale_iff, eventually_and]
  refine ⟨(eventually_gt_atTop 0).mono (fun _ hn => half_pos (tiny_pos hn)),?_,?_,?_⟩ <;>
    scale_rate

theorem payScale_letter : ∀ᶠ n in atTop, PayScale K n (N n) 1 := by
  simp only [payScale_iff, eventually_and]
  refine ⟨(eventually_gt_atTop 0).mono (fun _ hn => N_rpos hn),?_,?_,?_⟩ <;> scale_rate

section

variable (hc : RectBound u C) (hn : 0 < n) (ha : X.aug x = 0)
include hc hn ha

theorem buy_strip (hv : X.start.V 0 x (-fee n)) :
    Buy (fun Y => Y.V 1 (strip X n u x) (margin n)) (stripCost C n) := by
  let R : Cell d := {⟨u,rho n+slab n⟩,⟨-u,-rho n⟩}
  refine buy_v (P := mainPage) (R := R) (by simp [strip,aug_proj,ha]) ?_
    ((hv.proj _ _).sub (hv.proj _ _)) ?_
  · rw [in_insert,in_singleton]
    refine ⟨conf_proj.sub (conf_proj.mono (le_add_of_nonneg_right (slab_pos hn).le)),?_⟩
    unfold strip
    rw [← sub_sub_sub_cancel_left _ _ x]
    refine (conf_rest (C := ⟨u,rho n⟩)).sub ?_
    exact (conf_rest (C := ⟨u,rho n+slab n⟩)).mono (by linarith [slab_pos hn])
  apply (hc.sliver_ticket D.B (add_pos (margin_pos hn) (fee_pos hn)).le
    (rho_pos hn) (slab_pos hn)).covers
  intro z hz
  simp [R] at hz
  obtain ⟨hu,hr,hl⟩ := hz
  have h0 := D.pos.trans hr
  norm_num [Form.level_mk]
  intro hp
  exact ⟨⟨⟨⟨h0,by linarith⟩,hl.le⟩,fun he => hu.not_ge he.2⟩,by linarith⟩

end

variable {ι : Type*} {f : ι → Layer X → Prop} {z ε : ℝ}

theorem buy_all [Fintype ι] {g : ι → ℝ}
    (h : ∀ i, Buy (f i) (g i)) :
    Buy (fun Y => ∀ i, f i Y) (∑ i, g i) :=
  (buy_sum (fun i _ => h i)).imp (by simp)

theorem buy_card [Finite ι] {k : ℕ} (hk : Nat.card ι ≤ k)
    (hz : 0 ≤ z) (h : ∀ i, Buy (f i) z) :
    Buy (fun Y => ∀ i, f i Y) (k*z) := by
  let := Fintype.ofFinite ι
  apply (buy_all h).mono
  rw [Nat.card_eq_fintype_card] at hk
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  gcongr

def share (ι : Type*) (ε : ℝ) : ℝ := ε / (Nat.card ι + 1 : ℝ)

theorem share_pos (he : 0 < ε) : 0 < share ι ε := by unfold share; positivity

theorem buy_share [Finite ι] (he : 0 < ε) (h : ∀ i, Buy (f i) (share ι ε)) :
    Buy (fun Y => ∀ i, f i Y) ε := by
  apply (buy_card le_rfl (share_pos he).le h).mono
  rw [share,mul_div_assoc',div_le_iff₀ (by positivity)]
  linarith

/-- Arbitrarily cheap at this stage (fixed mesh size). -/
def Light (p : Layer X → Prop) : Prop := ∀ ε : ℝ, 0 < ε → Buy p ε

variable {A B : Layer X → Prop}

theorem Light.imp (h : Light A) (hp : ∀ Y, A Y → B Y) : Light B :=
  fun _ he => (h _ he).imp hp

theorem Light.and (h : Light A) (g : Light B) : Light (fun Y => A Y ∧ B Y) := by
  intro ε he
  rw [← add_halves ε]
  exact (h _ (half_pos he)).and (g _ (half_pos he))

theorem light_all [Finite ι] (h : ∀ i, Light (f i)) : Light (fun Y => ∀ i, f i Y) :=
  fun _ he => buy_share he (fun i => h i _ (share_pos he))

variable {Q : Page d}

/-- A whole tail in direction u. -/
theorem buy_tail (hc : RectBound u C) (ha : X.aug x = 0)
    (hv : X.start.V 0 x (-b)) {t R : ℝ}
    (ht : 0 < t) (hr : 0 ≤ R) (hr' : h+b ≤ R) :
    Buy (fun Y => Y.V 1 (X.proj Q ⟨-u,-t⟩ x) h) (C * (R/t)^2) := by
  apply buy_v (proj_pos ha) (in_singleton.mpr conf_proj) (hv.proj _ _)
  apply (hc.tail_ticket D.B hr ht).covers
  intro z hz
  simp at hz
  have h0 := D.pos.trans hz.1
  norm_num [Form.level_mk]
  intro hp
  exact ⟨⟨⟨h0,by linarith⟩,hz.2.le⟩,by linarith⟩

private lemma bracket (t : ℕ → ℝ) {r : ℝ} (hl : t 0 ≤ r) {k : ℕ} (hk : 0 < k)
    (hr : r ≤ t k) :
    ∃ i : Fin k, t i ≤ r ∧ r ≤ t (i+1 : ℕ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (t k) r with h|h
    · exact ⟨⟨k,lt_add_one k⟩,h,hr⟩
    have hk' : k ≠ 0 := by rintro rfl; exact h.not_ge hl
    obtain ⟨i,hi⟩ := ih (by omega) h.le
    exact ⟨i.castSucc,hi⟩

theorem buy_paid (hc : RectBound u C) (hn : 0 < n) (ha : X.aug x = 0)
    (ps : PayScale K n h b) (hv : X.start.V 0 x (-b)) :
    Buy (fun Y => ∀ c, 1 ≤ c → Paid Y c K n u x h) (paidCost C K n) := by
  let t (i : ℕ) := h/2 * (n:ℝ)^i
  let a (r : ℝ) := X.proj mainPage ⟨-u,-r⟩ x
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ap := angle_pos hn
  have hp := ps.pos
  have buy (i : Fin (K+400)) :
      Buy (fun Y => Y.V 1 (a (t i)) (5*angle n*t (i+1 : ℕ))) (C * (6*angle n*n)^2) := by
    have tp : 0 < t i := by unfold t; positivity
    rw [show 6*angle n*n = 6*angle n*t (i+1 : ℕ) / t i from ?_]
    · have hh : h/2 ≤ t (i+1 : ℕ) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ n1)
      apply buy_tail hc ha hv tp (by unfold t; positivity)
      linarith [ps.tilt,mul_le_mul_of_nonneg_left hh ap.le]
    rw [eq_div_iff tp.ne']
    dsimp only [t]
    ring
  apply ((buy_card (by simp) (by have := hc.pos; positivity) buy)).imp
  intro Y hy c hc
  have paid (r) (hl : h/2 ≤ r) (hr : r ≤ roof K n) : Y.V c (a r) (5*angle n*r) := by
    obtain ⟨i,hi,hi'⟩ := bracket t (by simpa [t]) (by omega) (hr.trans ps.shells)
    have hh := (hy i).proj mainPage ⟨-u,-r⟩
    unfold a at hh
    rw [proj_comm, (conf_proj.mono (neg_le_neg hi)).fix] at hh
    exact (hh.slope hc).mono (by gcongr)
  refine ⟨paid _ ps.reach le_rfl,?_⟩
  intro γ hg r hr
  rcases le_total (h/2) r with hl|hl
  · apply (paid _ hl hr).mono
    rcases hg with rfl|rfl <;> nlinarith
  have hb := (hv.proj mainPage ⟨-u,-r⟩).up (Y.start_le)
  apply (hb.slope (by linarith)).mono
  rcases hg with rfl|rfl <;> nlinarith [ps.tilt]

def slot (X : Space M D) (Q : Page d) (u : Dir d) (r s : ℝ) (x : X.A) : X.A :=
  X.proj Q ⟨-u,-r⟩ (X.proj Q ⟨u,s⟩ x)

/-- Thin open strip immediately below given level. -/
theorem light_slot (ha : X.aug x = 0) (Q : Page d) (u : Dir d) (s h : ℝ) :
    Light (fun Y => ∃ r < s, Y.V 1 (slot X Q u r s x) h) := by
  intro ε he
  let R (i : Set.Iio s) : Cell d := {⟨u,s⟩, ⟨-u,-i⟩}
  let U i := region D.a (R i)
  have hm i : MeasurableSet (U i) := measurable_region _ _
  have hf i : lam d (U i) < ⊤ := lam_region_lt _ D.B D.pos
  have dec : Antitone U := by
    intro i j hij z hz
    simp [U,R] at hz ⊢
    exact ⟨hz.1,hz.2.1,lt_of_le_of_lt hij hz.2.2⟩
  let i₀ : Set.Iio s := ⟨s-1,by simp⟩
  have hi : (⋂ i, U i) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun z hz => ?_)
    have hz' := Set.mem_iInter.mp hz
    simp [U,R] at hz'
    exact lt_irrefl _ (hz' _ (hz' i₀ i₀.2).1).2.2
  have ht := tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet)
    dec ⟨i₀,(hf i₀).ne⟩
  rw [hi, measure_empty] at ht
  obtain ⟨a,hv⟩ := X.start.v_low 0 x
  let g := |h-a|
  have ht' := ((ENNReal.tendsto_toReal (by simp)).comp ht).mul_const g
  simp at ht'
  obtain ⟨i,hi⟩ := (ht'.eventually (gt_mem_nhds he)).exists
  change (lam d).real (U i) * g < ε at hi
  suffices Buy (fun Y => Y.V 1 (slot X Q u i s x) h) ε from
    this.imp (fun _ hy => ⟨_,i.2,hy⟩)
  refine buy_v (P := Q) (R := R i) (proj_pos (proj_pos ha)) ?_
    ((hv.proj _ _).proj _ _) ?_
  · exact in_insert.mpr ⟨conf_proj.proj _,in_singleton.mpr conf_proj⟩
  apply (ticket_const (hm i) (hf i) (abs_nonneg _) hi.le).covers
  intro z hz _
  refine ⟨hz,?_⟩
  norm_num [Form.level_mk]
  linarith [le_abs_self (h-a),D.pos.trans hz.1]

theorem light_pierce (ha : X.aug x = 0) (u : Dir d) (K : ℕ) (hn : 0 < n) :
    Light (fun Y => ∀ c, 1 ≤ c → Pierced Y c K n u x) := by
  let δ : ℝ := 1 / N n
  have hd : 0 < δ := one_div_pos.mpr (N_rpos hn)
  obtain ⟨I,hI⟩ := (isCompact_Icc (a := -roof K n) (b := roof K n)).elim_finite_subcover
    (fun s => Set.Ioo s (s+δ)) (fun _ => isOpen_Ioo)
    (fun z _ => Set.mem_iUnion.mpr ⟨z-δ/2,by constructor <;> linarith⟩)
  apply (light_all (fun i : I => light_slot ha mainPage u i (5*angle n*roof K n))).imp
  intro Y hy c hc z hz
  obtain ⟨s,hs,h1,h2⟩ := Set.mem_iUnion₂.mp (hI hz)
  obtain ⟨r,hr,h⟩ := hy ⟨s,hs⟩
  exact ⟨r,s,(sub_le_iff_le_add).mpr h2.le,h1,hr,h.slope hc⟩

/-- Overhead per window face. -/
def overhead (m K : ℕ) (C : ℝ) (n : ℕ) : ℝ :=
  (n * N n ^ 2 : ℕ) * stripCost C n +
  ((n * N n : ℕ) * paidCost C K n + (m + 1 : ℕ) * paidCost C K n)

theorem overhead_le {m : ℕ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, overhead m K C n ≤ ε := by
  unfold overhead stripCost paidCost
  scale_rate

theorem buy_equip (he : 0 < ε) (hc : RectBound u C) (hn : 0 < n)
    (pb : PayScale K n (tiny n/2) (fee n)) (pl : PayScale K n (N n) 1)
    (H : Petition X p S q n) :
    Buy (fun Y => ∀ c, 1 ≤ c → Funded H K Y c u) (overhead S.card K C n + ε) := by
  have c0 := hc.pos
  have sc : 0 ≤ stripCost C n := by
    have := slab_pos hn
    have := rho_pos hn
    unfold stripCost; positivity
  have pc : 0 ≤ paidCost C K n := by
    unfold paidCost; positivity
  apply (((buy_card H.card sc (fun i => buy_strip hc hn (H.gen_aug i) (H.gen_v i))).and
    ((buy_card H.card_basic pc (fun i =>
      buy_paid hc hn (H.gen_aug i) pb (H.gen_v i))).and
      (buy_card (by simp) pc (fun i : S =>
        buy_paid hc hn (H.letter_aug i i.2) pl (H.letter_v i i.2))))).and
        ((light_all (fun i : S => light_pierce (H.letter_aug i i.2) u K hn)) _ he)).imp
  rintro Y ⟨⟨hs,hb,hl⟩,hp⟩ c hc
  exact ⟨fun g => (hs g).slope hc,
    fun g hg => hb ⟨g,hg⟩ c hc, fun l hl' => hl ⟨l,hl'⟩ c hc, fun l h => hp ⟨l,h⟩ c hc⟩

def Cheap (w : Window d) (frame : Frame d) (p : Test P) (S : Finset P.Letter)
    (K q n : ℕ) (z : ℝ) : Prop :=
  ∀ {Op : Type v} [Ring Op] [Algebra ℚ Op] {M : Arena Op} {D : Market Op d}
    {X : Space M D} (H : Petition X p S q n),
    Buy (fun Y => ∀ i c, 1 ≤ c → Funded H K Y c (frame.dir (i : w.Face))) z

theorem cheap_eventually (w : Window d) (frame : Frame d) (he : 0 < ε) :
    ∀ᶠ n in atTop, Cheap.{v} w frame p S K q n ε := by
  choose C hc using fun i => rect_bound (frame.dir (i : w.Face))
  have hz := eventually_all.mpr (fun i => overhead_le (m := S.card) (K := K)
    (hc i).pos (half_pos (share_pos (ι := w.Face) he)))
  filter_upwards [eventually_gt_atTop 0, payScale_basic (K := K),
    payScale_letter (K := K), hz] with n hn pb pl hz
  exact fun H => buy_share he (fun i => (buy_equip (half_pos (share_pos (ι := w.Face) he))
    (hc i) hn pb pl H).mono (by linarith [hz i]))

/-! ## Test tickets -/

variable {R : Cell d} {c₀ w : ℝ}

/-- Paying with radial mass. -/
theorem buy_test (ha : X.aug x = 0) (hv : X.start.V 2 x (-b))
    (hr : ∀ z ∈ region D.a R, z.1 ≤ h)
    (hp : ∀ z ∈ region D.a R, w + b ≤ (c₀-1)*z.1) :
    Buy (fun Y => Y.V c₀ (X.part mainPage R x) w)
      (Market.rmass (region D.a R)) := by
  apply buy_v (part_pos ha R) in_part (hv.part _ _)
  refine Covers.of_bound (f := (region D.a R).indicator Prod.fst) ?_ ?_
    (integral_indicator (measurable_region ..)).le
  · rw [integrable_indicator_iff (measurable_region ..)]
    apply IntegrableOn.of_bound (lam_region_lt _ D.B D.pos) continuous_fst.aestronglyMeasurable h
    filter_upwards [ae_restrict_mem (measurable_region ..)] with z hz
    rw [Real.norm_of_nonneg (D.pos.trans hz.1).le]
    exact hr z hz
  · intro z
    unfold gain
    by_cases hz : z ∈ region D.a R
    · have r0 := D.pos.trans hz.1
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      refine max_le ?_ r0.le
      norm_num [Form.level_mk]
      linarith [hp z hz,mul_le_mul_of_nonneg_right (le_max_left c₀ 0) r0.le]
    · simp [hz]

/-! ## Boundedness tickets -/

def Layer.Firm (Y : Layer X) (c : ℝ) (x : X.A) : Prop :=
  ∀ Q u, Y.Bounded c Q u x

theorem light_far (ha : X.aug x = 0) (Q : Page d) (u : Dir d) :
    Light (fun Y => ∃ t, Y.V 1 (x-X.proj Q ⟨u,t⟩ x) 1) := by
  intro ε he
  obtain ⟨C,hc⟩ := rect_bound u
  obtain ⟨a,hv⟩ := X.start.v_low 0 x
  have cp := hc.pos
  let R := |a| + 1
  have hr : 0 < R := by unfold R; positivity
  have hz : ∀ᶠ n : ℕ in atTop, C * (R/n)^2 ≤ ε := by by_rate
  obtain ⟨n,hn,hz⟩ := ((eventually_gt_atTop 0).and hz).exists
  apply ((buy_tail (Q := Q) hc ha (b := -a) (by simpa)
    (Nat.cast_pos.mpr hn) hr.le (h := 1) (by dsimp [R]; linarith [neg_le_abs a])).mono hz).imp
  exact fun _ h => ⟨n,by rw [← proj_neg ha]; exact h⟩

theorem light_firm (ha : X.aug x = 0) :
    Light (fun Y => ∀ c, 1 ≤ c → Y.V c x 0 → Y.Firm c x) := by
  have : Finite (Page d) := Finite.of_injective (fun Q => (Q.pos,Q.neg))
    (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)
  let w : Window d := ∅
  let e : Frame d := ⟨.refl _ _,fun _ => rfl⟩
  apply (light_all (fun Q => light_all (fun i : w.Face => light_far ha Q (e.dir i)))).imp
  intro Y h c hc hv Q u
  choose t ht using h Q
  obtain ⟨b,hb⟩ := (Set.finite_range t).bddAbove
  let S := cage e.dir t
  have bd (u : Dir d) : ∃ a, X.Conf Q (X.part Q S x) ⟨u,a⟩ := by
    obtain ⟨a,ha⟩ := (isCompact_closedBall (0 : Plane d) (|b|)).bddAbove_image
      u.continuous.continuousOn
    refine ⟨a,in_part.of_tent (fun z hz => ha (Set.mem_image_of_mem _ ?_))⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply Window.norm_le (w := w) (abs_nonneg b)
    intro i
    have ht : e.dir i z ≤ t i := all_cage.mp hz i
    rw [Frame.dir_apply] at ht
    exact ht.trans ((hb (Set.mem_range_self i)).trans (le_abs_self _))
  obtain ⟨r,hr⟩ := bd u
  obtain ⟨s,hs⟩ := bd (-u)
  exact ⟨hv,_,r,s,⟨1,zero_lt_one,(near_part (all_cage.mpr ht)).slope hc⟩,hr,hs⟩

namespace Layer

variable {c : ℝ} {y : X.A} {s : Set X.A}
open NonUnitalAlgebra

theorem Firm.v (hx : Y.Firm c x) : Y.V c x 0 := (hx mainPage Dir.r).1

theorem Firm.mul (hx : Y.Firm c x) (hy : Y.Firm c y) : Y.Firm c (x*y) :=
  fun _ _ => (hx _ _).mul (hy _ _)

theorem adjoin_firm (hs : ∀ x ∈ s, Y.Firm c x) (hx : x ∈ adjoin ℚ s) : Y.Firm c x := by
  induction hx using adjoin_induction with
  | mem x hx => exact hs x hx
  | zero => exact fun _ _ => bounded_zero
  | add _ _ _ _ h g => exact fun _ _ => (h _ _).add (g _ _)
  | mul _ _ _ _ h g => exact h.mul g
  | smul q _ _ h =>
    rw [Algebra.smul_def]
    exact Firm.mul (fun _ _ => bounded (a := 0) (b := 0) (v_const q)
      (conf_const fun _ => le_rfl) (conf_const fun _ => le_rfl)) h

theorem kill_all (hs : ∀ x ∈ s, Y.Firm c x) (hx : x ∈ adjoin ℚ s)
    (hk : ∀ y ∈ s, Y.High c (x*y)) :
    Y.High c x := by
  apply high_root (n := 2) (by decide)
  rw [sq]
  suffices ∀ y ∈ adjoin ℚ s, Y.High c (x*y) from this _ hx
  intro y hy
  induction hy using adjoin_induction with
  | mem y hy => exact hk y hy
  | zero => rw [mul_zero]; exact high_zero
  | add _ _ _ _ h g => rw [mul_add]; exact h.add g
  | mul _ _ _ hy h _ => rw [← mul_assoc]; exact h.mul (adjoin_firm hs hy).v
  | smul q _ _ h =>
    rw [mul_smul_comm, Algebra.smul_def, mul_comm]
    exact h.mul (v_const q)

end Layer
end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
