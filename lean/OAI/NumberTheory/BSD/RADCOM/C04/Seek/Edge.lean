module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Deck
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
import OAI.NumberTheory.HeckeWeil.AR.Sun
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay

/-!
# Edge budgets: excess from sending prices

The height excess inequality used by all three types of moves on an
edge. The local specialization inequality uses *clipped* profiles,
met along a window `(l,r]`. We compare two cuts with two flags that
have been identified locally at a price `α`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory

variable {E : Curve} {g : ℕ} {s : Play E g}

def Light (s : Play E g) (U : s.B.L) : Prop := s.B.ht U ≠ ⊤

/-- Normalized cost (use on light cuts). -/
def bill (s : Play E g) (M : ℝ) (U : s.B.L) :=
  (s.B.ht U).untopD 0 / (M * s.Λ)

def excess (s : Play E g) (M : ℝ) (V U : s.B.L) :=
  s.bill M V + s.bill M U - s.bill M (V ⊓ U) - s.bill M (V ⊔ U)

variable {V U : s.B.L} {M : ℝ}


section
variable [AngleAPI.{1,0}]

lemma Light.inf (v : s.Light V) (u : s.Light U) : s.Light (V ⊓ U) :=
  ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨v,u⟩) (s.B.ht_inf_le V U)

lemma Light.sup (v : s.Light V) (u : s.Light U) : s.Light (V ⊔ U) :=
  ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨v,u⟩) (s.B.ht_sup_le V U)

end

namespace Ready
variable (h : s.Ready)
include h

lemma bill_eq (pos : 0 < M) (u : s.Light U) :
    s.B.ht U = ↑(s.bill M U * (M * s.Λ) : ℝ) := by
  rw [bill, div_mul_cancel₀ _ (mul_pos pos h.Λp).ne']
  unfold Light at u
  generalize s.B.ht U = x at *
  cases x
  · contradiction
  · rfl

lemma bill_nonneg (pos : 0 < M) (u : s.Light U) : 0 ≤ s.bill M U := by
  have t := s.B.ht_nonneg U
  rw [h.bill_eq pos u, WithTop.coe_nonneg] at t
  exact nonneg_of_mul_nonneg_left t (mul_pos pos h.Λp)

lemma bill_le (pos : 0 < M) {r : ℝ} (le : s.B.ht U ≤ ↑(r * (M * s.Λ) : ℝ)) :
    s.Light U ∧ s.bill M U ≤ r := by
  have u : s.Light U := ne_top_of_le_ne_top WithTop.coe_ne_top le
  rw [h.bill_eq pos u, WithTop.coe_le_coe, mul_le_mul_iff_left₀ (mul_pos pos h.Λp)] at le
  exact ⟨u,le⟩

lemma cheap_cut (pos : 0 < M) {f} (c : s.Cheap M f) (t) :
    s.Light (cut (s.G f) t) ∧ s.bill M (cut (s.G f) t) ≤ s.q ^ 3 :=
  h.bill_le pos (by rw [← mul_assoc]; exact c t)

lemma cheap_hcut (pos : 0 < M) {f} (c : s.Cheap M f) (t) :
    s.Light (s.hcut f t) ∧ s.bill M (s.hcut f t) ≤ s.q ^ 3 := by
  rw [h.hcut_eq]; exact h.cheap_cut pos c _

section
variable [AngleAPI.{1,0}]

open OAI.NumberTheory.RankCircuits

private lemma angle (pos : 0 < M) (v : s.Light V) (u : s.Light U)
    (places : Finset (FinPlace s.field)) (t : FinPlace s.field → ℝ)
    (ht : ∀ i ∈ places, 0 ≤ t i) :
    ∑ i ∈ places, placeWeight s.field i * defect (s.B.spec i) V U (t i) ≤
      s.excess M V U * (M * s.Λ) := by
  have le := s.B.angle V U places t ht
  rw [h.bill_eq pos v, h.bill_eq pos u, h.bill_eq pos (v.inf u),
    h.bill_eq pos (v.sup u)] at le
  simp only [← WithTop.coe_add, WithTop.coe_le_coe] at le
  unfold excess
  linear_combination le

lemma excess_nonneg (pos : 0 < M) (v : s.Light V) (u : s.Light U) :
    0 ≤ s.excess M V U := by
  have t := h.angle pos v u ∅ 0 (by simp)
  rw [Finset.sum_empty] at t
  exact nonneg_of_mul_nonneg_left t (mul_pos pos h.Λp)

end
end Ready

variable {l r : ℝ}

/-- Profile described on the window `(l,r]`. -/
private def Profile (s : Play E g) (l r : ℝ) (f : s.B.X) (u : ℝ → s.B.L) : Prop :=
  ∀ t, cut (shift f l) t = if t ≤ l then ⊤ else if t ≤ r then u t else ⊥

private lemma profile_ind (l r : ℝ) (U : s.B.L) :
    Profile s l r (dil (r-l) (ind U)) (fun _ => U) := by
  intro t
  simp only [cut_shift, cut_dil_ind, sub_nonpos, sub_le_sub_iff_right]

private lemma profile_gap {f g : s.B.X} {u v}
    (lr : l ≤ r) (p : Profile s l r f u) (q : Profile s l r g v) :
    gap f g = ∫ t in l..r, gap (u t) (v t) := by
  rw [← gap_shift f g l, ← integral_gap_cut, intervalIntegral.integral_of_le lr,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc l r)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [p,q,ite_eq_right ht.1.not_ge,ite_eq_right ht.1.not_ge,ite_eq_left ht.2,ite_eq_left ht.2]
  · intro t ht
    rw [p,q]
    rcases le_or_gt t l with le|lt
    · rw [ite_eq_left le,ite_eq_left le,gap_of_le le_rfl]
    have e : ¬ t ≤ r := fun tr => ht ⟨lt,tr⟩
    rw [ite_eq_right lt.not_ge,ite_eq_right lt.not_ge,ite_eq_right e,ite_eq_right e,gap_of_le le_rfl]

private def profile (s : Play E g) (l r : ℝ) (f : s.A.X) : s.B.X :=
  shift (clip (dil s.Λ⁻¹ (s.G f)) l r) (-l)

open OAI.NumberTheory.RankCircuits

namespace Ready
variable (h : s.Ready)
include h

private lemma profile_map (l r : ℝ) (f : s.A.X) :
    Profile s l r (profile s l r f) (s.hcut f) := by
  intro t
  rw [profile, shift_shift, neg_add_cancel, shift_zero, cut_clip,
    cut_dil (inv_pos.mpr h.Λp), div_inv_eq_mul, h.hcut_eq, mul_comm]

private lemma G_dil (f : s.A.X) (α : ℝ) :
    s.G (dil α f) = dil α (s.G f) := by
  apply (canonicalEquiv s.B.X).injective
  change canonical _ = canonical _
  rw [← canonLift_canonical, canonical_dil, h.link.gauss.map_dil,
    canonLift_canonical, canonical_dil]

variable {i : FinPlace s.field} {α : ℝ} {f b : s.A.X}

omit h in
private lemma solar (s : Play E g) (i : FinPlace s.field) :
    OrderedSolar (s.B.R i) :=
  ⟨s.B.arith.solar i,s.B.arith.mono i⟩

private lemma local_close (l r) (ha : 0 < α) (c : Close s.A i f b α (s.q ^ 3)) :
    gap (s.B.R i (dil (α*s.Λ) (profile s l r f)))
      (s.B.R i (dil (α*s.Λ) (profile s l r b))) ≤ s.q ^ 3 * α := by
  have pos := mul_pos ha h.Λp
  have sol := solar s i
  simp only [profile,dil_shift pos.le,sol.shift,gap_shift,
    dil_clip pos.le,dil_dil pos.le (inv_pos.mpr h.Λp).le,
    mul_inv_cancel_right₀ h.Λp.ne',sol.clip]
  apply (gap_clip_le ..).trans
  apply (gap_le_d1 ..).trans
  apply (d1_le ..).trans
  rw [sol.rate, ← total_obj, h.link.gauss.two, Real.sqrt_one, one_mul,
    ← h.G_dil, ← h.G_dil, h.link.solar_dist]
  exact c

variable [AngleAPI.{1,0}]

private lemma local_defect (ha : 0 < α) (c : Close s.A i b f α (s.q ^ 3))
    (lr : l ≤ r) {A : ℝ} (le : A ≤ (r-l) * gap V U -
      (∫ t in l..r, gap V (s.hcut b t)) - ∫ t in l..r, gap (s.hcut f t) U) :
    (A - s.q ^ 3) * (α*s.Λ) ≤ defect (s.B.spec i) V U ((α*s.Λ) * (r-l)) := by
  have pos := mul_pos ha h.Λp
  have dt := sub_nonneg.mpr lr
  let D x := s.B.R i (dil (α*s.Λ) x)
  have norm (W : s.B.L) :
      s.B.spec i W ((α*s.Λ) * (r-l)) = D (dil (r-l) (ind W)) := by
    unfold D
    rw [dil_dil pos.le dt]
    rfl
  have bound {x y : s.B.X} {u v} (p : Profile s l r x u) (q : Profile s l r y v) :
      gap (D x) (D y) ≤ (α*s.Λ) * ∫ t in l..r, gap (u t) (v t) := by
    rw [← profile_gap lr p q, ← gap_dil pos.le]
    exact (solar s i).gap_le ..
  rw [(s.B.isSpec i).defect_gap _ _ (mul_nonneg pos.le dt), norm, norm]
  have near : gap (D (profile s l r b)) (D (profile s l r f)) ≤ s.q ^ 3 * (α*s.Λ) :=
    (h.local_close l r ha c).trans (by pmoney h only [ha])
  have total := (gap_triangle ..).trans (add_le_add
    (bound (profile_ind l r V) (h.profile_map l r b))
    ((gap_triangle ..).trans (add_le_add near
      (bound (h.profile_map l r f) (profile_ind l r U)))))
  linear_combination (mul_le_mul_of_nonneg_right le pos.le) + total

/-- Compare `V` to `U` via profiles of either orientation of `f ↦ b`. -/
lemma excess_pay {fee A : ℝ} {target} (send : s.Sends M fee f target)
    (pos : 0 < M) (nn : 0 ≤ fee) (v : s.Light V) (u : s.Light U) (lr : l ≤ r)
    (gap_est : ∀ b ∈ target,
        (A ≤ (r-l) * gap V U -
          (∫ t in l..r, gap V (s.hcut b t)) - ∫ t in l..r, gap (s.hcut f t) U) ∨
        (A ≤ (r-l) * gap V U -
          (∫ t in l..r, gap V (s.hcut f t)) - ∫ t in l..r, gap (s.hcut b t) U)) :
    fee * (A - s.q ^ 3) ≤ s.excess M V U := by
  rcases le_total (A - s.q ^ 3) 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos nn e).trans (h.excess_nonneg pos v u)
  obtain ⟨places,α,total,near⟩ := send
  apply (mul_le_mul_iff_left₀ (mul_pos pos h.Λp)).mp
  apply le_trans _ (h.angle pos v u places (fun i => (α i * s.Λ) * (r-l))
    (fun i hi => mul_nonneg (mul_nonneg (near i hi).1.le h.Λp.le) (sub_nonneg.mpr lr)))
  rw [show fee * (A - s.q ^ 3) * (M * s.Λ) = fee * M * ((A - s.q ^ 3)*s.Λ) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right total (mul_nonneg e h.Λp.le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨ha,b,hb,c⟩ := near i hi
  rw [mul_assoc,mul_left_comm (α i)]
  apply mul_le_mul_of_nonneg_left _ (s.B.arith.weights i)
  rcases gap_est b hb with a|a
  · apply h.local_defect ha _ lr a
    rw [Close, dist_comm]
    exact c
  · exact h.local_defect ha c lr a

/-- Variant comparing `V` to a level of `f`. -/
lemma excess_level {fee err : ℝ} {target} (send : s.Sends M fee f target)
    (pos : 0 < M) (nn : 0 ≤ fee) (v : s.Light V) (u : s.Light (s.hcut f l)) (lr : l ≤ r)
    (gap_est : ∀ b ∈ target, (∫ t in l..r, gap V (s.hcut b t)) ≤ err) :
    fee * ((r-l) * gap V (s.hcut f l) - err - s.q ^ 3) ≤ s.excess M V (s.hcut f l) := by
  apply h.excess_pay send pos nn v u lr
  intro b hb
  left
  have zero : (∫ t in l..r, gap (s.hcut f t) (s.hcut f l)) = 0 := by
    rw [intervalIntegral.integral_of_le lr]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    exact gap_of_le (antitone_cut (s.H f) ht.1.le)
  rw [zero, sub_zero]
  exact sub_le_sub le_rfl (gap_est b hb)

end Ready
end OAI.NumberTheory.BSD.RADCOM.Find.Play

end
end

/-!
## Edge budgets

Two inequalities about advancing panels.
* The new peak plus an old test level does not cost too much (bound in
  terms of next test and new peak).
* Adding old hits, at raised strike, pays for their rank
  increment via excess.

Here all comparisons and bounds at a single value of the strike parameter.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Real MeasureTheory

variable {E : Curve} {g : ℕ} {s : Play E g}

private lemma batch {ι : Type*} (f : ι → s.B.L) (I : Finset ι)
    (p : s.B.L → ℝ) (δ : ℝ) {U} (l : s.Light U)
    (step : ∀ i ∈ I, ∀ V, s.Light V → U ≤ V →
      s.Light (f i ⊔ V) ∧ p (f i ⊔ V) ≤ p V + δ) :
    s.Light (I.sup f ⊔ U) ∧ p (I.sup f ⊔ U) ≤ p U + I.card * δ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa
  | @insert i I ni ih =>
    obtain ⟨v,vp⟩ := ih (fun j hj => step j (Finset.mem_insert_of_mem hj))
    obtain ⟨w,wp⟩ := step i (Finset.mem_insert_self ..) _ v le_sup_right
    rw [Finset.sup_insert,sup_assoc,Finset.card_insert_of_notMem ni,Nat.cast_add,Nat.cast_one]
    exact ⟨w, by linear_combination vp + wp⟩

open OAI.NumberTheory.HeckeWeil.M.Gauss

/-- Explicit cost bound for all cuts of one lift. -/
lemma lift_bound (h : s.Ready) {a : s.A.X} (ha : 0 < size a)
    {C : ℝ} (hc : s.A.h a ≤ ↑C) (t : ℝ) :
    s.B.ht (cut (s.G a) (t * size a)) ≤ ↑(dens t / size a * C : ℝ) := by
  rw [h.link.spike ha]
  obtain ⟨r,eq⟩ : ∃ r : ℝ, s.A.h a = ↑r := by
    cases e : s.A.h a
    · rw [e] at hc; exact False.elim ((WithTop.coe_lt_top C).not_ge hc)
    · exact ⟨_,rfl⟩
  rw [eq,WithTop.coe_le_coe] at hc
  rw [eq,← WithTop.coe_mul,WithTop.coe_le_coe]
  exact mul_le_mul_of_nonneg_left hc (div_nonneg (dens_pos _).le ha.le)

lemma Ready.hit_bill (h : s.Ready) {a : s.A.X} (ha : s.IsSmall a)
    {M : ℝ} (pos : 0 < M) (cost : s.A.h a ≤ ↑(s.m * M * (1 + slack s.n) : ℝ))
    {z} (hz : Window s.n z) :
    s.Light (s.hit z a) ∧
      s.bill M (s.hit z a) ≤ len (s.hit z a) + s.q * N s.n ^ (-0.29:ℝ) := by
  have c := lift_bound h (h.σp.trans_eq (h.norm_eq ha).symm) cost (tz g s.n z)
  rw [h.norm_eq ha,mul_comm _ s.σ] at c
  apply h.bill_le pos
  apply c.trans
  rw [WithTop.coe_le_coe, h.hit_rank ha]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.mills_tz hz) (mul_pos pos h.Λp).le)
  apply le_of_eq
  change _ = _ * (M * (T g s.n * s.m / s.σ))
  have := h.Tp
  field_simp

namespace Edge

variable [AngleAPI.{1,0}] {p r : s.Panel} {i : Axis g} {β M : ℝ} {y : s.A.X}
    (e : s.Edge p r i β M y) (h : s.Ready) (good : s.Sound r)
    {z : ℝ} (hz : Window s.n z)
include e h good hz

/-! ### Cost of new peak -/

private lemma floor {a} (ha : a ∈ s.pool r.deck) {V}
    (v : s.Light V) (le : V ≤ s.hit z a) :
    len V ≤ s.bill M V + s.q * N s.n ^ (-0.28:ℝ) := by
  have sa := good.isSmall ha
  let U := s.hcut y (slack s.n)
  have sm : slack s.n ≤ 1 := by pmoney h only
  obtain ⟨u,c⟩ := h.cheap_hcut e.pos e.aux (slack s.n)
  have meet : len (V ⊓ U) ≤ s.q / N s.n ^ 3 :=
    (len_mono (inf_le_inf le le_rfl)).trans
      (h.upper_dev sa (h.unit_cap e.aux_cap) hz (e.aux_zero a ha))
  let δ := s.q * N s.n ^ (-0.29:ℝ)
  have pay := h.excess_level (err := δ) e.aux_send e.pos (sub_nonneg.mpr sm) v u sm
    (fun b hb => (shortfall_integral_le V (s.H b) sm).trans
      ((shortfall_sub (s.H b) le 1).trans (h.high_dev sa hb.1 hz (hb.2 a ha))))
  have a1 := h.bill_nonneg e.pos (v.inf u)
  have a2 := h.bill_nonneg e.pos (v.sup u)
  have size : gap V U ≤ s.q * N s.n ^ (0.003:ℝ) :=
    (gap_le_len ..).trans ((len_mono le).trans (h.hit_le sa hz))
  have loss :
      slack s.n * (2-slack s.n) * gap V U + len (V ⊓ U) +
        (1-slack s.n) * (δ + s.q^3) + s.q^3 ≤ s.q * N s.n ^ (-0.28:ℝ) := by
    unfold δ
    pmoney h only [size,meet]
  rw [excess] at pay
  linear_combination pay + a1 + a2 + c + loss - gap_eq V U

private lemma attach [Bins] {V} (v : s.Light V) :
    s.Light (s.peak r.deck z ⊔ V) ∧
      s.bill M (s.peak r.deck z ⊔ V) ≤
        s.bill M V + gap (s.peak r.deck z) V + s.weight r.todo * N s.n ^ (-0.27:ℝ) := by
  let δ := s.q * N s.n ^ (-0.28:ℝ) + s.q * N s.n ^ (-0.29:ℝ)
  have loss : (s.pool r.deck).card * δ ≤ s.weight r.todo * N s.n ^ (-0.27:ℝ) := by
    unfold δ
    pmoney h only [h.volume_bound good.toUsable,h.wp r.todo]
  rw [gap_eq_sup]
  refine (batch (s.hit z) (s.pool r.deck) (fun U => s.bill M U - len U) δ v ?_).imp
    id (fun c => ?_)
  · intro a ha U u _
    obtain ⟨w,c⟩ := h.hit_bill (good.isSmall ha) e.pos (e.new_cost a ha) hz
    refine ⟨w.sup u,?_⟩
    have b := e.floor h good hz ha (w.inf u) inf_le_left
    have nn := h.excess_nonneg e.pos w u
    rw [excess] at nn
    unfold δ
    linear_combination c + b + nn - len_val (s.hit z a) U
  · unfold peak
    linear_combination c + loss

lemma upper [Bins] [Orders] (bp : 1 / (s.n:ℝ) ≤ β) (u : ℝ) :
    s.Light (s.peak r.deck z ⊔ s.hcut p.test u) ∧
      s.bill M (s.peak r.deck z ⊔ s.hcut p.test u) ≤
        β⁻¹ * (∫ t in u..u+β, gap (s.peak r.deck z) (s.hcut r.test t)) +
          s.weight r.todo * N s.n ^ (-0.26:ℝ) := by
  let Y := s.peak r.deck z
  let Z := s.hcut p.test u
  have bot : s.Light ⊥ := by rw [Light, s.B.ht_bot]; simp
  have v : s.Light Y := by simpa using (e.attach h good hz bot).1
  obtain ⟨l,c⟩ := h.cheap_hcut e.pos e.test u
  refine ⟨v.sup l,?_⟩
  have add := (e.attach h good hz (v.inf l)).2
  rw [show s.peak r.deck z = Y from rfl, show s.hcut p.test u = Z from rfl,
    sup_inf_self, gap_inf] at add
  have bp' : 0 < β := (one_div_pos.mpr h.np).trans_le bp
  have lr : u ≤ u+β := le_add_of_nonneg_right bp'.le
  have o := Orders.hits s h good.toUsable hz
  have pay := h.excess_level e.carry e.pos (inv_nonneg.mpr bp'.le) v l lr
    (fun b hb => (gap_integral_compare Y (s.H r.test) (s.H b) lr).trans
      (add_le_add le_rfl (o.order _ _ (h.unit_cap good.cap)
        (h.unit_cap hb.1) good.split hb.2)))
  have loss : s.q^3 + s.weight r.todo * N s.n ^ (-0.27:ℝ) +
      β⁻¹ * (s.weight r.todo / N s.n + s.q^3) ≤ s.weight r.todo * N s.n ^ (-0.26:ℝ) := by
    pmoney h only [bp,h.q_le r.todo]
  rw [excess, add_sub_cancel_left, mul_sub, mul_sub, inv_mul_cancel_left₀ bp'.ne'] at pay
  linear_combination add + c + pay + loss

/-! ### Adding old hits -/

omit e good hz [AngleAPI] in
private lemma freeze (a : s.A.X) (t : ℝ) :
    s.hcut a (s.σ * tz g s.n t / s.Λ) = s.hit t a := by
  rw [hit,h.hcut_eq,mul_div_cancel₀ _ h.Λp.ne']

variable {d : ℝ} (span : d ∈ Set.Icc (10 / Real.sqrt s.n) (Real.log s.n))
include span

private lemma raise {a} (ha : a ∈ s.pool p.deck)
    {U} (l : s.Light U) (incl : s.peak r.deck z ≤ U) :
    s.Light (s.hit (z+d) a) ∧
      discount s.n * d * gap (s.hit (z+d) a) U +
        K s.n s.j i * s.bill M (s.hit (z+d) a ⊔ U) ≤
      K s.n s.j i * s.bill M U + s.q / N s.n ^ 2 := by
  let lo := s.σ * tz g s.n (z + 1 / s.n) / s.Λ
  let hi := s.σ * tz g s.n (z + d) / s.Λ
  let V := s.hit (z+d) a
  obtain ⟨v,c⟩ : s.Light V ∧ s.bill M V ≤ s.q^3 := h.cheap_cut e.pos (e.old a ha) _
  have dt : 0 ≤ d - 1 / s.n := by pmoney h only [span]
  have eq : hi-lo = s.σ * ((d - 1 / s.n) / T g s.n) / s.Λ := by
    unfold hi lo tz
    ring
  have lr : lo ≤ hi := by rw [← sub_nonneg,eq]; pmoney h only [dt]
  let fee := (1 - 4 / s.n) * Find.v s.n s.j i
  have nn : 0 ≤ fee := by unfold fee; pmoney h only
  have pay : fee * ((hi-lo)*(gap V U - s.q / N s.n ^ 3) - s.q^3) ≤ s.excess M V U := by
    apply h.excess_pay (e.cover a ha) e.pos nn v l lr
    intro b hb
    right
    have zero : (∫ t in lo..hi, gap V (s.hcut a t)) = 0 := by
      rw [intervalIntegral.integral_of_le lr]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      exact gap_of_le ((freeze h a (z+d)).ge.trans (hcut_anti a ht.2))
    rw [zero, sub_zero, mul_sub]
    apply sub_le_sub le_rfl
    have anti : Antitone (fun t => gap (s.hcut b t) U) :=
      fun _ _ ht => gap_mono (hcut_anti b ht) le_rfl
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on lr anti.intervalIntegrable
      intervalIntegrable_const ?_
    intro t ht
    apply (anti ht.1).trans
    dsimp only [lo]
    rw [freeze h]
    exact (gap_anti_right _ incl).trans (h.off_grid hz good.toUsable hb)
  let rate := K s.n s.j i * (fee * (hi-lo))
  have eqr : rate = (1 - 4 / s.n) * (d - 1 / s.n) := by
    unfold rate fee
    rw [eq, K_eq h.pos]
    have := h.Tp
    have := h.Λp
    have := h.σp
    have := h.vp i
    field_simp
  have target : discount s.n * d ≤ rate := by
    rw [eqr, discount]
    have cost : 4 / s.n * d + (1 - 4 / s.n) * (1 / s.n) ≤ d / Real.sqrt s.n := by
      pmoney h only [span]
    linear_combination cost
  have loss : rate * (s.q / N s.n ^ 3) +
      K s.n s.j i * (1 + fee) * s.q^3 ≤ s.q / N s.n ^ 2 := by
    rw [eqr]; unfold fee
    pmoney h only [span]
  refine ⟨v,?_⟩
  have k := h.Kp i
  rw [excess] at pay
  unfold rate at loss target
  have nz := h.bill_nonneg e.pos (v.inf l)
  linear_combination K s.n s.j i * (pay + c + nz) + loss +
    (mul_le_mul_of_nonneg_right target (gap_nonneg V U))

lemma raise_peak [Bins] (ok : s.Sound p) {U} (l : s.Light U)
    (incl : s.peak r.deck z ≤ U) :
    s.Light (s.peak p.deck (z+d) ⊔ U) ∧
      discount s.n * d * gap (s.peak p.deck (z+d)) U +
        K s.n s.j i * s.bill M (s.peak p.deck (z+d) ⊔ U) ≤
      K s.n s.j i * s.bill M U + s.weight p.todo / N s.n := by
  have cost : (s.pool p.deck).card * (s.q / N s.n ^ 2) ≤ s.weight p.todo / N s.n := by
    pmoney h only [h.volume_bound ok.toUsable,h.wp p.todo]
  rw [gap_eq_sup]
  refine (batch (s.hit (z+d)) (s.pool p.deck)
    (fun W => discount s.n * d * len W + K s.n s.j i * s.bill M W)
    (s.q / N s.n ^ 2) l ?_).imp id (fun c => ?_)
  · intro a ha W w le
    obtain ⟨v,t⟩ := e.raise h good hz span ha w (incl.trans le)
    rw [gap_eq_sup] at t
    exact ⟨v.sup w,by linear_combination t⟩
  · unfold peak
    linear_combination c + cost

end Edge
end OAI.NumberTheory.BSD.RADCOM.Find.Play
