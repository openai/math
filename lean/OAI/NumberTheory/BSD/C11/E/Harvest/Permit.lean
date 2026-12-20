module
public import OAI.NumberTheory.BSD.C11.E.Harvest.SoundH
public import OAI.NumberTheory.BSD.C11.A.Bridge.Split
public import OAI.NumberTheory.BSD.C11.D.Display.Blocks
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Grade
public import OAI.NumberTheory.BSD.Prob.Energy.Area

/-!
# Graded energy budgets

A permit caps twice graded energy. Permits hold for the frame's grading
by construction of the state. They transfer across single-color comparison
with matching calls, and can be reused on a block grading (under splitting).
They scale homogeneously.

The permit cap then funds the arithmetic costs in both day (frame's grading)
and night (block grading). Likewise for day section costs; night section
cost is zero.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Degree

variable {L M : Type*} [RankLat L] [RankLat M] {g : Grading L} {D : Degree L} {b : ℝ}

lemma graded_scale (hg : D.GradingRegular g) (c : ℝ) :
    (D.scale c).graded hg = (D.graded hg).scale c := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) ?_
  intro x hx
  rw [d_graded _ hx, d_scale_eq, d_graded D (hg := hg) hx, Finset.mul_sum]
  simp only [d_scale_eq, mul_sub]

structure Permit (D : Degree L) (g : Grading L) (b : ℝ) : Prop where
  reg : D.GradingRegular g
  bound : (D.graded reg).Bound (b/2)

lemma permit_of_finite {hg : D.GradingRegular g} (h : (D.graded hg).Finite) :
    D.Permit g (2 * (D.graded hg).energy) :=
  ⟨hg, by simpa using h.bound⟩

namespace Permit

lemma finite (h : D.Permit g b) : (D.graded h.reg).Finite := h.bound.finite

lemma energy_le (h : D.Permit g b) : 2 * (D.graded h.reg).energy ≤ b := by
  exact (le_div_iff₀' zero_lt_two).mp h.bound.energy_le

lemma whole (h : D.Permit g b) : D.Bound (b/2) := (D.gradeMap_grade h.reg).bound h.bound

lemma of_call_eq {E : Degree M} (h : E.Bound b)
    (hc : E.call = D.call) (ht : E.d ⊤ = D.d ⊤) (hv : total M = total L) :
    D.Bound b :=
  h.of_call_le hc.ge fun t => by rw [put_eq, put_eq, hc, ht, hv]

lemma transfer {E : Degree L} (h : D.Permit g b)
    (reg : E.GradingRegular g)
    (cell : ∀ i, D.callBetween (g.lo i) (g.hi i) = E.callBetween (g.lo i) (g.hi i))
    (top : D.d ⊤ = E.d ⊤) :
    E.Permit g b := by
  refine ⟨reg, of_call_eq h.bound ?_ (by simpa) rfl⟩
  ext t
  simp_rw [graded, call_pi, Degree.cell, call_interval, cell]

lemma split (h : D.Bound (b/2)) (g : Grading L) (hs : ∀ i, ∃ p, D.Splits p ∧ p.yes = g.hi i) :
    D.Permit g b := by
  refine ⟨gradingRegular_of_splits hs, of_call_eq h (call_graded_of_splits _ hs).symm
    (by simp) ?_⟩
  simp

lemma finite_cell (h : D.Permit g b) : ∀ i, (D.cell h.reg i).Finite :=
  (finite_pi _).mp h.finite

lemma eq_cell (_h : D.Permit g b) (i) :
    C11.E.between g D i = (D.cell _h.reg i).law :=
  (D.law_interval (_h.reg i).1 (_h.reg i).2).symm

lemma second (h : D.Permit g b) : ∑ i, (C11.E.between g D i).second ≤ b := by
  simp_rw [h.eq_cell, (h.finite_cell _).second_law, ← Finset.mul_sum, ← energy_pi _ h.finite_cell]
  exact h.energy_le

end Permit
end OAI.NumberTheory.BSD.Degree

namespace OAI.NumberTheory.ShaFiniteness.Blocks

open BSD

@[implicit_reducible] def scanOrder (ι : Type) [Fintype ι] : LinearOrder ι :=
  LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective

variable {L : Type*} [RankLat L] {ι : Type} [Fintype ι] (p : Blocks L ι)

/-- Grade along all blocks once each, in some order. -/
@[implicit_reducible]
def scan : Grading L :=
  letI := scanOrder ι
  { I := ι
    lo i := p.mask (Set.Iio i)
    hi i := p.mask (Set.Iic i)
    le _ := p.mono_mask Set.Iio_subset_Iic_self
    before lt := p.mono_mask fun _ hx => lt_of_le_of_lt hx lt
    tele f := by simpa using sum_prefix_diff (fun s => f (p.mask s)) }

lemma scan_diff (i : ι) (f : L → ℝ)
    (h : ∀ (s : Set ι) [DecidablePred (· ∈ s)],
      f (p.mask s) = ∑ j, if j ∈ s then f (p.block j) else 0) :
    f (p.scan.hi i) - f (p.scan.lo i) = f (p.block i) := by
  let := scanOrder ι
  change f (p.mask (Set.Iic i)) - f (p.mask (Set.Iio i)) = _
  classical
  rw [h, h, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [lt_iff_le_and_ne, hj]

lemma scan_len (i : ι) :
    len (p.scan.hi i) - len (p.scan.lo i) = len (p.block i) :=
  p.scan_diff i len p.len_mask

end OAI.NumberTheory.ShaFiniteness.Blocks

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L] {ι : Type} [Fintype ι] {p : Blocks L ι}
  {D : Degree L}

lemma SplitsBlocks.scan_d (h : D.SplitsBlocks p) (i : ι) :
    D.d (p.scan.hi i) - D.d (p.scan.lo i) = D.d (p.block i) :=
  p.scan_diff i D.d h.d_mask

lemma SplitsBlocks.mask_splits (h : D.SplitsBlocks p) (s : Set ι) :
    ∃ q, D.Splits q ∧ q.yes = p.mask s := by
  classical
  refine ⟨⟨p.mask s, p.mask sᶜ, by simp [← p.mask_inter], by simp [← p.mask_union]⟩,
    splits_iff.mpr ⟨h.reg_mask s, h.reg_mask sᶜ, ?_⟩, rfl⟩
  dsimp
  rw [h.d_mask, h.d_mask, h.top, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [hi]

lemma SplitsBlocks.permit_scan (h : D.SplitsBlocks p) {b} (hb : D.Bound (b/2)) :
    D.Permit p.scan b :=
  Permit.split hb p.scan (fun _ => h.mask_splits _)

lemma Permit.scan {g : Grading L} {b} (hb : D.Permit g b) (h : D.SplitsBlocks p) :
    D.Permit p.scan b :=
  h.permit_scan hb.whole

end OAI.NumberTheory.BSD.Degree

namespace OAI.NumberTheory.BSD.C11.E

open Walk

variable {L : Type*} [RankLat L] {ι : Type} [Fintype ι]

structure HChart.Accountable (A : HChart ι L) (β : ℝ) : Prop extends HChart.Basic A where
  cost (x) (g : Grading L) {b} : (A.D.probe x).Permit g b →
    (∀ i, (A.cellLaw g x i).Sq) ∧
      A.toll x x + β * ∑ i, (A.cellLaw g x i).second ≤ b

/-- Backing on both sides: proposed marks and budget lines. -/
structure Voucher (L : Type*) [RankLat L] extends Grading L where
  vol : total L = 1
  z : I → Mark
  capital : Fin 2 → ℝ
  bank : VecZ → ℝ

namespace Voucher

variable (v : Voucher L)

def p (i : v.I) : ℝ := len (v.hi i) - len (v.lo i)

def av (f : Mark → ℝ) : ℝ := ∑ i, v.p i * f (v.z i)

def cost (w : VecZ) : ℝ := v.bank w - v.av (fun z => z.2.quad (rvec w)^2)

variable (β : ℝ) (A : HChart ι L) (m : HPlane ι)

structure H (v : Voucher L) (A : HChart ι L) (m : HPlane ι) : Prop where
  funds (x) : ∃ b, (A.D.probe x).Permit v.toGrading b
  capital (c : ℝ) (i) :
    (A.D.probe (ray m (c • unit i))).Permit v.toGrading (c^4 * v.capital i)

  score (x i) : (A.D.probe (ray m x)).d (v.hi i) - (A.D.probe (ray m x)).d (v.lo i)
    = v.p i * (v.z i).1.quad x

structure D (v : Voucher L) (B : ℕ) (d : VecZ → Degree L) : Prop where
  bank (w) : (d w).Permit v.toGrading ((B:ℝ)^4 * v.bank w)
  score (w i) : (d w).d (v.hi i) - (d w).d (v.lo i)
    = v.p i * ((B:ℝ)^2 * (v.z i).2.quad (rvec w))

def furrow : Furrow L where
  toGrading := v.toGrading
  vol := v.vol
  z := v.z
  h i :=
    let x := ray m (unit i)
    (v.capital i - A.toll x x) / β -
      v.av (fun z => z.1.quad (unit i) * z.1.quad (unit i))
  d := v.cost
  e x y := A.toll (ray m x) (ray m y)

lemma backed : (v.furrow β A m).pack.Backed β v.capital :=
  fun _ => rfl

variable {β A m v}

lemma H.sound (h : v.H A m) (a : A.Accountable β) (hb : 0 < β) :
    SoundH (v.furrow β A m) A m :=
  SoundH.of_backed a.toBasic hb
    (fun i => ((h.capital 1 0).reg i).1)
    (fun i => ((h.capital 1 0).reg i).2)
    (fun _ _ => rfl)
    h.score
    (fun x => by obtain ⟨_, p⟩ := h.funds x; exact (a.cost x _ p).1)
    (v.backed β A m)
    (fun c i => (a.cost _ _ (h.capital c i)).2)

set_option backward.isDefEq.respectTransparency false in
lemma D.sound {B d} (h : v.D B d) :
    SoundD (v.furrow β A m) B d := by
  have pays (w) : (v.furrow β A m).Pays (between v.toGrading (d w))
      ((B:ℝ)^2 • tSide (quad (rvec w))) := by
    have k := h.bank w
    constructor
    · intro i
      rw [k.eq_cell, (k.finite_cell i).mass_law]
      rfl
    · intro i
      rw [k.eq_cell, (k.finite_cell i).mean_law, Degree.d_cell_top]
      exact h.score w i
    · intro i
      rw [k.eq_cell]
      exact (k.finite_cell i).sq_law
  refine ⟨fun w i => ((h.bank w).reg i).1, fun w i => ((h.bank w).reg i).2, pays, ?_⟩
  intro w
  have k := (pays w).second.symm.trans_le (h.bank w).second
  change _ ≤ _ * v.cost w
  rw [cost, mul_sub, le_sub_iff_add_le]
  refine le_trans (le_of_eq ?_) k
  change _ + (B:ℝ)^4 * (v.furrow β A m).pack.av (fun z => z.2.quad (rvec w)^2) = _
  rw [Furrow.zipAv]
  refine congrArg (_ + ·) (congrArg (v.furrow β A m).pack.av (funext fun z => ?_))
  change (B:ℝ)^4 * _ = ((B:ℝ)^2 * z.2.quad (rvec w))^2
  ring

section Night
variable {S : Type} [Fintype S] (v A m) (p : Blocks L S)

/-- The summand grading with the same arithmetic budget. -/
def night : Voucher L where
  toGrading := p.scan
  vol := v.vol
  z i := (A.read m (p.scan.lo i) (p.scan.hi i), 0)
  capital := v.capital
  bank _ := 0

lemma night_cost (w) : (v.night A m p).cost w = 0 := by
  simp [night, cost, av, Herm.quad_eq]

lemma read_cell (g : Grading L) (x : Vec) (i : g.I) :
    (A.read m (g.lo i) (g.hi i)).quad x =
      (A.D.probe (ray m x)).cellMean g i := by
  rw [A.read_quad, Degree.cellMean, div_eq_inv_mul]
  rfl

variable {v A m p}

set_option backward.isDefEq.respectTransparency false in
lemma H.night (h : v.H A m) (split : ∀ x, (A.D.probe x).SplitsBlocks p) :
    (v.night A m p).H A m where
  funds x := by obtain ⟨b, k⟩ := h.funds x; exact ⟨b, k.scan (split x)⟩
  capital c i := (h.capital c i).scan (split _)
  score x i := by
    change _ = _ * (A.read m _ _).quad x
    rw [read_cell, mul_comm]
    exact (Degree.cellMean_mul_total ..).symm

structure Silent (d : Degree L) (p : Blocks L S) : Prop where
  split : d.SplitsBlocks p
  vanishes (i) : d.d (p.block i) = 0
  nonpos (x) : d.reg x → d.d x ≤ 0

lemma Silent.top {d : Degree L} (h : Silent d p) : d.d ⊤ = 0 := by
  rw [h.split.top]; simp [h.vanishes]

lemma Silent.permit {d : Degree L} (h : Silent d p) : d.Permit p.scan 0 := by
  have a : d.Supports 0 :=
    Degree.supports_iff.mpr ⟨by simp [h.top], fun x hx => by simpa using h.nonpos x hx⟩
  exact h.split.permit_scan (by simpa using a.bound)

set_option backward.isDefEq.respectTransparency false in
lemma d_night {d : VecZ → Degree L} (h : ∀ w, Silent (d w) p) {B} :
    (v.night A m p).D B d where
  bank w := by
    change (d w).Permit p.scan (_ * 0)
    rw [mul_zero]
    exact (h w).permit
  score w i := by
    refine ((h w).split.scan_d i).trans ?_
    rw [(h w).vanishes]
    change _ = _ * (_ * quad (rvec w) 0)
    simp

variable (v A m β)

lemma night_cov (split : ∀ x, (A.D.probe x).SplitsBlocks p)
    (w : S → ℝ) (mass : ∀ i, len (p.block i) = w i) (r : Vec → S → ℝ)
    (lane : ∀ x i, (A.D.probe (ray m x)).d (p.block i) = w i * r x i) (x y : Vec) :
    (((v.night A m p).furrow β A m).pack.cov x y) = ∑ i, w i * (r x i * r y i) := by
  let u (x : Vec) (i : S) := (A.read m (p.scan.lo i) (p.scan.hi i)).quad x
  change ∑ i : S, (len (p.scan.hi i) - len (p.scan.lo i)) * (u x i * u y i) = _
  simp_rw [p.scan_len, mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hw : w i = 0
  · simp [hw]
  have e z : u z i = r z i := by
    dsimp [u]
    rw [A.read_quad, (split _).scan_d, p.scan_len, mass, lane, inv_mul_cancel_left₀ hw]
  rw [e, e]

end Night

end Voucher
end OAI.NumberTheory.BSD.C11.E
