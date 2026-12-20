module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferScalar
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

/-!
# Exact transfer, EI

Through an embedding scaling lengths and both energy dimensions
(the degree and the quadratic cost) by the same positive number,
and identifying the regular domains, the EI law is equivalent, with
Euler scaled linearly too. Indeed the charging flags correspond to
one another; all payments, objectives and payments between charges
are scaled by that number.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg.Transfer

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy
variable {L M : Type*} [RankLat L] [RankLat M]
  {B : Blocks} {v : Dims B}
  {d : Deg L (Form v)} {e : Deg M (Form v)} {c : ℝ} {f : L → M}
  (h : d.Transfer e c f)
include h

lemma eGrowth : e.EGrowth ↔ d.EGrowth :=
  ⟨fun he => ⟨h.eBase.mp he.toEBase, h.growth.mp he.growth⟩,
   fun hd => ⟨h.eBase.mpr hd.toEBase, h.growth.mpr hd.growth⟩⟩

lemma eSystem : e.ESystem ↔ d.ESystem :=
  ⟨fun he => ⟨h.eGrowth.mp he.toEGrowth, h.eClosed.mp he.closed⟩,
   fun hd => ⟨h.eGrowth.mpr hd.toEGrowth, h.eClosed.mpr hd.closed⟩⟩

lemma test (X : Form v) : (d.test X).Transfer (e.test X) c f :=
  h.map _

section
variable {ι : Type*} [Fintype ι]

lemma side (x : ι → F L) (a : Side v ι) :
    (d.side x a).Transfer (e.side (fun i => pushF f (x i)) a) c f :=
  (h.test a.1).charges x a.2

lemma cross (J : Euler v) {x : ι → F L} (hx : ∀ i, d.FinReg (x i))
    (a b : Side v ι) :
    e.cross (c • J) (fun i => pushF f (x i)) a b = c * d.cross J x a b := by
  simp only [Deg.cross, payment_apply, h.fd (hx _), h.pair_pushF,
    smul_apply, map_smul, smul_eq_mul]
  simp only [mul_add, Finset.mul_sum]
  simp only [mul_left_comm c, mul_assoc]

lemma adjust (J : Euler v) {x : ι → F L} (hx : ∀ i, d.FinReg (x i))
    (a b z : Side v ι) (k : ℝ) :
    e.adjust (c • J) (fun i => pushF f (x i)) a b z k = c * d.adjust J x a b z k := by
  have h0 := h.cross 0 hx z z
  rw [smul_zero] at h0
  rw [Deg.adjust, Deg.adjust, h.cross _ hx, h0, mul_sub, mul_left_comm k]

omit h in
private lemma emul_add (hc : 0 < c) (x : EReal) (y : ℝ) :
    (c : EReal) * (x + y) = (c : EReal) * x + (c * y : ℝ) := by
  induction x with
  | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
  | top => simp only [EReal.top_add_coe, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
  | coe x => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]

private lemma cost (J : Euler v) {x : ι → F L} (hx : ∀ i, d.FinReg (x i))
    (a b z : Side v ι) (k : ℝ) :
    (let y := fun i => pushF f (x i)
     (e.side y a).energy + (e.adjust (c • J) y a b z k : EReal) ≤ (e.side y (a+b)).energy) ↔
    (d.side x a).energy + (d.adjust J x a b z k : EReal) ≤ (d.side x (a+b)).energy := by
  dsimp only
  rw [(h.side ..).energy, h.adjust J hx, (h.side ..).energy,
    ← emul_add h.pos, emul_le_emul h.pos]

end


lemma ineq (J : Euler v) : e.Ineq (c • J) ↔ d.Ineq J := by
  constructor
  · intro he ι _ x hx a b z k hc
    exact (h.cost J hx ..).mp (he (fun i => h.finReg.mpr (hx i)) hc)
  · intro hd ι _ y hy a b z k hc
    choose x hx he using fun i => h.exists_finReg (hy i)
    rw [← show (fun i => pushF f (x i)) = y from funext he]
    exact (h.cost J hx ..).mpr (hd hx hc)

lemma ei (J : Euler v) : e.EI (c • J) ↔ d.EI J := by
  constructor
  · intro he
    have hs := he.symm.smul c⁻¹
    rw [inv_smul_smul₀ h.pos.ne'] at hs
    exact ⟨h.eGrowth.mp he.toEGrowth, hs, (h.ineq J).mp he.ineq⟩
  · exact fun hd => ⟨h.eGrowth.mpr hd.toEGrowth, hd.symm.smul c, (h.ineq J).mpr hd.ineq⟩

lemma eiGood (J : Euler v) : e.EIGood (c • J) ↔ d.EIGood J :=
  ⟨fun he => ⟨(h.ei J).mp he.toEI, h.eClosed.mp he.closed⟩,
   fun hd => ⟨(h.ei J).mpr hd.toEI, h.eClosed.mpr hd.closed⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Deg.Transfer
