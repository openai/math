module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Pack
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Product
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.TicketAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Denominator
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Cell
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Variance

-- Secondary slope and variance via cell law.
public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
namespace ProdStep
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Step

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
  {P : Program C} {J : Deck} (s : Step P J)

variable {β : Beta} {G : Guard C} (hP : P.Valid β G) (hp : s.p.Valid)

open Word

include hP hp
lemma rational (y) (hy : Whole y) (k) : ∃ a : ℚ, s.next.Y y k = a := by
  obtain ⟨i | i, rfl⟩ := (appendCoord J.e P.D.I).surjective k
  · rw [Y₁]
    exact hp.rational _ hy _
  · obtain ⟨a, ha⟩ := (hP.valid (s.m,false)).rational y hy i
    refine ⟨s.q * a, ?_⟩
    rw [Y₂, z, map_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, ← ha]

omit hP hp in
private lemma blocks {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    {m : Matrix I I ℝ} {n : Matrix X X ℝ} {o : Matrix Y Y ℝ} (e : X ⊕ Y ≃ I)
    (h : m.submatrix e e = Matrix.fromBlocks n 0 0 o) (v : I → ℝ) :
    let x := v ∘ e ∘ Sum.inl
    let y := v ∘ e ∘ Sum.inr
    dotProduct v (m.mulVec v) = dotProduct x (n.mulVec x) + dotProduct y (o.mulVec y) := by
  have hh (i j) : m (e i) (e j) = Matrix.fromBlocks n 0 0 o i j :=
    congrArg (· i j) h
  simp [dotProduct, Matrix.mulVec, ← Equiv.sum_comp e, hh, Fintype.sum_sum_type]

lemma flat (y l) : (s.next.test y).dot (s.next.atlas.cost l) = 0 := by
  let e := appendCoord J.e P.D.I
  let f := appendLabel J.e P.D.Λ
  have ha := hp.flat y (f l).1
  have hb := (hP.valid (s.m,false)).flat (s.z y) (f l).2
  rw [Ticket.test, Beta.sq_dot] at ha hb ⊢
  exact (blocks e (s.p.atlas.prod_l s.ref.atlas e f l) (s.next.Y y)).trans
    ((congrArg₂ (· + ·) ha hb).trans (add_zero _))

omit hp in
private lemma ref_chain (i) : s.ref.sec.ChainReg (s.chains i) := by
  rw [Ticket.sec, s.atlas_eq hP i]
  exact (hP.valid (s.spot i)).d

omit hp in
private lemma ref_d (y i) : s.ref.d y = (s.letter i).d y := by
  unfold Ticket.d Ticket.sec Ticket.test
  rw [s.atlas_eq hP i, s.Y_eq hP i]

variable [C.Ab] [C.Biexact] [C.ProductLength] [C.Compatible KB] [SectionProduct]

private lemma cell (y i j) :
    CellLaw (s.p.d y) (s.ref.d (s.z y)) (s.next.d y)
      (s.p.c.lo i) (s.p.c.hi i) ((s.chains i).lo j) ((s.chains i).hi j)
      (s.next.c.lo ⟨i,j⟩) (s.next.c.hi ⟨i,j⟩)
      (∃ (z : (group P.D J.snoc).I → ℤ) (c : ℝ), 0 < c ∧ ∀ k, (z k : ℝ) = c * s.next.Y y k) :=
  SectionProduct.cell ((hP.desk.grid.select P.D.sel).append J.e)
    (A := s.next.atlas) (A₁ := s.p.atlas) (A₂ := s.ref.atlas) rfl
    (s.p.c.le i) (hp.d.lo i) (hp.d.hi i)
    ((s.chains i).le j) ((s.ref_chain hP i).lo j) ((s.ref_chain hP i).hi j)
    rfl rfl (s.next.Y y)

lemma secondary (y) : (s.next.d y).ChainReg s.next.c :=
  ⟨fun k => (s.cell hP hp y k.1 k.2).reg_lo, fun k => (s.cell hP hp y k.1 k.2).reg_hi⟩

lemma d_lot [C.PureRects] (y i j) :
    s.next.lot.g true y ⟨i,j⟩ = s.p.lot.g true y i + (s.q:ℝ)^2 * (s.letter i).lot.g true y j := by
  rw [← Ticket.g_smul]
  have h := means_append s.p.c s.chains J.e (s.p.d y) (s.ref.d (s.z y)) (s.next.d y)
    (s.strict hP hp) i j (s.cell hP hp y i j).deg
  rw [s.ref_d hP _ i] at h
  exact h

lemma vd_next [SectionBasic] (y) (hy : Whole y) :
    s.next.vd y = s.p.vd y +
      ∑ i, (s.p.c.mass i : EReal) * (s.letter i).vd (s.z y) := by
  obtain ⟨m,pos,b,w⟩ := common_den (s.next.Y y) (s.rational hP hp y hy) 0
  have h := Deg.withinV_append (b := s.chains)
    (s.p.d_base y) (s.ref.d_base (s.z y)) (s.next.d_base y) (Ticket.dReg hp y)
    (fun i => ⟨(s.ref_chain hP i).lo, (s.ref_chain hP i).hi⟩)
    (s.secondary hP hp y) hP.desk.raw.rk (Equiv.refl _)
    (fun i j => (s.cell hP hp y i j).variance ⟨b,m,by positivity,w⟩)
  refine h.trans (congrArg (Add.add _) (Finset.sum_congr rfl fun i _ => ?_))
  rw [s.ref_d hP _ i]
  rfl

end Step

end ProdStep
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
