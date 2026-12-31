module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic

/-!
# Loss comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac


variable {R S : Arith}

theorem Bundle.Rat.domainTorsion {A B : R.Bundle} {f} (h : A.Rat B f) :
    IsTorsion (A.domain B f).quot :=
  A.fiber_eq_top _ |>.mp h.fiber_domain

/-- Loss commutes with exact functors. -/
@[no_expose] def AddMap.lossIso (m : AddMap R S) {A B : R.Bundle} {f} (h : A.Rat B f) :
    IsoA ((m.bundle A).domain (m.bundle B) (m.g.map f)).quot (m.c (A.domain B f).quot) := by
  rw [m.domain h]
  exact (m.exactC.rightExact.quotComp_isIso _).iso

namespace Isogeny

variable (u : R.Isogeny)

theorem rat : u.src.Rat u.tgt u.hom := u.src.rat_map _ _

theorem inv_rat : u.tgt.Rat u.src u.inv :=
  u.rat.inv (e := u.gen)

theorem domain_inv : u.tgt.domain u.src u.inv = u.f.range :=
  (u.rat.im_eq_domain (e := u.gen)).symm.trans (Bundle.im_map ..)

instance torsion_loss : IsTorsion u.loss := by
  rw [loss, ← u.domain_inv]
  exact u.inv_rat.domainTorsion

theorem monic : u.f.Monic :=
  (Bundle.monic_map_iff u.src u.tgt u.f).mp u.iso.monic

theorem src_rank : u.src.rank = u.rank := R.rank_iso u.gen

private def imageAux {C D : Ac.{0}} [Abel C] [Abel D] {X Y} (f : Mor X Y)
    {F : AF C D} (h : F.RightExact) :
    IsoA (F.map f).range.quot (F f.range.quot) := by
  rw [← h.sub_range]
  exact (h.quotComp_isIso _).iso


@[no_expose] def mapLoss (m : AddMap R S) : IsoA (m.isogeny u).loss (m.c u.loss) :=
  imageAux u.f m.exactC.rightExact

@[no_expose] def leftLoss (A : R.Bundle) : IsoA (u.withLeft A).loss (A.obj ⊗ₒ u.loss) :=
  imageAux u.f (R.exact_left A.obj).rightExact

@[no_expose] def rightLoss (A : R.Bundle) : IsoA (u.withRight A).loss (u.loss ⊗ₒ A.obj) :=
  imageAux u.f (R.exact_right A.obj).rightExact

variable {u} {v : R.Isogeny}

/-- Monotonicity of all pole parts under integral comparison. -/
theorem Compare.le (h : u.Compare v) {l} (hl : IsTorsionSize l) :
    l u.loss * v.rank ≤ u.rank * l v.loss := by
  have h₁ : l (u.withRight v.tgt).loss = l u.loss * v.rank := by
    rw [hl.iso (u.rightLoss v.tgt), hl.tensor_right, rank, Bundle.rank_eq_rk, mul_comm]
  have h₂ : l (v.withLeft u.tgt).loss = u.rank * l v.loss := by
    rw [hl.iso (v.leftLoss u.tgt), hl.tensor]
    rfl
  rw [← h₁, ← h₂]
  obtain ⟨a,ha⟩ := h
  have hh : (v.withLeft u.tgt).f.range ≤ (u.withRight v.tgt).f.range := by
    rw [withLeft_f, ← ha, withRight_f]
    exact Mor.range_seq_le ..
  exact hl.le_of_epic (Sb.quotOfLE_epic hh)

end Isogeny

theorem TMap.compare_iff (m : TMap R S) (hm : m.c.Faithful) (u v : R.Isogeny) :
    (m.isogeny u).Compare (m.isogeny v) ↔ u.Compare v := by
  refine ⟨?_, fun h => h.map m⟩
  rw [Isogeny.compare_iff, Isogeny.compare_iff,
    AddMap.isogeny_hom, AddMap.isogeny_inv, ← m.integral_iff hm (u.inv_rat.tensor v.rat)]
  intro h
  rw [← IsoA.inv_hom_seq (m.tg.mul u.tgt.gen v.src.gen) (m.g.map _), ← m.tg.mul_nat]
  exact Bundle.Integral.seq ⟨_, m.mul_inv ..⟩ (h.seq ⟨_, m.mul_hom ..⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
