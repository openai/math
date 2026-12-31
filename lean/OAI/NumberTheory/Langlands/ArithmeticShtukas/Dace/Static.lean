module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Slot receipts at a fixed appointment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Cache _root_.CategoryTheory Supply PIT Emission Cuisine DG


set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
variable {t : Trolley h M}
open Stand

omit [GeneralizedBooleanAlgebra M] in
lemma cross_id (a : h.Hull M) {v w} (e : h.Edge v w) (p : h.tX.Packet) :
    a.cross e (𝟙 p) = (a.SAt p).src.h.map (h.runEdge e) := by
  rw [Perch.Hull.cross, h.tX.gen.map_id, (a.S.src.ob _).h.map_id]
  exact Category.comp_id _

lemma moreY {a : h.Hull M} (c : t.Voucher a)
    {v w p} (hv : t.HotX v p) (hw : t.HotX w p) (e : h.Edge v w) :
    ∃ r : h.hedgeY.Arrow (t.landY v p) (t.landY w p),
      r.shoot = Freight.toll
        ((e.shoot.tape.wl h.billX.stamp.batch).wr p.val.box) t.sat ∧
      (a.SAt p).src.h.map (h.runEdge e) ≫ (c.Y w p hw).iso.hom =
        (c.Y v p hv).iso.hom ≫
          mapGrain h.ey U G m (c.Y v p hv).here (c.Y w p hw).here r := by
  obtain ⟨r, j, k⟩ := c.moveY hv hw e (.id _)
  refine ⟨r, ?_, ?_⟩
  · dsimp only [Perch.drive] at j
    rw [MX.wl_id, MX.seq_id] at j
    exact j
  · rw [Program.arrow_id, cross_id] at k
    exact k


lemma re_base {r : Recipe U (x.lamp m) M} {Ω : M}
    {R R' : Row M (venue x U F m).C.Obj} {v a p ℓ b f}
    (i : R' ≅ R)
    (s : Earns x U m F r Ω R v a p ℓ b f) :
    Earns x U m F r Ω R' v (i.hom.src ≫ a) p ℓ b f := by
  obtain ⟨l, k⟩ := s
  refine ⟨l, fun D g e => ?_⟩
  obtain ⟨t₁, ht⟩ := k D g e
  refine ⟨Row.mapIso i _ ≪≫ t₁, ?_⟩
  change (see x U F m D p).map i.hom.src ≫ t₁.hom.src = _
  rw [ht, (see x U F m D p).map_comp, Category.assoc]

@[instance_reducible] def resetY {v p} {r r' : Row M h.Y.Obj}
    (z : t.LeaseY v p r) (i : r' ≅ r) : t.LeaseY v p r' where
  here := z.here
  iso := Row.srcIso i ≪≫ z.iso
  earns q g := re_base i (z.earns q g)

@[instance_reducible] def resetX {v q} {r r' : Row M h.X.Obj}
    (z : t.LeaseX v q r) (i : r' ≅ r) : t.LeaseX v q r' where
  here := z.here
  iso := Row.srcIso i ≪≫ z.iso
  earns p g := re_base i (z.earns p g)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
