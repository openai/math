module
public import OAI.NumberTheory.BSD.C03.Transport.Recover

/-!
# Arrow lifting

For onto transports (e.g. limits), any target bundle arrow lifts as a
span of bundle arrows, with common source the family representing
its graph.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

namespace Link

variable {P} [P.IsOnto]
variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable (l : P.Link X x) (m : P.Link Y y)

/-- Strict monos lift (with flexible source link). -/
theorem lift_mono (f : z ⟶ᵦ x) (hi : Injective f.obj) (hf : f.IsStrict) :
    ∃ Z, ∃ (n : P.Link Z z) (a : ∀ i, Z i ⟶ᵦ X i), n.relHom l a f ∧
      ∀ i, Injective (a i).obj ∧ (a i).IsStrict := by
  obtain ⟨U, h⟩ := l.lift_recover f.good_range
  let e := f.obj.subIso hi hf.sat_range.symm
  let d := z.ofIso (x.sub _ h.good) e
  refine ⟨_, (l.sub h).relink d.symm, fun i => (X i).incl _ (h.all i), ?_,
    fun i => ⟨((X i).sat _).incl_injective, (X i).isStrict_incl _⟩⟩
  have hd := ((l.sub h).rel_relink d.symm).symm
  rw [d.symm_symm] at hd
  simp only [Bundle.Iso.symm_refl] at hd
  exact ((l.rel_incl h).comp hd.hom).obj.eq.trans
    (Hom.ext (f.obj.incl_subIso hi hf.sat_range.symm))

/-- Lift an arbitrary arrow as a span. The source leg passes to the
identity. -/
theorem fraction (f : x ⟶ᵦ y) :
    ∃ Z, ∃ (n : P.Link Z x) (a : ∀ i, Z i ⟶ᵦ X i) (b : ∀ i, Z i ⟶ᵦ Y i),
      n.relHom l a x.id ∧ n.relHom m b f := by
  let g := x.id.prod f
  have hi : Injective g.obj := fun _ _ e => congrArg Prod.fst e
  obtain ⟨Z,n,_,h,_⟩ := (l.prod m).lift_mono g hi (g.isStrict_of_leftInverse (x.fst y) rfl)
  exact ⟨Z,n,_,_, (l.rel_fst m).comp h, (l.rel_snd m).comp h⟩

end Link
end Transport
end OAI.NumberTheory.BSD.AC
