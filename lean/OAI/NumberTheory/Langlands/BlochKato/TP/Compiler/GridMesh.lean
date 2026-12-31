module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Paving
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AbelEnd
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mic.Expansion
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Laws.Motion

/-!
# Mesh from Grid

Suppose box wires in a grid have lengths equal to box volumes, and are
disjoint when the boxes are separated along one coordinate. Suppose
there is a commutative ring of bounded actors, including invertible
exact translations for points. Then the same ring works for mesh
representations at every scale, using the endomorphism ring of the wire
for a basic cell at the origin.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

open Script Paving
open scoped Ac
noncomputable section

variable {C : Ac.{0}} [Abel C] {P : Type} [AddCommMonoid P] [SemilatticeSup P]
    {g : Grid C P} {ι R : Type} [CommRing R]

@[expose] public def micShift (slot : Box ι →+ P) (f : R →+* g.Actor)
    (x : R) (b : Box ι) : Prop :=
  (f x).Shifts (slot b)

public lemma micShift_laws [IsOrderedAddMonoid P]
    {slot : Box ι →+ P} (hslot : Monotone slot)
    (f : R →+* g.Actor) : Laws (micShift slot f) := by
  constructor <;> unfold micShift
  · intro b
    rw [map_zero]
    exact .zero
  · rw [map_zero, map_one]
    exact .one
  · intro x y b hx hy
    rw [map_add]
    exact hx.add hy
  · intro x b hx
    rw [map_neg]
    exact hx.neg
  · intro x y b c hx hy
    rw [map_mul, map_add]
    exact hx.mul hy
  · intro x b c hx hbc
    exact hx.mono (hslot hbc)

def endCoeff (X : C) : Mor X X →+* AddMonoid.End (El X) where
  toFun f := f.addHom
  map_zero' := AddMonoidHom.ext fun _ => Mor.zero_apply ..
  map_add' _ _ := AddMonoidHom.ext fun _ => Mor.add_apply ..
  map_one' := AddMonoidHom.ext fun _ => Mor.one_apply ..
  map_mul' _ _ := AddMonoidHom.ext fun _ => Mor.mul_apply ..

lemma endCoeff_injective (X : C) : Function.Injective (endCoeff X) := by
  intro f g hfg
  exact Mor.ext fun x => congrArg (fun e : AddMonoid.End (El X) => e x) hfg

variable {slot : Box ι →+ P} (hslot : Monotone slot)
    (sep : ∀ b c : Box ι, ∀ i, (b i).1 + (c i).2 ≤ 0 →
      g.wire (slot b) ⊓ g.wire (slot c) = ⊥)
    (f : R →+* g.Actor)
    {N : ℕ} (hN : 0 < N)
    {move : (ι → ℤ) → R}
    (hzero : move 0 = 1)
    (hadd : ∀ z z', move (z+z') = move z * move z')
    (hmove : ∀ z, micShift slot f (move z) (post N z))

include hslot sep hN hzero hadd hmove in
lemma cell_independent {J : Type} (s : Finset J) (z : J → ι → ℤ)
    (hz : Function.Injective z)
    (v : J → El (g.obj (slot (base N))))
    (hs : (∑ j ∈ s, f (move (z j)) (g.incl _ (v j))) = 0) :
    ∀ j ∈ s, v j = 0 := by
  intro j hj
  have h : f (move (z j)) (g.incl _ (v j)) = 0 := by
    refine independent _ (g.wire_mono.comp hslot) sep hN s z hz _ ?_ hs j hj
    intro k _
    change _ ∈ g.wire (slot (base N + post N (z k)))
    rw [map_add]
    exact hmove _ _ (g.incl_mem _ _)
  have h' := congrArg (fun x => f (move (-z j)) x) h
  change f (move (-z j)) _ = f (move (-z j)) 0 at h'
  rw [map_zero, ← Grid.Actor.mul_apply, ← map_mul, ← hadd, neg_add_cancel,
    hzero, map_one, Grid.Actor.one_apply] at h'
  exact Grid.incl_eq_zero.mp h'

variable [Measured C] [Fintype ι] (length : ∀ b, len C (g.obj (slot b)) = vol b)

include hslot sep hN hzero hadd hmove length in
lemma cell_expand (x : R) (b : Box ι) (hx : micShift slot f x b) :
    ∃ (s : Finset (ι → ℤ))
      (a : s → Mor (g.obj (slot (base N))) (g.obj (slot (base N)))),
      (∀ z ∈ s, post N z ≤ b + pad (1/N)) ∧
        ∀ v, f x (g.incl _ v) = ∑ z : s, f (move z) (g.incl _ (a z v)) := by
  obtain ⟨s,c,hb,hc,hvol,hs⟩ := cover hN b
  let X := g.obj (slot (base N))
  have hx' : (f x).Sends (slot (base N)) (slot c) :=
    (hx _).mono ((map_add slot _ _).symm.le.trans (hslot hb))
  have hm (z : s) : (f (move z)).Sends (slot (base N)) (slot c) :=
    (hmove z _).mono ((map_add slot _ _).symm.le.trans (hslot (hc z z.2)))
  let F : Mor (bipro (fun _ : s => X)) _ := bipro.desc (fun z => (hm z).mor)
  have he (v) : g.incl _ (F v) =
      ∑ z : s, f (move z) (g.incl _ (bipro.proj (fun _ : s => X) z v)) := by
    unfold F
    rw [bipro.desc_apply, map_sum]
    simp only [Grid.Actor.Sends.incl_mor]
  have hmono : F.Monic := by
    rw [Mor.monic_iff]
    intro v hv
    apply bipro.el_ext
    intro z
    rw [Mor.map_zero]
    refine cell_independent hslot sep f hN hzero hadd hmove Finset.univ _
      Subtype.val_injective (fun z : s => bipro.proj (fun _ : s => X) z v) ?_ z (Finset.mem_univ z)
    rw [← he, hv, map_zero]
  have hF : F.IsIso := by
    rw [(len_faithful C).isIso_iff, (len C).rk_monic hmono]
    refine ⟨rfl, ?_⟩
    simp [Length.apply_bipro, X, length, hvol]
  obtain ⟨d,_,hd⟩ := hF
  refine ⟨s, fun z => hx'.mor ≫ₐ d ≫ₐ bipro.proj _ z, hs, fun v => ?_⟩
  simp only [Mor.seq_apply]
  rw [← he, ← Mor.seq_apply, hd, Mor.aid_apply, Grid.Actor.Sends.incl_mor]

include hslot sep hN length in
public theorem mesh_grid [IsOrderedAddMonoid P]
    {Good : (A : Type) → [Ring A] → Prop}
    (good : ∀ X : C, 0 < len C X → Good (Mor X X))
    (bounded : ∀ x, ∃ b, micShift slot f x b)
    [DecidableEq ι]
    (pointMove : ∀ (i : ι) (r : ℝ), ∃ x y, x * y = 1 ∧
      micShift slot f x (point (Pi.single i r)) ∧
      micShift slot f y (-point (Pi.single i r))) :
    Mesh Good (micShift slot f) N := by
  obtain ⟨mv,h0,ha,hm⟩ := (micShift_laws hslot f).motion N (fun i => by
    have hi : post N (Pi.single i 1) = point (Pi.single i (1/N)) := by
      unfold post
      apply congrArg point
      funext j
      by_cases h : j = i <;> simp [h]
    rw [hi]
    exact pointMove i _)
  let X := g.obj (slot (base N))
  let m : Mic ι R (Mor X X) (El X) g.Space :=
    ⟨g.action.comp f, mv, endCoeff X, g.incl _⟩
  have ready : m.Ready (micShift slot f) N := {
    zero := h0
    add := ha
    shifts := hm
    faithful := endCoeff_injective X
    bounded := bounded
    independent := fun s v =>
      cell_independent hslot sep f hN h0 ha hm s id Function.injective_id v
    expand := cell_expand hslot sep f hN h0 ha hm length }
  exact ready.mesh (good X ((length _).symm ▸ base_pos hN))

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
