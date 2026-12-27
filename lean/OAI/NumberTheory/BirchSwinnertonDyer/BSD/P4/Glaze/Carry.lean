module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Permit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Pennant
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Landing mappingFiber

variable {C V : Type*} [Category* C] [Category* V] [Abelian C] [Abelian V]
variable (F : C ⥤ V) {W : V}
local notation "F₀" => term F 0
local notation "F₁" => term F 1

section
variable {K O : Arrow (CochainComplex C ℤ)}
variable {F} [F.Additive] {i : K ⟶ O}

lemma Writes.pennant {x : W ⟶ (F₀).obj O.left} {b : W ⟶ (F₀).obj O.right}
    {a : W ⟶ center F K} (h : Writes F i x b a)
    (y : W ⟶ (F₀).obj K.right) [Mono ((F₀).map i.right)]
    (hy : y ≫ (F₀).map i.right = (x ≫ (F₀).map O.hom) - b) :
    Pennant F K.hom y a := by
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z, hz, (cancel_mono ((F₀).map i.right)).mp ?_⟩
  rw [hy]
  change (_ ≫ F.map _) ≫ F.map (i.right.f 0) =
    (x ≫ F.map (O.hom.f 0)) - (show W ⟶ F.obj (O.right.X 0) from b)
  erw [← inscription_snd, ← h, assoc, assoc, ← F.map_comp, ← F.map_comp, mf, map_f_snd]
end

section
variable {K O : Arrow (CochainComplex C ℤ)}
variable {N : CochainComplex C ℤ}

/-- Restricting to compact conditions on both sides
(with a common quotient after rationalization). -/
structure Cuts (i : K ⟶ O) (n : O.right ⟶ N) : Prop where
  left j : IsSES ((term F j).map i.left) ((term F j).map (O.hom ≫ n))
  right j : IsSES ((term F j).map i.right) ((term F j).map n)

variable {F} [F.Additive] {i : K ⟶ O} {n : O.right ⟶ N}

namespace Cuts

local notation "Q" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- Compact-to-open comparison is both a quasi-iso and a monomorphism. -/
lemma fiber (h : Cuts F i n) :
    QuasiIso ((Q).map (mf i)) ∧ Mono ((Q).map (mf i)) := by
  have l : IsSES ((Q).map i.left) ((Q).map O.hom ≫ (Q).map n) := by
    rw [← (Q).map_comp]
    exact IsSES.of_f h.left
  have r : IsSES ((Q).map i.right) ((Q).map n) := IsSES.of_f h.right
  have s : CommSq ((Q).map K.hom) ((Q).map i.left) ((Q).map i.right) ((Q).map O.hom) :=
    ⟨by rw [← (Q).map_comp, ← Arrow.w, (Q).map_comp]⟩
  have hs : s.HCart := by
    rw [← CommSq.hCart_flip_iff]
    exact (s.flip.hCart_iff_cokernel (𝟙 _) l r (by simp)).mpr inferInstance
  have := hs.quasiIso
  have := l.mono
  have := r.mono
  have : Mono s.fiberMap := by unfold CommSq.fiberMap; infer_instance
  have e : (Q).map (mf i) ≫ comm F O.hom = comm F K.hom ≫ s.fiberMap :=
    comm_natural ..
  have e' := congrArg (· ≫ inv (comm F O.hom)) e
  rw [assoc, IsIso.hom_inv_id, comp_id] at e'
  rw [e']
  exact ⟨inferInstance, inferInstance⟩

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma iso (h : Cuts F i n) : IsIso (centerMap F i) := by
  have := h.fiber.1
  unfold centerMap
  rw [← Iso.inv_hom_id_assoc ((mappingFiber K.hom).mapHomologyIso F 1)
      (F.map (homologyMap (mf i) 1)),
    ← mapHomologyIso_hom_naturality]
  infer_instance

lemma pull {a : W ⟶ center F K} {b : W ⟶ (F₀).obj K.right} (h : Cuts F i n)
    (g : Pennant F O.hom (b ≫ (F₀).map i.right) (a ≫ centerMap F i)) :
    Pennant F K.hom b a := by
  obtain ⟨z, hz, s⟩ := g
  let u := z ≫ F.map (fst O.hom 1)
  have nu : u ≫ (F₁).map (O.hom ≫ n) = 0 := by
    have v : u ≫ (F₁).map O.hom = b ≫ (F₀).map i.right ≫ F.map (O.right.d 0 1) := by
      rw [← assoc, ← s]
      exact Pennant.component_eq _ (hz.closed _)
    have w : F.map (O.right.d 0 1) ≫ (F₁).map n = (F₀).map n ≫ F.map (N.d 0 1) :=
      (F.map_comp ..).symm.trans ((congrArg F.map (n.comm 0 1).symm).trans (F.map_comp ..))
    rw [(F₁).map_comp, ← assoc, v, assoc, assoc, w, ← assoc ((F₀).map i.right),
      (h.right 0).zero, zero_comp, comp_zero]
  let x := (h.left 1).lift _ nu
  let z' : W ⟶ F.obj ((mappingFiber K.hom).X 1) := ((Pennant.frame K.hom 0).image F).bin.lift x b
  have xs : z' ≫ F.map (fst K.hom 1) = x :=
    ((Pennant.frame K.hom 0).image F).lift_fst ..
  have bs : z' ≫ F.map (snd K.hom 1 0 rfl) = b :=
    ((Pennant.frame K.hom 0).image F).lift_snd ..
  refine ⟨z', ?_, bs⟩
  have : IsIso (F.map (homologyMap (mf i) 1)) := h.iso
  have := h.fiber.2
  have : Mono (F.map ((mf i).f (1+1))) :=
    inferInstanceAs (Mono (((Q).map (mf i)).f (1+1)))
  apply IsRep.of_mono (mf i)
  have e : z' ≫ F.map ((mf i).f 1) = z := by
    apply ((Pennant.frame O.hom 0).image F).hom_ext
    · change _ ≫ F.map (fst O.hom 1) = u
      erw [assoc, ← F.map_comp, mf, map_f_fst, F.map_comp, ← assoc, xs]
      exact (h.left 1).lift_f ..
    · change _ ≫ F.map (snd O.hom 1 0 rfl) = z ≫ F.map (snd O.hom 1 0 rfl)
      erw [assoc, ← F.map_comp, mf, map_f_snd, F.map_comp, ← assoc, bs, s]
      rfl
  rw [e]
  exact hz

end Cuts
end

namespace Flag
variable {Y Y' E U : Flag C}
variable {F} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {i : Hom Y E} {p : Hom E U}
variable {l : W ⟶ (term F 0).obj E.B} {γ : W ⟶ (term F 0).obj E.N}
  {b : W ⟶ (term F 0).obj Y.B} {a : W ⟶ center F Y.O}
variable (s : SES i p) (m : Mono U.L.hom)
include s m

lemma Permit.pennant (g : Permit F i p l γ a) (h : Match F i l γ b) :
    Pennant F Y.O.hom (b ≫ (F₀).map Y.left) a := by
  obtain ⟨x, hx⟩ := h.inside
  have := U.mono_open m
  have := ((s.O.right).map F₀).mono
  exact ((g.in_open s m h).writes s.O
    (printed_of_match s.O h.closed _ hx)).pennant _ hx

variable {K : Arrow (CochainComplex C ℤ)}

/-- Carry the prescribed class to a compact fiber.
A loosening of conditions is allowed (the change of depth).
Projection to the Betti fiber is a relative class (pushed along
the transition, an identity in use). The second coordinate
of a representative is any compatible lift. -/
lemma carry (h : Match F i l γ b) (t : Hom Y Y') (j : K ⟶ Y'.O)
    (c : Cuts F j biprod.snd)
    (bK : W ⟶ (F₀).obj K.right) (lift : bK ≫ (F₀).map j.right = b ≫ (F₀).map (t.B ≫ Y'.left)) :
    ∃ k : W ⟶ center F K,
      (∃ d, Relative F i.D p.D l d ∧
        k ≫ centerMap F (j ≫ Y'.enter ≫ Y'.forget) = d ≫ centerMap F t.D)
      ∧ Pennant F K.hom bK k := by
  obtain ⟨a, g⟩ := exists_permit s m h
  have := c.iso
  let k := (a ≫ centerMap F t.O) ≫ inv (centerMap F j)
  have e : k ≫ centerMap F j = a ≫ centerMap F t.O := by simp [k]
  refine ⟨k, ⟨_, g.forget, ?_⟩, c.pull ?_⟩
  · rw [centerMap_comp, ← assoc, e, assoc, assoc, ← centerMap_comp, ← centerMap_comp,
      assoc Y.enter, t.forget, ← assoc Y.enter, t.enter, assoc]
  · rw [e, lift, ← t.left, (F₀).map_comp, ← assoc]
    exact (g.pennant s m h).map _ _ (Arrow.w t.O)

end Flag
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
