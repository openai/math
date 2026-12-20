module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Hor

/-! Testing matches over domains in fraction-compatible points. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {X Y : SFT B.X} {R S : Type} [CommRing R] [CommRing S]
variable [IsLocalRing R] [IsLocalRing S] {s : B.X.pt R}

open IsLocalRing

/-- Bridge a local point and an injective field-valued point. -/
lemma bridge (φ : R →+* S) (hs : Horiz (s.map φ))
    {D : Type} [Field D] (ι : R →+* D) (hi : Function.Injective ι) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L)
      (a : R →+* L) (b : L →+* S) (c : L →+* D),
      Horiz (s.map a) ∧ a.Flat ∧ Function.Injective c ∧ b.comp a = φ ∧ c.comp a = ι := by
  let P := (maximalIdeal S).comap φ
  let L := Localization.AtPrime P
  have hb (x : P.primeCompl) : IsUnit (φ x) := not_not.mp x.property
  have hc (x : P.primeCompl) : IsUnit (ι x) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr (fun e => x.property
      (show (x:R) ∈ P from e.symm ▸ P.zero_mem)))
  let b : L →+* S := IsLocalization.lift hb
  refine ⟨L,inferInstance,inferInstance,algebraMap R L,b,IsLocalization.lift hc,
    ?_, RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L P.primeCompl), ?_,
    IsLocalization.lift_comp hb, IsLocalization.lift_comp hc⟩
  · rcases horiz_or_over s with h|⟨v,h⟩
    · exact h.map _
    rw [h.horiz_map_iff] at hs ⊢
    exact (IsLocalization.AtPrime.isUnit_to_map_iff L P _).mpr (fun e => e hs)
  · rw [IsLocalization.lift_injective_iff]
    exact fun x y => ⟨fun e => by
      rw [← IsLocalization.lift_eq (S := L) hc x,
        ← IsLocalization.lift_eq (S := L) hc y,e],
      fun e => congrArg _ (hi e)⟩

namespace Hor

/-- Evaluate a horizontal map on moving an input point horizontally. -/
def value (f : Hor X Y) (x : X.pt s) (φ : R →+* S) (h : Horiz (s.map φ)) :
    Y.pt (s.map φ) := f.app h (mv φ rfl x)

omit [IsLocalRing R] in
lemma mv_value (f : Hor X Y) (x : X.pt s) (φ : R →+* S) (h : Horiz (s.map φ))
    {T : Type} [CommRing T] [IsLocalRing T] (ψ : S →+* T)
    (h' : Horiz (s.map (ψ.comp φ))) :
    mv ψ (s.map_map φ ψ) (f.value x φ h) = f.value x _ h' := by
  rw [value,value, ← f.natural _ _ h h',mv_mv]

lemma match_of_field (f : Hor X Y) (x : X.pt s) (y : Y.pt s)
    {D : Type} [Field D] (ι : R →+* D) (hi : Function.Injective ι)
    (h : Horiz (s.map ι))
    (e : f.value x ι h = mv ι rfl y) : f.Match x y := by
  rintro T _ _ _ φ rfl u
  obtain ⟨L,_,_,a,b,c,ha,_,ic,rfl,rfl⟩ := bridge φ u ι hi
  have g : f.value x a ha = mv a rfl y := by
    apply mv_injective c ic (s.map_map a c)
    rw [mv_value _ _ _ _ _ h,e,mv_mv]
  change f.value x _ u = _
  rw [← mv_value _ _ _ ha, g,mv_mv]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Hor
