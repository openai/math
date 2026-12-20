module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Over
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Canon
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.PowX
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.KbI

/-!
# Galois action on curve powers

The action is functorial with the line operations here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

variable {F : NF}

namespace AG

variable {X Y : Space KB} [X.GalStable] [Y.GalStable]

namespace Line

variable (σ : Gal(KB/ℚ))

lemma Rigid.twist {L : Line X} {p : pt KB ⟶ X} {s : X.Fn}
    (h : L.Rigid p s) :
    (twist σ L).Rigid (p.twist σ) (X.twist σ s) :=
  ⟨twist_mem σ L h.mem, h.isUnit.map _, by
    rw [← twist_comap, h.comap_eq, map_one]⟩

lemma Ready.twist {L : Line X} {p : pt KB ⟶ X} (h : L.Ready p) :
    (twist σ L).Ready (p.twist σ) :=
  (h.rigid.twist σ).ready

lemma ready_twist {L : Line X} {p : pt KB ⟶ X} :
    (twist σ L).Ready (p.twist σ) ↔ L.Ready p :=
  ⟨fun h => by simpa using h.twist σ⁻¹, fun h => h.twist σ⟩

lemma twist_canon [X.ProperConnected] (L : Line X) (p : pt KB ⟶ X) :
    X.twist σ (L.canon p) = (twist σ L).canon (p.twist σ) := by
  by_cases h : L.Ready p
  · exact (h.rigid.twist σ).eq_canon
  rw [canon_of_not_ready h, map_one, canon_of_not_ready ((ready_twist σ).not.mpr h)]

lemma twist_cpull [Y.ProperConnected] (L : Line X) (f : Y ⟶ X)
    (P : Line Y) (y : pt KB ⟶ Y) (s : X.Fn) :
    Y.twist σ (L.cpull f P y s) =
      (twist σ L).cpull (f.twist σ) (twist σ P) (y.twist σ) (X.twist σ s) := by
  rw [cpull_def, cpull_def, map_mul, twist_canon, twist_comap, map_sub, twist_pull]

lemma Over.canon [X.ProperConnected] {L : Line X} {p : pt KB ⟶ X}
    (hL : L.Over F) (hp : p.Over F) : (L.canon p).Over F :=
  fun σ h => by rw [twist_canon, hL σ h, hp σ h]

end Line

lemma Space.Fn.Over.cpull [Y.ProperConnected] {s : X.Fn}
    {L : Line X} {f : Y ⟶ X} {P : Line Y} {y : pt KB ⟶ Y}
    (hs : s.Over F) (hL : L.Over F) (hf : f.Over F) (hP : P.Over F) (hy : y.Over F) :
    (L.cpull f P y s).Over F :=
  fun σ h => by rw [Line.twist_cpull, hs σ h, hL σ h, hf σ h, hP σ h, hy σ h]

end AG

/-- Gaussian field. -/
def iField : NF :=
  NF.adjoin (Set.finite_singleton kbRootI.val)

lemma iField_le : iField ≤ F ↔ kbRootI.val ∈ F :=
  (NF.adjoin_le _).trans Set.singleton_subset_iff

lemma RootI.mem_iField (i : RootI KB) : i.val ∈ iField := by
  rcases i.eq_or_eq_neg kbRootI with rfl | rfl
  · exact iField_le.mp le_rfl
  · exact neg_mem (iField_le.mp le_rfl)

lemma OptI.map_gal (I : OptI KB) (h : I.isSome → iField ≤ F)
    {σ} (hσ : σ ∈ F.fix) : I.map σ.toRingHom = I :=
  OptI.ext Iff.rfl fun _ hi =>
    RootI.ext (F.mem_fix.mp hσ _ (h hi (I.get hi).mem_iField))

namespace Curve

variable (E : Curve) (σ : Gal(KB/ℚ))

instance : (E.X KB).GalStable :=
  ⟨fun _ => E.base_X _⟩

instance : (E.X KB).GalStableGroup where
  twist_add τ _ _ f g :=
    (Hom.castBase_add τ.toRingHom (GalStable.base_eq τ) f g : _)

lemma twist_points (P : E.Point KB) :
    (E.points KB P).twist σ = E.points KB (E.map σ.toRingHom P) :=
  E.base_points σ.toRingHom P

lemma over_points_iff_map (P : E.Point KB) :
    (E.points KB P).Over F ↔ ∀ σ ∈ F.fix, E.map σ.toRingHom P = P := by
  unfold Hom.Over
  simp only [twist_points, EmbeddingLike.apply_eq_iff_eq]

lemma twist_theta : Line.twist σ (E.theta KB) = E.theta KB :=
  E.base_theta σ.toRingHom

lemma over_theta : (E.theta KB).Over F :=
  fun σ _ => E.twist_theta σ

lemma twist_sx : (E.X KB).twist σ (E.sx KB) = E.sx KB :=
  E.extend_sx σ.toRingHom

lemma over_sx : (E.sx KB).Over F :=
  fun σ _ => E.twist_sx σ

lemma twist_sy : (E.X KB).twist σ (E.sy KB) = E.sy KB :=
  E.extend_sy σ.toRingHom

lemma over_sy : (E.sy KB).Over F :=
  fun σ _ => E.twist_sy σ

lemma twist_sz : (E.X KB).twist σ (E.sz KB) = E.sz KB :=
  E.extend_sz σ.toRingHom

lemma over_sz : (E.sz KB).Over F :=
  fun σ _ => E.twist_sz σ

variable {ι κ : Type} (c : ι → Color)

lemma twist_axis (i : ι) :
    (E.axis KB c i).twist σ = E.axis KB c i :=
  Hom.twist_proj σ i

lemma over_axis (i : ι) : (E.axis KB c i).Over F :=
  Hom.Over.proj i

lemma over_axes (f : κ → ι) : (E.axes KB c f).Over F :=
  Hom.Over.of_proj fun j => E.over_axis c (f j)

lemma twist_axisLine (i : ι) :
    Line.twist σ (E.axisLine KB c i) = E.axisLine KB c i := by
  rw [axisLine, Line.twist_pull, twist_axis, twist_theta]

lemma over_axisLine (i : ι) : (E.axisLine KB c i).Over F :=
  fun σ _ => E.twist_axisLine σ c i

end Curve
end OAI.NumberTheory.BSD.RADCOM
