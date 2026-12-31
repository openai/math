module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
public import OAI.NumberTheory.Langlands.CutMapMore

/-!
# Equivariant embeddings on cuts
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace MobilePP.NomEmb

section
variable {A : Type} [CommRing A] [LinearOrder A] {S T U : MobilePP A}
variable (f : S.NomEmb T) {X Y : Cut S} {I J : Ivl S}

private theorem inj : f.toHom.Injective := fun _ => f.injective

@[simp] theorem cut_map_le : X.map f.toHom ≤ Y.map f.toHom ↔ X ≤ Y := f.inj.cut_le_iff

@[simp] theorem cut_map_inj : X.map f.toHom = Y.map f.toHom ↔ X = Y := f.inj.cut_inj.eq_iff

@[simp] theorem ivl_map_inj : I.map f.toHom = J.map f.toHom ↔ I = J := f.inj.ivl_inj.eq_iff

@[simp] theorem cut_map_in {s} : (X.map f.toHom).In s ↔ X.In s := f.inj.cut_in_iff

@[simp] theorem ivl_map_in {s} : (I.map f.toHom).In s ↔ I.In s := f.inj.ivl_in_iff

@[simp] theorem cut_map_bare : (X.map f.toHom).Bare ↔ X.Bare := f.inj.cut_bare_iff

@[simp] theorem ivl_map_bare : (I.map f.toHom).Bare ↔ I.Bare := f.inj.ivl_bare_iff

@[simp] theorem keys_map (X : Cut S) : (X.map f.toHom).keys = X.keys := f.inj.keys_map _

@[simp] theorem map_has : (I.map f.toHom).Has (X.map f.toHom) ↔ I.Has X := f.inj.has_iff

@[simp] theorem map_rel :
    (X.map f.toHom).Rel (I.map f.toHom) (J.map f.toHom) ↔ X.Rel I J := f.inj.rel_iff

@[simp] theorem map_hom :
    (X.map f.toHom).Hom (I.map f.toHom) (J.map f.toHom) ↔ X.Hom I J := f.inj.hom_iff

@[simp] theorem map_iso :
    (X.map f.toHom).Iso (I.map f.toHom) (J.map f.toHom) ↔ X.Iso I J := f.inj.iso_iff

@[simp] theorem rk_cut_map (X : Cut S) : (X.map f.toHom).rk = X.rk :=
  Cut.rk_map_of (φ := _root_.id) (fun p => f.len_app p) X

@[simp] theorem gap_map (X Y : Cut S) :
    (X.map f.toHom).gap (Y.map f.toHom) = X.gap Y :=
  Cut.gap_map_of (φ := .id _) (fun p => f.len_app p) X Y

@[simp] theorem rk_ivl_map (I : Ivl S) : (I.map f.toHom).rk = I.rk := by simp [Ivl.rk]

@[simp] theorem size_map (I : Ivl S) (X : Cut S) :
    (I.map f.toHom).size (X.map f.toHom) = I.size X := by simp [Ivl.size]

@[simp] theorem cut_map_smul (g : Sym) (X : Cut S) :
    (g • X).map f.toHom = g • X.map f.toHom := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place; simp

@[simp] theorem ivl_map_smul (g : Sym) (I : Ivl S) :
    (g • I).map f.toHom = g • I.map f.toHom :=
  Ivl.ext (f.cut_map_smul g I.lo) (f.cut_map_smul g I.hi)

@[simp] theorem supports_cut_map {s} :
    Supports s (X.map f.toHom) ↔ Supports s X := by
  simp only [Supports, ← cut_map_smul, cut_map_inj]

@[simp] theorem supports_ivl_map {s} :
    Supports s (I.map f.toHom) ↔ Supports s I := by
  simp only [Supports, ← ivl_map_smul, ivl_map_inj]

variable {Z : Type*} [SMul Sym Z] {z : Z}

@[simp] theorem apart_cut_map : Apart z (X.map f.toHom) ↔ Apart z X := by simp [Apart]
@[simp] theorem cut_map_apart : Apart (X.map f.toHom) z ↔ Apart X z := by simp [Apart]
@[simp] theorem apart_ivl_map : Apart z (I.map f.toHom) ↔ Apart z I := by simp [Apart]
@[simp] theorem ivl_map_apart : Apart (I.map f.toHom) z ↔ Apart I z := by simp [Apart]

@[simp] theorem cut_map_id (X : Cut S) : X.map (NomEmb.id S).toHom = X := Cut.map_id _
@[simp] theorem ivl_map_id (I : Ivl S) : I.map (NomEmb.id S).toHom = I := Ivl.map_id _

@[simp] theorem cut_map_comp (g : T.NomEmb U) (X : Cut S) :
    X.map (g.comp f).toHom = (X.map f.toHom).map g.toHom :=
  Cut.map_comp ..

@[simp] theorem ivl_map_comp (g : T.NomEmb U) (I : Ivl S) :
    I.map (g.comp f).toHom = (I.map f.toHom).map g.toHom :=
  Ivl.map_comp ..

end

variable {S T : MobilePP ℝ} (f : S.NomEmb T)

@[simp] theorem cut_dist_map (X Y : Cut S) :
    dist (X.map f.toHom) (Y.map f.toHom) = dist X Y :=
  Cut.dist_map_of (φ := .id _) (fun p => f.len_app p) X Y

theorem cut_isometry : Isometry (Cut.map f.toHom) :=
  Isometry.of_dist_eq f.cut_dist_map

end MobilePP.NomEmb
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
