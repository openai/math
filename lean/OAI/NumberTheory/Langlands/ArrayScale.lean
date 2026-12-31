module

public import OAI.NumberTheory.Langlands.AbelArray
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore

/-!
# Transport of arrays

Any additive functor canonically commutes with wiring tiles and rational
actions, on cuts. Thus also on scores when measured scaling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bipro

variable {C D : Ac} {E : C} {I J K : Type*} [Finite I] [Finite J] [Finite K]

namespace copies

theorem packProd_proj (E : C) (e : K ≃ I × J) (i : I) (j : J) :
    (packProd E e).hom ≫ₐ proj _ (e.symm (i,j)) =
      proj _ i ≫ₐ proj _ j := by
  unfold packProd copies.reindex
  rw [IsoA.trans_hom, Mor.seq_assoc, reindex_hom_proj (fun _ => E) e.symm,
    flattenProd_hom_proj]

end copies

namespace AF

variable (f : AF C D)

def copiesIso (I : Type*) [Finite I] (E : C) : IsoA (f (copies I E)) (copies I (f E)) :=
  f.biproIso _

@[simp] theorem copiesIso_proj (i : I) :
    (f.copiesIso I E).hom ≫ₐ proj _ i = f.map (proj _ i) :=
  f.biproIso_hom_proj _ i

theorem copiesIso_packProd (E : C) (e : K ≃ I × J) :
    f.map (copies.packProd E e).hom ≫ₐ (f.copiesIso K E).hom =
      (f.copiesIso I (copies J E)).hom ≫ₐ
      bipro.map (fun _ => (f.copiesIso J E).hom) ≫ₐ
      (copies.packProd (f E) e).hom := by
  apply ext_in
  intro k
  obtain ⟨⟨i,j⟩,rfl⟩ := e.symm.surjective k
  rw [Mor.seq_assoc, copiesIso_proj, ← map_seq, copies.packProd_proj, map_seq]
  rw [Mor.seq_assoc, Mor.seq_assoc, copies.packProd_proj,
    ← Mor.seq_assoc (bipro.map _), map_proj, Mor.seq_assoc, copiesIso_proj,
    ← Mor.seq_assoc, copiesIso_proj]

variable [Abel C] [Abel D]

def arraySb (V : Sb (copies I E)) : Sb (copies I (f E)) :=
  (f.copiesIso I E).hom.push (f.sub V)

theorem arraySb_diag (V : Sb E) :
    f.arraySb (Sb.prodPi fun _ : I => V) = Sb.prodPi (fun _ => f.sub V) :=
  f.sub_prodPi ..

theorem arraySb_packProd (V : I → Sb (copies J E)) (e : K ≃ I × J) :
    f.arraySb (Sb.packProd V e) = Sb.packProd (fun i => f.arraySb (V i)) e := by
  unfold arraySb
  change Mor.push _ (f.sub ((copies.packProd E e).hom.push _)) = _
  rw [f.sub_push_of_monic (IsoA.hom_monic _), ← Mor.seq_push, copiesIso_packProd,
    Mor.seq_push, Mor.seq_push]
  unfold copiesIso
  rw [f.sub_prodPi, push_prodPi]
  rfl

theorem arraySb_tile (V : Sb (copies I E)) (e : J ≃ K × I) :
    f.arraySb (V.tile e) = (f.arraySb V).tile e :=
  f.arraySb_packProd _ _

theorem arraySb_replicate (V : Sb (copies I E)) (K : Type*) [Finite K] :
    f.arraySb (V.replicate K) = (f.arraySb V).replicate K :=
  f.arraySb_tile ..

theorem arraySb_onCut [QLinear C] [QLinear D] (V : Sb (copies I E)) (g : MatIso I J) :
    f.arraySb (g.onCut V) = g.onCut (f.arraySb V) := by
  unfold arraySb copiesIso
  change Mor.push _ (f.sub ((g.iso E).hom.push _)) = _
  rw [f.sub_push_of_monic (IsoA.hom_monic _), ← Mor.seq_push, MatIso.iso_hom, biproIso_scalar,
    Mor.seq_push]
  rfl

omit [Abel C] [Abel D] in
theorem copiesIso_reindex (E : C) (e : I ≃ J) :
    f.map (copies.reindex E e).hom ≫ₐ (f.copiesIso J E).hom =
      (f.copiesIso I E).hom ≫ₐ (copies.reindex (f E) e).hom := by
  unfold copies.reindex
  apply ext_in
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [Mor.seq_assoc, copiesIso_proj, ← map_seq, reindex_hom_proj,
    Mor.seq_assoc, reindex_hom_proj, copiesIso_proj]

theorem arraySb_reindex (V : Sb (copies I E)) (e : I ≃ J) :
    f.arraySb (V.reindex e) = (f.arraySb V).reindex e := by
  unfold arraySb
  change Mor.push _ (f.sub ((copies.reindex E e).hom.push _)) = _
  rw [f.sub_push_of_monic (IsoA.hom_monic _), ← Mor.seq_push, copiesIso_reindex, Mor.seq_push]
  rfl

variable {f} [Measured C] [Measured D]

namespace Scales

variable {r : ℝ} (h : f.Scales r)

def arrayHom (I : Type*) [Finite I] (E : C) :
    RankHom (Sb (copies I E)) (Sb (copies I (f E))) :=
  (f.copiesIso I E).rankHom.comp (h.rankHom _)

@[simp] theorem scale_arrayHom : (h.arrayHom I E).scale = r := by simp [arrayHom]

theorem arrayHom_apply (V : Sb (copies I E)) : h.arrayHom I E V = f.arraySb V := rfl

variable [LengthComplete C] [LengthComplete D] (F : Score (Sb (copies I E)))

def array : Score (Sb (copies I (f E))) := (h.arrayHom I E).mapScore F

theorem array_eq : h.array F = (f.copiesIso I E).score (h.score F) :=
  Score.ext rfl

@[simp] theorem ge_array (t : ℝ) : (h.array F).ge t = f.arraySb (F.ge t) := rfl

@[simp] theorem gt_array (t : ℝ) : (h.array F).gt t = f.arraySb (F.gt t) :=
  (h.arrayHom I E).gt_mapScore ..

theorem array_diag (F : Score (Sb E)) :
    h.array (F.diag I) = (h.score F).diag I :=
  Score.ext (funext fun _ => f.arraySb_diag _)

theorem array_tile (e : J ≃ K × I) :
    h.array (F.tile e) = (h.array F).tile e :=
  Score.ext (funext fun _ => f.arraySb_tile ..)

theorem array_replicate (K : Type*) [Finite K] :
    h.array (F.replicate K) = (h.array F).replicate K :=
  Score.ext (funext fun _ => f.arraySb_replicate ..)

theorem array_reindex (e : I ≃ J) : h.array (F.reindex e) = (h.array F).reindex e :=
  Score.ext (funext fun _ => f.arraySb_reindex ..)

theorem array_act [QLinear C] [QLinear D] (g : MatIso I J) :
    h.array (g.act F) = g.act (h.array F) :=
  Score.ext (funext fun _ => f.arraySb_onCut ..)

end OAI.NumberTheory.Langlands.AF.Scales
