module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Wash
public import OAI.NumberTheory.Langlands.DG.Postnikov
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Goal
public import OAI.NumberTheory.Langlands.DG.Tri

/-!
# Positive shell from a script
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory.Langlands

open _root_.CategoryTheory Limits Filter DG

variable {C : Type} [SmallCategory C] [Preadditive C] [Linear ℚ C] {T : TriCat.{0}}

lemma Shelled.iso {raw : T → Prop} {X Y} (h : Shelled raw X) (i : X ≅ Y) : Shelled raw Y := by
  cases h with
  | zero z => exact .zero (z.of_iso i.symm)
  | step a b t => exact .step a b (t.of_iso (.refl _) (.refl _) i)

variable {F : (cpx C).Obj ⥤ T}

def Via (cells : T → Prop) (X : T) : Prop := ∃ Y, ∃ _ : X ≅ Y, cells Y

private lemma flat (e : TriCat.Exact (C := (cpx C).triCat) F) (cells : T → Prop)
    {J : Fidx} (s : J → C) (h : ∀ j, Via cells (F.obj ((cpx.ι C).obj (s j)))) :
    IsRaw cells (F.obj (cpx.flat s)) := by
  have := e.additive
  choose Y i hi using h
  refine ⟨J, inferInstance, ⟨Y, fun j => (i j).inv ≫ F.map (cpx.flatIn s j),
    fun j => F.map (cpx.flatOut s j) ≫ (i j).hom, ?_, ?_, ?_⟩, hi⟩
  · intro j
    rw [Category.assoc, ← Category.assoc (F.map _), ← F.map_comp,
      cpx.flat_diag,F.map_id,Category.id_comp,Iso.inv_hom_id]
  · intro j k w
    rw [Category.assoc, ← Category.assoc (F.map _), ← F.map_comp,
      cpx.flat_off _ w,F.map_zero,zero_comp,comp_zero]
  · simp_rw [Category.assoc,Iso.hom_inv_id_assoc,← F.map_comp]
    rw [← F.map_sum,cpx.flat_total,F.map_id]

private lemma layer (A : (cpx C).Obj) (k : ℤ) : Nonempty (cpx.Layer A k) := by
  let e := (Fintype.equivFin {i | A.shift i = k}).symm
  refine ⟨⟨.fin _,fun i => (e i).val,Subtype.val_injective.comp e.injective,fun j => ?_⟩⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · exact fun h => ⟨e.symm ⟨j,h⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

lemma shelled_cpx (e : TriCat.Exact (C := (cpx C).triCat) F) (cells : T → Prop)
    (A : (cpx C).Obj) (h : ∀ i, Via cells (F.obj ((cpx.ι C).obj (A.cell i))))
    (low : ∀ i, 0 ≤ A.shift i) :
    Shelled (IsRaw cells) (F.obj A) := by
  obtain ⟨k,hk⟩ := (Set.finite_range A.shift).bddAbove
  let n := k.toNat
  let l (r : ℕ) := (layer A (n-r)).some
  obtain ⟨Z,f,g,z,⟨i⟩,t,_⟩ := cpx.postnikov n l
    (fun i => (hk (Set.mem_range_self i)).trans (Int.self_le_toNat _)) low
  have step (r) : Shelled (IsRaw cells) (F.obj (Z r)) := by
    induction r with
    | zero =>
      have := e.additive
      exact .zero (F.map_isZero z)
    | succ r ih => exact .step ih (flat e _ _ (fun j => h ((l r).ix j))) (e (t r)).ext
  exact (step _).iso (F.mapIso i)

open LatticeModifications PIT Supply Shuttle

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {A : Face} {D : DGCat.{0}} [Stable D]

theorem stocked_supplies {B : Crate A} {P : Price D.triCat} {Q : Price T}
    {j : Enh (cpx (B.cells H v)) D} {G : D.Obj ⥤ T} {X}
    (s : B.Supplies P j 0 X)
    (e : TriCat.Exact (C := D.triCat) G)
    (wash : Wash P Q G)
    (cells : T → Prop)
    (h : ∀ a, Via cells (G.obj (j.h.obj ((cpx.ι _).obj a)))) :
    Stocked Q (IsRaw cells) (G.obj X) := by
  obtain ⟨S,w,_,deg,f,src⟩ := s
  let err n := D.triCat.coneObj (atV f n)
  refine ⟨_,wash err src.error,fun n => ?_⟩
  refine ⟨_, shelled_cpx (j.exact.comp e) _ (S.ob n) (fun _ => h _) (fun i =>
    neg_nonpos.mp ((deg n).1 i)), ?_⟩
  obtain ⟨_,t⟩ := D.triCat.coneObj_tri (atV f n)
  exact (e t).ext
