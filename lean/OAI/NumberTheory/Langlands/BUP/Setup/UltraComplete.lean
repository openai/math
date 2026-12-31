module

public import OAI.NumberTheory.Langlands.UltraDiagonal
import OAI.NumberTheory.Langlands.Cuts.Trunc
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.DSeries

/-!
# Summit completeness of the bounded ultraproduct

Towers lift by fractions. Phase bounds on the lifted terms aren't
initially uniform; before diagonalizing, trim them using simultaneous
aligned approximations.
-/

public section

namespace OAI.NumberTheory.Langlands.BUP.Setup

open CategoryTheory Limits DG Filter

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} [Stable K.pre] {D : TriCat.{0}}
  [U.CI] {s : Series U C} {F : K.pre.triCat ⥤ D} (h : Setup s F)

include h

lemma trim {x : ℕ → K.pre.Obj} (bound : h.price.Bounded fun n => F.obj (x n)) :
    ∃ (y : ℕ → K.pre.Obj) (e : ∀ n, F.obj (y n) ≅ F.obj (x n)), Uniform s y ∧
      ∀ n m (f : x n ⟶ x m), ∃ g : y n ⟶ y m, F.map g ≫ (e m).hom = (e n).hom ≫ F.map f := by
  obtain ⟨a, b, band⟩ := bound
  obtain ⟨P, al⟩ := s.exists_aligned_seq fun n => h.bulk (x n)
  obtain ⟨k, hk⟩ := s.bddK
  have t n := (al n).trim ((h.high ..).mp (band n).1) ((h.low ..).mp (band n).2) (lt_add_one b) hk
  have up n := (al n).upper (fun _ => a)
  let z (n) : K.pre.Obj := ⟨_, h.mat.bulk.mpr (up n).bulk⟩
  let y (n) : K.pre.Obj := ⟨_, h.mat.bulk.mpr ((up n).lower (fun _ => b+1)).bulk⟩
  let i (n) : z n ⟶ x n := K.hom fun j => (P j).inc _ _
  let p (n) : z n ⟶ y n := K.hom fun j => (P j).proj _ _
  have instI (n) : IsIso (F.map (i n)) := by
    let l : K.pre.Obj := ⟨_, h.mat.bulk.mpr ((al n).lower (fun _ => a)).bulk⟩
    let q : x n ⟶ l := K.hom fun j => (P j).proj _ _
    refine (h.exact ((K.tri_iff (i n) q).mpr ?_)).iso₁ ((h.zero_iff _).mpr (t n).1)
    intro j; rw [eval_hom, eval_hom]; exact (P j).cut_tri ..
  have instP (n) : IsIso (F.map (p n)) := by
    let l : K.pre.Obj := ⟨_, h.mat.bulk.mpr ((up n).upper (fun _ => b+1)).bulk⟩
    let q : l ⟶ z n := K.hom fun j => (P j).inc _ _
    refine (h.exact ((K.tri_iff q (p n)).mpr ?_)).iso₂ ((h.zero_iff _).mpr (t n).2.1)
    intro j; rw [eval_hom, eval_hom]; exact (P j).cut_tri ..
  refine ⟨y, fun n => (asIso (F.map (p n))).symm ≪≫ asIso (F.map (i n)),
    ⟨a-k, b+1+k, fun n => (t n).2.2⟩, ?_⟩
  intro n m f
  let u : z n ⟶ z m := K.hom fun j => (P j).upperMap a ((K.eval j).h.map f)
  let g : y n ⟶ y m := K.hom fun j => (P j).lowerMap (b+1) ((K.eval j).h.map u)
  have hi : u ≫ i m = i n ≫ f := by
    apply K.pre_hom_ext
    intro j
    rw [Functor.map_comp, Functor.map_comp, eval_hom, eval_hom, eval_hom]
    exact (P j).upperMap_inc ..
  have hp : p n ≫ g = u ≫ p m := by
    apply K.pre_hom_ext
    intro j
    rw [Functor.map_comp, Functor.map_comp]
    simp only [p, g, eval_hom]
    exact (P j).proj_lowerMap ..
  refine ⟨g, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  rw [← cancel_epi (F.map (p n)), IsIso.hom_inv_id_assoc, ← Category.assoc, ← F.map_comp,
    hp, F.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, hi, F.map_comp]

variable {X : ℕ → D}

omit [U.CI] in
private lemma reps_seq (R : ∀ n x y, (F.obj x ≅ X n) → (F.obj y ≅ X (n+1)) → Prop)
    (step : ∀ n x i, ∃ y j, R n x y i j) :
    ∃ (x : ℕ → K.pre.Obj) (i : ∀ n, F.obj (x n) ≅ X n), ∀ n, R n _ _ (i n) (i (n+1)) := by
  choose y j r using step
  let v (n) := Σ x, F.obj x ≅ X n
  let w : ∀ n, v n := Nat.rec ⟨_, h.iso _⟩ (fun n u => ⟨y n _ u.2, j n _ u.2⟩)
  exact ⟨fun n => (w n).1, fun n => (w n).2, fun n => r n _ (w n).2⟩

private lemma finish_trim {s' t : ℕ → ℕ} (b : h.price.Bounded X)
    (f : ∀ n, X (s' n) ⟶ X (t n))
    (x : ℕ → K.pre.Obj) (i : ∀ n, F.obj (x n) ≅ X n)
    (r : ∀ n, ∃ g : x (s' n) ⟶ x (t n),
      F.map g ≫ (i _).hom = (i _).hom ≫ f n) :
    ∃ (y : ℕ → K.pre.Obj) (j : ∀ n, F.obj (y n) ≅ X n)
      (k : ∀ n, y (s' n) ⟶ y (t n)), Uniform s y ∧
        ∀ n, F.map (k n) ≫ (j _).hom = (j _).hom ≫ f n := by
  obtain ⟨p, q, b⟩ := b
  obtain ⟨y, e, u, l⟩ := h.trim (x := x) ⟨p, q, fun n =>
    ⟨h.price.high_iso (b n).1 (i n).symm, h.price.low_iso (b n).2 (i n).symm⟩⟩
  choose g w using r
  choose k v using fun n => l _ _ (g n)
  refine ⟨y, fun n => e n ≪≫ i n, k, u, fun n => ?_⟩
  simp only [Iso.trans_hom]
  rw [← Category.assoc, v, Category.assoc, w, Category.assoc]

lemma complete : h.price.Complete := by
  constructor
  · intro X f sm
    have step (n) (x) (i : F.obj x ≅ X n) :
        ∃ (y : K.pre.Obj) (j : F.obj y ≅ X (n+1)) (g : x ⟶ y), F.map g ≫ j.hom = i.hom ≫ f n := by
      let v := h.iso (X (n+1))
      obtain ⟨y, t, g, _, w⟩ := h.frac.cospan (i.hom ≫ f n ≫ v.inv)
      exact ⟨y, (asIso (F.map t)).symm ≪≫ v, g, by simp [← w]⟩
    obtain ⟨x, i, r⟩ := h.reps_seq (X := X)
      (fun n x y i j => ∃ g : x ⟶ y, F.map g ≫ j.hom = i.hom ≫ f n) step
    obtain ⟨y, j, g, u, w⟩ := h.finish_trim (s' := id) (t := Nat.succ) sm.bounded f x i r
    simp only [id_eq] at g w
    obtain ⟨Y, k, leg, z⟩ := h.direct u g (sm.summable.congr fun n => by
      rw [← h.price.cost_comp_iso (F.map (g n)) (j _).hom, w, h.price.cost_iso_comp])
    refine ⟨Y, fun n => (j n).inv ≫ k n, fun n => ?_, z.congr fun _ =>
      (h.price.cost_iso_comp ..).symm⟩
    rw [← cancel_epi (j n).hom, (j n).hom_inv_id_assoc, ← Category.assoc, ← w, Category.assoc,
      Iso.hom_inv_id_assoc, leg]
  · intro X f sm
    have step (n) (x) (i : F.obj x ≅ X n) :
        ∃ (y : K.pre.Obj) (j : F.obj y ≅ X (n+1)) (g : y ⟶ x),
          F.map g ≫ i.hom = j.hom ≫ f n := by
      let v := h.iso (X (n+1))
      obtain ⟨y, t, g, _, w⟩ := h.frac.roof (v.hom ≫ f n ≫ i.inv)
      exact ⟨y, asIso (F.map t) ≪≫ v, g, by simp [← w]⟩
    obtain ⟨x, i, r⟩ := h.reps_seq (X := X)
      (fun n x y i j => ∃ g : y ⟶ x, F.map g ≫ i.hom = j.hom ≫ f n) step
    obtain ⟨y, j, g, u, w⟩ := h.finish_trim (s' := Nat.succ) (t := id) sm.bounded f x i r
    simp only [id_eq] at g w
    obtain ⟨Y, k, leg, z⟩ := h.inverse u g (sm.summable.congr fun n => by
      rw [← h.price.cost_comp_iso (F.map (g n)) (j _).hom, w, h.price.cost_iso_comp])
    refine ⟨Y, fun n => k n ≫ (j n).hom, fun n => ?_, z.congr fun _ =>
      (h.price.cost_comp_iso ..).symm⟩
    rw [Category.assoc, ← w, ← Category.assoc, leg]

end OAI.NumberTheory.Langlands.BUP.Setup
