module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Lines

/-!
# Functoriality of recurrence syntax
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

open CategoryTheory P3.Paired

variable {P : Config}
variable {C : Type*} {D : Type*} [Category* C] [Category* D]

namespace Sys

variable {a b c : Test P}

section
variable (X : Sys P C) [Preadditive C]
    (p q : Expr (Step P) a b)

@[simp] lemma eval_zero : X.eval (0 : Expr _ a b) = 0 := Expr.eval_zero ..
@[simp] lemma eval_add : X.eval (p + q) = X.eval p + X.eval q := Expr.eval_add ..
@[simp] lemma eval_neg : X.eval p.neg = -X.eval p := Expr.eval_neg ..
@[simp] lemma eval_sum {ι : Type*} (I : Finset ι) (f : ι → Expr (Step P) a b) :
    X.eval (∑ i ∈ I, f i) = ∑ i ∈ I, X.eval (f i) := Expr.eval_sum ..
@[simp] lemma eval_single (e : Step P a b) : X.eval (.single e) = X.step e :=
  Expr.eval_single X.val e
@[simp] lemma eval_nil (a : Test P) :
    X.eval (.one .nil) = 𝟙 (X.obj a) := Expr.eval_one X.val .nil
@[simp] lemma eval_comp (r : Expr (Step P) b c) :
    X.eval (p.comp r) = X.eval p ≫ X.eval r := Expr.eval_comp ..

end

section Map

variable (X : Sys P C) (F : C ⥤ D)

lemma map_step (e : Step P a b) :
    F.map (X.step e) = (X.map F).step e := by cases e <;> rfl

lemma map_rm {j} (h : a.Rem b j) :
    F.map (X.rm h) = (X.map F).rm h := F.map_comp ..

lemma map_zone (k n i) :
    F.map (X.zone k n i) = (X.map F).zone k n i := rfl

variable [Preadditive C] [Preadditive D] [F.Additive]

lemma map_eval (p : Expr (Step P) a b) :
    F.map (X.eval p) = (X.map F).eval p := by
  refine (Expr.map_eval ..).trans (Expr.collect_congr _ _ _ (fun ⟨_,w⟩ _ => ?_))
  change w.eval (X.val.map F) = w.eval (X.map F).val
  clear * - w X F
  induction w with
  | nil => exact F.map_id _
  | snoc p e ih =>
    rw [Word.eval, Word.eval, ih]
    exact congrArg (_ ≫ ·) (X.map_step F e)

lemma map_run {k l n m} (f : Grid P k n l m) (i j) :
    F.map (X.run f i j) = (X.map F).run f i j :=
  X.map_eval F _

lemma map_factor (k n i j) :
    F.map (X.factor k n i j) = (X.map F).factor k n i j := by
  unfold factor
  split
  · dsimp only
    rw [F.map_sub, F.map_id, F.map_comp, map_rm]
    rfl
  · exact F.map_id _

lemma map_factors (k n i j) :
    F.map (X.factors k n i j) = (X.map F).factors k n i j := by
  induction j with
  | zero => exact F.map_id _
  | succ j ih => rewrite [factors, factors, F.map_comp, ih, map_factor]; rfl

lemma map_residual (k n i) :
    F.map (X.residual k n i) = (X.map F).residual k n i :=
  X.map_factors F ..

lemma map_active (k n i) :
    F.map (X.active k n i) = (X.map F).active k n i := by
  rewrite [active, active, F.map_comp, map_residual, map_zone]; rfl

end Map

namespace Hom

variable {X Y : Sys P C} (η : X ⟶ Y)

@[reassoc] lemma arr (h : a ≤ b) :
    X.arr h ≫ η.app b = η.app a ≫ Y.arr h := η.naturality (.arr h)

@[reassoc] lemma direct {j} (h : a.Direct b j) :
    X.direct h ≫ η.app a = η.app b ≫ Y.direct h := η.naturality (.direct _ h)

@[reassoc] lemma rm {j} (h : a.Rem b j) :
    X.rm h ≫ η.app a = η.app b ≫ Y.rm h := by
  rw [Sys.rm, Sys.rm, Category.assoc, direct, arr_assoc]

@[reassoc] lemma zone (k n i) :
    X.zone k n i ≫ η.app _ = η.app _ ≫ Y.zone k n i :=
  η.naturality (.cut (a := P.cell k n i) _ (P.sector_zone _ i))

variable [Preadditive C]

@[reassoc] lemma eval (p : Expr (Step P) a b) :
    X.eval p ≫ η.app b = η.app a ≫ Y.eval p := by
  refine Expr.naturality_of_all X.val p Y.val η.app ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro z _
    generalize z.2 = w
    clear * - w η
    induction w with
    | nil => trivial
    | snoc p e ih => exact ⟨ih,η.naturality e⟩

@[reassoc] lemma run {k l n m} (f : Grid P k n l m) (i j) :
    X.run f i j ≫ η.app _ = η.app _ ≫ Y.run f i j :=
  η.eval _

@[reassoc] lemma factor (k n i j) :
    X.factor k n i j ≫ η.app _ = η.app _ ≫ Y.factor k n i j := by
  unfold Sys.factor
  split
  · dsimp only
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, arr, rm_assoc]
  · simp

@[reassoc] lemma factors (k n i j) :
    X.factors k n i j ≫ η.app _ = η.app _ ≫ Y.factors k n i j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Sys.factors, Sys.factors, Category.assoc, factor, ← Category.assoc, ih, Category.assoc]

@[reassoc] lemma residual (k n i) :
    X.residual k n i ≫ η.app _ = η.app _ ≫ Y.residual k n i :=
  η.factors ..

@[reassoc] lemma active (k n i) :
    X.active k n i ≫ η.app _ = η.app _ ≫ Y.active k n i := by
  rw [Sys.active, Sys.active, Category.assoc, zone, residual_assoc]

end Hom
end Sys


variable [Preadditive C] [Preadditive D] {X Y : Sys P C} {R R' : ℤ → C}

section Map

variable (F : C ⥤ D) [F.Additive]

theorem Lines.Fits.map {L : Lines X R} (h : L.Fits) :
    (L.map F).Fits where
  diag n i := by
    rw [← X.map_active]
    change F.map _ ≫ F.map _ ≫ F.map _ = _
    rw [← F.map_comp, ← F.map_comp, h.diag]
  off ne := by
    rw [← X.map_active]
    change F.map _ ≫ F.map _ ≫ F.map _ = _
    rewrite [← F.map_comp, ← F.map_comp, h.off ne, F.map_zero]
    rfl

theorem Lines.map_active (L : Lines X R) (n) :
    F.map (L.active n) = (L.map F).active n := by
  simp_rw [active, F.map_sum, F.map_comp, X.map_active]
  rfl

namespace Script
variable (s : Script P) (L : Lines X R)

theorem map_perturbation :
    (s.perturbation L).map F = s.perturbation (L.map F) := by
  refine Blocks.get_ext fun t n => ?_
  simp_rw [Blocks.map_get, perturbation_get, F.map_sum, F.map_comp, X.map_run]
  rfl

theorem map_blocks : (s.blocks L).map F = s.blocks (L.map F) := by
  rw [blocks, blocks, Blocks.map_add, Blocks.map_basic, map_perturbation]

theorem map_read (S : Sums R) (n i) :
    F.map (s.read L S n i) = s.read (L.map F) (fun d => (S d).image F) n i := by
  simp_rw [read, BinSum.image_lift, F.map_sum, F.map_comp, X.map_run]
  rfl

theorem map_spot (S : Sums R) (k n i) :
    F.map (s.spot L S k n i) = s.spot (L.map F) (fun d => (S d).image F) k n i := by
  simp_rw [spot, BinSum.image_desc, F.map_sum, F.map_comp, X.map_run]
  rfl

theorem Realizes.map {s : Script P} {W : Pair C ℤ} {L : Lines X W.R}
    (h : s.Realizes W L) : s.Realizes (W.map F) (L.map F) where
  fits := h.fits.map F
  blocks := by rw [Pair.map_blocks, h.blocks]; exact map_blocks ..

end Script
end Map


namespace Lines.Inter
variable {L : Lines X R} {M : Lines Y R'}
variable {f : X ⟶ Y} {g : ∀ n, R n ⟶ R' n}
variable (h : L.Inter M f g) (s : Script P)
include h

@[reassoc]
lemma active (n) : L.active n ≫ g n = g n ≫ M.active n := by
  simp_rw [Lines.active, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
    h.give, f.active_assoc, h.take_assoc]

lemma perturbation : P3.Paired.Inter (s.perturbation L) (s.perturbation M) g := by
  refine P3.Paired.Inter.of_get fun t n => ?_
  simp_rw [Script.perturbation_get, Preadditive.sum_comp, Preadditive.comp_sum,
    Category.assoc, h.give, f.run_assoc, h.take_assoc]

lemma blocks : P3.Paired.Inter (s.blocks L) (s.blocks M) g :=
  (Blocks.basic_inter g).add_blocks (h.perturbation s)

variable (S : Sums R) (S' : Sums R')

@[reassoc] lemma read (n i) :
    s.read L S n i ≫ (S n).map (S' n) (g (n-1)) (g n)
      = f.app _ ≫ s.read M S' n i := by
  simp_rw [Script.read, BinSum.lift_map, BinSum.comp_lift, Preadditive.sum_comp,
    Preadditive.comp_sum, Category.assoc, h.give, f.run_assoc]


@[reassoc] lemma spot (k n i) :
    s.spot L S k n i ≫ f.app _ =
      (S n).map (S' n) (g (n-1)) (g n) ≫ s.spot M S' k n i := by
  simp_rw [Script.spot, BinSum.map_desc, BinSum.desc_comp, Preadditive.sum_comp,
    Preadditive.comp_sum, Category.assoc, f.run, h.take_assoc]

end Lines.Inter

namespace Script.Realizes

/-- Lane morphism. -/
@[simps]
def hom {s : Script P} {W W' : Pair C ℤ}
    {L : Lines X W.R} {M : Lines Y W'.R}
    (r : s.Realizes W L) (r' : s.Realizes W' M)
    {f : X ⟶ Y} {g : ∀ n, W.R n ⟶ W'.R n} (h : L.Inter M f g) : W ⟶ W' where
  f := g
  comm := by rw [r.blocks, r'.blocks]; exact h.blocks s

end Script.Realizes

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
