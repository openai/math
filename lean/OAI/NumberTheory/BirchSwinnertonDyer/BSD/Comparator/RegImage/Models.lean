module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Theory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmoothTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene

/-!
Reading cubical cochains. The singular models, shared over all diagrams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
namespace RdAux
open BSD.Plate BSDSpec.RegImage

open Sing Sing.Shape
section
open scoped Classical

variable {X Y : Type} (S : Shape X) {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- Evaluate, returning zero on invalid cubes. -/
def look (n : ℕ) : S.raw M →+ ((Sing.Box n → X) → M) where
  toFun x c := if h : S.good c then x (Shape.Cube.gen ⟨c,h⟩) else 0
  map_zero' := by funext c; simp
  map_add' _ _ := by funext c; simp; split <;> simp

lemma look_good {n} (x : S.raw M) (c : S.Cube n) :
    look S n x c = x c.gen := _root_.dite_eq_left c.good

lemma look_normalized {n} (x : S.raw M) {c : Sing.Box n → X}
    (h : S.good c) (hc : Reader.Degenerate c) : look S n x c = 0 :=
  (look_good S x ⟨c,h⟩).trans (by rw [Shape.Cube.gen_zero (⟨c,h⟩ : S.Cube _) hc, map_zero])

lemma look_coeff (f : M →+ N) {n} (x : S.raw M) (c : Sing.Box n → X) :
    look S n (S.rCoeff f x) c = f (look S n x c) := by
  dsimp [look]
  split
  · rfl
  · rw [map_zero]

lemma look_cnst (m : M) {c : Sing.Box 0 → X} (h : S.good c) :
    look S 0 (S.rCnst M m) c = m :=
  (look_good S (S.rCnst M m) ⟨c,h⟩).trans (by simp [aug_gen])

lemma look_natural {T : Shape Y} {f : X → Y} (hf : S.Map T f)
    (y : T.raw M) {n} {c : Box n → X} (h : S.good c) :
    look S n (rPull hf M y) c = look T n y (f ∘ c) := by
  refine (look_good S _ ⟨c,h⟩).trans ?_
  rw [rPull_apply, mapCh_gen]
  exact (look_good T y _).symm

lemma look_bijective {n} (φ : (Box n → X) → M)
    (hp : ∀ c, S.good c → Reader.Degenerate c → φ c = 0) :
    ∃! x : S.raw M, (S.raw M).Deg n x ∧ ∀ c, S.good c → look S n x c = φ c := by
  let u (k) : S.Cube k → M :=
    if e : n = k then e ▸ (fun c : S.Cube n => φ c) else fun _ => 0
  have hu : u n = (fun c : S.Cube n => φ c) := _root_.dite_eq_left rfl
  let x := DG.dual.cut (n : ℤ) (chainLift u)
  have dx : (S.raw M).Deg n x := DG.dual.cut_deg ..
  have hx (c : S.Cube n) : x c.gen = φ c := by
    unfold x
    rw [DG.dual.cut_apply, c.deg_gen.eq, chainLift_gen, hu]
    rw [hu]
    exact hp _ c.good
  refine ⟨x, ⟨dx, fun c h => (look_good S _ ⟨c,h⟩).trans (hx _)⟩, ?_⟩
  rintro y ⟨dy, hy⟩
  apply raw_ext
  intro k c
  by_cases e : k = n
  · subst k
    rw [hx, ← look_good, hy _ c.good]
  · rw [dy.dual_zero c.deg_gen, dx.dual_zero c.deg_gen] <;> omega

private lemma tw_nat (n : ℕ) (x : M) : tw (n : ℤ) x = (-1:ℤ)^n • x := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, one_smul]
    simp [tw,h]
  · rw [h.neg_one_pow, neg_one_smul]
    simp [tw, Nat.not_even_iff_odd.mpr h]

lemma look_faces {n} (x : S.raw M) {c : Box (n+1) → X} (h : S.good c) :
    look S (n+1) ((S.raw M).d x) c =
      ∑ i : Fin (n+1), (-1:ℤ)^i.val •
        (look S n x (c ∘ Reader.face i 1) - look S n x (c ∘ Reader.face i 0)) := by
  let b : S.Cube _ := ⟨c,h⟩
  refine (look_good S _ b).trans ?_
  change x (S.ch.d b.gen) = _
  rw [b.d_gen, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_tw, tw_nat, map_sub, ← look_good, ← look_good]
  rfl

lemma look_part {n} (x : S.raw M) {c : Box n → X} (h : S.good c) :
    look S n ((S.raw M).part n x) c = look S n x c := by
  let b : S.Cube _ := ⟨c,h⟩
  rw [look_good _ _ b, look_good _ _ b]
  exact congrArg x b.deg_gen.eq

end

namespace Sm
open CategoryTheory
variable {R : Type} [CommRing R]

/-- Complex points as smooth space. -/
abbrev lens (r : R →+* ℂ) := QP.toSceneBase r ⋙ SceneCat.forget

abbrev shape (r : R →+* ℂ) (X : QP R) :=
  smShape ((lens r).obj X).stage


lemma plots (j : Ω →+* ℂ) (X : QP Ω) (n : ℕ) (c : Box n → X.space.pt j) :
    (spaceQP X).SmoothCube j c ↔ (shape j X).good c :=
  smoothCube_iff X.space j c

abbrev co (j : Ω →+* ℂ) (M : Type) [AddCommGroup M] :=
  (SmRawTh M).pre (lens j)

lemma positive (j : Ω →+* ℂ) (M : Type) [AddCommGroup M] : Pos (co j M) :=
  fun _ => Shape.raw_GE ..

@[instance_reducible]
def singular (j : Ω →+* ℂ) (M : Type) [AddCommGroup M] : Reader.Singular j M where
  T := theory (positive j M)
  eval X := look (shape j (venue X))
  part X _ _ _ hs := look_part _ _ ((plots _ (venue X) _ _).mp hs)
  normalized X _ _ _ hs := look_normalized _ _ ((plots _ (venue X) _ _).mp hs)
  bijective X b φ hs := by
    obtain ⟨x,⟨dx,hx⟩,u⟩ := look_bijective (shape j (venue X)) φ
      (fun c hc => hs c ((plots _ _ _ _).mpr hc))
    refine ⟨x, ⟨dx,fun c hc => hx c ((plots _ _ _ _).mp hc)⟩, ?_⟩
    rintro y ⟨dy,hy⟩
    exact u y ⟨dy,fun c hc => hy c ((plots _ _ _ _).mpr hc)⟩
  natural X Y f y _ c hs :=
    look_natural _ (sm_map ((lens j).map (wrapHom f)).smooth) y
      ((plots _ (venue X) _ _).mp hs)
  faces X _ x c hs := look_faces _ x ((plots _ (venue X) _ _).mp hs)


end Sm
end RdAux

open BSDSpec.RegImage BSD.Plate

/-- Models, shared. -/
@[instance_reducible]
def models : Reader.Models where
  singular := RdAux.Sm.singular
  point := onSite (QP.trivial _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
