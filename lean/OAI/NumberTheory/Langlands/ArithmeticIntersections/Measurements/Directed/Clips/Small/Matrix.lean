module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Cipher
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Matrix restriction and absorption on a small leg

Paper 1, `measurements:D:prices`(3).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}

namespace Small

abbrev Scalar (C : Ac.{0}) [Tensor C] := Mor (tUnit C) (tUnit C)

variable {x y : C}

def act (a : Scalar C) (f : Mor x y) : Mor x y :=
  (tLUnit x).inv ≫ₐ a ⊗ₐ f ≫ₐ (tLUnit y).hom

theorem act_runs {A B : Ports C} {f} (h : Runs A B f) (a : Scalar C) :
    Runs A B (act a f) :=
  (Runs.rewire (Rewire.lunit A).symm).seq
    (((Runs.forward (A := .one) (B := .one) (f := a) (fun i => nomatch i)).tensor h).seq
      (Runs.rewire (.lunit B)))

theorem act_zero (f : Mor x y) : act 0 f = 0 := by simp [act]

theorem undo (e : IsoA (tUnit C) (tUnit C)) (f : Mor x y) :
    act e.inv (act e.hom f) = f := by
  have pre (a : Scalar C) (g : Mor x y) :
      act a g = (tLUnit x).inv ≫ₐ a ▷ₐ x ≫ₐ (tLUnit x).hom ≫ₐ g := by
    rw [← tLUnit_nat, ← Mor.seq_assoc (a ▷ₐ x), wr_seq_wl]
    rfl
  rw [pre,pre,IsoA.hom_inv_seq, ← Mor.seq_assoc (e.inv ▷ₐ x), ← wr_seq]
  simp

variable {L I J : Type} [Finite L] [Finite I] [Finite J]
  {p : Price C H} {A B : Ports C} {F : Format (H × ℝ) L} {s : L → ℝ}
  {z : H × ℝ} {t : I → ℝ} {f : I × L → Mor A.obj B.obj}

def changeLeg (a : I × J → Scalar C) (f : I × L → Mor x y)
    (j : J × L) : Mor x y :=
  ∑ᶠ i, act (a (i,j.1)) (f (i,j.2))

/-- Matrix restriction on a single small leg. -/
theorem matrix (hp : p.Law good) (a : I × J → Scalar C)
    (u : J → ℝ) (hs : F.LocalSum s)
    (hf : Allowed good A B ((Format.single z).prod F) (fun i => t i.1 + s i.2) f) :
    Allowed good A B ((Format.single z).prod F)
      (fun j => u j.1 + s j.2) (changeLeg a f) ∧
    p.val A B ((Format.single z).prod F) (fun j => u j.1 + s j.2) (changeLeg a f) ≤
      (⨆ k, p.scalar (a k) + ↑(u k.2 - t k.1)) +
        p.val A B ((Format.single z).prod F) (fun i => t i.1 + s i.2) f := by
  have ht := (Format.LocalSum.single z u).prod hs
  refine ⟨⟨hf.source,hf.target,ht, fun _ => Runs.finsum fun _ =>
    act_runs (hf.runs _) _⟩, ?_⟩
  have ha : Allowed good .one .one (.single z) (fun k => u k.2 - t k.1) a :=
    ⟨.one,.one,.single .., fun _ => Runs.forward (fun i => nomatch i)⟩
  have A' := (Rewire.lunit A).symm
  have B' := Rewire.lunit B
  rw [← hp.single z (fun k => u k.2 - t k.1) a, ← hp.tensor ha hf,
    ← hp.rewire (ha.tensor hf) A' B']
  refine contract hp ((ha.tensor hf).rewire A' B') (.single z)
    (·.1.1) (·.2.1) (fun k => (k.1.2,k.2.2)) (fun i j => ((i,j.1),(i,j.2)))
    (fun _ _ => ⟨rfl,rfl,rfl⟩) (fun _ h => Prod.ext rfl (Prod.ext h rfl)) ?_ ht ?_
  · simp only [Format.prod_eqAt, Format.single_eqAt]
    exact fun _ _ _ h => ⟨fun e => congrArg Prod.fst (h.1 e), h.2.1,
      fun e => congrArg Prod.snd (h.1 e), h.2.2⟩
  · simp [← add_assoc]

theorem diagonal (hp : p.Law good) (hs : F.LocalSum s)
    (hf : Allowed good A B ((Format.single z).prod F) (fun i => t i.1 + s i.2) f)
    (u : I → ℝ) (a : I → Scalar C) (ha : ∀ i, p.scalar (a i) ≤ ↑(t i - u i)) :
    let g := fun i => act (a i.1) (f i)
    Allowed good A B ((Format.single z).prod F)
      (fun j => u j.1 + s j.2) g ∧
    p.val A B ((Format.single z).prod F) (fun j => u j.1 + s j.2) g ≤
      p.val A B ((Format.single z).prod F) (fun i => t i.1 + s i.2) f := by
  classical
  intro g
  let d (i : I × I) := if i.1 = i.2 then a i.1 else 0
  have eq : g = changeLeg d f := by
    funext i
    unfold changeLeg
    let := Fintype.ofFinite I
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single i.1]
    · simp [g,d]
    · intro j _ h
      simp [d,h,act_zero]
    · simp
  rw [eq]
  have m := matrix hp d u hs hf
  refine ⟨m.1,m.2.trans (add_le_of_nonpos_left (ciSup_le' ?_))⟩
  rintro ⟨i,j⟩
  dsimp [d]
  split
  · rename_i h
    subst j
    refine (add_le_add (ha i) le_rfl).trans ?_
    simp [← WithBot.coe_add]
  · have z0 : p.scalar 0 = ⊥ :=
      hp.zero (F := (Format.triv (α := Unit))) .one .one (.const 0)
    simp [z0]

/-- Absorb the small scores on this leg into entries, given invertible
scalars of exact sizes. -/
theorem absorb (hp : p.Law good) (hs : F.LocalSum s)
    (hf : Allowed good A B ((Format.single z).prod F) (fun i => t i.1 + s i.2) f)
    (e : I → IsoA (tUnit C) (tUnit C))
    (ha : ∀ i, p.scalar (e i).hom = ↑(t i))
    (hb : ∀ i, p.scalar (e i).inv = ↑(-t i)) :
    let g := fun i => act (e i.1).hom (f i)
    Allowed good A B ((Format.single z).prod F) (fun j => s j.2) g ∧
    p.val A B ((Format.single z).prod F) (fun j => s j.2) g =
      p.val A B ((Format.single z).prod F) (fun i => t i.1 + s i.2) f := by
  intro g
  have m := diagonal hp hs hf 0 (fun i => (e i).hom) (by simp [ha])
  have n := diagonal hp hs m.1 t (fun i => (e i).inv) (by simp [hb])
  simp only [Pi.zero_apply,zero_add,undo] at m n
  exact ⟨m.1,m.2.antisymm n.2⟩

end Small

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips
