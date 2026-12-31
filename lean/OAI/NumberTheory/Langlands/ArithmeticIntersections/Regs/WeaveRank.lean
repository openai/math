module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankHom
import OAI.CategoryTheory.Langlands.ArrowRank

/-!
# Independence and ranks with a fixed bundle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs

open CategoryTheory.Langlands
open scoped Ac
open GaloisReciprocity

variable {R : Arith} (r : Regs finiteKit.groupoid R) (X : R.Bundle) {A B C : Alphabet}

private theorem mulrk {Y Z : R.G} (u : Sb Y) (v : Sb Z) :
    rk (u.tensor v) = rk u * rk v := by
  have := rk_tensor_map u.incl v.incl
  simp only [Length.rk, Sb.range_incl] at this
  exact this

private theorem rk_iso {Y Z : R.G} (e : IsoA Y Z) (u : Sb Y) :
    rk (e.hom.push u) = rk u :=
  (len R.G).sb_push_monic e.hom_monic u

private theorem rk_whisker {Y Z : R.G} (X : R.G) (e : IsoA Y Z) (u) :
    rk ((X ◁ₐ e.hom).push u) = rk u :=
  rk_iso ((IsoA.refl X).tensor e) u

@[simp] theorem rk_tile_top (A : Alphabet) : rk (⊤ : (r.tile A).Cut) = 1 :=
  (Sb.rk_top _).trans (r.rank_tile A)

@[simp] theorem rk_pass (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) : rk (r.pass p x) = rk x := by
  obtain ⟨D, f, rfl⟩ := p.exists_gate
  rw [pass_trans, pass_left, pass_gate]
  rw (transparency := .instances) [rk_iso, rk_iso, mulrk,
    r.rk_tile_top D, mul_one]

@[simp] theorem rk_weave (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) : rk (r.weave X p x) = rk x := by
  obtain ⟨D, f, rfl⟩ := p.exists_gate
  rw [weave_trans, weave_left, weave_gate]
  rw (transparency := .instances) [rk_whisker, rk_whisker, rk_iso,
    mulrk, r.rk_tile_top D, mul_one]

private theorem rk_inf_iso {Y Z : R.G} (e : IsoA Y Z) (u v : Sb Y) :
    rk (e.hom.push u ⊓ e.hom.push v) = rk (u ⊓ v) := by
  rw [← e.hom_monic.push_inf, rk_iso]

private theorem rk_inf_whisker {Y Z : R.G} (X : R.G) (e : IsoA Y Z) (u v) :
    rk ((X ◁ₐ e.hom).push u ⊓ (X ◁ₐ e.hom).push v) = rk (u ⊓ v) :=
  rk_inf_iso ((IsoA.refl X).tensor e) u v

private theorem rk_inf_tensor {Y Z : R.G} (u : Sb Y) (v : Sb Z) :
    rk (u.tensor ⊤ ⊓ Sb.tensor ⊤ v) = rk u * rk v := by
  rw [Sb.tensor_top, Sb.top_tensor, ← Sb.tensor_eq_inf]
  exact mulrk u v

theorem rk_pass_indep {p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A C} {q : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port B C} (h : p.Apart q) (x y) :
    rk (r.pass p x ⊓ r.pass q y) = rk x * rk y := by
  rw [← congrArg₂ (fun p q => r.pass p x ⊓ r.pass q y) h.left_pair h.right_pair]
  rw [pass_trans, pass_trans, ← pass_inf, rk_pass, pass_left, pass_right]
  rw (transparency := .instances) [rk_inf_iso, rk_inf_tensor]

theorem rk_weave_indep {p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A C} {q : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port B C} (h : p.Apart q) (x y) :
    rk (r.weave X p x ⊓ Sb.tensor ⊤ (r.pass q y)) = rk x * rk y := by
  rw [← congrArg₂ (fun p q => r.weave X p x ⊓ Sb.tensor ⊤ (r.pass q y)) h.left_pair h.right_pair]
  rw [weave_trans, pass_trans]
  rw (transparency := .instances) [← weave_tensor, ← weave_inf]
  rw [rk_weave, weave_left, pass_right]
  rw (transparency := .instances) [← Mor.aid_push (⊤ : Sb X.gen),
    ← Sb.push_tensor, rk_inf_whisker, ← Sb.assoc_push_tensor, rk_inf_iso,
    Sb.top_tensor_top, rk_inf_tensor]

/-- Port action as a rank homomorphism. -/
def passHom (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : RankHom (r.tile A).Cut (r.tile B).Cut where
  toFun := r.pass p
  map_top' := r.pass_top p
  map_bot' := r.pass_bot p
  map_sup' := r.pass_sup p
  map_inf' := r.pass_inf p
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by rw [one_mul]; exact r.rk_pass p x

@[simp] theorem passHom_scale (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : (r.passHom p).scale = 1 := rfl

@[simp] theorem passHom_apply (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) :
    r.passHom p x = r.pass p x := rfl

/-- Port action on the right factor as a rank homomorphism. -/
def weaveHom (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) :
    RankHom (X.tensor (r.tile A)).Cut (X.tensor (r.tile B)).Cut where
  toFun := r.weave X p
  map_top' := r.weave_top X p
  map_bot' := r.weave_bot X p
  map_sup' := r.weave_sup X p
  map_inf' := r.weave_inf X p
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by rw [one_mul]; exact r.rk_weave X p x

@[simp] theorem weaveHom_scale (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : (r.weaveHom X p).scale = 1 := rfl

@[simp] theorem weaveHom_apply (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) :
    r.weaveHom X p x = r.weave X p x := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
