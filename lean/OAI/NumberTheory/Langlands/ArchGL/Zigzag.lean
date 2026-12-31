module

public import OAI.NumberTheory.Langlands.ArchGL.Arrows
public import OAI.NumberTheory.Langlands.ArchIndTower
public import OAI.NumberTheory.Langlands.ArchIndCell
public import OAI.NumberTheory.Langlands.LocalChar.ZigzagDefs
import OAI.NumberTheory.Langlands.ArchGL.Two.Criterion
import OAI.NumberTheory.Langlands.ArchGL.Two.BGG
import OAI.NumberTheory.Langlands.ArchGL.Two.Swap

/-!
# Zigzag invariance of Bessel functions

For both a swap and a crossing, there are Whittaker-surviving arrows
in some direction for the principal series, and also in the reverse
direction for the Hermitian duals. By transport in each direction
we get equality of the sets of Bessel functions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

public abbrev pbessel (ψ : AddCharacter K) (x : Fin n → LocalChar K) :=
  bessel ψ (principal x) (principal (hd ∘ x))

variable [ArrowTools] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
include hψ

set_option backward.isDefEq.respectTransparency.types false in
private lemma lift [HasArchTower] (x y : Fin n → LocalChar K)
    (i j : Fin n) (h : i.val + 1 = j.val)
    (ho : ∀ l, l ≠ i → l ≠ j → x l = y l)
    (ha : Arrow ψ (principal ![x i,x j]) (principal ![y i,y j])) :
    Arrow ψ (principal x) (principal y) := by
  let s : Blocks n (Fin 3) :=
    ⟨![i.val, 2, n - (i.val + 2)], by simp [Fin.sum_univ_succ]; omega⟩
  have off : s.offset 1 = i.val := by simp [Blocks.offset, s]
  have e0 : s.coord 1 (0 : Fin 2) = i := Fin.ext (by rw [Blocks.val_coord, off]; rfl)
  have e1 : s.coord 1 (1 : Fin 2) = j := Fin.ext (by rw [Blocks.val_coord, off]; exact h)
  have iso : (principal x).IsIso (s.parInd fun k => principal (x ∘ s.coord k)) := by
    obtain ⟨e, he, -⟩ := (s.towerProps K).principal_stages x
    exact ⟨e, he⟩
  refine (Arrow.of_iso iso).trans (ArrowTools.parInd hψ s _ y fun k => ?_)
  by_cases hk : k = 1
  · subst k
    have he (z : Fin n → LocalChar K) : z ∘ s.coord 1 = ![z i,z j] := by
      change (fun k : Fin 2 => z (s.coord 1 k)) = _
      funext k
      fin_cases k
      · exact congrArg z e0
      exact congrArg z e1
    rw [he, he]
    exact ha
  · have e : x ∘ s.coord k = y ∘ s.coord k := by
      funext m
      exact ho _ ((s.coord_ne_of_ne hk m _).trans_eq e0) ((s.coord_ne_of_ne hk m _).trans_eq e1)
    rw [e]
    exact Arrow.refl _

variable [PrincipalWh] [HasArchDual] [HasArchTower] [HasArchCell]
    (hs : Function.Surjective ψ.scale)
include hs

private lemma link
    (x y : Fin n → LocalChar K) (i j : Fin n) (h : i.val + 1 = j.val)
    (ho : ∀ l, l ≠ i → l ≠ j → x l = y l)
    (T : (principal ![x i,x j]).Smooth →L[ℂ] (principal ![y i,y j]).Smooth)
    (hT : Equivariant T) (ha : Two.Active T) :
    pbessel ψ x = pbessel ψ y := by
  have arr := lift hψ x y i j h ho ⟨T,hT,ha.whExact hT hs⟩
  obtain ⟨p,hp⟩ := paired_principal ![x i,x j]
  obtain ⟨q,hq⟩ := paired_principal ![y i,y j]
  obtain ⟨S,hS,hpair⟩ := ArrowTools.transpose hp hq hT
  have ah : Two.Active S :=
    ha.transpose (ArrowTools.dense _) hq p S hS hpair
  have arr' : Arrow ψ (principal (hd ∘ y)) (principal (hd ∘ x)) := by
    refine lift hψ _ _ i j h (fun l h1 h2 => congrArg hd (ho l h1 h2).symm) ?_
    have e (z : Fin n → LocalChar K) : ![(hd ∘ z) i, (hd ∘ z) j] = hd ∘ ![z i,z j] := by
      funext k; fin_cases k <;> rfl
    rw [e, e]
    exact ⟨S,hS,ah.whExact hS hs⟩
  obtain ⟨_,hx⟩ := paired_principal x
  obtain ⟨_,hy⟩ := paired_principal y
  exact (arr.bessel hψ (PrincipalWh.unique _) (PrincipalWh.ne_bot _ hψ) hy).antisymm
    (arr'.bessel_dual hψ (PrincipalWh.unique _) (PrincipalWh.ne_bot _ hψ) hx)

private lemma swap_link (x : Fin n → LocalChar K) (i j : Fin n)
    (h : i.val + 1 = j.val) (he : (x j).exponent ≤ (x i).exponent) :
    pbessel ψ x = pbessel ψ (x ∘ Equiv.swap i j) := by
  have hl := link hψ hs x (x ∘ Equiv.swap i j) i j h (by
    intros; simp [Equiv.swap_apply_of_ne_of_ne, *])
  rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hl
  obtain ⟨T,hT,hne⟩ := Two.swap_map ![x i,x j] ψ hψ hs he
  refine hl T hT (Two.active_of_neg hne ?_)
  refine mul_neg_of_pos_of_neg (by exact_mod_cast absDegree_pos K) ?_
  change (x j).exponent - (x i).exponent - 1 < 0
  linarith

public lemma zigzag {x y : Fin n → LocalChar K} (h : LocalChar.Zigzag x y) :
    pbessel ψ x = pbessel ψ y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | swap x i j h =>
    rcases le_total (x j).exponent (x i).exponent with h'|h'
    · exact swap_link hψ hs x i j h h'
    · have hl := swap_link hψ hs (x ∘ Equiv.swap i j) i j h (by simpa)
      simpa [Function.comp_def] using hl.symm
  | cross x y i j h k hk hi hj ho =>
    obtain ⟨T,hT,v,hv⟩ := Two.cross_map ![x i,x j] ![y i,y j] k hk hi hj
    exact link hψ hs x y i j h (fun l h1 h2 => (ho l h1 h2).symm)
      T hT (Two.active_of_grid v hv)

end OAI.NumberTheory.Langlands.ArchGL
