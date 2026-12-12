module

public import OAI.NumberTheory.EffectiveVojta.Transfer.IndependentPerturbations

/-!
# Expanding menus with auxiliary coordinates

An expansion uses auxiliaries, modifying old coordinates and introducing new
ones by monomial scalings. Provided the expanded coordinates have room to be
independent (certified by derivations), it gives a new menu and preserves the
logarithmic Jacobians.

For arbitrary proposed auxiliary values, we will achieve the independence
condition by perturbing each of them slightly (multiplicatively by small-height
integers, with height as small a fraction of the scale as desired). See
`Expansion.exists_menu`.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]

open IntermediateField

def Menu.ground (P : Menu h I A) :=
  adjoin (small h) (Set.range (P.y P.base))

/-- An expansion with auxiliary index set `J`, extra options parametrized by `B`.
Auxiliary coordinate `j` of each new chart will be chosen from a common tuple,
times a chart-dependent factor `w` from the ground field.
Old coordinate `i` changes by `n`-th power of the auxiliary coordinate
indexed by `key`. -/
structure Expansion (P : Menu h I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → M.Q
  w_ne (p j) : w p j ≠ 0
  w_mem (p j) : w p j ∈ P.ground
  w_mod (p j) : w p j ∈ M.modestField .rat h

namespace Expansion

variable {P : Menu h I A} {J B : Type} (e : Expansion P J B)

def z (t : J → M.Q) (p : A × B) (j : J) : M.Q := e.w p j * t j

def coords (t : J → M.Q) (p : A × B) : I ⊕ J → M.Q :=
  Sum.elim (fun i => P.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)

variable {t : J → M.Q}

theorem z_ne (ht : ∀ j, t j ≠ 0) (p j) : e.z t p j ≠ 0 :=
  mul_ne_zero (e.w_ne p j) (ht j)

theorem coords_ne (ht : ∀ j, t j ≠ 0) (p k) : e.coords t p k ≠ 0 := by
  cases k with
  | inl i => exact mul_ne_zero (P.y_ne _ _) (zpow_ne_zero _ (e.z_ne ht p _))
  | inr j => exact e.z_ne ht p j

private theorem coords_mod (ht : ∀ j, t j ∈ M.modestField .rat h) (p k) :
    e.coords t p k ∈ M.modestField .rat h := by
  have hz (j) : e.z t p j ∈ M.modestField .rat h := mul_mem (e.w_mod p j) (ht j)
  cases k with
  | inl i => exact mul_mem (P.modest _ _) (zpow_mem (hz _) _)
  | inr j => exact hz j

private theorem generates (ht : ∀ j, t j ≠ 0) (b : B) (p k) :
    e.coords t p k ∈ adjoin (small h) (Set.range (e.coords t (P.base, b))) := by
  let a := (P.base, b)
  let F := adjoin (small h) (Set.range (e.coords t a))
  have mem k' : e.coords t a k' ∈ F := subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : e.z t a j ∈ F := mem (.inr j)
  have hF : P.ground ≤ F := by
    rw [Menu.ground, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords, Sum.elim_inl, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at hm
    exact hm
  have ht' j : t j ∈ F := by
    have hm := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, mul_div_cancel_left₀ _ (e.w_ne a j)] at hm
    exact hm
  have hz' j : e.z t p j ∈ F := F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inl i => exact F.mul_mem (hF (P.generates _ _)) (zpow_mem (hz' _) _)
  | inr j => exact hz' j

theorem z_mul (r u : J → M.Q) (p j) : e.z (r * u) p j = e.z r p j * u j :=
  (mul_assoc ..).symm

theorem exists_menu [Finishing M] [Fintype J] [DecidableEq J]
    [Nonempty B] [Finite B] [Finite A]
    {r : J → M.Q} (hr : ∀ j, r j ≠ 0) (hm : ∀ j, r j ∈ M.modestField .rat h)
    {N : ℕ} (hN : 0 < N) :
    ∃ (u : J → M.Q) (P' : Menu h (I ⊕ J) (A × B)), (∀ j, Noise H N (u j)) ∧
      P'.y = e.coords (r * u) ∧ ∀ p, P'.j p = P.j p.1 := by
  obtain ⟨w, hw, hi⟩ := noise h hN
  let S := Set.range (Function.uncurry P.y) ∪ Set.range (Function.uncurry (e.z r))
  have hs : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨f, E, h0, hid⟩ := select J hi hs
  let u := w ∘ f
  have ht (j) : (r * u) j ≠ 0 := mul_ne_zero (hr j) (hw (f j)).1
  refine ⟨u, {
    D := Sum.elim P.D E
    y := e.coords (r * u)
    j := fun p => P.j p.1
    base := (P.base, Classical.ofNonempty)
    jacobian := ?_
    j_ne := fun _ => P.j_ne _
    generates := e.generates ht _
    modest := e.coords_mod (fun j => mul_mem (hm j) ((hw _).modest h hN))
  }, fun _ => hw _, rfl, fun _ => rfl⟩
  intro p
  rw [← P.jacobian]
  refine jac_expand _ (P.y_ne _) (e.z_ne ht p) ?_ ?_ _ _
  · intro j i; exact h0 j _ (.inl ⟨(p.1, i), rfl⟩)
  · intro j l
    rw [z_mul, ld_mul _ (e.z_ne hr p l) (show u l ≠ 0 from (hw _).1),
      h0 j (e.z r p l) (.inr ⟨(p, l), rfl⟩), zero_add]
    exact hid j l

end Expansion

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
