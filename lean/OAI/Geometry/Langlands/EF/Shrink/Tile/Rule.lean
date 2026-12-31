module

public import OAI.Geometry.Langlands.EF.Shrink.Tile
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tile substitution rules

A rule expresses the demand wire tensor as a sum over records,
each contributing dyadically scaled supply wiring on local ternary tables.
Also tracks an integrality condition when grouping by positive shift.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Tile

open scoped Classical

abbrev BitStr (n : ℕ) := Fin n → Bool

variable {E V : Type}

abbrev Payload (x : E → ℕ) := ∀ e, BitStr (x e)
abbrev Tips (x : E → ℕ) := ∀ e, Bool → BitStr (x e)

abbrev End (pt : E → Bool → V) (v : V) :=
  {eb : E × Bool // pt eb.1 eb.2 = v}

abbrev Socket (pt : E → Bool → V) (x : E → ℕ) (v : V) :=
  ∀ eb : End pt v, BitStr (x eb.val.1)

def delta {x : E → ℕ} (a : Tips x) : ℤ :=
  if ∀ e, a e false = a e true then 1 else 0

variable (t : Tile)

/-- Local tables and resource labels at a record. -/
structure Stamp (x : t.Dem → ℕ) where
  p : ℕ
  n : ℕ
  y : t.Sup → ℕ
  table : ∀ v, Socket t.dport x v → Socket t.sport y v → ℤ
  ternary : ∀ v a b, |table v a b| ≤ 1

/-- Tile rule, with records labelled from zero. Laws in `OK`. -/
structure Rule where
  records : (t.Dem → ℕ) → ℕ
  stamp : ∀ x, Fin (records x) → t.Stamp x

variable {t}

/-- Contract the supply wires at a record. -/
def Stamp.value {x : t.Dem → ℕ} (s : t.Stamp x) (a : Tips x) : ℤ :=
  ∑ b : Payload s.y, ∏ v : t.Node,
    s.table v (fun e => a e.val.1 e.val.2) (fun e => b e.val.1)

namespace Rule

/-- Validity and size of a rule. `C` controls width growth factor.
`B` may absorb fixed costs and control polynomial degree etc. -/
structure OK (r : t.Rule) (C B : ℕ) : Prop where
  card (x) : r.records x ≤ ((∑ d, x d) + 2) ^ B
  shift (x) (i) : (r.stamp x i).p + (r.stamp x i).n ≤ B * ((∑ d, x d) + 1)
  width (x) (i) : (∑ e, (r.stamp x i).y e) ≤ C * (∑ d, x d) + B
  exactSum (x) (a : Tips x) :
    (delta a : ℚ) = ∑ i, (2:ℚ) ^ ((r.stamp x i).p - ((r.stamp x i).n : ℤ)) *
      ((r.stamp x i).value a : ℚ)
  integral (x) (a : Tips x) (P : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ∑ i,
      if (r.stamp x i).p = P then
        (2:ℚ) ^ (-((r.stamp x i).n : ℤ)) * ((r.stamp x i).value a : ℚ)
      else 0

theorem OK.mono {r : t.Rule} {C B C' B' : ℕ} (h : r.OK C B)
    (hc : C ≤ C') (hb : B ≤ B') : r.OK C' B' where
  card x := (h.card x).trans (Nat.pow_le_pow_right (by omega) hb)
  shift x i := (h.shift x i).trans (Nat.mul_le_mul_right _ hb)
  width x i := (h.width x i).trans (Nat.add_le_add (Nat.mul_le_mul_right _ hc) hb)
  exactSum := h.exactSum
  integral := h.integral

theorem OK.records_pos {r : t.Rule} {C B : ℕ} (h : r.OK C B)
    (x : t.Dem → ℕ) : 0 < r.records x := by
  by_contra! hle
  have : IsEmpty (Fin (r.records x)) := ⟨fun i => by have := i.isLt; omega⟩
  have hd := h.exactSum x (fun _ _ _ => false)
  simp [delta] at hd

/-! ### Exact rule for a bundle -/

private theorem bundling (e : t.Sup) (u : ∀ e', e' = e)
    (par : ∀ d b, t.dport d b = t.sport e b) (x : t.Dem → ℕ) :
    ∃ s : t.Stamp x, s.p = 0 ∧ s.n = 0 ∧ (∀ e, s.y e = ∑ d, x d) ∧
      ∀ a, s.value a = delta a := by
  let y : t.Sup → ℕ := fun _ => ∑ d, x d
  let code : BitStr (y e) ≃ Payload x :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_pi]
      simp [BitStr, y, Finset.prod_pow_eq_pow_sum])
  let fits (v : t.Node) (a : Socket t.dport x v) (c : Socket t.sport y v) :=
    ∀ b (h : t.sport e b = v), ∀ d : t.Dem,
      a ⟨(d,b), (par _ _).trans h⟩ = code (c ⟨(e,b),h⟩) d
  let s : t.Stamp x :=
    { p := 0
      n := 0
      y := y
      table := fun v a c => if fits v a c then 1 else 0
      ternary := by intros; split <;> decide }
  refine ⟨s, rfl, rfl, fun _ => rfl, fun a => ?_⟩
  let expected : Payload y := fun _ => code.symm (fun d => a d false)
  let gate (c : Payload y) (v : t.Node) :=
    s.table v (fun p => a p.val.1 p.val.2) (fun p => c p.val.1)
  have ok (c : Payload y) (hc : ∏ v, gate c v ≠ 0) :
      c = expected ∧ ∀ d, a d false = a d true := by
    have val (b) (d) : a d b = code (c e) d := by
      have h := (Finset.prod_ne_zero_iff.mp hc) (t.sport e b) (Finset.mem_univ _)
      unfold gate at h
      simp only [s] at h
      split at h
      · rename_i hv
        exact hv b rfl d
      · contradiction
    refine ⟨funext fun i => ?_, fun d => (val false d).trans (val true d).symm⟩
    obtain rfl := u i
    exact code.eq_symm_apply.mpr (funext (val false)).symm
  change ∑ c : Payload y, ∏ v, gate c v = _
  rw [Finset.sum_eq_single_of_mem expected (Finset.mem_univ _) (fun c _ hc =>
    Classical.byContradiction fun h => hc (ok _ h).1)]
  unfold delta
  split
  · rename_i hv
    refine Finset.prod_eq_one fun v _ => ite_eq_left (fun b _ d => ?_)
    change a d b = code (code.symm _) d
    rw [Equiv.apply_symm_apply]
    cases b
    · rfl
    · exact (hv d).symm
  · rename_i hv
    exact Classical.byContradiction fun h => hv (ok _ h).2

theorem bundle (e : t.Sup) (u : ∀ e', e' = e)
    (par : ∀ d b, t.dport d b = t.sport e b) :
    ∃ r : t.Rule, r.OK 1 0 ∧ ∀ x i e', (r.stamp x i).y e' = ∑ d, x d := by
  choose s hp hn hy hv using bundling e u par
  let r : t.Rule := ⟨fun _ => 1, fun x _ => s x⟩
  refine ⟨r, ?_, fun x _ => hy x⟩
  have : Unique t.Sup := ⟨⟨e⟩, u⟩
  constructor
  · intro x
    simp [r]
  · intro x i
    simp [r, hp, hn]
  · intro x i
    simp [r, hy]
  · intro x a
    simp [r, hv, hp, hn]
  · intro x a P
    refine ⟨if 0 = P then delta a else 0, ?_⟩
    simp [r, hv, hp, hn, apply_ite ((↑) : ℤ → ℚ)]

end Rule

end OAI.Geometry.Langlands.EF.Shrink.Tile
