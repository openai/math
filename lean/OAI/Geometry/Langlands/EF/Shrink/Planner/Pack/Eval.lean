module

public import OAI.Geometry.Langlands.EF.Shrink.Planner.Pack
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Correctness of page packaging

Pure mathematics.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Planner.Pack

open Page Filter
open scoped Classical

variable {s : Scale} {p : ℕ} {u : Root s p} (A : Pack u)

public lemma card_row : Fintype.card (Row s) = s.P := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Scale.P_eq]

/- Push a message assignment to a full page assignment (unused edges get
zero width). The edge length cap on unused edges forces this form. -/

abbrev Assign (s : Scale) := Edge s → Row s → RString s

def length (x : Assign s) (e : Edge s) := ∑ r, (x e r).1.val

lemma length_le (x : Assign s) (e) : length x e ≤ s.P * s.b^80 := by
  calc
    _ ≤ ∑ _ : Row s, s.b^80 := Finset.sum_le_sum (fun r _ => Nat.lt_succ_iff.mp (x e r).1.isLt)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_row, smul_eq_mul]

def nil (s : Scale) : RString s := ⟨0, fun _ => false⟩

def pushMsg (m : Messages s u.S) : Assign s :=
  Function.extend A.edge (fun x r => m ((x.1, r), x.2)) (fun _ _ => nil s)

def pullMsg (x : Assign s) : Messages s u.S :=
  fun v => x (A.edge (v.1.1, v.2)) v.1.2

lemma push_edge (m) (v i r) : A.pushMsg m (A.edge (v, i)) r = m ((v, r), i) := by
  rw [pushMsg, A.injective.extend_apply]

lemma pull_push (m) : A.pullMsg (A.pushMsg m) = m :=
  funext (fun _ => push_edge ..)

lemma length_off (m e) (h : e ∉ Set.range A.edge) : length (A.pushMsg m) e = 0 := by
  rw [length, pushMsg, Function.extend_apply' _ _ _ h]
  simp [nil]

lemma push_pull (x) (h : ∀ e, length x e ≤ A.limit e) :
    A.pushMsg (A.pullMsg x) = x := by
  funext e r
  by_cases mem : e ∈ Set.range A.edge
  · obtain ⟨⟨v, i⟩, rfl⟩ := mem
    rw [push_edge]; rfl
  rw [pushMsg, Function.extend_apply' _ _ _ mem]
  have le : (x e r).1.val ≤ length x e :=
    Finset.single_le_sum (f := fun r => (x e r).1.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have ze : (x e r).1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero
    ((le.trans (h e)).trans (by simp [limit, mem])))
  generalize x e r = w at *
  rcases w with ⟨i, f⟩
  change i = 0 at ze
  subst i
  unfold nil
  exact congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)

lemma total_length (m) : ∑ e, length (A.pushMsg m) e = weight m := by
  have h := Fintype.sum_of_injective A.edge A.injective
    (fun x => ∑ r, (m ((x.1, r), x.2)).1.val) _ (A.length_off m)
    (by rintro ⟨v, i⟩; simp [length, push_edge])
  rw [← h, weight]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/- Reindex a sum over (control choice, messages) into a sum over
(exponent, descriptor, control choice, page assignment). -/

abbrev Full (u : Root s p) := s.Cost × Desc s × u.D × Assign s

variable (j₀ : s.Cost)

def tagFull (d : u.D) (x : Assign s) : Desc s :=
  (A.header j₀ d, fun e => .ofNat _ (length x e))

lemma len_tag (d x e) : (A.tagFull j₀ d x).len e = length x e :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt ((length_le ..).trans_lt A.len))

def inject (v : u.Index) : Full u :=
  let x := A.pushMsg v.2
  (u.j j₀ v.1, A.tagFull j₀ v.1 x, v.1, x)

def proj (v : Full u) : u.Index := (v.2.2.1, A.pullMsg v.2.2.2)

lemma leftInverse : Function.LeftInverse A.proj (A.inject j₀) :=
  fun v => Prod.ext rfl (A.pull_push v.2)

def test (v : Full u) : Prop :=
  A.allow j₀ v.2.2.1 v.1 v.2.1 ∧ v.2.1.matchLens v.2.2.2

lemma match_iff (g : Desc s) (x : Assign s) : g.matchLens x ↔ ∀ e, length x e = g.len e := by
  simp only [Desc.matchLens, finsum_eq_sum_of_fintype, length]

lemma inject_test (d m) :
    A.test j₀ (A.inject j₀ (d, m)) ↔ u.ok j₀ d ∧ weight m ≤ u.cap := by
  have hl e : length (A.pushMsg m) e ≤ A.limit e := by
    unfold limit
    split
    · exact length_le ..
    next h => exact (A.length_off _ _ h).le
  simp only [test, inject, allow, match_iff, len_tag, total_length, hl]
  simp [tagFull]

lemma image (v : Full u) (h : A.test j₀ v) :
    v ∈ Set.range (A.inject j₀) := by
  rcases v with ⟨j, g, d, x⟩
  simp only [test, allow, match_iff] at h
  obtain ⟨⟨-, rfl, head, hl, -⟩, hx⟩ := h
  refine ⟨(d, A.pullMsg x), ?_⟩
  dsimp only [inject]
  rw [A.push_pull x (fun e => (hx e).trans_le (hl e))]
  have eq : A.tagFull j₀ d x = g := Prod.ext head.symm
    (funext fun e => BitVec.eq_of_toNat_eq ((A.len_tag ..).trans (hx e)))
  rw [eq]

variable (z : Fin p → Packet s)

def table (g : Desc s) (x : Assign s) (n : Node s) (r : Row s) : ℤ :=
  A.dict.read (g.key n) r (fun i => (g.src p n i).cord z x (r + g.mask n i))

lemma table_eq (d m n r) {g : Desc s} (h : g.1 = A.header j₀ d) :
    A.table z g (A.pushMsg m) n r = u.row z (initial j₀) (d, m) (n, r) := by
  dsimp [table, dict, Form.row, initial]
  have key : A.decode (g.key n) = u.tag j₀ d n := by rw [Desc.key, h]; exact A.codec _
  rw [key]
  congr 1
  all_goals
    funext i
    rw [Desc.mask, get h]
  · rw [pin h]
    dsimp [Pins.read]
    cases (u.pins j₀ d).addr (n, i) <;> rfl
  · rw [tap h]
    dsimp [field, Source.cord]
    rw [add_zero, push_edge]
    rfl
  · rw [tap h]
    dsimp [field, Source.cord]
    erw [A.push_edge m ((u.links j₀ d).pull (n, i)).1 ((u.links j₀ d).pull (n, i)).2]
    rfl

def summand (v : Full u) : ℚ :=
  if A.test j₀ v then
    2 ^ s.exp v.1 * ((∏ n, ∏ r, A.table z v.2.1 v.2.2.2 n r : ℤ) : ℚ)
  else 0

lemma summand_inj (d m) :
    A.summand j₀ z (A.inject j₀ (d, m)) = u.term z (initial j₀) (d, m) := by
  rw [summand, Form.term]
  refine if_ctx_congr (inject_test ..) (fun _ => ?_) (fun _ => rfl)
  rw [Fintype.prod_prod_type (α₁ := Node s)]
  simp only [inject]
  simp_rw [A.table_eq j₀ z d m _ _ (g := A.tagFull j₀ d (A.pushMsg m)) rfl]
  rfl

lemma pair_expand (j : s.Cost) (g : Desc s) :
    (2 : ℚ) ^ s.exp j * (A.output.coeff (j₀, j, g) : ℚ) *
      (g.contract A.output.dict z : ℚ) =
    ∑ d, ∑ x, A.summand j₀ z (j, g, d, x) := by
  rw [Desc.contract, finsum_eq_sum_of_fintype]
  dsimp only [output]
  rw [Int.cast_sum, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [finprod_eq_prod_of_fintype, summand, test, iv]
  by_cases h : A.allow j₀ d j g
  · rw [ite_eq_left h, Int.cast_one, mul_one]
    by_cases h' : g.matchLens x
    · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩]; rfl
    · simp [h']
  · simp [h]

public theorem eval :
    A.output.eval j₀ z = u.eval z (initial j₀) := by
  let := Fintype.ofFinite s.Cost
  let := Fintype.ofFinite (Desc s)
  have eq : A.output.eval j₀ z = ∑ v, A.summand j₀ z v := by
    simp only [Output.eval, finsum_eq_sum_of_fintype, pair_expand]
    conv_rhs =>
      rw [Fintype.sum_prod_type]
      arg 2
      ext
      rw [Fintype.sum_prod_type]
      arg 2
      ext
      rw [Fintype.sum_prod_type]
  rw [eq, Form.eval]
  symm
  exact Fintype.sum_of_injective _ (A.leftInverse j₀).injective _ _
    (fun v h => ite_eq_right (fun hv => h (A.image j₀ v hv))) (fun _ => (summand_inj ..).symm)

end OAI.Geometry.Langlands.EF.Shrink.Planner.Pack
