module

public import OAI.NumberTheory.EffectiveVojta.Poly.PrimitiveRecursion

/-!
# Primitive recursive operations on coordinate recipes

`graph` constructs a recipe from graph equations. Local laws can be
expressed by polynomials and inequations using `literal` and `fraction`.
`union` combines alternatives. `comp n s r` applies `r` then `s`,
and `inv n m r` reverses the relation. When reversing a local law, add
patch equations if the law does not check the source coordinates.
-/

open Primrec

namespace OAI.NumberTheory.EffectiveVojta.Recipe

variable {F : Type} [Field F] {β : F} {xs ys zs : List F} {n m : ℕ}

private def block (n m : ℕ) : List Poly :=
  (List.range m).map fun i => Poly.X (n + i)

private theorem primrec_block : Primrec₂ block :=
  .mk ((list_range.comp snd).list_map (.mk (Poly.primrec_X.comp
    (nat_add.comp (fst.comp fst) snd))))

private theorem eval_block (hx : xs.length = n) (hy : ys.length = m) :
    (block n m).map (Poly.eval · β (xs ++ (ys ++ zs))) = ys := by
  subst n m
  apply List.ext_getElem (by simp [block])
  intro i _ hi
  simp [block, Poly.eval_X, List.getElem?_append, hi]

@[expose] public def union (l : List Recipe) : Recipe := l.flatten

public theorem primrec_union : Primrec union := list_flatten

public theorem mem_eval_union {l : List Recipe} :
    ys ∈ (union l).eval β xs ↔ ∃ r ∈ l, ys ∈ r.eval β xs := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨r, hr, hc⟩ := List.mem_flatten.mp hc
    exact ⟨r, hr, c, hc, h⟩
  · rintro ⟨r, hr, c, hc, h⟩
    exact ⟨c, List.mem_flatten.mpr ⟨r, hr, hc⟩, h⟩

public def graph (n m : ℕ) (E : List Poly) : Recipe := [(m, E, [], block n m)]

public theorem primrec_graph :
    Primrec fun p : ℕ × ℕ × List Poly => graph p.1 p.2.1 p.2.2 :=
  list_cons.comp (pair (fst.comp snd) (pair (snd.comp snd)
    (pair (const _) (primrec_block.comp fst (fst.comp snd))))) (const _)

public theorem mem_eval_graph (h : xs.length = n) {E : List Poly} :
    ys ∈ (graph n m E).eval β xs ↔
      ys.length = m ∧ ∀ p ∈ E, p.eval β (xs ++ ys) = 0 := by
  have H {ws : List F} (hw : ws.length = m) :
      (block n m).map (Poly.eval · β (xs ++ ws)) = ws := by
    simpa using eval_block (β := β) (zs := []) h hw
  simp only [Recipe.eval, graph, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left,
    Clause.eval]
  constructor
  · rintro ⟨ws, hw, he, _, hys⟩
    rw [hys, H hw]
    exact ⟨hw, he⟩
  · rintro ⟨hy, he⟩
    exact ⟨ys, hy, he, by simp, (H hy).symm⟩

@[expose] public def literal (ness outs : List Poly) : Recipe := [(0, [], ness, outs)]

public theorem primrec_literal : Primrec₂ literal :=
  .mk (list_cons.comp (pair (const _) (pair (const _) .id)) (const _))

public theorem mem_eval_literal {ness outs : List Poly} :
    ys ∈ (literal ness outs).eval β xs ↔
      (∀ p ∈ ness, p.eval β xs ≠ 0) ∧ ys = outs.map (Poly.eval · β xs) := by
  simp [literal, Recipe.eval, Clause.eval]

private def minusOne : Poly := [([], [(-1, 1)])]

private theorem eval_minusOne : minusOne.eval β xs = -1 := by
  simp [minusOne, Poly.eval, Coeff.eval]

public def fraction (n : ℕ) (ness nums : List Poly) (den : Poly) : Recipe :=
  [(1, [((den.trunc n).mulX n).add minusOne],
    ness.map (Poly.trunc · n), nums.map (fun p => (p.trunc n).mulX n))]

public theorem primrec_fraction :
    Primrec fun p : ℕ × List Poly × List Poly × Poly =>
      fraction p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  list_cons.comp (pair (const _) (pair
    (list_cons.comp (Poly.primrec_add.comp (Poly.primrec_mulX.comp
      (Poly.primrec_trunc.comp (snd.comp (snd.comp snd)) fst) fst) (const _)) (const _))
    (pair
      ((fst.comp snd).list_map (.mk (Poly.primrec_trunc.comp snd (fst.comp fst))))
      ((fst.comp (snd.comp snd)).list_map (.mk (Poly.primrec_mulX.comp
        (Poly.primrec_trunc.comp snd (fst.comp fst)) (fst.comp fst))))))) (const _)

public theorem mem_eval_fraction (h : xs.length = n) {ness nums : List Poly} {den : Poly} :
    ys ∈ (fraction n ness nums den).eval β xs ↔
      (∀ p ∈ ness, p.eval β xs ≠ 0) ∧ den.eval β xs ≠ 0 ∧
        ys = nums.map (fun p => p.eval β xs / den.eval β xs) := by
  subst n
  simp [fraction, Recipe.eval, Clause.eval, List.length_eq_one_iff, Poly.eval_add,
    Poly.eval_mulX, Poly.eval_trunc, eval_minusOne, Function.comp_def,
    ← sub_eq_add_neg, sub_eq_zero, div_eq_mul_inv]
  constructor
  · rintro ⟨w, hw, hne, hy⟩
    rw [inv_eq_of_mul_eq_one_right hw]
    exact ⟨hne, left_ne_zero_of_mul (hw ▸ one_ne_zero), hy⟩
  · rintro ⟨hne, hd, hy⟩
    exact ⟨_, mul_inv_cancel₀ hd, hne, hy⟩

/-! Compiling clauses using blocks.

A body is a clause with no auxiliaries. We operate on it by applying it
to a prefix or suffix of the variables (`first` and `last`), and by wiring
outputs to variables (`wire`). -/

private abbrev Body := List Poly × List Poly × List Poly

namespace Body

private def Emits (b : Body) (β : F) (xs ys : List F) : Prop :=
  (∀ p ∈ b.1, p.eval β xs = 0) ∧
  (∀ p ∈ b.2.1, p.eval β xs ≠ 0) ∧
  ys = b.2.2.map (Poly.eval · β xs)

private theorem mem_clause {b : Body} :
    ys ∈ Clause.eval (m, b) β xs ↔ ∃ ws : List F, ws.length = m ∧ b.Emits β (xs ++ ws) ys :=
  Iff.rfl

private def arity (b : Body) : ℕ := b.2.2.length

private theorem primrec_arity : Primrec arity := list_length.comp (snd.comp snd)

private theorem Emits.length {b : Body} (h : b.Emits β xs ys) : ys.length = b.arity := by
  rw [h.2.2, List.length_map, arity]

private def first (n : ℕ) (b : Body) : Body :=
  (b.1.map (Poly.trunc · n), b.2.1.map (Poly.trunc · n), b.2.2.map (Poly.trunc · n))

private theorem primrec_first : Primrec₂ first := by
  have h : Primrec₂ fun p : ℕ × Body => fun q : Poly => q.trunc p.1 :=
    .mk (Poly.primrec_trunc.comp snd (fst.comp fst))
  exact .mk (pair ((fst.comp snd).list_map h)
    (pair ((fst.comp (snd.comp snd)).list_map h) ((snd.comp (snd.comp snd)).list_map h)))

private theorem emits_first {b : Body} (h : xs.length = n) :
    (first n b).Emits β (xs ++ ys) zs ↔ b.Emits β xs zs := by
  subst n
  simp [Emits, first, Function.comp_def, Poly.eval_trunc]

private def last (n : ℕ) (b : Body) : Body :=
  (b.1.map (Poly.offset · n), b.2.1.map (Poly.offset · n), b.2.2.map (Poly.offset · n))

private theorem primrec_last : Primrec₂ last := by
  have h : Primrec₂ fun p : ℕ × Body => fun q : Poly => q.offset p.1 :=
    .mk (Poly.primrec_offset.comp snd (fst.comp fst))
  exact .mk (pair ((fst.comp snd).list_map h)
    (pair ((fst.comp (snd.comp snd)).list_map h) ((snd.comp (snd.comp snd)).list_map h)))

private theorem emits_last {b : Body} (h : xs.length = n) :
    (last n b).Emits β (xs ++ ys) zs ↔ b.Emits β ys zs := by
  subst n
  simp [Emits, last, Function.comp_def, Poly.eval_offset]

private def wires (n : ℕ) (l : List Poly) : List Poly :=
  (List.range l.length).map fun i => (l.getD i []).add (Poly.Xneg (n + i))

private theorem primrec_wires : Primrec₂ wires :=
  .mk ((list_range.comp (list_length.comp snd)).list_map (.mk
    (Poly.primrec_add.comp ((list_getD []).comp (snd.comp fst) snd)
      (Poly.primrec_Xneg.comp (nat_add.comp (fst.comp fst) snd)))))

private theorem wires_eq {l : List Poly} (hx : xs.length = n) (hy : ys.length = l.length) :
    (∀ p ∈ wires n l, p.eval β (xs ++ (ys ++ zs)) = 0) ↔
      ys = l.map (Poly.eval · β (xs ++ (ys ++ zs))) := by
  subst n
  simp only [wires, List.forall_mem_map, List.mem_range,
    Poly.eval_add, Poly.eval_Xneg, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro h
    apply List.ext_getElem (by simpa using hy)
    intro i hi _
    have hi' : i < l.length := hy ▸ hi
    simpa [hi, hi', List.getElem?_append] using (h i hi').symm
  · intro h i hi'
    have hi : i < ys.length := hy ▸ hi'
    have e := congrArg (fun l : List F => l[i]?.getD 0) h
    simpa [hi, hi', List.getElem?_append] using e.symm

/-- Check `a` with its outputs tied to variables starting at `n`,
then run `b`, all on the same variables. -/
private def wire (n : ℕ) (a b : Body) : Body :=
  (a.1 ++ (wires n a.2.2 ++ b.1), a.2.1 ++ b.2.1, b.2.2)

private theorem primrec_wire :
    Primrec fun p : ℕ × Body × Body => wire p.1 p.2.1 p.2.2 :=
  pair
    (list_append.comp (fst.comp (fst.comp snd))
      (list_append.comp (primrec_wires.comp fst ((snd.comp snd).comp (fst.comp snd)))
        (fst.comp (snd.comp snd))))
    (pair (list_append.comp ((fst.comp snd).comp (fst.comp snd))
      ((fst.comp snd).comp (snd.comp snd))) ((snd.comp snd).comp (snd.comp snd)))

private theorem emits_wire {a b : Body} {ws : List F} (hx : xs.length = n)
    (hy : ys.length = a.arity) :
    (wire n a b).Emits β (xs ++ (ys ++ zs)) ws ↔
      a.Emits β (xs ++ (ys ++ zs)) ys ∧ b.Emits β (xs ++ (ys ++ zs)) ws := by
  simp only [wire, Emits, List.mem_append, or_imp, forall_and, wires_eq hx hy]
  tauto

end Body

omit [Field F] in
private theorem splitLen {P : List F → Prop} :
    (∃ ws : List F, ws.length = n + m ∧ P ws) ↔
      ∃ xs : List F, xs.length = n ∧ ∃ ys : List F, ys.length = m ∧ P (xs ++ ys) := by
  constructor
  · rintro ⟨ws, hw, h⟩
    exact ⟨ws.take n, by simp [hw], ws.drop n, by simp [hw], by simpa⟩
  · rintro ⟨xs, rfl, ys, rfl, h⟩
    exact ⟨xs ++ ys, List.length_append, h⟩

open Body

private def compC (n : ℕ) (c d : Clause) : Clause :=
  -- variables: input, d aux, d outputs, c aux
  let k := n + d.1
  (d.1 + (arity d.2 + c.1), wire k (first k d.2) (last k c.2))

-- Avoid expanding the Primcodable encoding in unification
attribute [local irreducible] Primrec

private theorem primrec_compC :
    Primrec fun p : ℕ × Clause × Clause => compC p.1 p.2.1 p.2.2 := by
  have hk : Primrec fun p : ℕ × Clause × Clause => p.1 + p.2.2.1 :=
    nat_add.comp fst (fst.comp (snd.comp snd))
  exact pair
    (nat_add.comp (fst.comp (snd.comp snd))
      (nat_add.comp (primrec_arity.comp (snd.comp (snd.comp snd))) (fst.comp (fst.comp snd))))
    (primrec_wire.comp (pair hk (pair (primrec_first.comp hk (snd.comp (snd.comp snd)))
      (primrec_last.comp hk (snd.comp (fst.comp snd))))))

private theorem mem_eval_compC (hx : xs.length = n) {c d : Clause} :
    zs ∈ (compC n c d).eval β xs ↔ ∃ ys ∈ d.eval β xs, zs ∈ c.eval β ys := by
  rcases c with ⟨i, a⟩
  rcases d with ⟨j, b⟩
  have H {vs ys ws : List F} (hv : vs.length = j) (hy : ys.length = arity b) :
      (wire (n+j) (first (n+j) b) (last (n+j) a)).Emits β (xs ++ (vs ++ (ys ++ ws))) zs ↔
        Emits b β (xs ++ vs) ys ∧ Emits a β (ys ++ ws) zs := by
    have h : (xs ++ vs).length = n+j := by simp [hx, hv]
    rw [← List.append_assoc xs vs, emits_wire h _, emits_first h, emits_last h]
    simp [hy, arity, first]
  simp only [compC, mem_clause, splitLen]
  constructor
  · rintro ⟨vs, hv, ys, hy, ws, hw, h⟩
    obtain ⟨hb, ha⟩ := (H hv hy).mp h
    exact ⟨ys, ⟨vs, hv, hb⟩, ws, hw, ha⟩
  · rintro ⟨ys, ⟨vs, hv, hb⟩, ws, hw, ha⟩
    exact ⟨vs, hv, ys, hb.length, ws, hw, (H hv hb.length).mpr ⟨hb, ha⟩⟩

public def comp (n : ℕ) (s r : Recipe) : Recipe :=
  s.flatMap fun c => r.map fun d => compC n c d

-- Product type with many leaves under Primcodable
set_option synthInstance.maxSize 512 in
public theorem primrec_comp :
    Primrec fun p : ℕ × Recipe × Recipe => comp p.1 p.2.1 p.2.2 :=
  (fst.comp snd).list_flatMap (.mk (((snd.comp snd).comp fst).list_map (.mk
    (primrec_compC.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp fst) snd))))))

public theorem mem_eval_comp (hx : xs.length = n) {s r : Recipe} :
    zs ∈ (comp n s r).eval β xs ↔ ∃ ys ∈ r.eval β xs, zs ∈ s.eval β ys := by
  simp only [comp, Recipe.eval, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, h⟩
    obtain ⟨ys, hr, hs⟩ := (mem_eval_compC hx).mp h
    exact ⟨ys, ⟨d, hd, hr⟩, c, hc, hs⟩
  · rintro ⟨ys, ⟨d, hd, hr⟩, c, hc, hs⟩
    exact ⟨_, ⟨c, hc, d, hd, rfl⟩, (mem_eval_compC hx).mpr ⟨ys, hr, hs⟩⟩

private def invC (n m : ℕ) (c : Clause) : Clause :=
  -- variables: input (= c outputs), c input, c aux
  (n + c.1, wire 0 (last m c.2) ([], [], block m n))

private theorem primrec_invC :
    Primrec fun p : ℕ × ℕ × Clause => invC p.1 p.2.1 p.2.2 :=
  pair (nat_add.comp fst (fst.comp (snd.comp snd)))
    (primrec_wire.comp (pair (const _) (pair
      (primrec_last.comp (fst.comp snd) (snd.comp (snd.comp snd)))
      (pair (const _) (pair (const _) (primrec_block.comp (fst.comp snd) fst))))))

private theorem mem_eval_invC {c : Clause} (hy : ys.length = m) (hc : arity c.2 = m) :
    xs ∈ (invC n m c).eval β ys ↔ xs.length = n ∧ ys ∈ c.eval β xs := by
  rcases c with ⟨i, b⟩
  have H {us vs : List F} (hu : us.length = n) :
      (wire 0 (last m b) ([], [], block m n)).Emits β (ys ++ (us ++ vs)) xs ↔
        Emits b β (us ++ vs) ys ∧ xs = us := by
    have h : ys.length = arity (last m b) := by
      change arity b = m at hc
      rw [hy]
      exact hc.symm.trans (by simp [arity, last])
    rw [← List.nil_append (ys ++ _), emits_wire (xs := []) (n := 0) rfl h, List.nil_append,
      emits_last hy]
    simp [Emits, eval_block hy hu]
  simp only [invC, mem_clause, splitLen]
  constructor
  · rintro ⟨us, hu, vs, hv, h⟩
    obtain ⟨h, rfl⟩ := (H hu).mp h
    exact ⟨hu, vs, hv, h⟩
  · rintro ⟨hx, vs, hv, h⟩
    exact ⟨xs, hx, vs, hv, (H hx).mpr ⟨h, rfl⟩⟩

public def inv (n m : ℕ) (r : Recipe) : Recipe :=
  r.filterMap fun c => if arity c.2 = m then some (invC n m c) else none

public theorem primrec_inv :
    Primrec fun p : ℕ × ℕ × Recipe => inv p.1 p.2.1 p.2.2 :=
  (snd.comp snd).listFilterMap (.mk (Primrec.ite
    (Primrec.eq.comp (primrec_arity.comp (snd.comp snd)) ((fst.comp snd).comp fst))
    (option_some.comp (primrec_invC.comp
      (pair (fst.comp fst) (pair ((fst.comp snd).comp fst) snd))))
    (const _)))

public theorem mem_eval_inv {r : Recipe} (hy : ys.length = m) :
    xs ∈ (inv n m r).eval β ys ↔ xs.length = n ∧ ys ∈ r.eval β xs := by
  have H (p : Prop) [Decidable p] (x y : Clause) :
      (if p then some x else none) = some y ↔ p ∧ x = y := by split <;> simp_all
  simp only [inv, Recipe.eval, Set.mem_ofPred_eq, List.mem_filterMap, H]
  constructor
  · rintro ⟨_, ⟨c, hc, he, rfl⟩, h⟩
    obtain ⟨hx, h⟩ := (mem_eval_invC hy he).mp h
    exact ⟨hx, c, hc, h⟩
  · rintro ⟨hx, c, hc, h⟩
    have he : arity c.2 = m := by
      obtain ⟨_, _, e⟩ := mem_clause.mp h
      exact e.length.symm.trans hy
    exact ⟨_, ⟨c, hc, he, rfl⟩, (mem_eval_invC hy he).mpr ⟨hx, h⟩⟩

end OAI.NumberTheory.EffectiveVojta.Recipe
