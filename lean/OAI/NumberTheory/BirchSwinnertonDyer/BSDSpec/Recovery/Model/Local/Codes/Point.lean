module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Check

/-! # Tuple arithmetic on codes in an algebraic-number certificate

Evaluation on geometric points, computably (no time bound).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local.Codes
open FP Algebraic BSD
open scoped Classical

/-! ## Coded operations -/

def AllFin (n : ℕ) (q : ℕ → Prop) : Prop := ∀ i : Fin n, q i
def ExFin (n : ℕ) (q : ℕ → Prop) : Prop := ∃ i : Fin n, q i

/-- Code for a coordinate tuple. -/
abbrev Point := List Element

def get (x : Point) (i : ℕ) : Element := x.getD i []

section Ops
variable (M : Data) (d : ℕ)

def tuple (f : ℕ → Element) : Point :=
  (List.range (M.n+1)).map f

def base : Point :=
  tuple M (fun j => coeff d (M.origin.getD j 0))

/-- Projective equality test (needs nonzero tuples). -/
def align (x y : Point) : Prop :=
  AllFin (M.n+1) fun i => AllFin (M.n+1) fun j =>
    same d (times d (get x i) (get y j)) (times d (get y i) (get x j))

def zero (x : Point) : Prop :=
  AllFin (M.n+1) fun i => same d (get x i) []

def evalTerm {A I : Type} (cast : A → ℚ) (z : I → Element) (e : Terms A I) : Element :=
  total d (e.map fun t => times d (coeff d (cast t.1)) (product d (t.2.map z)))

def eval (e : Equation) (x : Point) : Element :=
  evalTerm d (fun n : ℤ => (n : ℚ)) (fun i => get x (min i M.n)) (ofDegree e.1 e.2)

def good (x : Point) : Prop :=
  ¬zero M d x ∧ AllIn M.eqns (fun e => same d (eval M d e x) [])

def run (c : Chart) (x y : Point) : Point :=
  tuple M fun i =>
    evalTerm d (fun a => a) (fun t => times d (get x (min t.1 M.n)) (get y (min t.2 M.n)))
      (ofDegree M.d (c.getD i []))

def diff (x y : Point) : Point :=
  ((M.charts.map fun c => run M d c x y).filter (fun z => ¬ zero M d z)).getD 0 []

def opp (x : Point) := diff M d (base M d) x
def add (x y : Point) := diff M d x (opp M d y)
def multiple (x : Point) (m : ℕ) := (fun t => add M d t x)^[m] (base M d)
end Ops

/-! ## Computability -/

section Recursive
variable {α : Type} [Code α]
variable {M : α → Data} {d m : α → ℕ}
  {x y : α → Point} {e : α → Equation} {c : α → Chart}

@[fun_prop] lemma allFin_r {n : α → ℕ} {q : α → ℕ → Prop} (hn : R n)
    (hq : R (fun z : α × ℕ => q z.1 z.2)) :
    R (fun w => AllFin (n w) (q w)) :=
  (R.allLt hn hq).congr (by simp [AllLt, AllFin, Fin.forall_iff])

@[fun_prop] lemma exFin_r {n : α → ℕ} {q : α → ℕ → Prop} (hn : R n)
    (hq : R (fun z : α × ℕ => q z.1 z.2)) :
    R (fun w => ExFin (n w) (q w)) :=
  (R.exLt hn hq).congr (by simp [ExLt, ExFin, Fin.exists_iff])

@[fun_prop] lemma tuple_r (hM : R M) {f : α → ℕ → Element}
    (hf : R (fun z : α × ℕ => f z.1 z.2)) :
    R (fun w => tuple (M w) (f w)) := by
  unfold tuple; with_reducible_and_instances fun_prop

@[fun_prop] lemma evalTerm_r (hd : R d)
    {A I : Type} [Code A] [Code I] {cast : α → A → ℚ} {z : α → I → Element}
    {p : α → Terms A I}
    (hc : R (fun w : α × A => cast w.1 w.2))
    (hz : R (fun w : α × I => z w.1 w.2)) (hp : R p) :
    R (fun w => evalTerm (d w) (cast w) (z w) (p w)) := by
  unfold evalTerm; with_reducible_and_instances fun_prop

@[fun_prop] lemma get_r (hx : R x) (hm : R m) :
    R (fun w => get (x w) (m w)) := by
  unfold get; with_reducible_and_instances fun_prop

@[fun_prop] lemma base_r (hM : R M) (hd : R d) :
    R (fun w => base (M w) (d w)) := by
  unfold base; with_reducible_and_instances fun_prop

@[fun_prop] lemma align_r (hM : R M) (hd : R d) (hx : R x) (hy : R y) :
    R (fun w => align (M w) (d w) (x w) (y w)) := by
  unfold align; with_reducible_and_instances fun_prop

@[fun_prop] lemma zero_r (hM : R M) (hd : R d) (hx : R x) :
    R (fun w => zero (M w) (d w) (x w)) := by
  unfold zero; with_reducible_and_instances fun_prop

@[fun_prop] lemma eval_r (hM : R M) (hd : R d) (he : R e) (hx : R x) :
    R (fun w => eval (M w) (d w) (e w) (x w)) := by
  unfold eval; with_reducible_and_instances fun_prop

@[fun_prop] lemma good_r (hM : R M) (hd : R d) (hx : R x) :
    R (fun w => good (M w) (d w) (x w)) := by
  unfold good; with_reducible_and_instances fun_prop

@[fun_prop] lemma run_r (hM : R M) (hd : R d) (hc : R c) (hx : R x) (hy : R y) :
    R (fun w => run (M w) (d w) (c w) (x w) (y w)) := by
  unfold run; with_reducible_and_instances fun_prop

@[fun_prop] lemma diff_r (hM : R M) (hd : R d) (hx : R x) (hy : R y) :
    R (fun w => diff (M w) (d w) (x w) (y w)) := by
  unfold diff; with_reducible_and_instances fun_prop

@[fun_prop] lemma opp_r (hM : R M) (hd : R d) (hx : R x) :
    R (fun w => opp (M w) (d w) (x w)) := by
  unfold opp; with_reducible_and_instances fun_prop

@[fun_prop] lemma add_r (hM : R M) (hd : R d) (hx : R x) (hy : R y) :
    R (fun w => add (M w) (d w) (x w) (y w)) := by
  unfold add; with_reducible_and_instances fun_prop

@[fun_prop] lemma multiple_r (hM : R M) (hd : R d) (hx : R x) (hm : R m) :
    R (fun w => multiple (M w) (d w) (x w) (m w)) := by
  unfold multiple; with_reducible_and_instances fun_prop

end Recursive

/-! ## Interpretation -/

variable (M : Data) {v : FPlace ℚ} {d : ℕ} (r : Reading v d)

def decode (x : Point) : M.Tuple Data.K :=
  fun i => r.read (get x i.val)

@[simp] lemma decode_nil : decode M r [] = 0 := by
  ext; simp [decode, get]

lemma decode_tuple (f : ℕ → Element) :
    decode M r (tuple M f) = fun i => r.read (f i.val) := by
  ext i
  simp [decode, get, tuple, i.isLt]

@[simp] lemma decode_base : decode M r (base M d) = M.base := by
  ext
  simp [base, decode_tuple, Data.base]

lemma align_iff (x y : Point) :
    align M d x y ↔ M.Align (decode M r x) (decode M r y) := by
  simp only [align, AllFin, r.same_iff, r.read_times]
  rfl

lemma zero_iff (x : Point) :
    zero M d x ↔ decode M r x = 0 := by
  simp only [zero, AllFin, r.same_iff, r.read_nil, funext_iff]
  rfl

lemma evalTerm_read {A I : Type} (cast : A → ℚ) (z : I → Element) (p : Terms A I) :
    r.read (evalTerm d cast z p) =
      evalTerms (fun a => algebraMap ℚ Data.K (cast a)) (fun i => r.read (z i)) p := by
  simp [evalTerm, evalTerms, Function.comp_def]

@[simp] lemma eval_read (e : Equation) (x : Point) :
    r.read (eval M d e x) = M.eval e (decode M r x) := by
  rw [eval, evalTerm_read]
  simp only [map_intCast]; rfl

lemma good_iff (x : Point) : good M d x ↔ M.ValidTuple (decode M r x) := by
  simp only [good, zero_iff M r, AllIn, r.same_iff, eval_read, r.read_nil]
  rfl

@[simp] lemma decode_run (c : Chart) (x y : Point) :
    decode M r (run M d c x y) = M.run c (decode M r x) (decode M r y) := by
  simp only [run, decode_tuple, evalTerm_read, r.read_times]
  rfl

@[simp] lemma decode_diff (x y : Point) :
    decode M r (diff M d x y) = M.diff (decode M r x) (decode M r y) := by
  unfold diff Data.diff; generalize M.charts = l
  induction l with
  | nil => simp
  | cons c _ ih =>
    by_cases h : zero M d (run M d c x y)
    · have h' := (zero_iff M r _).mp h
      rw [decode_run] at h'
      simpa [List.filter_cons, h, h'] using ih
    · have h' := mt (zero_iff M r _).mpr h
      rw [decode_run] at h'
      simp [h, h']

@[simp] lemma decode_opp (x : Point) : decode M r (opp M d x) = M.opp (decode M r x) := by
  simp [opp, Data.opp]

@[simp] lemma decode_add (x y : Point) :
    decode M r (add M d x y) = M.plus (decode M r x) (decode M r y) := by
  simp [add, Data.plus]

@[simp] lemma decode_multiple (x : Point) (m : ℕ) :
    decode M r (multiple M d x m) = M.multiple (decode M r x) m := by
  unfold multiple Data.multiple
  induction m with
  | zero => simp
  | succ m ih => simp only [Function.iterate_succ_apply', decode_add, ih]

lemma decode_range (x : M.Tuple Data.K) (h : ∀ i, x i ∈ Set.range r.read) :
    ∃ y, decode M r y = x := by
  choose f hf using h
  exact ⟨List.ofFn f, funext fun i => by
    simp only [decode, get, List.getD, List.getElem?_eq_getElem
      (show i.val < (List.ofFn f).length by rw [List.length_ofFn]; exact i.isLt),
      List.getElem_ofFn, Fin.eta, Option.getD_some, hf]⟩

lemma cover_family (v : FPlace ℚ) {α : Type} [Finite α]
    (x : α → M.Tuple Data.K) :
    ∃ d, valid v.p d ∧ ∃ r : Reading v d, ∀ a, x a ∈ Set.range (decode M r) := by
  obtain ⟨d,h,r,hr⟩ := cover v
    (Set.finite_range (fun a : α × M.Ix => x a.1 a.2)).toFinset
  exact ⟨d,h,r, fun a => decode_range M r _ (fun i =>
    hr ((Set.Finite.mem_toFinset _).mpr ⟨(a,i),rfl⟩))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local.Codes
