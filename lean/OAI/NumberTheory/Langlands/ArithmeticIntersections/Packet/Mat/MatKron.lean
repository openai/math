module

public import OAI.NumberTheory.Langlands.MatVec
public import OAI.NumberTheory.Langlands.BiproDefs

/-! Kronecker multiplication of matrix arrows, slice formulas,
and product decompositions into slices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat
open scoped Ac

variable {a b c d a' b' c' : Mat}

set_option backward.isDefEq.respectTransparency.types false in
/-- Decomposition into individual coordinates. -/
def byCoord (a : Mat) : BiproData (fun _ : Idx a => one) where
  obj := a
  proj := pr
  incl := iota
  diag := by simp
  off h := by simp [h]
  ext_out {_ f g} h := by
    apply ext; intro i j
    simpa [iota] using congrArg (fun m => get (a := one) m i (() : Idx one)) (h j)

/-- Decomposition into columns. -/
def byCol (a b : Mat) : BiproData (fun _ : Idx b => a) where
  obj := prod a b
  proj := col
  incl j := push (pair · j)
  diag j := push_pull fun _ _ e => (pair_inj.mp e).1
  off {j j'} h := ext fun _ _ => by simp [col, Ne.symm h]
  ext_out {_ f g} h := by
    apply ext; intro i j
    induction j using prodCases with
    | mk j₁ j₂ =>
      simpa using congrArg (fun m => get m i j₁) (h j₂)


/-- Decomposition into rows. -/
def byRow (a b : Mat) : BiproData (fun _ : Idx a => b) where
  obj := prod a b
  proj := row
  incl i := push (pair i)
  diag i := push_pull fun _ _ e => (pair_inj.mp e).2
  off {i i'} h := ext fun _ _ => by simp [row, Ne.symm h]
  ext_out {_ f g} h := by
    apply ext; intro i j
    induction j using prodCases with
    | mk j₁ j₂ =>
      simpa using congrArg (fun m => get m i j₂) (h j₁)

theorem sum_pair {G : Type*} [AddCommMonoid G] (f : Idx (prod a b) → G) :
    ∑ i, f i = ∑ i, ∑ j, f (pair i j) :=
  Fintype.sum_prod_type (fun k : Idx a × Idx b => f k)

/-- Kronecker product of two arrows, on product arrays. -/
def kron (f : Mor a c) (g : Mor b d) : Mor (prod a b) (prod c d) :=
  of fun i j => get f i.1 j.1 * get g i.2 j.2

@[simp] theorem get_kron (f : Mor a c) (g : Mor b d) (i k j l) :
    get (kron f g) (pair i k) (pair j l) = get f i j * get g k l := rfl

theorem ext_pair {h h' : Mor (prod a b) (prod c d)}
    (e : ∀ i k j l, get h (pair i k) (pair j l) = get h' (pair i k) (pair j l)) :
    h = h' :=
  ext (prodCases fun i k => prodCases (e i k))


@[simp] theorem tr_kron (f : Mor a c) (g : Mor b d) :
    tr (kron f g) = kron (tr f) (tr g) := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem kron_seq (f : Mor a b) (g : Mor a' b') (f' : Mor b c) (g' : Mor b' c') :
    kron f g ≫ₐ kron f' g' = kron (f ≫ₐ f') (g ≫ₐ g') := by
  apply ext_pair
  intro i k j l
  simp only [get_seq, sum_pair, get_kron]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

@[simp] theorem kron_aid :
    kron (aid a) (aid b) = aid (prod a b) :=
  ext_pair fun i k j l => by by_cases h : i = j <;> simp [h]

@[simp] theorem kron_zero (f : Mor a c) : kron f (0 : Mor b d) = 0 :=
  ext_pair (by simp)

@[simp] theorem zero_kron (g : Mor b d) : kron (0 : Mor a c) g = 0 :=
  ext_pair (by simp)

theorem kron_add (f : Mor a c) (g g' : Mor b d) :
    kron f (g + g') = kron f g + kron f g' :=
  ext_pair (by simp [mul_add])

theorem add_kron (f f' : Mor a c) (g : Mor b d) :
    kron (f + f') g = kron f g + kron f' g :=
  ext_pair (by simp [add_mul])


theorem kron_col (f : Mor a c) (g : Mor b d) (j : Idx d) :
    kron f g ≫ₐ col j = ∑ k, col k ≫ₐ f ≫ₐ scalar c (get g j k) := by
  apply ext; intro i
  apply prodCases; intro u v
  rw [col, get_seq_pull, get_kron, get_sum]
  have step (k) (m : Mor a c) :
      get (col k ≫ₐ m) i (pair u v) = if k = v then get m i u else 0 := by
    by_cases e : k = v <;> simp [get_seq, col, e]
  simp [step, mul_comm]

theorem kron_row (f : Mor a c) (g : Mor b d) (i : Idx c) :
    kron f g ≫ₐ row i = ∑ k, row k ≫ₐ g ≫ₐ scalar d (get f i k) := by
  apply ext; intro j
  apply prodCases; intro u v
  rw [row, get_seq_pull, get_kron, get_sum]
  have step (k) (m : Mor b d) :
      get (row k ≫ₐ m) j (pair u v) = if k = u then get m j v else 0 := by
    by_cases e : k = u <;> simp [get_seq, row, e]
  simp [step]


@[simp] theorem kron_aid_col (f : Mor a c) (j : Idx b) :
    kron f (aid b) ≫ₐ col j = col j ≫ₐ f := by
  rw [kron_col, Finset.sum_eq_single j]
  · simp
  · intro k _ e
    simp [Ne.symm e]
  · simp

@[simp] theorem aid_kron_row (g : Mor b d) (i : Idx a) :
    kron (aid a) g ≫ₐ row i = row i ≫ₐ g := by
  rw [kron_row, Finset.sum_eq_single i]
  · simp
  · intro k _ e
    simp [Ne.symm e]
  · simp

theorem kron_ext_pull (f : Idx c → Idx a) (g : Idx d → Idx b)
    (h : Idx (prod c d) → Idx (prod a b))
    (e : ∀ i k, h (pair i k) = pair (f i) (g k)) :
    kron (pull f) (pull g) = pull h :=
  ext_pair fun i k j l => by by_cases r : f i = j <;> simp [e, r]

theorem kron_ext_push (f : Idx a → Idx c) (g : Idx b → Idx d)
    (h : Idx (prod a b) → Idx (prod c d))
    (e : ∀ i k, h (pair i k) = pair (f i) (g k)) :
    kron (push f) (push g) = push h :=
  congrArg tr (kron_ext_pull f g h e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat
