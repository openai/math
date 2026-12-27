module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local.Codes.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local.Euler

/-! # Local computation at one prime -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local
open Algebraic FP Codes

/-! Witness to read an Euler row:

* level k;
* local number field arithmetic certificate s;
* table xs of *all* torsion at level 2k;
* list ys exhibiting the reduced inertia solutions (at level k)
  as free in dimension d;
* matrix F of geometric Frobenius there.
-/

abbrev Table := List Point
abbrev Grid := List (List ℕ)

def atRow (xs : Table) (i : ℕ) : Point := xs.getD i []

def entry (F : Grid) (i j : ℕ) : ℕ := (F.getD i []).getD j 0

def matrix (d : ℕ) (F : Grid) := fun i j : Fin d => entry F i j

def digit (m k i : ℕ) := k / m^i % m

section
variable (M : Data) (s : ℕ)

def size (m : ℕ) := (m*m)^(2*M.g)

def combo (d : ℕ) (ys : Table) (c : ℕ → ℕ) : Point :=
  (List.range d).foldl (fun y i => Codes.add M s y (multiple M s (atRow ys i) (c i))) (base M s)

def actionOn (a : ℕ) (x : Point) : Point :=
  tuple M (fun j => act s a (Codes.get x j))

def fixed (x : Point) : Prop :=
  AllIn (inertia s) fun a => align M s (actionOn M s a x) x

def OK (n : ℕ) (xs : Table) : Prop := AllFin n fun i => good M s (atRow xs i)

def complete (m : ℕ) (xs : Table) : Prop :=
  (AllFin (size M m) fun i => align M s (multiple M s (atRow xs i) (m*m)) (base M s)) ∧
  (AllFin (size M m) fun i => AllFin (size M m) fun j =>
    Imp (align M s (atRow xs i) (atRow xs j)) (i = j))

def layer (m : ℕ) (xs : Table) (y : Point) : Prop :=
  ExFin (size M m) fun i =>
    fixed M s (atRow xs i) ∧ align M s (multiple M s (atRow xs i) m) y

def spans (m d : ℕ) (xs ys : Table) : Prop :=
  AllFin (size M m) fun i =>
    Imp (fixed M s (atRow xs i)) <|
      ExFin (m^d) fun k =>
        align M s (multiple M s (atRow xs i) m) (combo M s d ys (digit m k))

def indep (m d : ℕ) (ys : Table) : Prop :=
  AllFin (m^d) fun k =>
    Imp (align M s (combo M s d ys (digit m k)) (base M s)) (AllFin d fun i => digit m k i = 0)

def frob (d : ℕ) (ys : Table) (F : Grid) : Prop :=
  AllFin d fun j => align M s (actionOn M s (geo s) (atRow ys j))
    (combo M s d ys (fun i => entry F i j))

def columns (m d : ℕ) (xs ys : Table) (F : Grid) : Prop :=
  (AllFin d fun j => layer M s m xs (atRow ys j)) ∧
  spans M s m d xs ys ∧ indep M s m d ys ∧ frob M s d ys F

def verify (m d : ℕ) (xs ys : Table) (F : Grid) : Prop :=
  OK M s (size M m) xs ∧ OK M s d ys ∧ complete M s m xs ∧ columns M s m d xs ys F

end

def liftGrid (p m d : ℕ) (F : Grid) := liftRow p m (matrix d F)

def test (x : Data × ℕ × List ℤ × ℕ) : Prop :=
  ∃ s, valid x.2.1 s ∧ ∃ d xs ys F,
    verify x.1 s (aux x.2.1 ^ x.2.2.2) d xs ys F ∧
    liftGrid x.2.1 (aux x.2.1 ^ x.2.2.2) d F = x.2.2.1

/-! ## Computability -/

section Recursive
variable {α : Type} [Code α] {M : α → Data} {s d m i j k : α → ℕ} {x : α → Point}
  {xs ys : α → Table} {F : α → Grid}

@[fun_prop] lemma atRow_r (hxs : R xs) (hi : R i) :
    R (fun w => atRow (xs w) (i w)) := by
  unfold atRow; with_reducible_and_instances fun_prop

@[fun_prop] lemma entry_r (hF : R F) (hi : R i) (hj : R j) :
    R (fun w => entry (F w) (i w) (j w)) := by
  unfold entry; with_reducible_and_instances fun_prop

@[fun_prop] lemma digit_r (hm : R m) (hk : R k) (hi : R i) :
    R (fun w => digit (m w) (k w) (i w)) := by
  unfold digit; with_reducible_and_instances fun_prop

@[fun_prop] lemma size_r (hM : R M) (hm : R m) :
    R (fun w => size (M w) (m w)) := by
  unfold size; with_reducible_and_instances fun_prop

@[fun_prop] lemma combo_r (hM : R M) (hs : R s) (hd : R d) (hys : R ys)
    {c : α → ℕ → ℕ} (hc : R (fun x : α × ℕ => c x.1 x.2)) :
    R (fun w => combo (M w) (s w) (d w) (ys w) (c w)) := by
  unfold combo; with_reducible_and_instances fun_prop

@[fun_prop] lemma actionOn_r (hM : R M) (hs : R s) (hi : R i) (hx : R x) :
    R (fun w => actionOn (M w) (s w) (i w) (x w)) := by
  unfold actionOn; with_reducible_and_instances fun_prop

@[fun_prop] lemma fixed_r (hM : R M) (hs : R s) (hx : R x) :
    R (fun w => fixed (M w) (s w) (x w)) := by
  unfold fixed; with_reducible_and_instances fun_prop

@[fun_prop] lemma OK_r (hM : R M) (hs : R s) (hd : R d) (hxs : R xs) :
    R (fun w => OK (M w) (s w) (d w) (xs w)) := by
  unfold OK; with_reducible_and_instances fun_prop

@[fun_prop] lemma complete_r (hM : R M) (hs : R s) (hm : R m) (hxs : R xs) :
    R (fun w => complete (M w) (s w) (m w) (xs w)) := by
  unfold complete; with_reducible_and_instances fun_prop

@[fun_prop] lemma layer_r (hM : R M) (hs : R s) (hm : R m) (hxs : R xs) (hx : R x) :
    R (fun w => layer (M w) (s w) (m w) (xs w) (x w)) := by
  unfold layer; with_reducible_and_instances fun_prop

@[fun_prop] lemma spans_r (hM : R M) (hs : R s) (hm : R m) (hd : R d) (hxs : R xs) (hys : R ys) :
    R (fun w => spans (M w) (s w) (m w) (d w) (xs w) (ys w)) := by
  unfold spans; with_reducible_and_instances fun_prop

@[fun_prop] lemma indep_r (hM : R M) (hs : R s) (hm : R m) (hd : R d) (hys : R ys) :
    R (fun w => indep (M w) (s w) (m w) (d w) (ys w)) := by
  unfold indep; with_reducible_and_instances fun_prop

@[fun_prop] lemma frob_r (hM : R M) (hs : R s) (hd : R d) (hys : R ys) (hF : R F) :
    R (fun w => frob (M w) (s w) (d w) (ys w) (F w)) := by
  unfold frob; with_reducible_and_instances fun_prop

@[fun_prop] lemma columns_r (hM : R M) (hs : R s) (hm : R m) (hd : R d) (hxs : R xs) (hys : R ys)
    (hF : R F) :
    R (fun w => columns (M w) (s w) (m w) (d w) (xs w) (ys w) (F w)) := by
  unfold columns; with_reducible_and_instances fun_prop

@[fun_prop] lemma verify_r (hM : R M) (hs : R s) (hm : R m) (hd : R d) (hxs : R xs) (hys : R ys)
    (hF : R F) :
    R (fun w => verify (M w) (s w) (m w) (d w) (xs w) (ys w) (F w)) := by
  unfold verify; with_reducible_and_instances fun_prop

@[fun_prop] lemma aux_r (hk : R k) :
    R (fun w => aux (k w)) := by
  unfold aux; with_reducible_and_instances fun_prop

@[fun_prop] lemma liftGrid_r {p : α → ℕ} (hp : R p) (hm : R m) (hd : R d) (hf : R F) :
    R (fun w => liftGrid (p w) (m w) (d w) (F w)) := by
  change R (fun w => (List.range (d w + 1)).map (fun i =>
    center (m w) ((p w : ℤ)^i * charN (d w) (fun u v => (entry (F w) u v : ℤ)) (d w - i))))
  unfold center
  with_reducible_and_instances fun_prop

end Recursive

theorem test_re : RE test := by
  unfold test
  apply RE.ex
  apply RE.and
  · exact R.re (by with_reducible_and_instances fun_prop)
  iterate 4 apply RE.ex
  exact R.re (by with_reducible_and_instances fun_prop)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local
