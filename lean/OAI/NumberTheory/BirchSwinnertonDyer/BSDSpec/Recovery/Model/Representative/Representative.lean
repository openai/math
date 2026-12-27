module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read.Check
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Tally.Counter
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Tally
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.PrimeAPI


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Representative
open FP Data

/-- Form a trace vector, using the indices 0,...,P,
keeping just the test primes (through P). -/
def traces (N P : ℕ) (t : ℕ → ℤ) :=
  (List.range (P+1)).map fun p => if p.Prime ∧ ¬ p ∣ N then t p else 0

def vector (N P : ℕ) (T : Target) :=
  traces N P (fun p => T.t p 1)

/-- Dimension bound, level, test limit, vector. -/
abbrev Input := ℕ × ℕ × ℕ × List ℤ

/-- The algorithm: try witnesses in order until the first passing one,
then output its equations. Fast steps (witness unary); no effective time bound. -/
structure Search where
  pass : Input × ℕ → Prop
  output : ℕ → Data
  fast : F pass
  read : F output
  sound (g N P xs i) : pass ((g,N,P,xs),i) →
    ∃ T, T.g ≤ g ∧ Regional N T ∧ (output i).Entry N T ∧ xs = vector N P T
  certified (g N P xs i) : pass ((g,N,P,xs),i) → ∃ c, (output i).Valid N c
  complete (g N P) (T : Target) :
    2 ∣ N → T.g ≤ g → T.Bound N →
      ∃ i, pass ((g,N,P,vector N P T),i)

lemma traces_eq {N P} {f g : ℕ → ℤ}
    (h : ∀ p, p ≤ P → p.Prime → ¬ p ∣ N → f p = g p) :
    traces N P f = traces N P g := by
  refine List.map_congr_left fun p hp => ?_
  split
  · next ht => exact h p (Nat.le_of_lt_succ (List.mem_range.mp hp)) ht.1 ht.2
  · rfl

variable (c : Counter)

private def predict (a N P : ℕ) :=
  traces N P (fun p => toTrace (c.predict (a,p)) 1)

private lemma predict_eq {a N P T} (h : (modelAt a).Entry N T) :
    predict c a N P = vector N P T := by
  apply traces_eq
  intro p _ hp hn
  rw [c.predict_entry h hp hn]
  exact T.toTrace_row p 1

private def fits (x : Input × ℕ) : Prop :=
  Read.accepted (x.2,x.1.2.1) ∧ (modelAt x.2).g ≤ x.1.1 ∧
    x.1.2.2.2 = predict c x.2 x.1.2.1 x.1.2.2.1

private lemma re_fits : RE (fits c) := by
  have : R (fun x : ℕ × ℕ × ℕ => predict c x.1 x.2.1 x.2.2) := by
    unfold predict traces
    with_reducible_and_instances fun_prop
  unfold fits
  with_reducible_and_instances fun_prop

theorem search : Nonempty Search := by
  obtain ⟨t⟩ := nonempty_tally
  obtain ⟨c⟩ := t.counter
  obtain ⟨v,hv,test⟩ := re_fits c
  let pair := FP.enum (ℕ × ℕ)
  refine ⟨{
    pass := fun x => v ((x.1,(pair x.2).1),(pair x.2).2)
    output := fun i => modelAt (pair i).1
    fast := by unfold pair; fun_prop
    read := by unfold pair; fun_prop
    sound := ?_
    certified := ?_
    complete := ?_ }⟩
  · intro g N P xs i hi
    obtain ⟨ha,hg,he⟩ := (test ((g,N,P,xs),(pair i).1)).mpr ⟨_,hi⟩
    obtain ⟨T,r,hT⟩ := Read.accepted_sound ha
    exact ⟨T,hT.shows.2.ge.trans hg,r,hT,he.trans (predict_eq _ hT)⟩
  · intro g N P xs i hi
    exact ((test ((g,N,P,xs),(pair i).1)).mpr ⟨_,hi⟩).1
  · intro g N P T he hg hN
    obtain ⟨a,ha,hT⟩ := Read.accepts hN.1 he (regional_of_bound hN)
    obtain ⟨j,hj⟩ := (test ((g,N,P,vector N P T),a)).mp
      ⟨ha,hT.shows.2.le.trans hg,(predict_eq _ hT).symm⟩
    obtain ⟨i,h : pair i = (a,j)⟩ := enum_surjective _ (a,j)
    exact ⟨i,by rw [h]; exact hj⟩

variable {g N P : ℕ}

lemma vector_get (T : Target) {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ N) (hl : p ≤ P) :
    (vector N P T).getD p 0 = T.t p 1 := by
  simp [vector,traces,Nat.lt_succ_of_le hl,hp,hn]

/-- Once P covers the test, every hit is correct for every variety
with this vector (given the level and dimension bound). -/
theorem Search.identifies (s : Search) {T : Target} {i}
    (hw : width g N ≤ P) (hg : T.g ≤ g) (hN : T.Bound N)
    (hi : s.pass ((g,N,P,vector N P T),i)) :
    ∃ U, (s.output i).Shows U ∧ T.A.Isogenous U.A := by
  obtain ⟨U,hu,_,he,h⟩ := s.sound _ _ _ _ _ hi
  refine ⟨U,he.shows,(primeTest _ _ _ _ hg hu hN he.bound).mpr ?_⟩
  intro p hp hn _ hl
  have hpP : p ≤ P := by exact_mod_cast hl.trans hw
  rw [← vector_get T hp hn hpP,h,vector_get U hp hn hpP]

/-! ## Using with Box Reads -/

lemma vector_box {M Y L R D k β W f} (h : Box.Reads M g P Y L R D k β W f)
    (N : ℕ) {d : Box.Tape} {T : Target}
    (hd : Box.Promise M g Y L R D k (2*β) T (Box.observation d)) :
    traces N P (fun p => f (d,p,1)) = vector N P T :=
  traces_eq (fun p hl hp _ => h.digital d T hd p 1 ⟨hp,Or.inl hl⟩)

lemma fast_traces {α : Type} [Code α] {N P : α → ℕ} {f : α → ℕ → ℤ}
    (hN : F N) (hP : F P) (hf : F (fun x : α × ℕ => f x.1 x.2)) :
    F (fun x => traces (N x) (P x) (f x)) := by
  unfold traces; with_reducible_and_instances fun_prop

/-! ## Bounded additional time -/

lemma finite_vector (g N P : ℕ) :
    Set.Finite {l | ∃ T : Target, T.g ≤ g ∧ vector N P T = l} := by
  let b : ℤ := ⌈2 * g * Real.sqrt P⌉
  let K := Fin (P+1) → Set.Icc (-b) b
  let v (t : K) := traces N P (fun p => (t (var P p)).val)
  apply (Set.finite_range v).subset
  rintro _ ⟨T,hg,rfl⟩
  have ht (p : Fin (P+1)) : |T.t p 1| ≤ b := by
    suffices |(T.t p 1 : ℝ)| ≤ b by exact_mod_cast this
    have : p.val ≤ P := by omega
    refine (T.trace_bound _ _).trans (le_trans ?_ (Int.le_ceil _))
    rw [pow_one]
    gcongr
  refine ⟨(fun p => ⟨T.t p 1, abs_le.mp (ht p)⟩), traces_eq ?_⟩
  intro p hl _ _
  simp [var,hl]

/-- Every successful search at fixed parameters takes the additional
input from a finite set; in particular a witness is found by a bounded
time (ineffective bound). -/
theorem Search.bounded (s : Search) (g N P : ℕ) :
    ∃ n, ∀ l, (∃ i, s.pass ((g,N,P,l),i)) → ∃ i ≤ n, s.pass ((g,N,P,l),i) := by
  classical
  let X : Set (List ℤ) := {l | ∃ i, s.pass ((g,N,P,l),i)}
  have hx : X.Finite := (finite_vector g N P).subset (by
    rintro l ⟨i,hi⟩
    obtain ⟨T,hg,_,_,he⟩ := s.sound _ _ _ _ _ hi
    exact ⟨T,hg,he.symm⟩)
  choose! k hk using fun l (h : l ∈ X) => (show ∃ i, s.pass ((g,N,P,l),i) from h)
  obtain ⟨n,hn⟩ := (hx.image k).bddAbove
  exact ⟨n, fun l h => ⟨k l,hn ⟨l,h,rfl⟩,hk l h⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Representative
