module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Layout
public import OAI.NumberTheory.Langlands.BlochKato.Cal.CovSwap
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tame

/-!
# Far invariance

See Paper 9, Lemma sr:th:14:far and following metric
recovery. Algebraic step after the selection on far slots. We can use a
*signed swap* rather than perturbing extensions of long segments, because
the scalar chart also has (possibly nonlinear on word labels) external
scalar shears in **both orders**. Thus the resulting comparison to the
scalar metric has high absolute accuracy, even on long segments.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

/-! ## Stabilizer of a reading -/

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands.Cov _root_.Matrix Filter Topology
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {Ω : Type} {U : UFrame Ω}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- Coefficient ring of moderate complex sequences (no quotienting). -/
def brushRing (s : U.H ℝ) : Subring (Ω → ℂ) where
  carrier := {x | Budget s x}
  add_mem' := Budget.add
  mul_mem' := Budget.mul
  neg_mem' := Budget.neg
  zero_mem' := Budget.const _
  one_mem' := Budget.const _

namespace brush

variable {s z : U.H ℝ}

def read (w : Ω) : brushRing s →+* ℂ where
  toFun x := x.1 w
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def mat (A : Matrix I J (brushRing s)) (w : Ω) : Matrix I J ℂ := A.map (read w)

lemma budget_mat (A : Matrix I J (brushRing s)) : Budget s (mat A) :=
  budget_matrix.mpr fun i j => (A i j).property

lemma as_mat {X : Ω → Matrix I J ℂ} (h : Budget s X) :
    ∃ A : Matrix I J (brushRing s), mat A = X :=
  ⟨of fun i j => ⟨_, h.entry i j⟩, rfl⟩

omit [Fintype I] [Fintype J] in
lemma mat_inj : Function.Injective (mat (I := I) (J := J) (s := s)) := by
  intro A B e
  ext i j w
  exact congrArg (· w i j) e

omit [Fintype I] [Fintype K] in
lemma mat_mul (A : Matrix I J (brushRing s)) (B : Matrix J K (brushRing s)) (w) :
    mat (A * B) w = mat A w * mat B w := Matrix.map_mul ..

abbrev Group (s : U.H ℝ) (I : Type) [Fintype I] [DecidableEq I] :=
  (Matrix I I (brushRing s))ˣ

variable [DecidableEq I]

omit [Fintype I] in
lemma mat_one (w) : mat (s := s) (I := I) (J := I) 1 w = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

def frame (F : Group s I) (w : Ω) : Frame I :=
  Units.map (read w).mapMatrix.toMonoidHom F

lemma safe_frame (F : Group s I) : Safe s (frame F) :=
  ⟨budget_mat F.val, budget_mat F⁻¹.val⟩

lemma as_frame {F : Ω → Frame I} (h : Safe s F) : ∃ G : Group s I, frame G = F := by
  obtain ⟨A,ha⟩ := as_mat h.1
  obtain ⟨B,hb⟩ := as_mat h.2
  have p : A * B = 1 := mat_inj (funext fun w => by
    rw [mat_mul, mat_one, ha, hb]; exact (F w).mul_inv)
  have q : B * A = 1 := mat_inj (funext fun w => by
    rw [mat_mul, mat_one, hb, ha]; exact (F w).inv_mul)
  exact ⟨⟨A,B,p,q⟩, funext fun w => Units.ext (congrFun ha w)⟩

lemma frame_mul (F G : Group s I) (w) :
    frame (F * G) w = frame F w * frame G w :=
  Units.ext (mat_mul _ _ _)

/-- A reading of covariance pairs is nearly preserved by a linear action. -/
def Keeps (s z : U.H ℝ) (f : (Ω → Point I) → (Ω → Point I) → U.H ℝ)
    (F : Ω → Frame I) : Prop :=
  ∀ Q R, Tame s Q → Tame s R →
    Negligible z (f (fun w => F w • Q w) (fun w => F w • R w) - f Q R)

/-- Changes of basis preserving a reading up to negligible error. -/
def stabilizer (s z : U.H ℝ) (f : (Ω → Point I) → (Ω → Point I) → U.H ℝ) :
    Subgroup (Group s I) where
  carrier := {F | Keeps s z f (frame F)}
  one_mem' := by
    intro Q R _ _
    have e (w) : frame (I := I) (s := s) 1 w = 1 := Units.ext (mat_one _)
    simp [e]
  mul_mem' := by
    intro F G h g Q R a b
    change Keeps _ _ _ _ at h g
    simp only [frame_mul, mul_smul]
    simpa only [sub_add_sub_cancel] using
      (h _ _ (a.act (safe_frame G)) (b.act (safe_frame G))).add (g _ _ a b)
  inv_mem' := by
    intro F h Q R a b
    change Keeps _ _ _ _ at h
    have h' := (h _ _ (a.act (safe_frame F⁻¹)) (b.act (safe_frame F⁻¹))).neg
    have e (w) : frame F⁻¹ w = (frame F w)⁻¹ := rfl
    simpa only [e, smul_inv_smul, neg_sub] using h'

variable {f : (Ω → Point I) → (Ω → Point I) → U.H ℝ}

open port

lemma move_iff {p : J ↪ I} {q : K ↪ I} (d : Apart p q) (A : Matrix K J (brushRing s)) :
    Move (stabilizer s z f) p q A ↔
      Keeps s z f fun w => shear d (mat A w) := by
  rw [Move, exists_prop_of_true d]
  change Keeps s z f _ ↔ _
  have e : frame (shear d A) = fun w => shear d (mat A w) :=
    funext fun w => Units.ext (map_val_shear d (read w) A)
  rw [e]

lemma keeps_swap [DecidableEq J] {p q : J ↪ I}
    (a : Open (stabilizer s z f) p q)
    (b : Open (stabilizer s z f) q p) :
    Keeps s z f fun _ => swap (a 0).apart := by
  have h := a.swap_mem b
  change Keeps _ _ _ _ at h
  have e : frame (s := s) (swap (a 0).apart) = fun _ => swap (a 0).apart :=
    funext fun w => Units.ext (map_val_swap _ (read w))
  rwa [e] at h

/-- A sequence of matrices certifies near-invariance under the corresponding shears. -/
def Cert (s z : U.H ℝ) (f : (Ω → Point I) → (Ω → Point I) → U.H ℝ)
    (p : J ↪ I) (q : K ↪ I) (A : Ω → Matrix K J ℂ) : Prop :=
  ∃ d : Apart p q, Keeps s z f fun w => shear d (A w)

lemma Cert.move {p : J ↪ I} {q : K ↪ I} {A : Matrix K J (brushRing s)}
    (c : Cert s z f p q (mat A)) : Move (stabilizer s z f) p q A :=
  (move_iff c.choose A).mpr c.choose_spec

lemma all {p : J ↪ I} {q : K ↪ I}
    (c : ∀ A, Budget s A → Cert s z f p q A) :
    Open (stabilizer s z f) p q := fun A => (c _ (budget_mat A)).move

variable [DecidableEq K] {p : J ↪ I} {q : K ↪ I}

lemma cols {t : Unit ↪ I} (a : Open (stabilizer s z f) p t)
    {X : Ω → Frame K} (g : Safe s X)
    (c : ∀ j, Cert s z f t q fun w => of fun i _ => (X w).val i j)
    (d : Apart p q) : Open (stabilizer s z f) p q := by
  obtain ⟨B,rfl⟩ := as_frame g
  refine a.post_cols B (fun j => Cert.move ?_) d
  have e : mat (B.val * put _ (one j)) =
      fun w => of fun i _ => (frame B w).val i j := by
    ext w i u
    rw [mat, map_apply, mul_put]
    rfl
  rw [e]
  exact c j

lemma rows {t : Unit ↪ I} (a : Open (stabilizer s z f) t p)
    {X : Ω → Frame K} (g : Safe s X)
    (c : ∀ i, Cert s z f q t fun w => of fun _ j => (X w).val i j)
    (d : Apart q p) : Open (stabilizer s z f) q p := by
  obtain ⟨B,rfl⟩ := as_frame g
  refine a.pre_rows B (fun i => Cert.move ?_) d
  have e : mat (port.get _ (one i) * B.val) =
      fun w => of fun _ j => (frame B w).val i j := by
    ext w u j
    rw [mat, map_apply, get_mul]
    rfl
  rw [e]
  exact c i

lemma post {t : K ↪ I} (a : Open (stabilizer s z f) p t)
    {X : Ω → Frame K} (g : Safe s X) (c : Cert s z f t q fun w => (X w).val)
    (d : Apart p q) : Open (stabilizer s z f) p q := by
  obtain ⟨B,rfl⟩ := as_frame g
  exact a.post_iso B (Cert.move c) d

lemma pre {t : K ↪ I} (a : Open (stabilizer s z f) t p)
    {X : Ω → Frame K} (g : Safe s X) (c : Cert s z f q t fun w => (X w).val)
    (d : Apart q p) : Open (stabilizer s z f) q p := by
  obtain ⟨B,rfl⟩ := as_frame g
  exact a.pre_iso B (Cert.move c) d

end brush

end OAI.NumberTheory.Langlands.BlochKato.Cal

/-! ## Comparison -/

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands.Cov _root_.Matrix Filter port brush
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {R J : Type}

def Tag.isC : Tag R J → Prop
  | .showM ⟨.d _ _, _⟩ => False
  | _ => True

variable {n : R → ℕ}
variable {Ω : Type} {U : UFrame Ω}
variable {I C : Type} [Fintype C] [DecidableEq C]

/-- A chart reading (e.g. distance or longitude increment). -/
abbrev FarRead (U : UFrame Ω) {κ : Type} (E : κ → Type) :=
  ∀ {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C],
    Layout E I C → (Ω → Point C) → (Ω → Point C) → U.H ℝ

/-- Near-invariance under some series of generating matrices. -/
structure FarStable (s z : U.H ℝ) (L : Layout (Tag.shape (J := J) n) I C)
    (f : (Ω → Point C) → (Ω → Point C) → U.H ℝ) : Prop where
  external {x y} (h : L.Free x) (g : L.Free y) (ne : x ≠ y)
    (A : Ω → Matrix Unit Unit ℂ) (b : Budget s A) :
    Cert s z f (one x) (one y) A
  column {x} (h : L.Free x) (early : L.late x = false) {t : Tag R J} {p}
    (c : t.isC) (hp : L.Has t p) :
    ∃ X : Ω → Frame (t.shape n), Safe s X ∧ ∀ j,
      Cert s z f (one x) p fun w => of fun i _ => (X w).val i j
  row {x} (h : L.Free x) (late : L.late x = true) {m p}
    (c : (Tag.showM m).isC) (hp : L.Has (.showM m) p) :
    ∃ X : Ω → Frame (m.shape n), Safe s X ∧ ∀ i,
      Cert s z f p (one x) fun w => of fun _ j => (X w).val i j
  dInput {r j l p q}
    (hp : L.Has (.aid r j l) p)
    (hq : L.Has (.showM ⟨.d r j, l⟩) q) :
    ∃ X : Ω → Frame (Sq (n r)), Safe s X ∧ Cert s z f p q (fun w => (X w).val)
  dOutput {r j l p q}
    (hp : L.Has (.showM ⟨.d r j, l⟩) p)
    (hq : L.Has (.showM ⟨.t r, 1⟩) q) :
    ∃ X : Ω → Frame (Sq (n r)), Safe s X ∧ Cert s z f p q (fun w => (X w).val)

namespace FarStable

variable {L : Layout (Tag.shape (J := J) n) I C} {s z : U.H ℝ}
variable {f : (Ω → Point C) → (Ω → Point C) → U.H ℝ}
variable (h : FarStable s z L f)
variable {x y : C} (hx : L.Free x) (hy : L.Free y) (d : x ≠ y)
variable (all : ∀ t, ∃ p, L.Has t p) {m : Marker R J}

include h hx hy d all

lemma open_in {p} (early : L.late y = false) (hp : L.Has (.showM m) p) :
    Open (stabilizer s z f) (one x) p := by
  have e := brush.all (h.external hx hy d)
  have col {t : Tag R J} {q} (c : t.isC) (g : L.Has t q) :
      Open (stabilizer s z f) (one x) q := by
    obtain ⟨_,a,b⟩ := h.column hy early c g
    exact brush.cols e a b (hx.apart g)
  rcases m with ⟨(_|⟨r,j⟩|_|_|_), l⟩
  case d =>
    obtain ⟨q,g⟩ := all (.aid r j l)
    obtain ⟨_,a,b⟩ := h.dInput g hp
    exact brush.post (col (t:=.aid r j l) trivial g) a b (hx.apart hp)
  all_goals exact col trivial hp

lemma open_out {p} (late : L.late y = true) (hp : L.Has (.showM m) p) :
    Open (stabilizer s z f) p (one x) := by
  have e := brush.all (h.external hy hx d.symm)
  have row {m : Marker R J} {q} (c : (Tag.showM m).isC) (g : L.Has (.showM m) q) :
      Open (stabilizer s z f) q (one x) := by
    obtain ⟨_,a,b⟩ := h.row hy late c g
    exact brush.rows e a b (hx.apart g).symm
  rcases m with ⟨(_|⟨r,j⟩|_|_|_), l⟩
  case d =>
    obtain ⟨q,g⟩ := all (.showM ⟨.t r,1⟩)
    obtain ⟨_,a,b⟩ := h.dOutput hp g
    exact brush.pre (row (m:=⟨.t r,1⟩) trivial g) a b (hx.apart hp).symm
  all_goals exact row trivial hp



omit hx hy d
variable {D : Type} [Fintype D] [DecidableEq D]

lemma swap {p q : D ↪ C}
    (covers : ∀ i, ∃ m r, L.Has (.showM m) r ∧ ∃ j, r j = p i)
    (free : ∀ i, L.Free (q i))
    (spare : ∀ b, ∃ y, L.Free y ∧ L.late y = b ∧ ∀ i, q i ≠ y) :
    ∃ d : Apart p q, Keeps s z f fun _ => port.swap d := by
  have a : Open (stabilizer s z f) p q := by
    refine Open.of_rows fun i => Open.of_cols fun j => ?_
    obtain ⟨_,free',l,d⟩ := spare true
    obtain ⟨m,r,g,k,e⟩ := covers j
    rw [←e]
    exact (h.open_out (free i) free' (d i) all l g).col (one k)
  have b : Open (stabilizer s z f) q p := by
    refine Open.of_cols fun i => Open.of_rows fun j => ?_
    obtain ⟨_,free',l,d⟩ := spare false
    obtain ⟨m,r,g,k,e⟩ := covers j
    rw [←e]
    exact (h.open_in (free i) free' (d i) all l g).row (one k)
  exact ⟨_, keeps_swap a b⟩

end FarStable

namespace FarRead
open Layout

variable {κ : Type} {E : κ → Type}

structure Pads (f : FarRead U E) : Prop where
  left {I C I' C' : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']
    (L : Layout E I C) (M : Layout E I' C') (Q P) :
    f (L.sum M) (fun w => (Q w).prod 1) (fun w => (P w).prod 1) = f L Q P
  right {I C I' C' : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']
    (L : Layout E I C) (M : Layout E I' C') (Q P) :
    f (L.sum M) (fun w => Point.prod 1 (Q w)) (fun w => Point.prod 1 (P w)) = f M Q P

/-- Comparison with external scalar layout at arbitrary tame covariance pairs. -/
lemma compare_outer [Finite R] [Finite J] {s z : U.H ℝ}
    {f : FarRead U (Tag.shape (J := J) n)}
    (pad : Pads f)
    (far : ∀ {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] L,
      FarStable s z L (f (I := I) (C := C) L))
    [Fintype I] [DecidableEq I]
    (L : Layout (Tag.shape (J := J) n) I C)
    (covers : ∀ i, ∃ m p, L.Has (.showM m) p ∧ ∃ j, p j = i)
    (late : C → Bool)
    {Q P : Ω → Point C} (a : Tame s Q) (b : Tame s P) :
    Negligible z (f (outer _ late) Q P - f L Q P) := by
  classical
  let := Fintype.ofFinite R
  let := Fintype.ofFinite J
  let E := Tag.shape (J := J) n
  let B := (full E).sum (outer E (id : Bool → Bool))
  let M := outer E late
  let L' := (L.sum M).sum B
  let K := (Σ t, E t) ⊕ Bool
  let p : C ↪ (C ⊕ C) ⊕ K := .trans .inl .inl
  let q : C ↪ (C ⊕ C) ⊕ K := .trans .inr .inl
  have all t : ∃ r, L'.Has t r := ⟨_, ((full_has E t).inl _).inr _⟩
  have cov i : ∃ m r, L'.Has (.showM m) r ∧ ∃ j, r j = p i := by
    obtain ⟨_,_,g,j,rfl⟩ := covers i
    exact ⟨_,_,(g.inl _).inl _, j, rfl⟩
  obtain ⟨d,h⟩ := (far L').swap (q := q) all cov
    (fun i => ((outer_free E late i).inr _).inl _)
    (fun b => ⟨_, ((outer_free E id b).inr _).inr _, rfl, fun i e => by cases e⟩)
  have e (X : Point C) : (swap d : Frame ((C ⊕ C) ⊕ K)) • ((X.prod 1).prod 1) =
      (Point.prod 1 X).prod 1 :=
    Padded.swap_smul d (Padded.id X).inl.inl (Padded.id X).inr.inl
  simpa only [e, L', pad.left, pad.right] using
    h _ _ ((a.prod (Tame.const 1)).prod (Tame.const 1))
      ((b.prod (Tame.const 1)).prod (Tame.const 1))

end FarRead

end OAI.NumberTheory.Langlands.BlochKato.Cal
