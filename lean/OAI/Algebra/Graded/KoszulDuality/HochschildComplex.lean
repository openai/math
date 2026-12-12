import Mathlib.Tactic.Abel
import OAI.Algebra.Graded.KoszulDuality.Coefficients

/-!
The bar differential on graded paths induces the Hochschild differential on cyclic words with
bimodule coefficients. Inserting units gives a homotopy to the normalized complex.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

section

/-! Based bigraded complexes. -/

abbrev Degree := ℤ × ℤ

abbrev homShift : Degree := (1, 0)

abbrev intShift (j : ℤ) : Degree := (0, j)

structure BasedComplex where
  B : Type
  degree : B → Degree
  d : B → Coefficients B
  degreeD (x : B) : SupportedOn (d x) (fun y => degree y = degree x + homShift)
  dd (x : B) : extend (d x) d = 0

instance : CoeSort BasedComplex Type := ⟨BasedComplex.B⟩

namespace BasedComplex

variable (G S T : BasedComplex)

def IsHomogeneous (w : Degree) (a : Coefficients G) := SupportedOn a (fun x => G.degree x = w)

theorem at_d {w : Degree} {a : Coefficients G} (h : G.IsHomogeneous w a) :
    G.IsHomogeneous (w + homShift) (extend a G.d) :=
  SupportedOn.extend fun x hx => (h x hx ▸ G.degreeD x)

theorem dd' (a : Coefficients G) : extend (extend a G.d) G.d = 0 := by simp [dd]

structure Map where
  m : G → Coefficients S
  degreeM (x : G) : S.IsHomogeneous (G.degree x) (m x)
  closed (x : G) : extend (m x) S.d = extend (G.d x) m

scoped infixr:25 " ⇝ₘ " => Map

def Id : G ⇝ₘ G where
  m := basisVec
  degreeM _ := SupportedOn.basisVec rfl
  closed _ := by simp

namespace Map
variable {G S T}

theorem at_m {f : G ⇝ₘ S} {w : Degree} {a : Coefficients G} (h : G.IsHomogeneous w a) :
    S.IsHomogeneous w (extend a f.m) :=
  SupportedOn.extend fun x hx => (h x hx ▸ f.degreeM x)

theorem closed' (f : G ⇝ₘ S) (a : Coefficients G) :
    extend (extend a f.m) S.d = extend (extend a G.d) f.m := by simp [closed]

end Map

structure Homotopy (f g : G ⇝ₘ S) where
  h : G → Coefficients S
  ht (x : G) : extend (h x) S.d + extend (G.d x) h = f.m x - g.m x

end BasedComplex

def sign (h : ℤ) : ℂ := (-1 : ℂ)^h

@[scoped simp] theorem sign_zero : sign 0 = 1 := by simp [sign]

@[scoped simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add (h k : ℤ) : sign (h + k) = sign h * sign k :=
  zpow_add₀ (by simp) _ _

@[scoped simp] theorem sign_sq (h : ℤ) : sign h * sign h = 1 := by
  simp [sign, ← mul_zpow]

namespace BasedComplex

variable (G S : BasedComplex)

def sign (x : G) := KoszulDuality.sign (G.degree x).1

theorem move_sign {X : Type} {a : Coefficients G} {w : Degree} (ha : G.IsHomogeneous w a)
    (f : G → Coefficients X) :
    (⨍ₘ x ← a, G.sign x • f x) = KoszulDuality.sign w.1 • extend a f := by
  rw [← extend_fsmul]
  exact extend_congr fun x hx => by rw [BasedComplex.sign,ha x hx]

theorem move_d {X : Type} (x : G) (f : G → Coefficients X) :
    (⨍ₘ u ← G.d x, G.sign u • f u) = - (G.sign x • extend (G.d x) f) := by
  rw [move_sign _ (G.degreeD x)]
  simp [homShift, BasedComplex.sign, sign_add]

abbrev tens : BasedComplex where
  B := G × S
  degree t := G.degree t.1 + S.degree t.2
  d t := (⨍ₘ u ← G.d t.1, ⌜(u, t.2)⌝) +
         G.sign t.1 • (⨍ₘ v ← S.d t.2, ⌜(t.1, v)⌝)
  degreeD t := by

    refine SupportedOn.add (SupportedOn.extend fun u hu => SupportedOn.basisVec ?_)
      (SupportedOn.smul _ (SupportedOn.extend fun v hv => SupportedOn.basisVec ?_))
    · dsimp; rw [G.degreeD _ u hu]; abel
    · dsimp; rw [S.degreeD _ v hv]; abel
  dd t := by
    rcases t with ⟨x, y⟩
    simp only [extend_add, extend_smul, extend_extend, extend_basisVec, extend_fadd, move_d,
        extend_fsmul,
      post% (@BasedComplex.dd)]
    rw [swap (S.d y) (G.d x)]
    simp

abbrev zeroDiff (B : Type) (wt : B → Degree) : BasedComplex where
  B := B
  degree := wt
  d _ := 0
  degreeD _ := SupportedOn.zero
  dd _ := by simp

end BasedComplex

end
noncomputable section

section

theorem intShift_add (p q : ℤ) : intShift (p + q) = intShift p + intShift q := by
  ext <;> simp [intShift]

structure PositiveCategory (I : Type) where
  A : I → I → Type
  q : ∀ {i j}, A i j → ℤ
  comp : ∀ {i j k}, A i j → A j k → Coefficients (A i k)
  one : ∀ i, A i i
  left {i j} (a : A i j) : comp (one i) a = ⌜a⌝
  right {i j} (a : A i j) : comp a (one j) = ⌜a⌝
  assoc {i j k l} (a : A i j) (b : A j k) (c : A k l) :
    (⨍ₘ u ← comp a b, comp u c) = extend (comp b c) (comp a)
  qcomp {i j k} (a : A i j) (b : A j k) :
    SupportedOn (comp a b) (fun u => q u = q a + q b)
  qone (i) : q (one i) = 0
  nonneg {i j} (a : A i j) : 0 ≤ q a
  homologyIso {i j} (a : A i j) (h : q a = 0) : i = j
  unique {i} (a : A i i) (h : q a = 0) : a = one i

attribute [scoped simp] PositiveCategory.left PositiveCategory.right PositiveCategory.qone

variable {I J : Type}

structure RightModule (C : PositiveCategory I) where
  G : I → BasedComplex
  act : ∀ {i j}, G i → C.A i j → Coefficients (G j)
  degree {i j} (x : G i) (a : C.A i j) :
    (G j).IsHomogeneous ((G i).degree x + intShift (C.q a)) (act x a)
  d {i j} (x : G i) (a : C.A i j) :
    extend (act x a) (G j).d = ⨍ₘ u ← (G i).d x, act u a
  one {i} (x : G i) : act x (C.one i) = ⌜x⌝
  assoc {i j k} (x : G i) (a : C.A i j) (b : C.A j k) :
    (⨍ₘ u ← act x a, act u b) = extend (C.comp a b) (act x)

structure LeftModule (C : PositiveCategory I) where
  G : I → BasedComplex
  act : ∀ {i j}, C.A i j → G j → Coefficients (G i)
  degree {i j} (a : C.A i j) (x : G j) :
    (G i).IsHomogeneous (intShift (C.q a) + (G j).degree x) (act a x)
  d {i j} (a : C.A i j) (x : G j) :
    extend (act a x) (G i).d = extend ((G j).d x) (act a)
  one {i} (x : G i) : act (C.one i) x = ⌜x⌝
  assoc {i j k} (a : C.A i j) (b : C.A j k) (x : G k) :
    (⨍ₘ u ← C.comp a b, act u x) = extend (act b x) (act a)

structure Bimodule (C : PositiveCategory I) (D : PositiveCategory J) where
  G : I → J → BasedComplex
  L : ∀ {i j k}, C.A i j → G j k → Coefficients (G i k)
  R : ∀ {i j k}, G i j → D.A j k → Coefficients (G i k)
  degreeL {i j k} (a : C.A i j) (x : G j k) :
    (G i k).IsHomogeneous (intShift (C.q a) + (G j k).degree x) (L a x)
  degreeR {i j k} (x : G i j) (a : D.A j k) :
    (G i k).IsHomogeneous ((G i j).degree x + intShift (D.q a)) (R x a)
  dL {i j k} (a : C.A i j) (x : G j k) :
    extend (L a x) (G i k).d = extend ((G j k).d x) (L a)
  dR {i j k} (x : G i j) (a : D.A j k) :
    extend (R x a) (G i k).d = ⨍ₘ u ← (G i j).d x, R u a
  oneL {i j} (x : G i j) : L (C.one i) x = ⌜x⌝
  oneR {i j} (x : G i j) : R x (D.one j) = ⌜x⌝
  LL {i j k l} (a : C.A i j) (b : C.A j k) (x : G k l) :
    (⨍ₘ u ← C.comp a b, L u x) = extend (L b x) (L a)
  RR {i j k l} (x : G i j) (a : D.A j k) (b : D.A k l) :
    (⨍ₘ u ← R x a, R u b) = extend (D.comp a b) (R x)

  LR {i j k l} (a : C.A i j) (x : G j k) (b : D.A k l) :
    (⨍ₘ u ← L a x, R u b) = extend (R x b) (L a)

attribute [scoped simp] RightModule.one LeftModule.one Bimodule.oneL Bimodule.oneR

variable {C : PositiveCategory I} {D : PositiveCategory J}

structure Bimodule.Map (P Q : Bimodule C D) where
  g : ∀ i j, BasedComplex.Map (P.G i j) (Q.G i j)
  left {i j k} (a : C.A i j) (x : P.G j k) :
    extend (P.L a x) (g i k).m = extend ((g j k).m x) (Q.L a)
  right {i j k} (x : P.G i j) (a : D.A j k) :
    extend (P.R x a) (g i k).m = ⨍ₘ u ← (g i j).m x, Q.R u a

abbrev PositiveCategory.hom (C : PositiveCategory I) (i j : I) : BasedComplex :=
  BasedComplex.zeroDiff (C.A i j) (fun a => intShift (C.q a))

abbrev PositiveCategory.delta (C : PositiveCategory I) : Bimodule C C where
  G := C.hom
  L := C.comp
  R := C.comp
  degreeL a b := (C.qcomp a b).mono fun _ h => (congrArg intShift h).trans (intShift_add ..)
  degreeR a b := (C.qcomp a b).mono fun _ h => (congrArg intShift h).trans (intShift_add ..)
  dL a b := by delta PositiveCategory.hom BasedComplex.zeroDiff; simp
  dR a b := by delta PositiveCategory.hom BasedComplex.zeroDiff; simp
  oneL := C.left
  oneR := C.right
  LL := C.assoc
  RR := C.assoc
  LR := C.assoc

abbrev Bimodule.rightModule (P : Bimodule C D) (i : I) : RightModule D :=
  ⟨P.G i, P.R, P.degreeR, P.dR, P.oneR, P.RR⟩

abbrev Bimodule.leftModule (P : Bimodule C D) (j : J) : LeftModule C :=
  ⟨fun i => P.G i j, P.L, P.degreeL, P.dL, P.oneL, P.LL⟩

abbrev externalTensor (N : LeftModule C) (M : RightModule D) : Bimodule C D where
  G i j := (N.G i).tens (M.G j)
  L a t := ⨍ₘ u ← N.act a t.1, ⌜(u, t.2)⌝
  R t a := ⨍ₘ u ← M.act t.2 a, ⌜(t.1, u)⌝
  degreeL a t := SupportedOn.extend fun u hu => SupportedOn.basisVec (by
    simp only [N.degree _ _ u hu, add_assoc])
  degreeR t a := SupportedOn.extend fun u hu => SupportedOn.basisVec (by
    simp only [M.degree _ _ u hu, add_assoc])
  oneL t := by simp
  oneR t := by simp
  LL a b t := by simp [post% (@LeftModule.assoc)]
  RR t a b := by simp [post% (@RightModule.assoc)]
  LR a t b := by simp; rw [swap]
  dL a t := by
    rcases t with ⟨x, y⟩
    delta BasedComplex.tens
    dsimp
    simp [post% (@LeftModule.d),
      BasedComplex.move_sign _ (N.degree a x)]
    rw [swap]
    rfl
  dR t a := by
    delta BasedComplex.tens
    dsimp
    simp [post% (@RightModule.d)]
    rw [swap]

end

noncomputable section

section

/-! Composable words and the internal bar differential (first internal face has sign -). -/

variable {I : Type}

inductive Path (C : PositiveCategory I) : I → I → Type
  | nil {i} : Path C i i
  | cons {i j k} : C.A i j → Path C j k → Path C i k

namespace Path

variable {C : PositiveCategory I} {i j k l : I}

def len {i j : I} : Path C i j → ℕ
  | nil => 0
  | cons _ p => p.len + 1

def intDegree {i j : I} : Path C i j → ℤ
  | nil => 0
  | cons a p => C.q a + p.intDegree

def Positive {i j : I} : Path C i j → Prop
  | nil => True
  | cons a p => 0 < C.q a ∧ p.Positive

def sign (p : Path C i j) := KoszulDuality.sign p.len

def degree (p : Path C i j) : Degree := (-p.len, p.intDegree)

attribute [scoped simp] len intDegree Positive

theorem len_le_intDegree (p : Path C i j) (hp : p.Positive) : p.len ≤ p.intDegree := by
  induction p with
  | nil => simp
  | cons a p h =>
    simp at hp ⊢
    have := h hp.2
    omega

def join {i j : I} : Path C i j → Path C j k → Path C i k
  | nil, r => r
  | cons a p, r => cons a (p.join r)

@[scoped simp] theorem nil_join (p : Path C i j) : nil.join p = p := rfl

@[scoped simp] theorem cons_join (a : C.A i j) (p : Path C j k) (r : Path C k l) :
    (cons a p).join r = cons a (p.join r) := rfl

@[scoped simp] theorem join_nil (p : Path C i j) : p.join nil = p := by
  induction p <;> simp [*]

@[scoped simp] theorem join_join (p : Path C i j) (r : Path C j k) (t : Path C k l) :
    (p.join r).join t = p.join (r.join t) := by
  induction p <;> simp [*]

@[scoped simp] theorem intDegree_join (p : Path C i j) (r : Path C j k) :
    (p.join r).intDegree = p.intDegree + r.intDegree := by induction p <;> simp [*, add_assoc]

@[scoped simp] theorem len_join (p : Path C i j) (r : Path C j k) :
    (p.join r).len = p.len + r.len := by
  induction p <;> simp [*, add_assoc, Nat.add_comm 1]

@[scoped simp] theorem positive_join (p : Path C i j) (r : Path C j k) :
    (p.join r).Positive ↔ p.Positive ∧ r.Positive := by induction p <;> simp [*, and_assoc]

def snoc (p : Path C i j) (a : C.A j k) : Path C i k := p.join (cons a nil)

theorem cons_snoc (a : C.A i j) (p : Path C j k) (b : C.A k l) :
    (cons a p).snoc b = cons a (p.snoc b) := rfl

@[scoped simp] theorem len_snoc (p : Path C i j) (a : C.A j k) :
    (p.snoc a).len = p.len + 1 := by simp [snoc]

@[scoped simp] theorem intDegree_snoc (p : Path C i j) (a : C.A j k) :
    (p.snoc a).intDegree = p.intDegree + C.q a := by simp [snoc]

@[scoped simp] theorem positive_snoc (p : Path C i j) (a : C.A j k) :
    (p.snoc a).Positive ↔ p.Positive ∧ 0 < C.q a := by simp [snoc]

@[scoped simp] theorem sign_nil : (nil : Path C i i).sign = 1 := by simp [Path.sign]

@[scoped simp] theorem sign_cons (a : C.A i j) (p : Path C j k) :
    (cons a p).sign = -p.sign := by simp [Path.sign,sign_add]

@[scoped simp] theorem sign_snoc (p : Path C i j) (a : C.A j k) :
    (p.snoc a).sign = -p.sign := by simp [Path.sign,sign_add]

@[scoped simp] theorem sign_sq (p : Path C i j) : p.sign * p.sign = 1 := KoszulDuality.sign_sq _

@[elab_as_elim]
theorem casesSnoc {motive : ∀ {k}, Path C i k → Prop}
    (nil : motive Path.nil)
    (snoc : ∀ {j k} (p : Path C i j) (a : C.A j k), motive (p.snoc a)) :
    ∀ {k}, (p : Path C i k) → motive p := by
  intro k p
  suffices ∀ {j k} (r : Path C j k), ∀ p : Path C i j, motive p → motive (p.join r) from
    this p Path.nil nil
  intro j k r
  induction r with
  | nil => simp
  | cons a r h =>
    intro t _
    simpa [Path.snoc] using h _ (snoc t a)

inductive Tail (C : PositiveCategory I) : I → I → Type
  | nil {i : I} : Tail C i i
  | mk {i j k : I} : Path C i j → C.A j k → Tail C i k

def tail {i j : I} : Path C i j → Tail C i j
  | nil => .nil
  | cons a r => match r.tail with
    | .nil => .mk nil a
    | .mk p b => .mk (cons a p) b

@[scoped simp] theorem tail_snoc (p : Path C i j) (a : C.A j k) :
    (p.snoc a).tail = .mk p a := by
  induction p with
  | nil => rfl
  | cons b p h => rw [cons_snoc, tail, h]

def front : C.A i j → Path C j k → Coefficients (Path C i k)
  | _, nil => 0
  | a, cons b p => ⨍ₘ u ← C.comp a b, ⌜cons u p⌝

@[scoped simp] theorem front_nil (a : C.A i j) : front a nil = 0 := rfl

@[scoped simp] theorem front_cons (a : C.A i j) (b : C.A j k) (p : Path C k l) :
    front a (cons b p) = ⨍ₘ u ← C.comp a b, ⌜cons u p⌝ := rfl

def μ {i j : I} : Path C i j → Coefficients (Path C i j)
  | nil => 0
  | cons a p => -front a p - (⨍ₘ r ← μ p, ⌜cons a r⌝)

theorem front_front (a : C.A i j) (b : C.A j k) (p : Path C k l) :
    (⨍ₘ u ← C.comp a b, front u p) = extend (front b p) (front a) := by
  cases p <;> simp [post% (@PositiveCategory.assoc)]

theorem front_μ (a : C.A i j) (p : Path C j k) :
    extend (front a p) μ = extend p.μ (front a) := by
  cases p with
  | nil => simp [μ]
  | cons b p =>
    simp [μ, front_front]
    rw [swap (C.comp a b)]

theorem μμ (p : Path C i j) : extend p.μ μ = 0 := by
  induction p with
  | nil => simp [μ]
  | cons a p ih =>
    simp [μ, front_μ, post% ih]

theorem len_intDegree_μ (p : Path C i j) :
    SupportedOn p.μ (fun r => p.len = r.len + 1 ∧ p.intDegree = r.intDegree ∧
      (p.Positive → r.Positive) ∧ (p.len = 1 → False)) := by
  induction p with
  | nil => exact SupportedOn.zero
  | cons a p ih =>
    rw [μ]
    refine SupportedOn.sub (SupportedOn.neg ?_) (SupportedOn.extend ?_)
    · cases p with
      | nil => exact SupportedOn.zero
      | cons b p =>
        refine SupportedOn.extend fun u hu => SupportedOn.basisVec ?_
        simp [C.qcomp a b u hu]
        grind
    · intro r hr
      obtain ⟨l, c, g, w⟩ := ih r hr
      exact SupportedOn.basisVec (by simp [l, c]; exact fun h t => ⟨h, g t⟩)

theorem move_μ {V : Type} [AddCommGroup V] [Module ℂ V] (p : Path C i j) (f : Path C i j → V) :
    (⨍ₘ r ← p.μ, r.sign • f r) = -(p.sign • extend p.μ f) := by
  rw [← neg_smul, ← extend_fsmul]
  refine extend_congr fun r hr => ?_
  simp [Path.sign, (p.len_intDegree_μ _ hr).1, sign_add]

theorem snoc_front {m} (a : C.A i j) (p : Path C j k) (b : C.A k l) (c : C.A l m) :
    (⨍ₘ r ← front a (p.snoc b), ⌜r.snoc c⌝) = front a ((p.snoc b).snoc c) := by
  cases p <;> simp [snoc]

theorem μ_snoc (p : Path C i j) (a : C.A j k) (b : C.A k l) :
    ((p.snoc a).snoc b).μ =
    (⨍ₘ r ← (p.snoc a).μ, ⌜r.snoc b⌝) - p.sign • (⨍ₘ u ← C.comp a b, ⌜p.snoc u⌝) := by
  induction p with
  | nil => simp [snoc, μ]
  | cons x p ih =>
    simp [cons_snoc, μ, ih, snoc_front]
    abel

end Path

end

noncomputable section

section

/-! Hochschild chains with a complex of bimodules as coefficient. -/

variable {I : Type} {C : PositiveCategory I} {i j k l : I}

namespace Hochschild

open Path

/-- Basis of unnormalized chains. -/
inductive CyclicBasis (P : Bimodule C C) where
  | w {i j : I} : P.G i j → Path C j i → CyclicBasis P

export CyclicBasis (w)

variable {P : Bimodule C C}

def CyclicBasis.len : CyclicBasis P → ℕ
  | w _ p => p.len

def CyclicBasis.Positive : CyclicBasis P → Prop
  | w _ p => p.Positive

def degree : CyclicBasis P → Degree
  | w x p => (P.G ..).degree x + p.degree

def verticalDiff : CyclicBasis P → Coefficients (CyclicBasis P)
  | w x p => p.sign • (⨍ₘ u ← (P.G ..).d x, ⌜w u p⌝)

def innerDiff : CyclicBasis P → Coefficients (CyclicBasis P)
  | w x p => ⨍ₘ r ← p.μ, ⌜w x r⌝

def left : CyclicBasis P → Coefficients (CyclicBasis P)
  | w _ nil => 0
  | w x (cons a p) => ⨍ₘ u ← P.R x a, ⌜w u p⌝

def rear (x : P.G i j) : Tail C j i → Coefficients (CyclicBasis P)
  | .nil => 0
  | .mk p a => - (p.sign • (⨍ₘ u ← P.L a x, ⌜w u p⌝))

def right : CyclicBasis P → Coefficients (CyclicBasis P)
  | w x p => rear x p.tail

def d (y : CyclicBasis P) : Coefficients (CyclicBasis P) :=
  verticalDiff y + innerDiff y + left y + right y

theorem left_nil (x : P.G i i) : left (w x nil) = 0 := rfl

theorem left_cons (x : P.G i j) (a : C.A j k) (p : Path C k i) :
    left (w x (cons a p)) = ⨍ₘ u ← P.R x a, ⌜w u p⌝ := rfl

theorem right_nil (x : P.G i i) : right (w x nil) = 0 := rfl

theorem right_snoc (x : P.G i j) (p : Path C j k) (a : C.A k i) :
    right (w x (p.snoc a)) = -(p.sign • (⨍ₘ u ← P.L a x, ⌜w u p⌝)) := by
  rw [right, tail_snoc, rear]

private theorem verticalDiff_sq (y : CyclicBasis P) : extend (verticalDiff y) verticalDiff = 0 := by
  cases y
  simp [verticalDiff, post% (@BasedComplex.dd)]

private theorem innerDiff_sq (y : CyclicBasis P) : extend (innerDiff y) innerDiff = 0 := by
  cases y
  simp [innerDiff, post% (@Path.μμ)]

private theorem innerDiff_verticalDiff (y : CyclicBasis P) :
    extend (innerDiff y) verticalDiff = -extend (verticalDiff y) innerDiff := by
  cases y
  simp [innerDiff, verticalDiff, move_μ]
  rw [swap]

private theorem left_verticalDiff (y : CyclicBasis P) :
    extend (left y) verticalDiff = - extend (verticalDiff y) left := by
  cases y with
  | w x p => cases p <;> simp [verticalDiff,left_nil,left_cons,post% (@Bimodule.dR)]

private theorem right_verticalDiff (y : CyclicBasis P) :
    extend (right y) verticalDiff = - extend (verticalDiff y) right := by
  cases y with
  | w x p =>
    induction p using casesSnoc with
    | nil => simp [right_nil,verticalDiff]
    | snoc p a => simp [right_snoc,verticalDiff,post% (@Bimodule.dL)]

private theorem left_right (y : CyclicBasis P) :
    extend (left y) right = - extend (right y) left := by
  cases y with
  | w x p =>
    cases p with
    | nil => simp [left_nil,right_nil]
    | cons a p =>
      induction p using casesSnoc with
      | nil =>
        rw [left_cons]
        rw [show cons a nil = nil.snoc a from rfl, right_snoc]
        simp [left_nil, right_nil]
      | snoc p b =>
        rw [left_cons, ← cons_snoc, right_snoc]
        simp [right_snoc, left_cons, post% (@Bimodule.LR)]

private theorem left_innerDiff (y : CyclicBasis P) :
    extend (innerDiff y) left = -extend (left y) innerDiff - extend (left y) left := by
  cases y with
  | w x p =>
    cases p with
    | nil => simp [innerDiff,left_nil,μ]
    | cons a p =>
      simp [innerDiff, μ, left_cons]
      rw [swap p.μ]
      cases p <;> simp [left_nil, left_cons, post% (@Bimodule.RR)]
      abel

private theorem right_innerDiff (y : CyclicBasis P) :
    extend (innerDiff y) right = -extend (right y) innerDiff - extend (right y) right := by
  cases y with
  | w x p =>
    induction p using casesSnoc with
    | nil => simp [right_nil,innerDiff,μ]
    | snoc p b =>
      induction p using casesSnoc with
      | nil =>
        simp [right_snoc, right_nil, innerDiff]
        simp [Path.snoc, μ]
      | snoc p a =>
        simp [μ_snoc, innerDiff, right_snoc, post% (@Bimodule.LL), move_μ]
        rw [swap]

theorem dd (y : CyclicBasis P) : extend (d y) d = 0 := by
  change extend (d y) (fun z => ((verticalDiff z + innerDiff z) + left z) + right z) = 0
  rw [extend_fadd, extend_fadd, extend_fadd, d]
  simp only [extend_add, verticalDiff_sq, innerDiff_sq, innerDiff_verticalDiff, left_verticalDiff,
      right_verticalDiff, left_right, left_innerDiff, right_innerDiff]
  abel

def FaceDegree (y : CyclicBasis P) (z : CyclicBasis P) : Prop :=
  Hochschild.degree z = Hochschild.degree y + homShift ∧ y.len = z.len + 1 ∧
    (y.Positive → z.Positive)

theorem faceDegree_innerDiff (y : CyclicBasis P) : SupportedOn (innerDiff y) (FaceDegree y) := by
  cases y with
  | w x p =>
    refine SupportedOn.extend fun r hr => SupportedOn.basisVec ⟨?_, ?_, ?_⟩
    · simp only [Hochschild.degree, Path.degree, (p.len_intDegree_μ _ hr).1,
          (p.len_intDegree_μ _ hr).2.1]
      ext <;> simp [homShift]; omega
    · exact (p.len_intDegree_μ _ hr).1
    · exact (p.len_intDegree_μ _ hr).2.2.1

theorem faceDegree_left (y : CyclicBasis P) : SupportedOn (left y) (FaceDegree y) := by
  cases y with
  | w x p =>
    cases p with
    | nil => exact SupportedOn.zero
    | cons a p =>
      rw [left_cons]
      refine SupportedOn.extend fun u hu => SupportedOn.basisVec ⟨?_, rfl, fun h => h.2⟩
      simp [Hochschild.degree, P.degreeR _ _ u hu, Path.degree]
      ext <;> simp [intShift, homShift] <;> omega

theorem faceDegree_right (y : CyclicBasis P) : SupportedOn (right y) (FaceDegree y) := by
  cases y with
  | w x p =>
    induction p using casesSnoc with
    | nil => exact SupportedOn.zero
    | snoc p a =>
      rw [right_snoc]
      refine SupportedOn.neg (SupportedOn.smul _ (SupportedOn.extend fun u hu =>
        SupportedOn.basisVec ⟨?_, len_snoc p a, fun h => ((positive_snoc ..).1 h).1⟩))
      simp [Hochschild.degree, P.degreeL _ _ u hu, Path.degree]
      ext <;> simp [intShift, homShift] <;> omega

theorem lower (y : CyclicBasis P) : SupportedOn (d y - verticalDiff y) (FaceDegree y) := by
  rw [show d y - verticalDiff y = innerDiff y + left y + right y by unfold d; abel]
  exact ((faceDegree_innerDiff y).add (faceDegree_left y)).add (faceDegree_right y)

theorem degree_v (y : CyclicBasis P) : SupportedOn (verticalDiff y)
    (fun z => Hochschild.degree z = Hochschild.degree y + homShift ∧ y.len = z.len ∧
        (y.Positive → z.Positive)) := by
  cases y with
  | w x p =>
    exact SupportedOn.smul _ (SupportedOn.extend fun u hu =>
      SupportedOn.basisVec ⟨by rw [Hochschild.degree,Hochschild.degree,(P.G ..).degreeD _ u hu]; abel, rfl, id⟩)

abbrev bar (P : Bimodule C C) : BasedComplex where
  B := CyclicBasis P
  degree := Hochschild.degree
  d := d
  dd := dd
  degreeD y := by
    rw [← sub_add_cancel (d y) (verticalDiff y)]
    exact ((lower y).mono fun _ h => h.1).add ((degree_v y).mono fun _ h => h.1)

end Hochschild

end

noncomputable section

/-! Normalization deformation retract, by doubling first degenerate slot. -/

variable {I : Type} {C : PositiveCategory I} {i j k l : I}

namespace Path

@[scoped simp] theorem sign_join (p : Path C i j) (r : Path C j k) :
    (p.join r).sign = p.sign * r.sign := by simp [Path.sign,sign_add]

def term (p : Path C i j) : ℂ := if p.len = 0 then 1 else 0

@[scoped simp] theorem term_nil : (nil : Path C i i).term = 1 := by simp [term]

@[scoped simp] theorem term_cons (a : C.A i j) (p : Path C j k) :
    (cons a p).term = 0 := by simp [term]

@[scoped simp] theorem term_snoc (p : Path C i j) (a : C.A j k) :
    (p.snoc a).term = 0 := by simp [term]

def insertUnit (p : Path C i j) (r : Path C j k) := p.join (cons (C.one _) r)

@[scoped simp] theorem nil_insertUnit (r : Path C i j) : nil.insertUnit r = cons (C.one i) r := rfl

@[scoped simp] theorem cons_insertUnit (a : C.A i j) (p : Path C j k) (r : Path C k l) :
    (cons a p).insertUnit r = cons a (p.insertUnit r) := rfl

theorem sign_insertUnit (p : Path C i j) (r : Path C j k) :
    (p.insertUnit r).sign = -(p.sign * r.sign) := by simp [insertUnit]

theorem insertUnit_nil (p : Path C i j) : p.insertUnit nil = p.snoc (C.one _) := rfl

theorem insertUnit_snoc (p : Path C i j) (r : Path C j k) (a : C.A k l) :
    p.insertUnit (r.snoc a) = (p.insertUnit r).snoc a := by simp [insertUnit,snoc]

theorem μ_insertUnit (p : Path C i j) (r : Path C j k) :
    (p.insertUnit r).μ =
    (⨍ₘ u ← p.μ, ⌜u.insertUnit r⌝) -
      p.sign • (⨍ₘ v ← r.μ, ⌜p.insertUnit v⌝) +
      p.sign • (r.term - p.term) • ⌜p.join r⌝ := by
  induction p with
  | nil =>
    cases r <;> simp [μ]
    abel
  | cons a p h =>
    rw [cons_insertUnit, μ, h]
    cases p <;> simp [μ, sub_smul] <;> abel

def degeneracy {i j : I} : Path C i j → Coefficients (Path C i j)
  | nil => 0
  | cons a p =>
      if C.q a = 0 then ⌜cons a (cons (C.one _) p)⌝
      else -(⨍ₘ u ← degeneracy p, ⌜cons a u⌝)

theorem degeneracy_positive (p : Path C i j) (hp : p.Positive) : p.degeneracy = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [degeneracy, ite_eq_right hp.1.ne', ih hp.2, extend_zero, neg_zero]

theorem degeneracy_insertUnit (p : Path C i j) (hp : p.Positive) (r : Path C j k) :
    (p.insertUnit r).degeneracy = p.sign • ⌜p.insertUnit (cons (C.one _) r)⌝ := by
  induction p with
  | nil => simp [degeneracy]
  | cons a p ih => simp [degeneracy,hp.1.ne',ih hp.2]

theorem first_insertUnit (p : Path C i j) (hn : ¬p.Positive) :
    ∃ (k : I) (u : Path C i k) (r : Path C k j), u.Positive ∧ p = u.insertUnit r := by
  induction p with
  | nil => exact absurd trivial hn
  | @cons i s j a p ih =>
    rcases (C.nonneg a).eq_or_lt with h|h
    · obtain rfl := C.homologyIso a h.symm
      obtain rfl := C.unique a h.symm
      exact ⟨_, nil, p, trivial, rfl⟩
    obtain ⟨k, u, r, hu, rfl⟩ := ih (fun hp => hn ⟨h, hp⟩)
    exact ⟨k, cons a u, r, ⟨h, hu⟩, rfl⟩

end Path

namespace Hochschild

open Path

variable {P : Bimodule C C}

private def top : (x : P.G i j) → Path C j k → Path C k i → Coefficients (CyclicBasis P)
  | _, nil, _ => 0
  | x, cons a p, r => ⨍ₘ y ← P.R x a, ⌜w y (p.insertUnit r)⌝

private def lastFaceAux : (x : P.G i j) → Path C j k → Tail C k i → Coefficients (CyclicBasis P)
  | _, _, .nil => 0
  | x, p, .mk r a => -r.sign • (⨍ₘ y ← P.L a x, ⌜w y (p.insertUnit r)⌝)

private def lastFace (x : P.G i j) (p : Path C j k) (r : Path C k i) :=
  lastFaceAux x p r.tail

private theorem left_insertUnit (x : P.G i j) (p : Path C j k) (r : Path C k i) :
    left (w x (p.insertUnit r)) =
      top x p r + p.sign • p.term • ⌜w x (p.join r)⌝ := by
  cases p <;> simp [left_cons, top]

private theorem right_insertUnit (x : P.G i j) (p : Path C j k) (r : Path C k i) :
    right (w x (p.insertUnit r)) =
      -p.sign • (lastFace x p r + r.term • ⌜w x (p.join r)⌝) := by
  induction r using casesSnoc with
  | nil =>
    rw [insertUnit_nil, right_snoc]
    simp [lastFace, tail, lastFaceAux]
  | snoc r a =>
    rw [insertUnit_snoc, right_snoc]
    simp [lastFace, lastFaceAux, sign_insertUnit, mul_smul]

private def leftTerm (x : P.G i j) (p : Path C j k) (r : Path C k i) :=
  top x p r + (⨍ₘ u ← p.μ, ⌜w x (u.insertUnit r)⌝)

private def rightTerm (x : P.G i j) (p : Path C j k) (r : Path C k i) :=
  lastFace x p r + (⨍ₘ v ← r.μ, ⌜w x (p.insertUnit v)⌝)

private theorem diff_insertUnit (x : P.G i j) (p : Path C j k) (r : Path C k i) :
    d (w x (p.insertUnit r)) =
      verticalDiff (w x (p.insertUnit r)) + leftTerm x p r - p.sign • rightTerm x p r := by
  simp [d, left_insertUnit, right_insertUnit, innerDiff, μ_insertUnit, leftTerm, rightTerm,
      sub_smul, smul_sub, smul_add]
  abel

def insertUnit : CyclicBasis P → Coefficients (CyclicBasis P)
  | w x p => ⨍ₘ r ← p.degeneracy, ⌜w x r⌝

theorem insertUnit_gap (x : P.G i j) (p : Path C j k) (hp : p.Positive)
    (r : Path C k i) :
    Hochschild.insertUnit (w x (p.insertUnit r)) = p.sign • ⌜w x
      (p.insertUnit (cons (C.one _) r))⌝ := by
  simp [Hochschild.insertUnit, degeneracy_insertUnit p hp]

private theorem leftTerm_insertUnit (x : P.G i j) (p : Path C j k) (hp : p.Positive)
    (r : Path C k i) :
    extend (leftTerm x p r) Hochschild.insertUnit = -p.sign • leftTerm x p (cons (C.one _) r) := by
  unfold leftTerm
  rw [extend_add, smul_add]
  congr 1
  · cases p with
    | nil => simp [top]
    | cons a p =>
      simp only [top, extend_extend, extend_basisVec, insertUnit_gap _ p hp.2, sign_cons,
        extend_fsmul, neg_neg]

  · simp only [extend_extend, extend_basisVec]
    rw [← extend_fsmul]
    refine extend_congr fun u hu => ?_
    obtain ⟨h, _, e, _⟩ := p.len_intDegree_μ _ hu
    rw [insertUnit_gap x u (e hp)]
    simp [Path.sign, h, sign_add]

private theorem rightTerm_insertUnit (x : P.G i j) (p : Path C j k) (hp : p.Positive)
    (r : Path C k i) :
    extend (rightTerm x p r) Hochschild.insertUnit =
      -p.sign • (rightTerm x p (cons (C.one _) r) + ⌜w x (p.insertUnit r)⌝) := by
  have unit : front (C.one k) r = (1 - r.term) • ⌜r⌝ := by
    cases r <;> simp
  rw [rightTerm, rightTerm, μ, unit]
  simp only [extend_add, extend_extend, extend_basisVec, extend_sub, extend_neg,
    extend_smul, insertUnit_gap _ p hp, extend_fsmul]
  clear unit
  induction r using casesSnoc with
  | nil =>
    rw [show lastFace x p (cons _ nil) = lastFace x p (nil.snoc (C.one _)) by rfl]
    simp [lastFace, tail, lastFaceAux]
  | snoc r a =>
    rw [show lastFace x p (cons _ (r.snoc a)) = lastFace x p ((cons (C.one _) r).snoc a) by rfl]
    simp [lastFace, lastFaceAux, insertUnit_gap _ p hp]

    rw [smul_comm r.sign p.sign, smul_sub, smul_neg]
    abel

theorem homotopy_degenerate (y : CyclicBasis P) (hn : ¬ y.Positive) :
    extend (Hochschild.insertUnit y) d + extend (d y) Hochschild.insertUnit = ⌜y⌝ := by
  cases y with
  | w x v =>
    obtain ⟨_, p, r, hp, rfl⟩ := first_insertUnit v hn
    rw [insertUnit_gap x p hp, extend_smul, extend_basisVec,
      diff_insertUnit x p (cons _ r), diff_insertUnit x p r, extend_sub, extend_add, extend_smul,
      leftTerm_insertUnit _ p hp, rightTerm_insertUnit _ p hp]
    simp [verticalDiff, sign_insertUnit, insertUnit_gap _ p hp, smul_add, smul_sub,
      mul_smul, smul_comm r.sign p.sign]

    simp only [← mul_smul p.sign p.sign, p.sign_sq, one_smul]
    abel

theorem normalized_d (y : CyclicBasis P) (hy : y.Positive) :
    SupportedOn (d y) CyclicBasis.Positive := by
  rw [← sub_add_cancel (d y) (verticalDiff y)]
  exact ((lower y).mono fun _ h => h.2.2 hy).add ((degree_v y).mono fun _ h => h.2.2 hy)

theorem insertUnit_normalized (y : CyclicBasis P) (hy : y.Positive) :
    Hochschild.insertUnit y = 0 := by
  cases y with
  | w x p => simp [Hochschild.insertUnit,degeneracy_positive _ hy]

open scoped Classical

def norm (y : CyclicBasis P) := if y.Positive then ⌜y⌝ else 0

theorem norm_normalized (y : CyclicBasis P) (hy : y.Positive) : norm y = ⌜y⌝ := ite_eq_left hy

theorem norm_degenerate (y : CyclicBasis P) (hy : ¬y.Positive) : norm y = 0 := ite_eq_right hy

theorem homotopy (y : CyclicBasis P) :
    extend (Hochschild.insertUnit y) d + extend (d y) Hochschild.insertUnit = ⌜y⌝ - norm y := by
  by_cases h : y.Positive
  · rw [norm_normalized _ h, insertUnit_normalized _ h, sub_self, extend_zero, zero_add]
    rw [← extend_const_zero (d y)]
    exact extend_congr fun _ hz => insertUnit_normalized _ (normalized_d y h _ hz)
  rw [norm_degenerate _ h, sub_zero]
  exact homotopy_degenerate y h

theorem norm_d (y : CyclicBasis P) : extend (norm y) d = extend (d y) norm := by
  have e (z : CyclicBasis P) :
      norm z = ⌜z⌝ - extend (Hochschild.insertUnit z) d - extend (d z) insertUnit := by
    rw [sub_sub, homotopy, sub_sub_cancel]
  rw [show norm = _ from funext e]
  simp [dd, post% (@dd)]

theorem degenerate_d (y : CyclicBasis P) (hy : ¬y.Positive) :
    SupportedOn (d y) (fun z => ¬z.Positive) := by
  intro z hz hg
  have h := norm_d y
  rw [norm_degenerate y hy, extend_zero] at h
  have h := congrArg (fun a => a z) h
  rw [extend_apply] at h
  have c (x : CyclicBasis P) : norm x z = (⌜x⌝ : Coefficients (CyclicBasis P)) z := by
    by_cases p : x.Positive
    · rw [norm_normalized _ p]
    rw [norm_degenerate _ p, basisVec_ne (fun e : x = z => p (e ▸ hg))]
    rfl
  simp only [c, ← extend_apply (d y) basisVec z, extend_id] at h
  exact hz h.symm

end Hochschild

end

end

end

end

end

end OAI.Algebra.Graded.KoszulDuality
