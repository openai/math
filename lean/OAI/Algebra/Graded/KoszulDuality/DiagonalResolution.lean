import OAI.Algebra.Graded.KoszulDuality.BarResolution

/-!
A semifree bar resolution of the diagonal bimodule computes the Hochschild complex via the
augmentation pairing.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open BasedComplex Path Hochschild BarProduct
variable {I : Type} {C : PositiveCategory I}

/-- Basis freely acted on, with generator-height filtration. -/
structure SemifreeBasis (M : RightModule C) where
  S : I → Type
  f : ∀ {i j}, S i → C.A i j → M.G j
  inv : ∀ {j}, M.G j → (Σ i, S i × C.A i j)
  invf {i j} (s : S i) (a : C.A i j) : inv (f s a) = ⟨i, s, a⟩
  finv {j} (x : M.G j) : f (inv x).2.1 (inv x).2.2 = x
  height : ∀ {i}, M.G i → ℕ
  act {i j k} (s : S i) (a : C.A i j) (b : C.A j k) :
    M.act (f s a) b = ⨍ₘ u ← C.comp a b, ⌜f s u⌝
  height_act {i j} (s : S i) (a : C.A i j) :
    height (f s a) = height (f s (C.one _))
  lower {i} (x : M.G i) : SupportedOn ((M.G i).d x) (fun u => height u < height x)

variable {i j k l : I} {M : RightModule C} {N : LeftModule C}

namespace SemifreeBasis

variable (t : SemifreeBasis M)

def gen (s : t.S i) := t.f s (C.one _)

theorem acts (s : t.S i) (a : C.A i j) : M.act (t.gen s) a = ⌜t.f s a⌝ := by
  simp [gen, t.act]

theorem all_f (x : M.G j) : ∃ (i : I) (s : t.S i) (a : C.A i j), x = t.f s a :=
  ⟨_, _, _, (t.finv x).symm⟩

def h : Word M N → Coefficients (Word M N)
  | barWord x p y => ⌜barWord (t.gen (t.inv x).2.1) (cons (t.inv x).2.2 p) y⌝

theorem h_f (s : t.S i) (a : C.A i j) (p : Path C j k) (y : N.G k) :
    t.h (barWord (t.f s a) p y) = ⌜barWord (t.gen s) (cons a p) y⌝ := by
  change ⌜barWord (t.gen (t.inv (t.f s a)).2.1) (cons _ p) y⌝ = _
  rw [t.invf]

def rank : Word M N → ℕ | barWord x _ _ => t.height x

private def moduleDiff : Word M N → Coefficients (Word M N)
  | barWord x p y => p.sign • (N.G _).sign y • (⨍ₘ u ← (M.G _).d x, ⌜barWord u p y⌝)

private theorem loss_eq (x : M.G i) (p : Path C i j) (y : N.G j) :
    moduleDiff (barWord x p y) = p.sign • (N.G _).sign y •
      (⨍ₘ u ← (M.G _).d x, ⌜barWord u p y⌝) := rfl

private theorem loss_lower (z : Word M N) :
    SupportedOn (moduleDiff z) (fun b => t.rank b < t.rank z) := by
  induction z using barWord_cases
  rw [loss_eq]
  exact SupportedOn.smul _ (SupportedOn.smul _ (SupportedOn.extend fun u hu => SupportedOn.basisVec
        (t.lower _ u hu)))

theorem h_rank (z : Word M N) :
    SupportedOn (t.h z) (fun b => t.rank b = t.rank z) := by
  induction z using barWord_cases with
  | word x p y =>
    obtain ⟨_, s, a, rfl⟩ := t.all_f x
    rw [h_f]; exact SupportedOn.basisVec (t.height_act s a).symm

variable {G : BasedComplex} (f : Fold M N G)
  (spl : G → Coefficients (Word M N))
  (law : ∀ {i : I} (y : N.G i) (s : t.S i),
    extend (f.pair y (t.gen s)) spl = ⌜barWord (t.gen s) nil y⌝)

include law

private theorem side (s : t.S i) (a : C.A i j) (p : Path C j k) (y : N.G k) :
    right (barWord (t.gen s) (cons a p) y) +
      extend (right (barWord (t.f s a) p y)) t.h =
    -extend (f.m (barWord (t.f s a) p y)) spl := by
  induction p using casesSnoc with
  | nil =>
    rw [show cons a nil = nil.snoc a from rfl]
    have e := f.bal (t.gen s) a y
    rw [t.acts, extend_basisVec] at e
    simp [e, law]
  | snoc p b =>
    rw [← cons_snoc]
    simp [t.h_f]

private theorem lower_err (z : Word M N) :
    SupportedOn (⌜z⌝ - extend (t.h z) (barProduct M N).d - extend ((barProduct M N).d z) t.h -
        extend (f.m z) spl) (fun b => t.rank b < t.rank z) := by

  suffices ⌜z⌝ - extend (t.h z) (barProduct M N).d - extend ((barProduct M N).d z) t.h -
        extend (f.m z) spl =
      - extend (t.h z) moduleDiff - extend (moduleDiff z) t.h by
    rw [this]
    exact SupportedOn.sub (SupportedOn.neg (SupportedOn.extend fun u hu =>
        (t.loss_lower u).mono fun _ h => lt_of_lt_of_eq h (t.h_rank _ _ hu)))
      (SupportedOn.extend fun u hu => (t.h_rank u).mono fun _ h =>
        lt_of_eq_of_lt h (t.loss_lower z u hu))
  induction z using barWord_cases with
  | word x p y =>
    obtain ⟨_, s, a, rfl⟩ := t.all_f x
    have e := t.side f spl law s a p y
    have r := congrArg Neg.neg e
    rw [neg_neg] at r
    rw [←r]
    rw [h_f, extend_basisVec, extend_basisVec, diff, diff]
    simp [loss_eq, h_f, t.acts, μ, smul_add]
    cases p <;> simp [t.act, h_f] <;> abel

theorem quasi (sec : ∀ z, extend (spl z) f.m = ⌜z⌝) : f.map.Quasi := by
  refine Map.quasi_lower _ spl sec t.h ?_ t.rank (t.lower_err f spl law)
  intro z
  induction z using barWord_cases with
  | word x p y =>
    obtain ⟨_, s, a, rfl⟩ := t.all_f x
    rw [h_f, extend_basisVec]; rfl

end SemifreeBasis

namespace BarResolution

inductive Basis (M : RightModule C) (j : I) where
  | gen {i : I} : M.G i → Path C i j → Basis M j

theorem zero_vertical (zero : ∀ {i : I} (x : M.G i), (M.G i).d x = 0)
    (z : (barResolution M).G j) : verticalDiff z = 0 := by
  induction z using ind
  simp [verticalDiff, zero]

def semifreeBasis (zero : ∀ {i : I} (x : M.G i), (M.G i).d x = 0) :
    SemifreeBasis (barResolution M) where
  S := Basis M
  f
    | .gen x p, a => sp x p a
  inv
    | sp x p a => ⟨_, .gen x p, a⟩
  invf s a := by cases s; rfl
  finv z := by induction z using ind; rfl
  height z := CyclicBasis.len z
  act s a b := by cases s; exact act ..
  height_act s a := by cases s; rfl
  lower z := by
    have h := Hochschild.lower z
    rw [zero_vertical zero z, sub_zero] at h
    exact h.mono fun _ g => g.2.1.symm ▸ Nat.lt_succ_self _

end BarResolution

/-! Enveloping category and diagonal comparison. -/

abbrev PositiveCategory.op (C : PositiveCategory I) : PositiveCategory I where
  A i j := C.A j i
  q := C.q
  comp a b := C.comp b a
  one := C.one
  left := C.right
  right := C.left
  assoc a b c := (C.assoc c b a).symm
  qcomp a b := (C.qcomp b a).mono fun _ h => h.trans (add_comm ..)
  qone := C.qone
  nonneg := C.nonneg
  homologyIso a h := (C.homologyIso a h).symm
  unique := C.unique

variable {J : Type}

abbrev PositiveCategory.tensorProduct (C : PositiveCategory I) (D : PositiveCategory J) :
    PositiveCategory (I × J) where
  A i j := C.A i.1 j.1 × D.A i.2 j.2
  q a := C.q a.1 + D.q a.2
  comp a b := ⨍ₘ u ← C.comp a.1 b.1, ⨍ₘ v ← D.comp a.2 b.2, ⌜(u, v)⌝
  one i := (C.one _, D.one _)
  left a := by simp
  right a := by simp
  assoc a b c := by
    simp
    simp_rw [swap (D.comp a.2 b.2) (C.comp _ _), swap (D.comp b.2 c.2) (C.comp _ _)]
    simp only [post% (@PositiveCategory.assoc)]
  qcomp a b := SupportedOn.extend fun u hu => SupportedOn.extend fun v hv => SupportedOn.basisVec (by
    dsimp; rw [C.qcomp _ _ u hu, D.qcomp _ _ v hv]; abel)
  qone _ := by simp
  nonneg a := add_nonneg (C.nonneg a.1) (D.nonneg a.2)
  homologyIso a h := by
    obtain ⟨p, r⟩ := (add_eq_zero_iff_of_nonneg (C.nonneg a.1) (D.nonneg a.2)).mp h
    exact Prod.ext (C.homologyIso _ p) (D.homologyIso _ r)
  unique a h := by
    obtain ⟨p, r⟩ := (add_eq_zero_iff_of_nonneg (C.nonneg a.1) (D.nonneg a.2)).mp h
    exact Prod.ext (C.unique _ p) (D.unique _ r)

abbrev PositiveCategory.enveloping (C : PositiveCategory I) := C.tensorProduct C.op

variable {D : PositiveCategory J}

abbrev Bimodule.out (P : Bimodule D C) : RightModule (C.tensorProduct D.op) where
  G z := P.G z.2 z.1
  act x a := extend (P.R x a.1) (P.L a.2)
  degree x a := SupportedOn.extend fun u hu => SupportedOn.mono (P.degreeL a.2 u) fun v hv => by
    rw [hv, P.degreeR _ _ u hu]
    simp only [intShift_add]
    abel
  d x a := by simp [P.dL, post% (@Bimodule.dR)]
  one x := by simp
  assoc x a b := by
    simp only [extend_extend, post% (@Bimodule.LR), post% (@Bimodule.RR)]
    simp only [extend_basisVec]
    simp_rw [swap (D.comp _ _) (P.R _ _), P.LL]

abbrev Bimodule.into (P : Bimodule C D) : LeftModule (C.tensorProduct D.op) where
  G z := P.G z.1 z.2
  act a x := extend (P.R x a.2) (P.L a.1)
  degree a x := SupportedOn.extend fun u hu => SupportedOn.mono (P.degreeL a.1 u) fun v hv => by
    rw [hv, P.degreeR _ _ u hu]
    simp only [intShift_add]
    abel
  d a x := by simp [P.dL, post% (@Bimodule.dR)]
  one x := by simp
  assoc a b x := by
    simp only [extend_extend, post% (@Bimodule.LR), post% (@Bimodule.RR)]
    simp only [extend_basisVec]
    rw [swap]
    simp_rw [swap (C.comp _ _) (P.R _ _), P.LL]

structure RightModule.Map (M M' : RightModule C) where
  g : ∀ i, M.G i ⇝ₘ M'.G i
  act {i j : I} (x : M.G i) (a : C.A i j) :
    extend (M.act x a) (g j).m = ⨍ₘ u ← (g i).m x, M'.act u a

def Bimodule.Map.out {P Q : Bimodule D C} (f : P.Map Q) : RightModule.Map P.out Q.out where
  g z := f.g z.2 z.1
  act x a := by simp [f.left,post% (@Bimodule.Map.right)]

abbrev PositiveCategory.diagonalResolution (C : PositiveCategory I) := C.delta.comp C.delta

namespace DiagonalResolution

variable {m : I}

@[match_pattern] def doubleWord (a : C.A i j) (p : Path C j k) (b : C.A k l) :
    C.diagonalResolution.G i l := BarResolution.sp (M := C.delta.rightModule i) a p b

@[elab_as_elim] theorem ind {motive : C.diagonalResolution.G i l → Prop}
    (rag : ∀ {j k : I} (a : C.A i j) (p : Path C j k) (b : C.A k l),
      motive (doubleWord a p b))
    (z : C.diagonalResolution.G i l) : motive z := BarResolution.ind (@rag) z

theorem left (a : C.A i j) (b : C.A j k) (p : Path C k l) (c : C.A l m) :
    C.diagonalResolution.L a (doubleWord b p c) = ⨍ₘ u ← C.comp a b, ⌜doubleWord u p c⌝ :=
  stepM_apply (M := C.delta.rightModule j) (N := C.delta.leftModule m) b p c (C.delta.pasteL a)

theorem right (a : C.A i j) (p : Path C j k) (b : C.A k l) (c : C.A l m) :
    C.diagonalResolution.R (doubleWord a p b) c = ⨍ₘ u ← C.comp b c, ⌜doubleWord a p u⌝ :=

  BarResolution.act (M := C.delta.rightModule i) a p b c

def eps (C : PositiveCategory I) : C.diagonalResolution.Map C.delta where
  g i j := BarResolution.eps (C.delta.rightModule i) j
  left a z := by
    induction z using ind with
    | rag b p c =>
      rw [DiagonalResolution.left]
      cases p with
      | nil =>
        simp only [extend_extend, extend_basisVec, doubleWord, BarResolution.eps_nil]
        exact C.assoc a b c
      | cons => simp only [extend_extend,extend_basisVec,doubleWord,BarResolution.eps_cons,extend_zero,extend_const_zero]
  right z a := BarResolution.eps_act z a

theorem eps_quasi (C : PositiveCategory I) (i j : I) : ((eps C).g i j).Quasi :=
  BarResolution.quasi_eps (C.delta.rightModule _) _

def semifree (C : PositiveCategory I) : SemifreeBasis C.diagonalResolution.out where
  S z := Path C z.2 z.1
  f p a := doubleWord a.2 p a.1
  inv
    | doubleWord a p b => ⟨(_, _),p,b,a⟩
  invf _ _ := rfl
  finv z := by cases z; rfl
  height z := CyclicBasis.len z
  act p a b := by
    change extend (C.diagonalResolution.R _ b.1) _ = _
    rw [DiagonalResolution.right]
    simp only [extend_extend, extend_basisVec]
    exact extend_congr (fun _ _ => DiagonalResolution.left ..)
  height_act _ _ := rfl
  lower {z} x :=
    (BarResolution.semifreeBasis (M := C.delta.rightModule z.2) (fun _ => rfl)).lower x

variable {z : I × I}

def contractWith (y : C.delta.into.G z) :
    Bimodule.GradedMap (externalTensor (C.delta.leftModule z.1) (C.delta.rightModule z.2)) C.delta
      (C.q y) where
  g i j :=
    { m := fun x => extend (C.comp y x.2) (C.comp x.1)
      degreeM := fun x => SupportedOn.extend fun u hu =>
        (C.qcomp x.1 u).mono fun v hv => by
          simp only [hv, C.qcomp _ _ u hu, intShift_add]
          abel
      closed := fun x => by simp }
  left a x := by
    simp
    rw [swap]; simp_rw [C.assoc a x.1]
  right x a := by
    simp
    simp_rw [C.assoc x.1 _ a]
    rw [post% (@PositiveCategory.assoc)]

def contract (y : C.delta.into.G z) (x : C.diagonalResolution.out.G z) :
    Coefficients (CyclicBasis C.delta) :=
  (gradedMap (contractWith y)).m x

theorem contract_eq (y : C.delta.into.G z) (a : C.A z.2 i)
    (p : Path C i j) (b : C.A j z.1) :
    contract y (doubleWord a p b) =
    ⨍ₘ u ← C.comp y a, ⨍ₘ v ← C.comp b u, ⌜w (P := C.delta) v p⌝ :=
  extend_extend ..

theorem act {z' : I × I} (a : C.A z.2 i) (p : Path C i j) (b : C.A j z.1)
    (g : C.enveloping.A z z') :
    C.diagonalResolution.out.act (doubleWord a p b) g =
      ⨍ₘ u ← C.comp b g.1, ⨍ₘ v ← C.comp g.2 a, ⌜doubleWord v p u⌝ := by
  change extend (C.diagonalResolution.R _ g.1) _ = _
  rw [DiagonalResolution.right, extend_extend]
  exact extend_congr fun _ _ => (extend_basisVec ..).trans (DiagonalResolution.left ..)

def augmentationPairing (C : PositiveCategory I) :
    Fold C.diagonalResolution.out C.delta.into (bar C.delta) where
  pair := contract
  degree y x := by rw [add_comm]; exact (gradedMap (contractWith y)).degreeM x
  diff y x := by
    change _ = extend 0 _ + KoszulDuality.sign 0 • _
    rw [extend_zero, zero_add, sign_zero, one_smul]
    exact (gradedMap (contractWith y)).closed x
  bal x g y := by
    change _ = extend (extend (C.comp y g.2) (C.comp g.1)) _
    induction x using ind with
    | rag a p b =>
      rw [act]
      simp only [extend_extend, extend_basisVec, contract_eq, post% (@PositiveCategory.assoc)]
      rw [swap]

      simp_rw [swap (C.comp b g.1) (C.comp y _)]
      simp only [post% (@PositiveCategory.assoc)]

def sectionMap : CyclicBasis C.delta → Coefficients (Word C.diagonalResolution.out C.delta.into)
  | @CyclicBasis.w _ _ _ i j y p =>
      ⌜barWord (i := (i, j)) (doubleWord (C.one _) p (C.one _)) nil y⌝

theorem quasi_augmentationPairing (C : PositiveCategory I) : (augmentationPairing C).map.Quasi := by
  refine (semifree C).quasi (augmentationPairing C) sectionMap ?_ ?_
  · intro z y p
    change extend (contract y (doubleWord (C.one _) p (C.one _))) sectionMap = _
    erw [contract_eq, C.right, extend_basisVec, C.left, extend_basisVec, extend_basisVec]
    rfl
  · rintro ⟨x, p⟩
    unfold sectionMap
    rw [extend_basisVec, fold_nil]
    change contract _ (doubleWord _ _ _) = _
    rw [contract_eq, C.right, extend_basisVec, C.left, extend_basisVec]

end DiagonalResolution

end

end OAI.Algebra.Graded.KoszulDuality
