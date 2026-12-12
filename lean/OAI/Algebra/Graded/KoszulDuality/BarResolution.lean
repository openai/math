import OAI.Algebra.Graded.KoszulDuality.PathSplitting

/-!
The augmentation of the right module bar resolution is a quasi-isomorphism. A contraction on the
kernel gives the comparison on homology.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open BasedComplex
variable {I : Type} {C : PositiveCategory I}

structure BasedComplex.GradedMap (G S : BasedComplex) (q : ℤ) where
  m : G → Coefficients S
  degreeM (x : G) : S.IsHomogeneous (G.degree x + intShift q) (m x)
  closed (x : G) : extend (m x) S.d = extend (G.d x) m

theorem intShift_zero : intShift 0 = 0 := rfl

def BasedComplex.GradedMap.toMap {G S : BasedComplex} (f : GradedMap G S 0) : G ⇝ₘ S :=
  ⟨f.m, fun x => by simpa only [intShift_zero, add_zero] using f.degreeM x, f.closed⟩

def BasedComplex.Map.gradedMap {G S : BasedComplex} (f : G ⇝ₘ S) : GradedMap G S 0 :=
  ⟨f.m, fun x => by rw [intShift_zero, add_zero]; exact f.degreeM x, f.closed⟩

structure RightModule.GradedMap (M M' : RightModule C) (q : ℤ) where
  g : ∀ i, BasedComplex.GradedMap (M.G i) (M'.G i) q
  act {i j} (x : M.G i) (a : C.A i j) :
    extend (M.act x a) (g j).m = ⨍ₘ u ← (g i).m x, M'.act u a

structure LeftModule.GradedMap (N N' : LeftModule C) (q : ℤ) where
  g : ∀ i, BasedComplex.GradedMap (N.G i) (N'.G i) q
  act {i j} (a : C.A i j) (x : N.G j) :
    extend (N.act a x) (g i).m = extend ((g j).m x) (N'.act a)

variable {J : Type} {D : PositiveCategory J}

structure Bimodule.GradedMap (P Q : Bimodule C D) (q : ℤ) where
  g : ∀ i j, BasedComplex.GradedMap (P.G i j) (Q.G i j) q
  left {i j k} (a : C.A i j) (x : P.G j k) :
    extend (P.L a x) (g i k).m = extend ((g j k).m x) (Q.L a)
  right {i j k} (x : P.G i j) (a : D.A j k) :
    extend (P.R x a) (g i k).m = ⨍ₘ u ← (g i j).m x, Q.R u a

def Bimodule.Map.gradedMap {P Q : Bimodule C D} (f : Bimodule.Map P Q) : Bimodule.GradedMap P Q 0 :=
  ⟨fun i j => (f.g i j).gradedMap, f.left, f.right⟩

variable {i j k : I}

def Bimodule.pasteL (P : Bimodule C D) (a : C.A i j) :
    RightModule.GradedMap (P.rightModule j) (P.rightModule i) (C.q a) where
  g k := ⟨P.L a, fun x => by rw [add_comm]; exact P.degreeL a x, P.dL a⟩
  act x b := (P.LR a x b).symm

def Bimodule.pasteR (P : Bimodule C D) {s t : J} (a : D.A s t) :
    LeftModule.GradedMap (P.leftModule s) (P.leftModule t) (D.q a) where
  g _ := ⟨fun x => P.R x a, fun x => P.degreeR x a, fun x => P.dR x a⟩
  act b x := P.LR b x a

variable {q : ℤ}

def RightModule.GradedMap.two {M M' : RightModule D} (f : RightModule.GradedMap M M' q)
    (N : LeftModule C) :
    Bimodule.GradedMap (externalTensor N M) (externalTensor N M') q where
  g i j :=

    { m := fun x => ⨍ₘ u ← (f.g j).m x.2, ⌜(x.1, u)⌝
      degreeM := fun x => SupportedOn.extend fun u hu => SupportedOn.basisVec (by
        simp only [(f.g j).degreeM _ _ hu, add_assoc])
      closed := fun x => by
        delta externalTensor BasedComplex.tens
        dsimp
        simp [post% (@BasedComplex.GradedMap.closed)]
        rw [swap] }
  left a x := by delta externalTensor BasedComplex.tens; simp; rw [swap]
  right x a := by delta externalTensor BasedComplex.tens; simp [post% (@RightModule.GradedMap.act)]

def LeftModule.GradedMap.two {N N' : LeftModule C} (f : LeftModule.GradedMap N N' q)
    (M : RightModule D) :
    Bimodule.GradedMap (externalTensor N M) (externalTensor N' M) q where
  g i j :=
    { m := fun x => ⨍ₘ u ← (f.g i).m x.1, ⌜(u, x.2)⌝
      degreeM := fun x => SupportedOn.extend fun u hu => SupportedOn.basisVec (by
        simp only [(f.g i).degreeM _ _ hu]; abel)
      closed := fun x => by
        delta externalTensor BasedComplex.tens
        dsimp
        simp [post% (@BasedComplex.GradedMap.closed), move_sign _ ((f.g i).degreeM x.1)]
        rw [swap]
        simp [BasedComplex.sign] }
  left a x := by delta externalTensor BasedComplex.tens; simp [post% (@LeftModule.GradedMap.act)]
  right x a := by delta externalTensor BasedComplex.tens; simp; rw [swap]

open Hochschild

namespace Hochschild
variable {P Q : Bimodule C C}

def mapBasis (f : Bimodule.GradedMap P Q q) : CyclicBasis P → Coefficients (CyclicBasis Q)
  | w x p => ⨍ₘ u ← (f.g ..).m x, ⌜w u p⌝

def gradedMap (f : Bimodule.GradedMap P Q q) : BasedComplex.GradedMap (bar P) (bar Q) q where
  m := mapBasis f

  degreeM := by
    rintro ⟨x, p⟩
    refine SupportedOn.extend fun u hu => SupportedOn.basisVec ?_
    simp only [Hochschild.degree, (f.g ..).degreeM _ _ hu]
    abel
  closed := by
    rintro ⟨x, p⟩
    delta Hochschild.bar
    dsimp
    unfold Hochschild.d
    simp only [extend_fadd, extend_add]
    refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_) ?_
    · simp [mapBasis, verticalDiff, post% (@BasedComplex.GradedMap.closed)]
    · simp [mapBasis, innerDiff]; rw [swap]
    · cases p <;> simp [mapBasis, left_nil, left_cons, post% (@Bimodule.GradedMap.right)]
    · induction p using Path.casesSnoc <;> simp [mapBasis, right_nil, right_snoc, post% (@Bimodule.GradedMap.left)]

def map (f : Bimodule.Map P Q) : bar P ⇝ₘ bar Q := (gradedMap f.gradedMap).toMap

end Hochschild

abbrev barProduct (M : RightModule C) (N : LeftModule C) := bar (externalTensor N M)

abbrev Word (M : RightModule C) (N : LeftModule C) := CyclicBasis (externalTensor N M)

variable {M M' : RightModule C} {N N' : LeftModule C}

/-- Basis generator of the two-sided bar complex. -/
@[match_pattern] def barWord (x : M.G i) (p : Path C i j) (y : N.G j) : Word M N :=
  w (y, x) p

@[elab_as_elim]
theorem barWord_cases {motive : Word M N → Prop}
    (word : ∀ {i j : I} (x : M.G i) (p : Path C i j) (y : N.G j), motive (barWord x p y))
    (z : Word M N) : motive z := by cases z; apply word

open Path

namespace BarProduct

variable (x : M.G i) (p : Path C i j) (y : N.G j)

theorem weight : (barProduct M N).degree (barWord x p y) =
    (N.G _).degree y + (M.G _).degree x + p.degree := rfl

theorem diff : (barProduct M N).d (barWord x p y) =
    p.sign • ((⨍ₘ v ← (N.G _).d y, ⌜barWord x p v⌝) +
        (N.G _).sign y • (⨍ₘ u ← (M.G _).d x, ⌜barWord u p y⌝)) +
    (⨍ₘ r ← p.μ, ⌜barWord x r y⌝) +
    left (barWord x p y) + right (barWord x p y) := by
  delta barProduct Hochschild.bar externalTensor BasedComplex.tens
  simp [Hochschild.d, verticalDiff, innerDiff, barWord]

@[scoped simp] theorem nil_left (y : N.G i) : left (barWord x nil y) = 0 := rfl

@[scoped simp] theorem nil_right (y : N.G i) : right (barWord x nil y) = 0 := rfl

@[scoped simp] theorem cons_left (a : C.A i k) (p : Path C k j) :
    left (barWord x (cons a p) y) =
    ⨍ₘ u ← M.act x a, ⌜barWord u p y⌝ := by
  delta barWord externalTensor BasedComplex.tens; simp [left_cons]

@[scoped simp] theorem snoc_right (p : Path C i k) (a : C.A k j) :
    right (barWord x (p.snoc a) y) =
    -(p.sign • (⨍ₘ v ← N.act a y, ⌜barWord x p v⌝)) := by
  delta barWord externalTensor BasedComplex.tens; simp [right_snoc]

def stepM (f : RightModule.GradedMap M M' q) (N : LeftModule C) :
    BasedComplex.GradedMap (barProduct M N) (barProduct M' N) q :=
  Hochschild.gradedMap (f.two N)

def stepN (f : LeftModule.GradedMap N N' q) (M : RightModule C) :
    BasedComplex.GradedMap (barProduct M N) (barProduct M N') q :=
  Hochschild.gradedMap (f.two M)

@[scoped simp] theorem stepM_apply (f : RightModule.GradedMap M M' q) :
    (stepM f N).m (barWord x p y) = ⨍ₘ u ← (f.g _).m x, ⌜barWord u p y⌝ := by
  delta barWord stepM Hochschild.gradedMap RightModule.GradedMap.two externalTensor BasedComplex.tens
  simp [Hochschild.mapBasis]

@[scoped simp] theorem stepN_apply (f : LeftModule.GradedMap N N' q) :
    (stepN f M).m (barWord x p y) = ⨍ₘ v ← (f.g _).m y, ⌜barWord x p v⌝ := by
  delta barWord stepN Hochschild.gradedMap LeftModule.GradedMap.two externalTensor BasedComplex.tens
  simp [Hochschild.mapBasis]

structure Fold (M : RightModule C) (N : LeftModule C) (G : BasedComplex) where
  pair : ∀ {i : I}, N.G i → M.G i → Coefficients G
  degree {i : I} (y : N.G i) (x : M.G i) :
    G.IsHomogeneous ((N.G i).degree y + (M.G i).degree x) (pair y x)
  diff {i : I} (y : N.G i) (x : M.G i) :
    extend (pair y x) G.d =
    (⨍ₘ v ← (N.G _).d y, pair v x) + (N.G i).sign y • extend ((M.G i).d x) (pair y)
  bal {i j : I} (x : M.G i) (a : C.A i j) (y : N.G j) :
    extend (M.act x a) (pair y) = ⨍ₘ v ← N.act a y, pair v x

variable {G : BasedComplex}

def Fold.m (f : Fold M N G) : Word M N → Coefficients G
  | barWord x nil y => f.pair y x
  | barWord _ (cons _ _) _ => 0

variable (f : Fold M N G)

@[scoped simp] theorem fold_nil (y : N.G i) : f.m (barWord x nil y) = f.pair y x := rfl

@[scoped simp] theorem fold_cons (a : C.A i k) (p : Path C k j) :
    f.m (barWord x (cons a p) y) = 0 := rfl

@[scoped simp] theorem fold_snoc (p : Path C i k) (a : C.A k j) :
    f.m (barWord x (p.snoc a) y) = 0 := by cases p <;> rfl

def Fold.map (f : Fold M N G) : barProduct M N ⇝ₘ G where
  m := f.m
  degreeM z := by
    induction z using barWord_cases with
    | word x p y =>
      cases p with
      | nil =>
        rw [weight, show (nil : Path C _ _).degree = 0 from rfl, add_zero]
        exact f.degree y x
      | cons => exact SupportedOn.zero
  closed z := by
    induction z using barWord_cases with
    | word x p y =>
      rw [BarProduct.diff]
      cases p with
      | nil => simp [μ,f.diff]
      | cons a p =>
        simp
        have mid : (⨍ₘ r ← (cons a p).μ, f.m (barWord x r y)) = 0 := by
          cases p <;> simp [μ]
        rw [mid]
        clear mid
        induction p using casesSnoc with
        | nil =>
          rw [show cons a nil = nil.snoc a from rfl]
          simp [f.bal]
        | snoc p b =>
          rw [← cons_snoc]
          simp

end BarProduct

open BarProduct

abbrev Bimodule.rightBarProduct (P : Bimodule C D) (M : RightModule C) : RightModule D where
  G k := barProduct M (P.leftModule k)
  act z a := (stepN (P.pasteR a) M).m z
  degree z a := (stepN (P.pasteR a) M).degreeM z
  d z a := (stepN (P.pasteR a) M).closed z
  one z := by
    induction z using barWord_cases
    simp [Bimodule.pasteR]
  assoc z a b := by
    induction z using barWord_cases
    simp [Bimodule.pasteR, post% (@Bimodule.RR)]

abbrev Bimodule.leftBarProduct (P : Bimodule C D) (N : LeftModule D) : LeftModule C where
  G i := barProduct (P.rightModule i) N
  act a := (stepM (P.pasteL a) N).m
  degree a z := by rw [add_comm]; exact (stepM (P.pasteL a) N).degreeM z
  d a z := (stepM (P.pasteL a) N).closed z
  one z := by
    induction z using barWord_cases
    simp [Bimodule.pasteL]
  assoc a b z := by
    induction z using barWord_cases
    simp [Bimodule.pasteL, post% (@Bimodule.LL)]

abbrev Bimodule.comp {K : Type} {E : PositiveCategory K} (P : Bimodule C D) (Q : Bimodule D E) :
    Bimodule C E where
  G i k := barProduct (P.rightModule i) (Q.leftModule k)
  L {i j k} := (P.leftBarProduct (Q.leftModule k)).act
  R {i j k} := (Q.rightBarProduct (P.rightModule i)).act
  degreeL {i j k} := (P.leftBarProduct (Q.leftModule k)).degree
  degreeR {i j k} := (Q.rightBarProduct (P.rightModule i)).degree
  dL {i j k} := (P.leftBarProduct (Q.leftModule k)).d
  dR {i j k} := (Q.rightBarProduct (P.rightModule i)).d
  oneL {i j} := (P.leftBarProduct (Q.leftModule j)).one
  oneR {i j} := (Q.rightBarProduct (P.rightModule i)).one
  LL {i j k l} := (P.leftBarProduct (Q.leftModule l)).assoc
  RR {i j k l} := (Q.rightBarProduct (P.rightModule i)).assoc
  LR a z b := by
    induction z using barWord_cases
    simp
    rw [swap]

abbrev barResolution (M : RightModule C) := C.delta.rightBarProduct M

namespace BarResolution

variable {l : I}

@[match_pattern] abbrev sp (x : M.G i) (p : Path C i j) (a : C.A j k) :
    (barResolution M).G k :=
  barWord (N := C.delta.leftModule k) x p a

theorem degree (x : M.G i) (p : Path C i j) (a : C.A j k) :
    ((barResolution M).G k).degree (sp x p a) = intShift (C.q a) + (M.G i).degree x + p.degree :=
      rfl

@[elab_as_elim] theorem ind {motive : (barResolution M).G k → Prop}
    (sp : ∀ {i j : I} (x : M.G i) (p : Path C i j) (a : C.A j k), motive (sp x p a))
    (z : (barResolution M).G k) : motive z := barWord_cases (@sp) z

private theorem act_eq (z : (barResolution M).G k) (b : C.A k l) :
    (barResolution M).act z b = (stepN (C.delta.pasteR b) M).m z := rfl

theorem act (x : M.G i) (p : Path C i j) (a : C.A j k) (b : C.A k l) :
    (barResolution M).act (sp x p a) b = ⨍ₘ u ← C.comp a b, ⌜sp x p u⌝ :=
  (act_eq (sp x p a) b).trans ((stepN_apply (N := C.delta.leftModule k)
        (N' := C.delta.leftModule l) x p a (C.delta.pasteR b)).trans (by rfl))

theorem diff_basisWord (x : M.G i) (p : Path C i j) (a : C.A j k) :
    ((barResolution M).G k).d (sp x p a) =
    p.sign • (⨍ₘ u ← (M.G i).d x, ⌜sp u p a⌝) +
    (⨍ₘ r ← p.μ, ⌜sp x r a⌝) + left (sp x p a) + right (sp x p a) := by
  refine (BarProduct.diff (N := C.delta.leftModule k) x p a).trans ?_
  simp [BasedComplex.sign, sp]

theorem nilL (x : M.G i) (a : C.A i k) : left (sp x nil a) = 0 := rfl

theorem nilR (x : M.G i) (a : C.A i k) : right (sp x nil a) = 0 := rfl

theorem consL (x : M.G i) (a : C.A i j) (p : Path C j k) (b : C.A k l) :
    left (sp x (cons a p) b) = ⨍ₘ u ← M.act x a, ⌜sp u p b⌝ := cons_left ..

theorem snocR (x : M.G i) (p : Path C i j) (a : C.A j k) (b : C.A k l) :
    right (sp x (p.snoc a) b) = -(p.sign • (⨍ₘ u ← C.comp a b, ⌜sp x p u⌝)) := snoc_right ..

variable (M)

def fold (k : I) : Fold M (C.delta.leftModule k) (M.G k) where
  pair a x := M.act x a
  degree a x := by rw [add_comm]; exact M.degree x a
  diff a x := by simpa [BasedComplex.sign] using M.d x a
  bal x a b := M.assoc x a b

def eps (k : I) : (barResolution M).G k ⇝ₘ M.G k := (fold M k).map

variable {M}

theorem eps_nil (x : M.G i) (a : C.A i k) :
    (eps M k).m (sp x nil a) = M.act x a := rfl

theorem eps_cons (x : M.G i) (a : C.A i j) (p : Path C j k) (b : C.A k l) :
    (eps M l).m (sp x (cons a p) b) = 0 := rfl

theorem eps_snoc (x : M.G i) (p : Path C i j) (a : C.A j k) (b : C.A k l) :
    (eps M l).m (sp x (p.snoc a) b) = 0 := by cases p <;> rfl

theorem eps_act (z : (barResolution M).G k) (b : C.A k l) :
    extend ((barResolution M).act z b) (eps M l).m =
    ⨍ₘ v ← (eps M k).m z, M.act v b := by
  induction z using ind with
  | sp x p a =>
    rw [act]
    cases p <;> simp [eps_nil, eps_cons, M.assoc]

def split (x : M.G k) : Coefficients ((barResolution M).G k) := ⌜sp x nil (C.one k)⌝

def h : (barResolution M).G k → Coefficients ((barResolution M).G k)
  | sp x p a => -(p.sign • ⌜sp x (p.snoc a) (C.one _)⌝)

theorem section_eps (x : M.G k) : extend (split x) (eps M k).m = ⌜x⌝ := by
  rw [split, extend_basisVec, eps_nil, M.one]

theorem ker_eps (z : (barResolution M).G k) : extend (h z) (eps M k).m = 0 := by
  induction z using ind
  rw [h, extend_neg, extend_smul, extend_basisVec, eps_snoc, smul_zero, neg_zero]

theorem h_sp (x : M.G i) (p : Path C i j) (a : C.A j k) :
    h (sp x p a) = -(p.sign • ⌜sp x (p.snoc a) (C.one _)⌝) := rfl

private theorem h_left (x : M.G i) (p : Path C i j) (a : C.A j k) :
    extend (left (sp x p a)) h =
    p.sign • left (sp x (p.snoc a) (C.one _)) -
    extend ((eps M k).m (sp x p a)) split := by
  cases p with
  | nil => simp only [nilL,extend_zero,Path.snoc,nil_join,consL,sign_nil,one_smul,eps_nil]; exact (sub_self _).symm
  | cons => simp only [consL,extend_extend,extend_basisVec,h,cons_snoc,eps_cons,extend_zero,sub_zero,sign_cons,
      extend_fneg, extend_fsmul, neg_smul]

theorem contraction (z : (barResolution M).G k) :
    extend (h z) ((barResolution M).G k).d + extend (((barResolution M).G k).d z) h =
    ⌜z⌝ - extend ((eps M k).m z) split := by
  induction z using ind with
  | sp x p a =>
    rw [diff_basisWord, h_sp, extend_neg, extend_smul, extend_basisVec, diff_basisWord, snocR]
    simp only [extend_add, extend_smul, extend_extend, extend_basisVec, h_sp, extend_fneg,
        extend_fsmul,
      move_μ, sign_snoc, PositiveCategory.right]
    rw [h_left]
    induction p using casesSnoc with
    | nil =>
      have t : ((nil : Path C _ _).snoc a).μ = 0 := by simp [Path.snoc,μ]
      rw [t, nilR]
      simp [μ]
      abel
    | snoc p b =>
      rw [μ_snoc, snocR]
      simp only [extend_sub, extend_smul, extend_extend, extend_basisVec, extend_neg, h, sign_snoc,
        extend_fneg, extend_fsmul, neg_smul, smul_neg, smul_add, smul_sub, ← mul_smul, neg_mul, Path.sign_sq, one_smul]
      abel

theorem quasi_eps (M : RightModule C) (k : I) : (eps M k).Quasi := by
  refine Map.quasi_lower _ split section_eps h ker_eps (fun _ => 0) ?_
  intro z
  rw [sub_sub ⌜z⌝, contraction, sub_sub_cancel, sub_self]
  exact SupportedOn.zero

end BarResolution

end

end OAI.Algebra.Graded.KoszulDuality
