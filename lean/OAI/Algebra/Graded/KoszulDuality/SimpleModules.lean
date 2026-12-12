import OAI.Algebra.Graded.KoszulDuality.DiagonalResolution

/-!
The simple modules of a positively graded category admit bar resolutions whose generators and
differentials can be read off from paths.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open Path BasedComplex Hochschild BarProduct BarResolution
variable {I : Type} {C : PositiveCategory I} {i j k l : I}

inductive SimpleBasis (i : I) : I → Type
  | simpleBasis : SimpleBasis i i

export SimpleBasis (simpleBasis)

abbrev simpleComplex (i j : I) := BasedComplex.zeroDiff (SimpleBasis i j) (fun _ => 0)

def simpleAction {i j k : I} (x : SimpleBasis i j) (a : C.A j k) : Coefficients (SimpleBasis i k) :=
  if h : C.q a = 0 then C.homologyIso a h ▸ ⌜x⌝ else 0

theorem simpleAction_one (x : SimpleBasis i j) : simpleAction x (C.one j) = ⌜x⌝ := by
  simp [simpleAction]

theorem simpleAction_pos (x : SimpleBasis i j) (a : C.A j k) (h : 0 < C.q a) :
    simpleAction x a = 0 :=
  dite_eq_right h.ne'

abbrev simpleR (C : PositiveCategory I) (i : I) : RightModule C where
  G := simpleComplex i
  act := simpleAction
  degree x a := by
    by_cases h : C.q a = 0
    · rw [h, intShift_zero, add_zero]; exact fun _ _ => rfl
    · rw [simpleAction, dite_eq_right h]; exact SupportedOn.zero
  d x a := by simp
  one := simpleAction_one
  assoc x a b := by
    rcases (C.nonneg a).eq_or_lt with h|h
    · obtain rfl := C.homologyIso _ h.symm
      simp [C.unique _ h.symm, simpleAction_one]
    rw [simpleAction_pos _ _ h, extend_zero]
    exact (extend_vanish (fun u hu => simpleAction_pos _ _ (by
      rw [C.qcomp _ _ u hu]; exact add_pos_of_pos_of_nonneg h (C.nonneg _)))).symm

abbrev simpleL (C : PositiveCategory I) (i : I) : LeftModule C where
  G := simpleComplex i
  act a x := simpleAction (C := C.op) x a
  degree a x := by rw [add_comm]; exact (simpleR C.op i).degree x a
  d a x := (simpleR C.op i).d x a
  one x := (simpleR C.op i).one x
  assoc a b x := ((simpleR C.op i).assoc x b a).symm

abbrev simpleBar (C : PositiveCategory I) (i j : I) := barProduct (simpleR C i) (simpleL C j)

namespace Path

@[match_pattern] def toSimpleBar (p : Path C i j) : simpleBar C i j :=
  barWord (M := simpleR C i) (N := simpleL C j) simpleBasis p simpleBasis

def toSimpleBarEquiv : Path C i j ≃ simpleBar C i j where
  toFun := toSimpleBar
  invFun
    | toSimpleBar p => p
  left_inv _ := rfl
  right_inv z := by
    induction z using barWord_cases with | word x _ y => cases x; cases y; rfl

def ofSimpleBar : simpleBar C i j → Path C i j := toSimpleBarEquiv.symm

@[scoped simp] theorem ofSimpleBar_toSimpleBar (p : Path C i j) :
    ofSimpleBar p.toSimpleBar = p := rfl

@[scoped simp] theorem toSimpleBar_ofSimpleBar (z : simpleBar C i j) :
    (ofSimpleBar z).toSimpleBar = z :=
  toSimpleBarEquiv.apply_symm_apply z

def bd (p : Path C i j) :=
  ⨍ₘ u ← (simpleBar C i j).d p.toSimpleBar, ⌜ofSimpleBar u⌝

theorem ofSimpleBar_positive (z : simpleBar C i j) :
    (ofSimpleBar z).Positive ↔ CyclicBasis.Positive z := by
  nth_rw 2 [←toSimpleBar_ofSimpleBar z]; rfl

theorem bd_degenerate (p : Path C i j) (h : ¬p.Positive) :
    SupportedOn p.bd (fun r => ¬r.Positive) :=
  SupportedOn.extend fun u hu => SupportedOn.basisVec (by
    rw [ofSimpleBar_positive]; exact degenerate_d p.toSimpleBar h u hu)

theorem bd_positive (p : Path C i j) (h : p.Positive) : p.bd = p.μ := by
  have l : left p.toSimpleBar = 0 := by
    cases p with
    | nil => rfl
    | cons a p =>
      rw [toSimpleBar, cons_left]
      simp [simpleAction_pos _ a h.1]
  have r : right p.toSimpleBar = 0 := by
    induction p using casesSnoc with
    | nil => rfl
    | snoc p a =>
      rw [toSimpleBar, snoc_right]
      simp [simpleAction_pos (C := C.op) _ a ((positive_snoc ..).mp h).2]
  rw [bd, toSimpleBar, diff]
  unfold toSimpleBar at l r
  rw [l, r]
  simp

  exact extend_id _

theorem bd_insertUnit (p : Path C i j) :
    extend p.degeneracy bd + extend p.bd degeneracy = ⌜p⌝ - cut Positive p := by
  have a (r : Path C i j) :
      Hochschild.insertUnit r.toSimpleBar = ⨍ₘ u ← r.degeneracy, ⌜u.toSimpleBar⌝ := rfl
  have b (z : simpleBar C i j) :
      (⨍ₘ u ← Hochschild.insertUnit z, ⌜ofSimpleBar u⌝) = (ofSimpleBar z).degeneracy := by
    rw [←toSimpleBar_ofSimpleBar z, a]
    simp
  have g := (post% (homotopy p.toSimpleBar)) (fun u => ⌜ofSimpleBar u⌝)
  rw [a] at g
  simp only [b, extend_extend, extend_basisVec, ofSimpleBar_toSimpleBar] at g
  unfold bd
  simp only [extend_extend, extend_basisVec]
  convert g using 2
  simp only [Hochschild.norm, cut]
  split
  · rw [ite_eq_left (by assumption), extend_basisVec, ofSimpleBar_toSimpleBar]
  · rw [ite_eq_right (by assumption), extend_zero]

end Path

abbrev simpleResolution (C : PositiveCategory I) (i : I) := barResolution (simpleR C i)

namespace SimpleResolution

@[match_pattern] def resolutionWord (p : Path C i j) (a : C.A j k) : (simpleResolution C i).G k :=
  BarResolution.sp simpleBasis p a

@[elab_as_elim]
theorem resolutionWords {motive : (simpleResolution C i).G k → Prop}
    (page : ∀ {j}, (p : Path C i j) → (a : C.A j k) → motive (resolutionWord p a))
    (z : (simpleResolution C i).G k) : motive z := by
  induction z using BarResolution.ind with | sp x p a => cases x; exact page p a

def gen (p : Path C i j) := resolutionWord p (C.one _)

theorem weight (p : Path C i j) (a : C.A j k) :
    ((simpleResolution C i).G k).degree (resolutionWord p a) = p.degree + intShift (C.q a) := by
  rw [resolutionWord, BarResolution.degree]
  change _ + 0 + _ = _
  abel

theorem act (p : Path C i j) (a : C.A j k) (b : C.A k l) :
    (simpleResolution C i).act (resolutionWord p a) b = ⨍ₘ u ← C.comp a b, ⌜resolutionWord p u⌝ :=
      BarResolution.act ..

theorem gen_act (p : Path C i j) (a : C.A j k) :
    (simpleResolution C i).act (gen p) a = ⌜resolutionWord p a⌝ := by rw [gen,SimpleResolution.act,C.left,extend_basisVec]

theorem diff_generator (p : Path C i j) (a : C.A j k) :
    ((simpleResolution C i).G k).d (resolutionWord p a) =
    (⨍ₘ r ← p.μ, ⌜resolutionWord r a⌝) + left (resolutionWord p a) +
      right (resolutionWord p a) := by
  rw [resolutionWord, diff_basisWord]
  simp [resolutionWord]

theorem left_one (p : Path C i j) (a : C.A j k) :
    left (resolutionWord (cons (C.one _) p) a) = ⌜resolutionWord p a⌝ := by
  rw [resolutionWord, consL, RightModule.one, extend_basisVec, resolutionWord]

theorem left_pos (a : C.A i j) (h : 0 < C.q a) (p : Path C j k) (b : C.A k l) :
    left (resolutionWord (cons a p) b) = 0 := by
  rw [resolutionWord, consL]
  simp [simpleAction_pos _ a h]

theorem right_snoc (p : Path C i j) (a : C.A j k) (b : C.A k l) :
    right (resolutionWord (p.snoc a) b) = -(p.sign • (⨍ₘ u ← C.comp a b, ⌜resolutionWord p u⌝)) :=
  snocR ..

inductive BasisArrow (C : PositiveCategory I) (i : I) where
  | g {j : I} (a : C.A i j)

export BasisArrow (g)

open scoped Classical

theorem basisArrow_end {a : C.A i j} {b : C.A i k} (h : g a = g b) : j = k := by injection h

def removeLeading (a : C.A i j) : Path C i k → Coefficients (Path C j k)
  | nil => 0
  | cons b p => if h : g a = g b then (basisArrow_end h) ▸ ⌜p⌝ else 0

theorem removeLeading_eq (a : C.A i j) (p : Path C j k) :
    removeLeading a (cons a p) = ⌜p⌝ := by rw [removeLeading,dite_eq_left rfl]

theorem removeLeading_ne {a : C.A i j} {b : C.A i k} (h : g a ≠ g b) (p : Path C k l) :
    removeLeading a (cons b p) = 0 := by rw [removeLeading,dite_eq_right h]

theorem removeLeading_nil (a : C.A i j) : removeLeading a nil = 0 := rfl

theorem removeLeading_at (a : C.A i j) (p : Path C i k) (r : Path C j k) :
    removeLeading a p r = ⌜cons a r⌝ p := by
  cases p with
  | nil => simp [removeLeading_nil]
  | cons b p =>
    by_cases h : g a = g b
    · simp only [BasisArrow.g.injEq] at h
      obtain ⟨rfl, e⟩ := h
      rw [eq_of_heq e, removeLeading_eq]
      simp [basisVec_apply, eq_comm]
    · rw [removeLeading_ne h, basisVec_ne]
      · rfl
      intro e
      simp only [Path.cons.injEq] at e
      exact h (by simp [e])

def dropFirst (a : C.A i j) : (simpleResolution C i).G k → Coefficients ((simpleResolution C j).G k)
  | resolutionWord p b => ⨍ₘ r ← removeLeading a p, ⌜resolutionWord r b⌝

theorem dropFirst_resolutionWord (a : C.A i j) (p : Path C i k) (b : C.A k l) :
    dropFirst a (resolutionWord p b) = ⨍ₘ r ← removeLeading a p, ⌜resolutionWord r b⌝ := rfl

theorem dropFirst_act (a : C.A i j) (z : (simpleResolution C i).G k) (b : C.A k l) :
    extend ((simpleResolution C i).act z b) (dropFirst a) = ⨍ₘ u ← dropFirst a z,
      (simpleResolution C j).act u b := by
  induction z using resolutionWords
  simp -proj only [SimpleResolution.act, dropFirst_resolutionWord, extend_extend, extend_basisVec]
  rw [swap]

theorem dropFirst_right (a : C.A i j) (z : (simpleResolution C i).G k) :
    extend (right z) (dropFirst a) = -extend (dropFirst a z) right := by
  induction z using resolutionWords with
  | page p c =>
    cases p with
    | nil => rw [show right (resolutionWord nil c) = 0 from rfl]; simp [dropFirst_resolutionWord,removeLeading_nil]
    | cons b p =>
      by_cases h : g a = g b
      · simp only [BasisArrow.g.injEq] at h
        obtain ⟨rfl, e⟩ := h
        obtain rfl := eq_of_heq e
        rw [dropFirst_resolutionWord, removeLeading_eq, extend_basisVec, extend_basisVec]
        induction p using casesSnoc with
        | nil =>
          rw [show cons _ nil = nil.snoc _ from rfl, SimpleResolution.right_snoc]
          simp [dropFirst_resolutionWord, removeLeading_nil]
          rfl
        | snoc p d =>
          rw [←cons_snoc, SimpleResolution.right_snoc, SimpleResolution.right_snoc]
          simp [dropFirst_resolutionWord, removeLeading_eq]
      · rw [dropFirst_resolutionWord, removeLeading_ne h, extend_zero, extend_zero, neg_zero]
        induction p using casesSnoc with
        | nil =>
          rw [show cons b nil = nil.snoc b from rfl, SimpleResolution.right_snoc]
          simp [dropFirst_resolutionWord, removeLeading_nil]
        | snoc p d =>
          rw [←cons_snoc, SimpleResolution.right_snoc]
          simp [dropFirst_resolutionWord, removeLeading_ne h]

theorem removeLeading_miss (a : C.A i j) (b : C.A i k) (p : Path C k l) (h : C.q a ≠ C.q b) :
    removeLeading a (cons b p) = 0 := by
  refine removeLeading_ne (fun e => ?_) _

  simp only [BasisArrow.g.injEq] at e
  obtain ⟨rfl, e⟩ := e
  exact h (by rw [eq_of_heq e])

theorem removeLeading_front (a : C.A i j) (ha : C.q a = 1)
    (b : C.A i k) (hb : 0 < C.q b) (p : Path C k l) {r} (c : C.A l r) :
    (⨍ₘ u ← front b p, dropFirst a (resolutionWord u c)) =
    extend (dropFirst a (resolutionWord (cons b p) c)) left := by
  cases p with
  | nil =>
    by_cases h : g a = g b
    · simp only [BasisArrow.g.injEq] at h
      obtain ⟨rfl, h⟩ := h; obtain rfl := eq_of_heq h
      simp [dropFirst_resolutionWord, removeLeading_eq]; rfl
    · simp [dropFirst_resolutionWord, removeLeading_ne h]
  | cons d p =>
    rcases (C.nonneg d).eq_or_lt with e|e
    · obtain rfl := C.homologyIso _ e.symm
      obtain rfl := C.unique _ e.symm
      by_cases h : g a = g b
      · simp only [BasisArrow.g.injEq] at h
        obtain ⟨rfl, h⟩ := h; obtain rfl := eq_of_heq h
        simp [dropFirst_resolutionWord, removeLeading_eq, left_one]
      · simp [dropFirst_resolutionWord, removeLeading_ne h]
    · have lhs : (⨍ₘ u ← front b (cons d p), dropFirst a (resolutionWord u c)) = 0 := by
        simp only [front_cons, extend_extend, extend_basisVec]
        refine extend_vanish fun u hu => ?_
        rw [dropFirst_resolutionWord, removeLeading_miss, extend_zero]
        rw [ha, C.qcomp b d u hu]
        omega

      rw [lhs, dropFirst_resolutionWord]
      by_cases h : g a = g b
      · simp only [BasisArrow.g.injEq] at h
        obtain ⟨rfl, h⟩ := h; obtain rfl := eq_of_heq h
        rw [removeLeading_eq, extend_basisVec, extend_basisVec, left_pos _ e]
      · rw [removeLeading_ne h, extend_zero, extend_zero]

theorem dropFirst_d (a : C.A i j) (ha : C.q a = 1) (z : (simpleResolution C i).G k) :
    extend (((simpleResolution C i).G k).d z) (dropFirst a) =
      - extend (dropFirst a z) ((simpleResolution C j).G k).d := by
  induction z using resolutionWords with
  | page p c =>
    rw [diff_generator, extend_add, dropFirst_right]
    cases p with
    | nil =>
      rw [μ, show left (resolutionWord nil c) = 0 from rfl]
      simp [dropFirst_resolutionWord, removeLeading_nil]
    | cons b p =>
      rw [μ]
      simp -proj only [extend_add, extend_sub, extend_neg, extend_extend, extend_basisVec]
      rcases (C.nonneg b).eq_or_lt with e|e
      · obtain rfl := C.homologyIso _ e.symm
        obtain rfl := C.unique _ e.symm
        have van {m} (r : Path C _ m) := removeLeading_miss a (C.one _) r (by rw [ha, C.qone]; decide)
        rw [left_one, extend_basisVec]
        cases p <;> simp [dropFirst_resolutionWord, van, removeLeading_nil]
      · rw [left_pos _ e, extend_zero, removeLeading_front a ha b e]
        by_cases h : g a = g b
        · simp only [BasisArrow.g.injEq] at h
          obtain ⟨rfl, h⟩ := h; obtain rfl := eq_of_heq h
          rw [dropFirst_resolutionWord, removeLeading_eq]
          simp -proj only [extend_basisVec]
          rw [diff_generator]
          simp only [dropFirst_resolutionWord, removeLeading_eq, extend_basisVec]

          abel
        · simp [dropFirst_resolutionWord, removeLeading_ne h]

theorem dropFirst_degree (a : C.A i j) (ha : C.q a = 1) (z : (simpleResolution C i).G k) :
    ((simpleResolution C j).G k).IsHomogeneous (((simpleResolution C i).G k).degree z + (1, -1))
      (dropFirst a z) := by
  induction z using resolutionWords with
  | page p c =>
    rw [dropFirst_resolutionWord, SimpleResolution.weight]
    refine SupportedOn.extend fun r hr => SupportedOn.basisVec ?_
    rw [removeLeading_at] at hr
    have : cons a r = p := by by_contra ne; exact hr (basisVec_ne ne)
    subst p
    rw [SimpleResolution.weight]
    ext <;> simp [Path.degree, intShift, ha]
    omega

def augmentLast_leftModule (C : PositiveCategory I) (j : I) :
    LeftModule.GradedMap (C.delta.leftModule j) (simpleL C j) 0 where
  g k :=
    { m := fun a => (simpleL C j).act a simpleBasis
      degreeM := fun a => (simpleL C j).degree a simpleBasis
      closed := fun _ => by simp }
  act a x := (simpleL C j).assoc a x simpleBasis

def augmentLast (C : PositiveCategory I) (i j : I) :
    (simpleResolution C i).G j ⇝ₘ simpleBar C i j :=
  (stepN (augmentLast_leftModule C j) (simpleR C i)).toMap

theorem augmentLast_resolutionWord (p : Path C i k) (a : C.A k j) :
    (augmentLast C i j).m (resolutionWord p a) =
      ⨍ₘ u ← (simpleL C j).act a simpleBasis, ⌜barWord (N := simpleL C j) simpleBasis p u⌝ :=
  stepN_apply (M := simpleR C i) (N := C.delta.leftModule j) simpleBasis p a
    (augmentLast_leftModule C j)

theorem augmentLast_gen (p : Path C i j) :
    (augmentLast C i j).m (gen p) = ⌜p.toSimpleBar⌝ := by
  rw [gen, augmentLast_resolutionWord, LeftModule.one, extend_basisVec]; rfl

theorem augmentLast_pos (p : Path C i k) (a : C.A k j) (h : 0 < C.q a) :
    (augmentLast C i j).m (resolutionWord p a) = 0 := by
  rw [augmentLast_resolutionWord]
  change extend (simpleAction (C := C.op) simpleBasis a) _ = _
  rw [simpleAction_pos (C := C.op) _ a h, extend_zero]

variable (f : Path C i j → ℂ)

def evalSimple (k : I) (z : (simpleResolution C i).G k) : Coefficients (SimpleBasis j k) :=

  if h : k = j then
    (⨍ₘ u ← (augmentLast C i k).m z, f (h ▸ ofSimpleBar u)) • ⌜(by subst k; exact simpleBasis)⌝
  else 0

theorem evalSimple_gen (p : Path C i j) :
    evalSimple f j (gen p) = f p • ⌜simpleBasis⌝ := by
  rw [evalSimple, dite_eq_left rfl, augmentLast_gen, extend_basisVec]
  rfl

theorem evalSimple_ne (e : k ≠ j) (z : (simpleResolution C i).G k) :
    evalSimple f k z = 0 := dite_eq_right e

theorem evalSimple_pos (p : Path C i l) (a : C.A l k) (h : 0 < C.q a) :
    evalSimple f k (resolutionWord p a) = 0 := by
  unfold evalSimple
  split
  · rw [augmentLast_pos _ _ h, extend_zero, zero_smul]
  · rfl

theorem evalSimple_act (z : (simpleResolution C i).G k) (a : C.A k l) :
    extend ((simpleResolution C i).act z a) (evalSimple f l) =
    ⨍ₘ v ← evalSimple f k z, (simpleR C j).act v a := by
  rcases (C.nonneg a).eq_or_lt with h|h
  · obtain rfl := C.homologyIso _ h.symm
    rw [C.unique _ h.symm, RightModule.one, extend_basisVec]
    simp [simpleAction_one]
  induction z using resolutionWords
  rw [SimpleResolution.act, extend_extend]
  simp [simpleAction_pos _ _ h]
  exact extend_vanish fun u hu => evalSimple_pos _ _ _ (by
    rw [C.qcomp _ _ u hu]; exact add_pos_of_nonneg_of_pos (C.nonneg _) h)

theorem evalSimple_at (g : Degree) (hf : ∀ p, f p ≠ 0 → p.degree = -g)
    (z : (simpleResolution C i).G k) :
    ((simpleR C j).G k).IsHomogeneous (((simpleResolution C i).G k).degree z + g)
      (evalSimple f k z) := by
  by_cases e : k = j
  · subst k
    induction z using resolutionWords with
    | page p a =>
      rcases (C.nonneg a).eq_or_lt with h|h
      · obtain rfl := C.homologyIso _ h.symm
        rw [SimpleResolution.weight, C.unique _ h.symm, C.qone, intShift_zero, add_zero, ← gen,
            evalSimple_gen]
        by_cases ne : f p = 0
        · rw [ne, zero_smul]; exact SupportedOn.zero
        rw [hf p ne, neg_add_cancel]; exact fun _ _ => rfl
      rw [evalSimple_pos _ _ _ h]
      exact SupportedOn.zero
  · rw [evalSimple_ne _ e]; exact SupportedOn.zero

private theorem move {X Y : Type} (a : Coefficients X) (f : X → ℂ) (y : Coefficients Y) :
    (⨍ₘ x ← a, f x • y) = extend a f • y := by
  induction a using coefficients_ind <;> simp [*, add_smul, mul_smul]

theorem evalSimple_d (z : (simpleResolution C i).G k) :
    extend (((simpleResolution C i).G k).d z) (evalSimple f k) =
    evalSimple (fun p => extend p.bd f) k z := by
  by_cases e : k = j
  · subst k
    unfold evalSimple
    simp only [dite_eq_left]
    change (⨍ₘ u ← ((simpleResolution C i).G j).d z,
      (⨍ₘ v ← (augmentLast C i j).m u, f (ofSimpleBar v)) • ⌜simpleBasis⌝) =
      (⨍ₘ v ← (augmentLast C i j).m z, extend (ofSimpleBar v).bd f) • ⌜simpleBasis⌝
    rw [move, ← extend_extend, ← (augmentLast C i j).closed, extend_extend]
    simp only [bd, toSimpleBar_ofSimpleBar, extend_extend, extend_basisVec]
  · rw [evalSimple_ne _ e]
    exact extend_vanish (fun _ _ => evalSimple_ne _ e _)

theorem coefficients_simpleBasis (v : Coefficients (SimpleBasis j j)) :
    v = v simpleBasis • ⌜simpleBasis⌝ := by
  ext x
  have : x = simpleBasis := by

    cases x; rfl
  subst x
  simp

theorem by_gen (m r : ∀ k, (simpleResolution C i).G k → Coefficients (SimpleBasis j k))
    (hm : ∀ {k l : I} (z : (simpleResolution C i).G k) (a : C.A k l),
      extend ((simpleResolution C i).act z a) (m l) = ⨍ₘ v ← m k z, (simpleR C j).act v a)
    (hr : ∀ {k l : I} (z : (simpleResolution C i).G k) (a : C.A k l),
      extend ((simpleResolution C i).act z a) (r l) = ⨍ₘ v ← r k z, (simpleR C j).act v a)
    (h : ∀ p, m j (gen p) simpleBasis = r j (gen p) simpleBasis) : m = r := by
  have main {k} (p : Path C i k) : m k (gen p) = r k (gen p) := by
    ext x; cases x; exact h _
  funext k z
  induction z using resolutionWords with
  | page p a =>
    have e := hm (gen p) a
    have g := hr (gen p) a
    rw [gen_act, extend_basisVec] at e g
    rw [e, g, main]

theorem d_gen (m : ∀ k, (simpleResolution C i).G k → Coefficients (SimpleBasis j k))
    (hm : ∀ {k l : I} (z : (simpleResolution C i).G k) (a : C.A k l),
      extend ((simpleResolution C i).act z a) (m l) = ⨍ₘ v ← m k z, (simpleR C j).act v a)
    (p : Path C i j) :
    extend (((simpleResolution C i).G j).d (gen p)) (m j) simpleBasis =
    ⨍ₘ u ← p.bd, m j (gen u) simpleBasis := by

  have e :=
    by_gen m (evalSimple (fun u => m j (gen u) simpleBasis)) hm (fun _ _ => evalSimple_act ..)
    (fun u => by rw [evalSimple_gen]; simp)
  conv => lhs; rw [e]
  rw [evalSimple_d, evalSimple_gen]
  simp

end SimpleResolution

end

end OAI.Algebra.Graded.KoszulDuality
