import OAI.Algebra.Graded.KoszulDuality.RelativeHochschild

/-!
Local cyclic traces determine relative Hochschild cycles by assigning coefficients to based loops.
Rotation gives the compatibility of these coefficients at different basepoints.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open BasedComplex Path Hochschild
open BigradedComplex

variable {I : Type} {C : PositiveCategory I} {i j k : I}

def unitCycle (p : Path C i i) : Loop C := cyclicWord (C.one i) p

theorem unitCycle_inj : Function.Injective (@unitCycle I C i) := by
  intro p q h; simpa [unitCycle, cyclicWord] using h

theorem unitCycle_degree (p : Path C i i) : Hochschild.degree (unitCycle p) = p.degree := by
  simp [Hochschild.degree, unitCycle, cyclicWord, show intShift 0 = 0 from rfl]

theorem diagonalLoop_unitCycle (p : Path C i i) :
    DiagonalLoop (unitCycle p) ↔ p.UnitDegree ∧ 0 < p.len := by
  rw [DiagonalLoop, unitCycle_degree]
  change (_ ∧ (- (p.len : ℤ) + p.intDegree = 0 ∧ 0 < p.intDegree)) ↔ _
  rw [unitDegree_iff]
  change (p.Positive ∧ _) ↔ _
  by_cases hp : p.Positive
  · simp only [hp, true_and]; omega
  · simp [hp]

theorem DiagonalLoop.shape {y : Loop C} (hy : DiagonalLoop y) :
    ∃ (i : I) (p : Path C i i), y = unitCycle p := by
  cases y with
  | w a p =>
    have h := hy.2.1
    simp [totalDegree, Hochschild.degree, intShift, Path.degree] at h
    have := p.len_le_intDegree hy.1
    have := C.nonneg a
    have e : C.q a = 0 := by omega
    obtain rfl := C.homologyIso a e
    rw [C.unique a e]
    exact ⟨_, p, rfl⟩

namespace ParityGrading

def phase (t : ParityGrading C) (i : I) := KoszulDuality.sign (t.parity i)

variable (t : ParityGrading C)

@[scoped simp] theorem sq (i : I) : t.phase i * t.phase i = 1 := KoszulDuality.sign_sq _

theorem nz (i : I) : t.phase i ≠ 0 :=
  fun h => one_ne_zero ((t.sq i).symm.trans (by rw [h, zero_mul]))

theorem phase_path (p : Path C i j) (hp : p.UnitDegree) :
    p.sign = t.phase i * t.phase j := by
  obtain ⟨x, h⟩ := t.path p
  rw [hp.intDegree] at h
  rw [Path.sign, show (p.len : ℤ) = x+x+t.parity i+t.parity j by omega,
      KoszulDuality.sign_add, KoszulDuality.sign_add, KoszulDuality.sign_add, KoszulDuality.sign_sq, one_mul]
  rfl

end ParityGrading

def atBasepoint (i : I) (z : Coefficients (Loop C)) : Coefficients (Path C i i) :=
  Finsupp.comapDomain unitCycle z unitCycle_inj.injOn

theorem atBasepoint_apply (z : Coefficients (Loop C)) (p : Path C i i) :
    atBasepoint i z p = z (unitCycle p) := Finsupp.comapDomain_apply ..

theorem dv_zero (y : Loop C) : verticalDiff y = 0 := by cases y; simp [verticalDiff]

theorem at_dm (z : Coefficients (Loop C)) (p : Path C i i) :
    extend z innerDiff (unitCycle p) = extend (atBasepoint i z) Path.μ p := by

  classical
  induction z using coefficients_ind' with
  | zero =>
    have h : atBasepoint i (0 : Coefficients (Loop C)) = 0 := by ext; simp [atBasepoint_apply]
    simp [h]
  | add a b ha hb =>
    have h : atBasepoint i (a+b) = atBasepoint i a + atBasepoint i b := by ext; simp [atBasepoint_apply]
    simp [h, ha, hb]
  | ket y c =>
    rw [extend_smul, extend_basisVec]
    by_cases h : ∃ r : Path C i i, y = unitCycle r
    · obtain ⟨r, rfl⟩ := h
      have e : atBasepoint i (c • ⌜unitCycle r⌝) = c • ⌜r⌝ := by ext; simp [atBasepoint_apply,basisVec_apply,unitCycle_inj.eq_iff]
      have m : innerDiff (unitCycle r) (unitCycle p) = r.μ p :=
        extend_hit _ unitCycle p (unitCycle p) (fun _ => unitCycle_inj.eq_iff)
      simp [e, m]
    · have e : atBasepoint i (c • ⌜y⌝) = 0 := by
        ext p; simp [atBasepoint_apply, basisVec_ne (show y ≠ unitCycle p from fun u => h ⟨p, u⟩)]
      have m : innerDiff y (unitCycle p) = 0 := by
        cases y with
        | w a r =>
          rw [innerDiff]
          refine extend_miss _ _ _ fun u hu => ?_
          simp only [unitCycle, cyclicWord, CyclicBasis.w.injEq] at hu
          obtain ⟨rfl, rfl, eq, _⟩ := hu
          exact h ⟨r, by rw [eq_of_heq eq]; rfl⟩
      simp [e, m]

variable {z : Coefficients (Loop C)}

theorem at_dm_ne (hz : SupportedOn z DiagonalLoop) (a : C.A i j) (p : Path C j i) (h : C.q a ≠ 0) :
    extend z innerDiff (cyclicWord a p) = 0 := by

  rw [extend_apply]
  refine extend_vanish fun y hy => ?_
  obtain ⟨k, r, rfl⟩ := (hz y hy).shape
  change (⨍ₘ u ← r.μ, ⌜unitCycle u⌝) _ = _
  refine extend_miss _ _ _ fun u hu => ?_
  simp only [unitCycle, cyclicWord, CyclicBasis.w.injEq] at hu
  obtain ⟨rfl, rfl, eq, _⟩ := hu
  exact h (by rw [← eq_of_heq eq, C.qone])

theorem first_exists (p : Path C i j) (h : 0 < p.len) :
    ∃ (k : I) (a : C.A i k) (q : Path C k j), p = cons a q := by
  cases p; simp at h; exact ⟨_, _, _, rfl⟩

theorem last_exists (p : Path C i j) (h : 0 < p.len) :
    ∃ (k : I) (q : Path C i k) (a : C.A k j), p = q.snoc a := by
  induction p using casesSnoc; simp at h; exact ⟨_, _, _, rfl⟩

theorem at_left (hz : SupportedOn z DiagonalLoop) (a : C.A i j) (p : Path C j i) :
    extend z left (cyclicWord a p) = z (unitCycle (cons a p)) := by
  rw [extend_point _ _ (unitCycle (cons a p))]
  · simp [unitCycle, cyclicWord, left_cons]
  intro y h hy
  obtain ⟨k, r, rfl⟩ := (hz y hy).shape
  obtain ⟨l, b, q, rfl⟩ := first_exists r ((diagonalLoop_unitCycle _).mp (hz _ hy)).2
  have hn : cyclicWord b q ≠ cyclicWord a p := by
    intro e
    simp only [cyclicWord, CyclicBasis.w.injEq] at e
    obtain ⟨rfl, rfl, he, hq⟩ := e
    exact h (by rw [eq_of_heq he, eq_of_heq hq])
  simp only [unitCycle, cyclicWord, left_cons]
  change (⨍ₘ u ← C.comp (C.one _) b, ⌜cyclicWord u q⌝) (cyclicWord a p) = _
  rw [C.left, extend_basisVec, basisVec_ne hn]

theorem at_right (hz : SupportedOn z DiagonalLoop) (a : C.A i j) (p : Path C j i) :
    extend z right (cyclicWord a p) = z (unitCycle (p.snoc a)) * -p.sign := by
  rw [extend_point _ _ (unitCycle (p.snoc a))]
  · simp [unitCycle, cyclicWord, right_snoc]

  intro y h hy
  obtain ⟨k, r, rfl⟩ := (hz y hy).shape
  obtain ⟨l, q, b, rfl⟩ := last_exists r ((diagonalLoop_unitCycle _).mp (hz _ hy)).2
  have hn : cyclicWord b q ≠ cyclicWord a p := by
    intro e
    simp only [cyclicWord, CyclicBasis.w.injEq] at e
    obtain ⟨rfl, rfl, he, hq⟩ := e
    exact h (by rw [eq_of_heq he, eq_of_heq hq])
  simp only [unitCycle, cyclicWord, right_snoc]
  change (-(q.sign • (⨍ₘ u ← C.comp b (C.one _), ⌜cyclicWord u q⌝))) (cyclicWord a p) = _
  simp [basisVec_ne hn]

theorem coeff_d (t : ParityGrading C) (hz : SupportedOn z DiagonalLoop) (a : C.A i j)
    (p : Path C j i) :
    extend z Hochschild.d (cyclicWord a p) =
      extend z innerDiff (cyclicWord a p) + z (unitCycle (cons a p)) +
        z (unitCycle (p.snoc a)) := by
  have h : extend z verticalDiff = 0 := extend_vanish fun y _ => dv_zero y
  unfold Hochschild.d
  simp only [extend_fadd, h, zero_add, Finsupp.add_apply, at_left hz, at_right hz]
  by_cases g : z (unitCycle (p.snoc a)) = 0
  · rw [g, zero_mul]
  have s : (p.snoc a).sign = 1 :=
    (t.phase_path _ ((diagonalLoop_unitCycle _).mp (hz _ g)).1).trans (t.sq _)
  rw [sign_snoc] at s
  rw [s, mul_one]

theorem unitCycle_zero (hz : SupportedOn z DiagonalLoop) (p : Path C i i) (h : ¬p.UnitDegree) :
    z (unitCycle p) = 0 :=
  not_not.mp fun ne => h ((diagonalLoop_unitCycle _).mp (hz _ ne)).1

theorem coeff_unit (t : ParityGrading C) (hz : SupportedOn z DiagonalLoop) (p : Path C i i) :
    extend z Hochschild.d (unitCycle p) = extend (atBasepoint i z) Path.μ p := by
  rw [unitCycle, coeff_d t hz, unitCycle_zero hz, unitCycle_zero hz, add_zero, add_zero]
  · exact at_dm z p
  · simp [Path.snoc]
  · simp

variable {P : I → Prop}

theorem rel_iff (t : ParityGrading C) (hz : SupportedOn z DiagonalLoop)
    (outside : SupportedOn z (fun y => ¬LiesIn P y)) :
    z ∈ relative C P ↔
    ((∀ {i j : I} (a : C.A i j) (p : Path C j i),
        z (unitCycle (cons a p)) = -z (unitCycle (p.snoc a))) ∧
    (∀ {i : I} (p : Path C i i), ¬p.In P → extend (atBasepoint i z) Path.μ p = 0)) := by
  constructor
  · rintro ⟨_, _, d⟩
    constructor
    · intro i j a p
      by_cases h : p.In P
      · have kill {k} (q : Path C k k) (g : q.In P) : z (unitCycle q) = 0 :=
          not_not.mp fun n => outside _ n g
        rw [kill, kill, neg_zero]
        · simp [Path.snoc,h,h.first,h.last]
        · exact ⟨h.last, h⟩

      by_cases ha : C.q a = 0
      · rw [unitCycle_zero hz, unitCycle_zero hz, neg_zero] <;> simp [Path.snoc, ha]
      have e : extend z Hochschild.d (cyclicWord a p) = 0 := not_not.mp fun ne => h (d _ ne)
      rw [coeff_d t hz, at_dm_ne hz _ _ ha, zero_add] at e
      exact eq_neg_of_add_eq_zero_left e
    · intro i p h
      rw [← coeff_unit t hz]
      exact not_not.mp fun n => h (d _ n)
  · rintro ⟨rot, mu⟩
    refine ⟨hz, outside, ?_⟩
    rintro ⟨a, p⟩ ne
    by_cases ha : C.q a = 0
    · obtain rfl := C.homologyIso _ ha
      obtain rfl := C.unique _ ha
      by_contra h
      exact ne ((coeff_unit t hz _).trans (mu _ h))
    · exact absurd (by
        change extend z Hochschild.d (cyclicWord a p) = _
        rw [coeff_d t hz, at_dm_ne hz _ _ ha, rot, zero_add, neg_add_cancel]) ne

theorem atBasepoint_closed (t : ParityGrading C) (z : relative C P) (h : ¬P i) :
    extend (atBasepoint i z.val) Path.μ = 0 := by
  ext p
  exact (((rel_iff t z.prop.1 z.prop.2.1).mp z.prop).2 p (fun u => h u.first))

theorem atBasepoint_supportedOn (z : relative C P) :
    SupportedOn (atBasepoint i z.val) Path.UnitDegree := by
  intro p ne
  rw [atBasepoint_apply] at ne
  exact ((diagonalLoop_unitCycle _).mp (z.prop.1 _ ne)).1

theorem rotate_many (t : ParityGrading C) (z : relative C P)
    (p : Path C i j) (q : Path C j i) :
    z.val (unitCycle (p.join q)) = p.sign * z.val (unitCycle (q.join p)) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have rot := ((rel_iff t z.prop.1 z.prop.2.1).mp z.prop).1 a
    rw [cons_join, rot, Path.snoc, join_join, ih]
    simp

theorem turn (t : ParityGrading C) (z : relative C P)
    (p : Path C i j) (q : Path C j i) :
    t.phase i * z.val (unitCycle (p.join q)) = t.phase j * z.val (unitCycle (q.join p)) := by
  rw [rotate_many t z p q]
  by_cases h : p.UnitDegree
  · rw [t.phase_path p h, ← mul_assoc, ← mul_assoc, t.sq, one_mul]
  · rw [unitCycle_zero z.prop.1 (q.join p) (by simp [h]), mul_zero, mul_zero, mul_zero]

theorem relative_zero (t : ParityGrading C) (z : relative C P)
    (hz : ∀ {i : I}, ¬P i → ∀ p : Path C i i, z.val (unitCycle p) = 0) : z = 0 := by
  apply Subtype.ext
  ext y
  change z.val y = 0
  by_contra ne
  obtain ⟨i, p, rfl⟩ := (z.prop.1 y ne).shape
  obtain ⟨k, u, v, h, rfl⟩ := exists_factor_of_not_mem p (z.prop.2.1 _ ne)
  exact ne (by rw [rotate_many t z u v, hz h, mul_zero])

theorem relative_of_localCyclicTrace (t : ParityGrading C) (d : LocalCyclicTrace C P)
    (z : Coefficients (Loop C))
    (hz : SupportedOn z DiagonalLoop)
    (hz_eq : ∀ {i : I} (p : Path C i i), z (unitCycle p) = t.phase i * d.read p)
    (closed : ∀ {i : I}, ¬P i → extend (atBasepoint i z) Path.μ = 0) :
    z ∈ relative C P := by
  have twist {i j : I} (p : Path C i j) (q : Path C j i) :
      z (unitCycle (p.join q)) = p.sign * z (unitCycle (q.join p)) := by
    by_cases h : p.UnitDegree
    · rw [t.phase_path p h, hz_eq, hz_eq, d.rotate p]
      rw [mul_assoc, ← mul_assoc (t.phase j), t.sq, one_mul]
    · rw [unitCycle_zero hz, unitCycle_zero hz, mul_zero] <;> simp [h]
  have out : SupportedOn z (fun y => ¬LiesIn P y) := by
    intro y hy g
    obtain ⟨i, p, rfl⟩ := (hz y hy).shape
    exact hy (by rw [hz_eq, d.read_zero _ g, mul_zero])
  rw [rel_iff t hz out]
  constructor
  · intro i j a p
    simpa [Path.snoc] using twist (cons a nil) p
  · intro i p hp
    obtain ⟨k, u, v, tv, rfl⟩ := exists_factor_of_not_mem p hp
    refine cut_zero (atBasepoint i z) (atBasepoint k z) ?_ ?_ (closed tv) u v
    · intro p q
      rw [atBasepoint_apply, atBasepoint_apply, twist q p, ← mul_assoc, q.sign_sq, one_mul]
    · intro p hp
      rw [atBasepoint_apply] at hp
      exact (t.phase_path p ((diagonalLoop_unitCycle _).mp (hz _ hp)).1).trans (t.sq _)

inductive BasedLoop (C : PositiveCategory I) where
  | basedLoop {i : I} (p : Path C i i)

def BasedLoop.loop : BasedLoop C → Loop C | .basedLoop p => unitCycle p

theorem basedLoop_inj : Function.Injective (@BasedLoop.loop I C) := by
  rintro ⟨p⟩ ⟨q⟩ h
  simp only [BasedLoop.loop, unitCycle, cyclicWord, CyclicBasis.w.injEq] at h
  obtain ⟨rfl, _, _, g⟩ := h
  rw [eq_of_heq g]

theorem realize [Finite I] [∀ i j, Finite (C.A i j)]
    (t : ParityGrading C) (d : LocalCyclicTrace C P) (m : ℕ)
    (edge : ∀ {i : I} (h : ¬P i) (p : Path C i i), d.t h p ≠ 0 →
      p.UnitDegree ∧ 0 < p.len ∧ p.len = m) :
    ∃ z : Coefficients (Loop C), SupportedOn z DiagonalLoop ∧ C.hochschildComplex.IsHomogeneous
      (-m, m) z ∧
      ∀ {i : I} (p : Path C i i), z (unitCycle p) = t.phase i * d.read p := by
  let c : BasedLoop C → ℂ := fun
    | @BasedLoop.basedLoop _ _ i p => t.phase i * d.read p
  have good {i : I} (p : Path C i i) (h : c (.basedLoop p) ≠ 0) :
      p.UnitDegree ∧ 0 < p.len ∧ p.len = m := by
    have ne : d.read p ≠ 0 := right_ne_zero_of_mul h
    obtain ⟨k, u, v, tv, rfl⟩ := exists_factor_of_not_mem p (fun hp => ne (d.read_zero _ hp))
    rw [d.at_cut u v tv] at ne
    obtain ⟨pt, l, a⟩ := edge tv _ ne
    simpa [and_comm, Nat.add_comm] using And.intro pt (And.intro l a)

  have fin : (Function.support c).Finite := by
    have a : Set.Finite (⋃ i, BasedLoop.basedLoop '' {p : Path C i i | p.len = m}) :=
      Set.finite_iUnion fun _ => (finite_len m).image _
    refine a.subset ?_
    rintro ⟨p⟩ hp
    exact Set.mem_iUnion.mpr ⟨_, p, (good p hp).2.2, rfl⟩
  refine ⟨⨍ₘ u ← Finsupp.ofSupportFinite c fin, ⌜u.loop⌝, SupportedOn.extend ?_,
      SupportedOn.extend ?_, ?_⟩
  · rintro ⟨p⟩ hp
    exact SupportedOn.basisVec ((diagonalLoop_unitCycle p).mpr ⟨(good p hp).1, (good p hp).2.1⟩)
  · rintro ⟨p⟩ hp
    obtain ⟨pt, _, l⟩ := good p hp
    refine SupportedOn.basisVec ?_
    change Hochschild.degree (unitCycle p) = _
    rw [unitCycle_degree, Path.degree, pt.intDegree, l]
  · intro i p
    exact extend_hit _ BasedLoop.loop (.basedLoop p) (BasedLoop.loop (.basedLoop p))
      (fun _ => basedLoop_inj.eq_iff)

end

end OAI.Algebra.Graded.KoszulDuality
