import OAI.Algebra.Graded.KoszulDuality.PathSplitting

/-!
The inclusion of a full subcategory defines a relative boundary map on cyclic words. Grading and
purity control the image and kernel of this map.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open BasedComplex Path Hochschild Function
open BigradedComplex OAI.CategoryTheory.BigradedDG
variable {I J : Type}

abbrev PositiveCategory.part (C : PositiveCategory I) (e : J ↪ I) : PositiveCategory J where
  A i j := C.A (e i) (e j)
  q := C.q
  comp := C.comp
  one i := C.one (e i)
  left := C.left
  right := C.right
  assoc := C.assoc
  qcomp := C.qcomp
  qone _ := C.qone _
  nonneg := C.nonneg
  homologyIso a h := e.injective (C.homologyIso a h)
  unique := C.unique

abbrev PositiveCategory.hochschildComplex (C : PositiveCategory I) := bar C.delta

abbrev Loop (C : PositiveCategory I) := CyclicBasis C.delta

variable {C : PositiveCategory I} {e : J ↪ I} {i j k : J}

namespace Path

def upcast {i j : J} : Path (C.part e) i j → Path C (e i) (e j)
  | nil => nil
  | cons a p => cons a p.upcast

attribute [scoped simp] upcast

variable (p : Path (C.part e) i j)

@[scoped simp] theorem len_upcast : p.upcast.len = p.len := by induction p <;> simp [*]

@[scoped simp] theorem intDegree_upcast : p.upcast.intDegree = p.intDegree := by
  induction p <;> simp [*]

@[scoped simp] theorem positive_upcast : p.upcast.Positive ↔ p.Positive := by
  induction p <;> simp [*]

@[scoped simp] theorem degree_upcast : p.upcast.degree = p.degree := by simp [Path.degree]

@[scoped simp] theorem sign_upcast : p.upcast.sign = p.sign := by simp [Path.sign]

theorem upcast_inj : Injective (@upcast I J C e i j) := by
  intro p
  induction p with
  | nil =>
    intro q h
    exact (eq_nil q (by rw [← len_upcast, ← h]; rfl)).symm
  | cons a p ih =>
    intro q
    cases q with
    | nil => simp
    | cons b r =>
      intro h
      simp only [upcast, Path.cons.injEq] at h
      obtain rfl := e.injective h.1
      rw [eq_of_heq h.2.1, ih (eq_of_heq h.2.2)]

theorem upcast_snoc (a : (C.part e).A j k) :
    (p.snoc a).upcast = p.upcast.snoc a := by
  induction p with
  | nil => rfl
  | cons => simp [cons_snoc, *]

theorem in_upcast : p.upcast.In (Set.range e) := by
  induction p <;> simp [*] <;> exact ⟨_, rfl⟩

theorem from_in {i j : J} (r : Path C (e i) (e j)) (h : r.In (Set.range e)) :
    ∃ p : Path (C.part e) i j, p.upcast = r := by

  suffices aux : ∀ {x y : I} (r : Path C x y), r.In (Set.range e) →
      ∀ {i j}, x = e i → y = e j → ∃ p : Path (C.part e) i j, HEq p.upcast r by
    simpa using aux r h rfl rfl
  intro x y r
  induction r with
  | nil =>
    rintro _ i j rfl h
    have := e.injective h; subst j
    exact ⟨nil, HEq.rfl⟩
  | cons a p ih =>
    rintro ⟨_, hp⟩ i j rfl rfl
    obtain ⟨k,rfl⟩ := hp.first
    obtain ⟨q, hq⟩ := ih hp rfl rfl
    obtain rfl := eq_of_heq hq
    exact ⟨cons a q, HEq.rfl⟩

theorem μ_upcast :
    (⨍ₘ r ← p.μ, ⌜r.upcast⌝) = p.upcast.μ := by
  induction p with
  | nil => simp [μ]
  | cons a p ih =>
    rw [upcast, μ, μ, ←ih]
    cases p <;> simp

end Path

def cyclicWord {u v : I} (x : C.A u v) (p : Path C v u) : Loop C := w x p

def LiesIn (P : I → Prop) : Loop C → Prop
  | w _ p => p.In P

def inject : Loop (C.part e) → Loop C
  | w x p => w x p.upcast

theorem inject_inj : Injective (inject (C := C) (e := e)) := by
  rintro ⟨x, p⟩ ⟨y, q⟩ h
  simp only [inject, CyclicBasis.w.injEq] at h
  obtain rfl := e.injective h.1
  obtain rfl := e.injective h.2.1
  rw [eq_of_heq h.2.2.1, upcast_inj (eq_of_heq h.2.2.2)]

theorem in_inject (z : Loop (C.part e)) : LiesIn (Set.range e) (inject z) := by
  cases z; exact in_upcast _

set_option backward.isDefEq.respectTransparency false in
theorem inject_surj {y : Loop C} (h : LiesIn (Set.range e) y) :
    ∃ z : Loop (C.part e), inject z = y := by
  cases y with
  | w x p =>
    rw [LiesIn] at h
    obtain ⟨_,rfl⟩ := h.first
    obtain ⟨_, rfl⟩ := h.last
    obtain ⟨q, rfl⟩ := from_in p h
    exact ⟨w x q, rfl⟩

theorem inject_degree (z : Loop (C.part e)) :
    Hochschild.degree (inject z) = Hochschild.degree z := by
  cases z; simp [inject, Hochschild.degree]

theorem inject_positive (z : Loop (C.part e)) : (inject z).Positive ↔ z.Positive := by
  cases z; exact positive_upcast _

variable (C e)

def inclusion : (C.part e).hochschildComplex ⇝ₘ C.hochschildComplex where
  m z := ⌜inject z⌝
  degreeM z := SupportedOn.basisVec (inject_degree z)
  closed z := by
    change extend _ Hochschild.d = extend (Hochschild.d _) _
    rw [extend_basisVec, Hochschild.d, Hochschild.d, extend_add, extend_add, extend_add]
    cases z with
    | w x p =>
      refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_
      · simp [inject, verticalDiff]; right; exact extend_zero _
      · simp [inject, innerDiff, ←μ_upcast]
      · cases p <;> simp [inject, left_nil, left_cons]
      · induction p using casesSnoc <;> simp [inject, right_nil, right_snoc, upcast_snoc]

theorem inclusion_hit (x : Coefficients (Loop (C.part e))) (z : Loop (C.part e)) :
    extend x (inclusion C e).m (inject z) = x z := extend_hit x inject z _
      (fun _ => inject_inj.eq_iff)

theorem inclusion_inj : Injective (fun x => extend x (inclusion C e).m) := by
  intro x y h
  ext z
  rw [←inclusion_hit, ←inclusion_hit]
  exact congrArg (fun a : Coefficients _ => a (inject z)) h

theorem inclusion_liesIn (x : Coefficients (Loop (C.part e))) :
    SupportedOn (extend x (inclusion C e).m) (LiesIn (Set.range e)) :=
  SupportedOn.extend fun z _ => SupportedOn.basisVec (in_inject z)

open scoped Classical

def restrictLoop (y : Loop C) :=
  if h : LiesIn (Set.range e) y then ⌜(inject_surj h).choose⌝ else 0

theorem put_witness (x : Coefficients (Loop C)) (h : SupportedOn x (LiesIn (Set.range e))) :
    extend (extend x (restrictLoop C e)) (inclusion C e).m = x := by
  rw [extend_extend]
  conv => rhs; rw [←extend_id x]

  apply extend_congr
  intro y hy
  rw [restrictLoop, dite_eq_left (h y hy), extend_basisVec]
  exact congrArg basisVec (inject_surj (h y hy)).choose_spec

theorem liesIn_d (x : Coefficients (Loop C)) (h : SupportedOn x (LiesIn (Set.range e))) :
    SupportedOn (extend x Hochschild.d) (LiesIn (Set.range e)) := by
  rw [← put_witness C e x h, (inclusion C e).closed']
  exact inclusion_liesIn C e _

theorem restrictLoop_at {g : KoszulDuality.Degree} {x : Coefficients (Loop C)}
    (hx : C.hochschildComplex.IsHomogeneous g x) :
    (C.part e).hochschildComplex.IsHomogeneous g (extend x (restrictLoop C e)) := by
  refine SupportedOn.extend fun y hy => ?_
  rw [restrictLoop]
  split
  next h =>
    refine SupportedOn.basisVec ((inject_degree _).symm.trans ?_)
    exact (congrArg Hochschild.degree (inject_surj h).choose_spec).trans (hx y hy)

  next => exact SupportedOn.zero

variable {C e}

/-- Degree-diagonal bottom edge, away from degree zero. -/
def DiagonalLoop (y : Loop C) : Prop :=
  y.Positive ∧ totalDegree (Hochschild.degree y) = 0 ∧ 0 < (Hochschild.degree y).2

/-- Relative cycles of diagonal 0, represented on words outside the corner. -/
def relative (C : PositiveCategory I) (P : I → Prop) : Submodule ℂ (Coefficients (Loop C)) where
  carrier := {z | SupportedOn z DiagonalLoop ∧ SupportedOn z (fun y => ¬LiesIn P y) ∧ SupportedOn (extend z Hochschild.d) (LiesIn P)}
  zero_mem' := ⟨.zero, .zero, by rw [extend_zero]; exact .zero⟩
  add_mem' := by
    rintro x y ⟨a, b, c⟩ ⟨d, e, f⟩
    exact ⟨a.add d, b.add e, by rw [extend_add]; exact c.add f⟩
  smul_mem' := by
    rintro t x ⟨a, b, c⟩
    exact ⟨a.smul t, b.smul t, by rw [extend_smul]; exact c.smul t⟩

variable (C e)

def boundaryChain (z : relative C (Set.range e)) :=
  extend (extend z.val Hochschild.d) (restrictLoop C e)

theorem inclusion_boundaryChain (z : relative C (Set.range e)) :
    extend (boundaryChain C e z) (inclusion C e).m = extend z.val Hochschild.d :=
  put_witness _ _ _ z.prop.2.2

theorem boundaryChain_cycle (z : relative C (Set.range e)) :
    extend (boundaryChain C e z) (C.part e).hochschildComplex.d = 0 := by
  apply inclusion_inj C e
  beta_reduce
  rw [← (inclusion C e).closed', inclusion_boundaryChain, extend_zero]
  exact C.hochschildComplex.dd' _

def boundary : (relative C (Set.range e)) →ₗ[ℂ] (C.part e).hochschildComplex.H where
  toFun z := (C.part e).hochschildComplex.cls _ (boundaryChain_cycle C e z)
  map_add' x y := by
    rw [←cls_add]
    exact cls_congr (by simp [boundaryChain])
  map_smul' c x := by
    rw [RingHom.id_apply, ←cls_smul]
    exact cls_congr (by simp [boundaryChain])

theorem boundary_gr {z : relative C (Set.range e)} {g : KoszulDuality.Degree}
    (hz : C.hochschildComplex.IsHomogeneous g z.val) :
    Morita.Homogeneous (g + homShift) (boundary C e z) :=
  gr_cls (restrictLoop_at C e (C.hochschildComplex.at_d hz))

variable {C e}

def PureHH (C : PositiveCategory I) : Prop :=
  ∀ g (y : C.hochschildComplex.H), Morita.Homogeneous g y → y ≠ 0 → g = 0

structure ParityGrading (C : PositiveCategory I) where
  parity : I → ℤ
  even {i j : I} (a : C.A i j) : Even (C.q a - parity i - parity j)

theorem loop_degree_bounds {y : Loop C} (h : y.Positive) :
    0 ≤ totalDegree (Hochschild.degree y) ∧ (Hochschild.degree y).1 ≤ 0 := by
  cases y with
  | w a p =>
    have := C.nonneg a
    have := p.len_le_intDegree h
    simp [totalDegree, Hochschild.degree, Path.degree, intShift]
    omega

namespace ParityGrading

variable (t : ParityGrading C) {s v : I}

theorem path (p : Path C s v) : Even (p.intDegree - t.parity s - t.parity v) := by
  induction p with
  | @nil i => exact ⟨-t.parity i, by simp; omega⟩
  | @cons i j k a p ih =>
    obtain ⟨x, h⟩ := ih
    obtain ⟨u, e⟩ := t.even a
    exact ⟨u+x+t.parity j, by rw [intDegree]; omega⟩

include t

theorem loop (y : Loop C) : Even (Hochschild.degree y).2 := by
  cases y with
  | @w i j a p =>
    obtain ⟨x, h⟩ := t.path p
    obtain ⟨u, g⟩ := t.even a
    exact ⟨u+x+t.parity i+t.parity j, by simp [Hochschild.degree, intShift, Path.degree]; omega⟩

end ParityGrading

namespace Hochschild

variable {P : Bimodule C C}

def normalize (P : Bimodule C C) : bar P ⇝ₘ bar P where
  m := Hochschild.norm
  degreeM z := by unfold Hochschild.norm; split; exact SupportedOn.basisVec rfl; exact SupportedOn.zero
  closed := norm_d

theorem normalize_id (y : (bar P).H) : (normalize P).h y = y := by
  have u : Homotopy _ _ (bar P).Id (normalize P) := ⟨Hochschild.insertUnit, homotopy⟩
  rw [←u.eq, Map.h_Id]

theorem normalize_positive (a : Coefficients (CyclicBasis P)) :
    SupportedOn (extend a (normalize P).m) CyclicBasis.Positive := cut_supportedOn _ a

theorem normalize_fixed {a : Coefficients (CyclicBasis P)}
    (ha : SupportedOn a CyclicBasis.Positive) :
    extend a (normalize P).m = a := ha.cut_yes

theorem positive_rep {g : KoszulDuality.Degree} {y : (bar P).H} (hy : Morita.Homogeneous g y) :
    ∃ a ha, (bar P).IsHomogeneous g a ∧ SupportedOn a CyclicBasis.Positive ∧ (bar P).cls a ha =
      y := by
  obtain ⟨b, hb, t, rfl⟩ := cls_surj_at hy
  exact ⟨_, _, Map.at_m (f := normalize P) t, normalize_positive b,
    ((normalize P).h_cls hb).symm.trans (normalize_id _)⟩

theorem positive_fill {g : KoszulDuality.Degree} {a : Coefficients (CyclicBasis P)} {ha}
    (w : (bar P).IsHomogeneous g a) (ap : SupportedOn a CyclicBasis.Positive)
    (h : (bar P).cls a ha = 0) :
    ∃ z, (bar P).IsHomogeneous (g-homShift) z ∧ SupportedOn z CyclicBasis.Positive ∧
      extend z (bar P).d = a := by
  obtain ⟨b, t, rfl⟩ := cls_zero_at w h
  exact ⟨_, Map.at_m (f := normalize P) t, normalize_positive b,
    ((normalize P).closed' b).trans (normalize_fixed ap)⟩

end Hochschild

theorem diagonalLoop_closed_zero (pure : PureHH C) {g : KoszulDuality.Degree} (hne : g ≠ 0)
    (hδ : totalDegree g = 0)
    {x : Coefficients (Loop C)} (w : C.hochschildComplex.IsHomogeneous g x)
      (xp : SupportedOn x CyclicBasis.Positive)
    (hx : extend x C.hochschildComplex.d = 0) : x = 0 := by
  have h : C.hochschildComplex.cls x hx = 0 := by by_contra a; exact hne (pure _ _ (gr_cls w) a)
  obtain ⟨b, t, bp, rfl⟩ := positive_fill w xp h
  have : b = 0 := by
    refine SupportedOn.empty fun z hz => ?_
    have le := (loop_degree_bounds (bp z hz)).1
    rw [show Hochschild.degree z = _ from t z hz] at le
    simp [totalDegree, homShift] at le
    unfold totalDegree at hδ
    omega
  rw [this, extend_zero]

theorem inclusion_positive {x : Coefficients (Loop (C.part e))}
    (xp : SupportedOn x CyclicBasis.Positive) :
    SupportedOn (extend x (inclusion C e).m) CyclicBasis.Positive :=
  SupportedOn.extend fun z hz => SupportedOn.basisVec ((inject_positive z).mpr (xp z hz))

theorem secure_part (pure : PureHH C) (t : ParityGrading C)
    {g : KoszulDuality.Degree} {y : (C.part e).hochschildComplex.H} (hy : Morita.Homogeneous g y)
      (hne : y ≠ 0) :
    Even g.2 ∧ 0 ≤ totalDegree g ∧ (totalDegree g = 0 → g = 0) := by
  obtain ⟨x, hx, w, xp, rfl⟩ := positive_rep hy
  obtain ⟨z, hz⟩ : ∃ z, x z ≠ 0 := by
    by_contra! h
    have : x = 0 := Finsupp.ext h
    subst x
    exact hne cls_zero'

  have wg : Hochschild.degree z = g := w z hz
  refine ⟨by rw [← wg, ←inject_degree]; exact t.loop _, by rw [← wg]; exact (loop_degree_bounds (xp z hz)).1, ?_⟩
  intro δg
  by_contra gn
  have : x = 0 := inclusion_inj C e (by
    beta_reduce
    rw [extend_zero]
    exact diagonalLoop_closed_zero pure gn δg (Map.at_m w) (inclusion_positive xp) ((inclusion C e).sends hx))
  exact hz (by rw [this]; rfl)

private theorem supportedOn_liesIn_cut (z : Coefficients (Loop C)) (P : I → Prop) :
    SupportedOn (z - extend z (cut (LiesIn P))) (fun y => ¬LiesIn P y) := by
  have : z - extend z (cut (LiesIn P)) = ⨍ₘ u ← z, (⌜u⌝ - cut (LiesIn P) u) := by simp
  rw [this]
  refine SupportedOn.extend fun y _ => ?_
  by_cases h : LiesIn P y
  · rw [cut, ite_eq_left h, sub_self]; exact .zero
  · rw [cut, ite_eq_right h, sub_zero]; exact .basisVec h

theorem boundary_surj (pure : PureHH C)
    {g : KoszulDuality.Degree} (hδ : totalDegree g = 1) (y : (C.part e).hochschildComplex.H)
      (hy : Morita.Homogeneous g y) :
    y ∈ (boundary C e).range := by
  obtain ⟨x, hx, w, xp, rfl⟩ := positive_rep hy

  by_cases vanish : x = 0
  · subst x; rw [cls_zero']; exact Submodule.zero_mem _
  obtain ⟨u,hu⟩ : ∃ u, x u ≠ 0 := by by_contra! h; exact vanish (Finsupp.ext h)
  have hu' := (loop_degree_bounds (xp _ hu)).2
  rw [show Hochschild.degree u = _ from w u hu] at hu'
  have pos : 0 < g.2 := by unfold totalDegree at hδ; omega
  have h : C.hochschildComplex.cls _ ((inclusion C e).sends hx) = 0 := by
    by_contra k
    have hz := pure _ _ (gr_cls (Map.at_m w)) k
    rw [hz] at pos
    exact (lt_irrefl 0) pos
  obtain ⟨z, wz, zp, dz⟩ := positive_fill (Map.at_m w) (inclusion_positive xp) h
  have zr : SupportedOn z DiagonalLoop := by
    intro v hv
    refine ⟨zp v hv, ?_⟩
    rw [show Hochschild.degree v = _ from wz v hv]
    simp [totalDegree, homShift]
    unfold totalDegree at hδ
    omega
  let a := extend z (cut (LiesIn (Set.range e)))
  have ai : SupportedOn a (LiesIn (Set.range e)) := cut_supportedOn _ _
  have zr' : SupportedOn a DiagonalLoop :=
    SupportedOn.extend fun u hu => by rw [cut]; split; exact .basisVec (zr u hu); exact .zero
  have rel : z-a ∈ relative C (Set.range e) := by
    refine ⟨zr.sub zr', supportedOn_liesIn_cut _ _, ?_⟩
    rw [extend_sub, dz]
    exact (inclusion_liesIn C e x).sub (liesIn_d C e a ai)
  let r : relative C (Set.range e) := ⟨_, rel⟩
  refine ⟨r, ?_⟩

  change (C.part e).hochschildComplex.cls _ (boundaryChain_cycle C e r) =
    (C.part e).hochschildComplex.cls x hx
  refine (cls_eq.mpr ⟨extend a (restrictLoop C e), ?_⟩).symm
  apply inclusion_inj C e
  beta_reduce
  rw [←(inclusion C e).closed', put_witness _ _ _ ai, extend_sub, inclusion_boundaryChain,
      show r.val = z-a from rfl, extend_sub, dz, sub_sub_cancel]

theorem boundary_kernel (pure : PureHH C)
    {g : KoszulDuality.Degree} (hne : g ≠ 0) (hδ : totalDegree g = 0) (z : relative C (Set.range e))
    (w : C.hochschildComplex.IsHomogeneous g z.val) (h : boundary C e z = 0) : z = 0 := by
  obtain ⟨x, t, dx⟩ := cls_zero_at (restrictLoop_at C e (C.hochschildComplex.at_d w))
    (show (C.part e).hochschildComplex.cls _ (boundaryChain_cycle C e z) = 0 from h)

  rw [add_sub_cancel_right] at t
  have zd :
      extend (extend x (inclusion C e).m) C.hochschildComplex.d =
        extend z.val C.hochschildComplex.d := by
    rw [(inclusion C e).closed', dx]
    exact inclusion_boundaryChain C e z
  have zp : SupportedOn z.val CyclicBasis.Positive := z.prop.1.mono fun _ h => h.1
  have zi :
      SupportedOn (extend (extend x (inclusion C e).m) (normalize C.delta).m)
        (LiesIn (Set.range e)) := by
    refine SupportedOn.extend fun y hy => ?_
    change SupportedOn (Hochschild.norm y) _
    rw [Hochschild.norm]
    split
    · exact .basisVec (inclusion_liesIn C e x y hy)
    · exact .zero

  have ze : z.val = extend (extend x (inclusion C e).m) (normalize C.delta).m := by
    refine sub_eq_zero.mp (diagonalLoop_closed_zero pure hne hδ
      (w.sub (Map.at_m (Map.at_m t))) (zp.sub (normalize_positive _)) ?_)
    rw [extend_sub, (normalize C.delta).closed', zd, ←(normalize C.delta).closed',
      normalize_fixed zp, sub_self]
  rw [← ze] at zi
  exact Subtype.ext (SupportedOn.empty fun y hy => z.prop.2.1 y hy (zi y hy))

end

end OAI.Algebra.Graded.KoszulDuality
