import OAI.Algebra.Graded.KoszulDuality.CyclicTraces
import OAI.Algebra.Graded.KoszulDuality.SimpleModules
import OAI.Geometry.ExoticSphere.JetBounds.Corner

/-!
Degree-one arrows define cochains on bar words. The resulting path presentation computes products by
concatenation and describes traces on the complement of a full subcategory.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open Function Path OAI.Geometry.ExoticSphere.JetBounds
open BigradedComplex OAI.CategoryTheory.BigradedDG

structure PathPresentation {I : Type} (C : PositiveCategory I) (E : Morita.IndexedCategory I) where
  pathClass : ∀ {i j}, Path C i j → E.cohomHom i j
  unit {i} : pathClass nil = E.one i
  join {i j k} (p : Path C i j) (q : Path C j k) :
    pathClass (p.join q) = pathClass q ⋄ pathClass p
  zero {i j} (p : Path C i j) (h : ¬p.UnitDegree) : pathClass p = 0
  span {i j} (x : E.cohomHom i j) : ∃ a, extend a pathClass = x
  read {i j} (a : Coefficients (Path C i j)) : SupportedOn a Path.UnitDegree → extend a μ = 0 →
    ∃ f : E.cohomHom i j →ₗ[ℂ] ℂ, ∀ p, f (pathClass p) = a p
  write {i j} (a : Coefficients (Path C i j)) (m : ℕ) (f : E.cohomHom i j →ₗ[ℂ] ℂ)
    (h : ∀ p, a p = if p.len = m then f (pathClass p) else 0) : extend a μ = 0

variable {I J : Type} {C : PositiveCategory I} {E : Morita.IndexedCategory I} {i j : I}

abbrev Out (P : I → Prop) := {i // ¬P i}

abbrev ComplementTraces (E : Morita.IndexedCategory I) (P : I → Prop) :=
  (traces (E.restrict (fun i : Out P => i.val)))

variable {P : I → Prop}

def localTrace (F : ComplementTraces E P) (n : ¬P i) : E.cohomHom i i →ₗ[ℂ] ℂ := F.val ⟨i, n⟩

theorem localTrace_add (F G : ComplementTraces E P) (n : ¬P i) (x : E.cohomHom i i) :
    localTrace (F+G) n x = localTrace F n x + localTrace G n x := rfl

theorem localTrace_smul (F : ComplementTraces E P) (c : ℂ) (n : ¬P i) (x : E.cohomHom i i) :
    localTrace (c • F) n x = c • localTrace F n x := rfl

theorem localTrace_zero (n : ¬P i) (x : E.cohomHom i i) : localTrace 0 n x = 0 := rfl

namespace PathPresentation

variable (s : PathPresentation C E) (t : ParityGrading C)

theorem trace_ext_of_paths {F G : ComplementTraces E P}
    (h : ∀ {i : I} (n : ¬P i) (p : Path C i i),
      localTrace F n (s.pathClass p) = localTrace G n (s.pathClass p)) : F = G := by
  apply Subtype.ext
  funext i
  change localTrace F i.prop = localTrace G i.prop
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := s.span x
  rw [extend_post, extend_post]
  exact extend_congr (fun _ _ => h i.prop _)

def localF (z : relative C P) (n : ¬P i) : E.cohomHom i i →ₗ[ℂ] ℂ :=
  t.phase i • (s.read _ (atBasepoint_supportedOn z) (atBasepoint_closed t z n)).choose

theorem localF_apply (z : relative C P) (n : ¬P i) (p : Path C i i) :
    s.localF t z n (s.pathClass p) = t.phase i * z.val (unitCycle p) := by
  rw [localF, LinearMap.smul_apply, Exists.choose_spec (s.read _ (atBasepoint_supportedOn z)

    (atBasepoint_closed t z n)) p, atBasepoint_apply, smul_eq_mul]

theorem localF_turn (z : relative C P) (n : ¬P i) (k : ¬P j)
    (x : E.cohomHom i j) (y : E.cohomHom j i) :
    s.localF t z n (y ⋄ x) = s.localF t z k (x ⋄ y) := by
  obtain ⟨a, rfl⟩ := s.span x
  obtain ⟨b, rfl⟩ := s.span y
  induction a using coefficients_ind with
  | ket p =>
    rw [extend_basisVec]
    induction b using coefficients_ind with
    | ket q =>
      simp only [extend_basisVec, ← s.join, localF_apply]
      exact turn t z p q
    | _ => simp [*]
  | _ => simp [*]

def function (z : relative C P) : ComplementTraces E P :=
  ⟨fun i => s.localF t z i.prop, by
    constructor
    · intro i
      change s.localF t z i.prop (E.one _) = 0
      rw [←s.unit, localF_apply]
      have h : z.val (unitCycle (nil : Path C i.val i.val)) = 0 := by
        by_contra h
        have := ((diagonalLoop_unitCycle _).mp (z.prop.1 _ h)).2
        simp at this
      rw [h, mul_zero]
    · intro i j x y
      exact s.localF_turn t z i.prop j.prop x y⟩

theorem function_apply (z : relative C P) (n : ¬P i) (p : Path C i i) :
    localTrace (s.function t z) n (s.pathClass p) = t.phase i * z.val (unitCycle p) :=
  s.localF_apply t z n p

def character : relative C P →ₗ[ℂ] ComplementTraces E P where
  toFun := s.function t
  map_add' x y := by
    refine s.trace_ext_of_paths (fun n p => ?_)
    rw [localTrace_add, function_apply, function_apply, function_apply]
    simp [mul_add]

  map_smul' c x := by
    refine s.trace_ext_of_paths (fun n p => ?_)
    rw [localTrace_smul, function_apply, function_apply]
    simp [mul_left_comm]

theorem char_apply (z : relative C P) (n : ¬P i) (p : Path C i i) :
    localTrace (s.character t z) n (s.pathClass p) = t.phase i * z.val (unitCycle p) :=
  s.function_apply t z n p

theorem faithful : Injective (s.character (P := P) t) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  refine relative_zero t z (fun {i} n p => ?_)
  have g := s.char_apply t z n p
  rw [h, localTrace_zero] at g
  exact (mul_eq_zero.mp g.symm).resolve_left (t.nz i)

def sliceLocalCyclicTrace (F : ComplementTraces E P) (m : ℕ) : LocalCyclicTrace C P where
  t h p := if p.len = m then localTrace F h (s.pathClass p) else 0
  turn h k p q := by
    rw [s.join, s.join, len_join, len_join, Nat.add_comm p.len]
    congr 1
    exact F.prop.2 ⟨_, h⟩ ⟨_, k⟩ _ _

theorem slice_edge (F : ComplementTraces E P) (m : ℕ) (n : ¬P i) (p : Path C i i)
    (h : (s.sliceLocalCyclicTrace F m).t n p ≠ 0) : p.UnitDegree ∧ 0 < p.len ∧ p.len = m := by
  change (if p.len = m then localTrace F n (s.pathClass p) else 0) ≠ 0 at h
  split at h
  · have len : p.len ≠ 0 := by
      intro l
      rw [eq_nil p l, s.unit] at h
      exact h (F.prop.1 ⟨_, n⟩)
    refine ⟨?_, Nat.pos_of_ne_zero len,‹_›⟩
    by_contra g
    rw [s.zero p g, map_zero] at h
    exact h rfl
  · exact (h rfl).elim

section

variable [Finite I] [∀ i j, Finite (C.A i j)]

theorem slice_lift (F : ComplementTraces E P) (m : ℕ) :
    ∃ z : relative C P, C.hochschildComplex.IsHomogeneous (-(m : ℤ), m) z.val ∧
      ∀ {i : I} (n : ¬P i) (p : Path C i i),
      localTrace (s.character t z) n (s.pathClass p) = (s.sliceLocalCyclicTrace F m).t n p := by
  obtain ⟨z, hz, w, eq⟩ := realize t (s.sliceLocalCyclicTrace F m) m (s.slice_edge F m)
  have hr : z ∈ relative C P := by
    refine relative_of_localCyclicTrace t _ _ hz eq ?_
    intro i n
    apply s.write _ m (t.phase i • localTrace F n)
    intro p
    rw [atBasepoint_apply, eq, LocalCyclicTrace.read_at_basepoint _ p n]
    simp [sliceLocalCyclicTrace]
  refine ⟨⟨z, hr⟩, w, ?_⟩

  intro i n p
  rw [s.char_apply]
  change _ * z (unitCycle p) = _
  rw [eq, LocalCyclicTrace.read_at_basepoint _ p n, ←mul_assoc, t.sq, one_mul]

theorem lift_of_support (e : J ↪ I) (pure : PureHH C)
    (support : ∀ g, totalDegree g = 1 → g.2 ≠ 2 → ∀ y : (C.part e).hochschildComplex.H,
        Morita.Homogeneous g y → y = 0)
    (F : ComplementTraces E (Set.range e)) :
    ∃ z : relative C (Set.range e), C.hochschildComplex.IsHomogeneous (-2, 2) z.val ∧
      s.character t z = F := by
  obtain ⟨z, w, eq⟩ := s.slice_lift t F 2
  refine ⟨z, by simpa using w, ?_⟩
  apply s.trace_ext_of_paths
  intro i n p
  rw [eq]
  change (if p.len = 2 then localTrace F n (s.pathClass p) else 0) = _
  split
  · rfl
  next ne =>
    by_contra h
    have hm : p.len ≠ 0 := by
      intro l
      apply h
      rw [eq_nil p l, s.unit]
      exact (F.prop.1 ⟨_, n⟩).symm
    obtain ⟨r, t', hr⟩ := s.slice_lift t F p.len
    have bz := support _ (by simp [totalDegree, homShift]) (by simp [homShift]; omega) _ (boundary_gr C e t')
    have rz := boundary_kernel pure (by simpa using hm) (by simp [totalDegree]) r t' bz
    have hp := hr n p
    erw [rz, map_zero, localTrace_zero] at hp
    exact h (by simpa [sliceLocalCyclicTrace] using hp)

end

include s t

theorem into_traces (e : J ↪ I) (pure : PureHH C) :
    Injects (diagonal (C.part e).hochschildComplex.chain 1) (ComplementTraces E (Set.range e)) := by
  have cover : diagonal (C.part e).hochschildComplex.chain 1 ≤ (boundary C e).range :=
    iSup_le fun g => iSup_le fun h _ hy => boundary_surj pure h _ hy
  obtain ⟨g, hg⟩ := (boundary C e).rangeRestrict.exists_rightInverse_of_surjective (by
    exact LinearMap.range_eq_top.mpr (by exact LinearMap.surjective_rangeRestrict _))
  refine ⟨(s.character t).comp (g.comp (Submodule.inclusion cover)), ?_⟩
  have ig : Injective g := by
    refine LeftInverse.injective (g := (boundary C e).rangeRestrict) ?_
    intro x
    exact DFunLike.congr_fun hg x
  exact (s.faithful t).comp (ig.comp (Submodule.inclusion_injective cover))

theorem from_traces [Finite I] [∀ i j, Finite (C.A i j)]
    (e : J ↪ I) (pure : PureHH C)
    (support : ∀ g, totalDegree g = 1 → g.2 ≠ 2 → ∀ y : (C.part e).hochschildComplex.H,
        Morita.Homogeneous g y → y = 0) :
    Injects (ComplementTraces E (Set.range e)) (diagonal (C.part e).hochschildComplex.chain 1) := by
  choose z wz cz using s.lift_of_support t e pure support
  let g : ComplementTraces E (Set.range e) →ₗ[ℂ] relative C (Set.range e) :=
    { toFun := z
      map_add' := fun x y => s.faithful t (by rw [map_add, cz, cz, cz])
      map_smul' := fun c x => s.faithful t (by rw [map_smul, cz, cz]; rfl) }

  have sub :
      (C.part e).hochschildComplex.chain.coh.G ((-2, 2)+homShift) ≤
        diagonal (C.part e).hochschildComplex.chain 1 :=
    le_iSup₂_of_le _ (by decide) le_rfl
  refine ⟨((boundary C e).comp g).codRestrict _ (fun x => sub (boundary_gr C e (wz x))), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : boundary C e (z x) = 0 := congrArg Subtype.val hx
  have hz := boundary_kernel pure (by decide) (by decide) (z x) (wz x) h
  rw [←cz x, hz, map_zero]

end PathPresentation

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open BasedComplex Path SimpleResolution Hochschild Function BigradedComplex
  OAI.CategoryTheory.BigradedDG

variable {I : Type} {C : PositiveCategory I}

def CochainDegree {i j : I} (g : KoszulDuality.Degree) (f : Path C i j → ℂ) :=
  ∀ p, f p ≠ 0 → p.degree = -g

def IsCocycle {i j : I} (f : Path C i j → ℂ) :=
  ∀ p : Path C i j, extend p.bd f = 0

structure CochainPresentation (C : PositiveCategory I) (E : Morita.IndexedCategory I) where
  rep : ∀ {i j}, E.cohomHom i j → (Path C i j → ℂ) → Prop
  zero {i j} : @rep i j 0 0
  add {i j} {x y : E.cohomHom i j} {f t} : rep x f → rep y t → rep (x+y) (f+t)
  scale {i j} (c : ℂ) {x : E.cohomHom i j} {f} : rep x f → rep (c • x) (c • f)
  uniq {i j} {x y : E.cohomHom i j} {f} : rep x f → rep y f → x = y
  exact_d {i j} {f : Path C i j → ℂ} : rep 0 f →
    ∃ t, ∀ p, f p = extend p.bd t
  coboundary {i j} {g} {t : Path C i j → ℂ} : CochainDegree g t → rep 0 (fun p => extend p.bd t)
  onto {i j} {g} {x : E.cohomHom i j} : Morita.Homogeneous g x →
    ∃ f, CochainDegree g f ∧ IsCocycle f ∧ rep x f
  make {i j} {g} {f : Path C i j → ℂ} : CochainDegree g f → IsCocycle f →
    ∃ x, rep x f

  unit {i} : rep (E.one i) (fun p => ⌜nil⌝ p)
  prepend_degree_one {i j} (a : C.A i j) (ha : C.q a = 1) :
    ∃ x : E.cohomHom i j, ∀ {k} (y : E.cohomHom j k) (f), rep y f →
      rep (y ⋄ x) (fun p => extend (removeLeading a p) f)

-- Double homotopy degree correction.
variable {i j k : I}

theorem degree_degeneracy (p : Path C i j) :
    SupportedOn p.degeneracy (fun r => r.degree = p.degree - homShift) := by
  induction p with
  | nil => exact SupportedOn.zero
  | cons a p ih =>
    rw [degeneracy]
    split
    · apply SupportedOn.basisVec
      ext <;> simp [Path.degree, homShift]
      omega
    · refine SupportedOn.neg (SupportedOn.extend fun u hu => SupportedOn.basisVec ?_)
      have w := ih u hu
      change u.degree = p.degree - homShift at w
      have := congrArg Prod.fst w
      have := congrArg Prod.snd w
      ext <;> simp [Path.degree, homShift] at * <;> omega

namespace CochainPresentation

variable {E : Morita.IndexedCategory I} (c : CochainPresentation C E)

theorem sub {x y : E.cohomHom i j} {f t} (hx : c.rep x f) (hy : c.rep y t) :
    c.rep (x-y) (f-t) := by
  simpa [sub_eq_add_neg] using c.add hx (c.scale (-1) hy)

open scoped Classical

theorem normalized {g} {x : E.cohomHom i j} (hx : Morita.Homogeneous g x) :
    ∃ f, CochainDegree g f ∧ (∀ p, ¬ p.Positive → f p = 0) ∧ c.rep x f := by
  obtain ⟨f, hf, hc, r⟩ := c.onto hx

  refine ⟨fun p => if p.Positive then f p else 0, fun p h => hf p (by beta_reduce at h; split at h; exact h; exact (h rfl).elim), ?_, ?_⟩
  · intro p h; simp [h]
  let t := fun p : Path C i j => extend p.degeneracy f
  have ht : CochainDegree (g - homShift) t := by

    intro p hp
    by_contra w
    refine hp (extend_vanish fun r hr => ?_)
    by_contra ne
    have e := hf r ne
    rw [degree_degeneracy p r hr] at e
    exact w (by rw [neg_sub, sub_eq_add_neg homShift, ← e]; abel)
  have e : (fun p => if p.Positive then f p else 0) = f - (fun p => extend p.bd t) := by
    funext p
    unfold IsCocycle at hc
    have h := post (bd_insertUnit p) f
    simp only [extend_add, extend_sub, extend_extend, hc, extend_const_zero, zero_add,
        extend_basisVec] at h
    change _ = f p - extend p.bd (fun p => extend p.degeneracy f)
    rw [h, sub_sub_cancel, cut]
    split <;> simp
  rw [e]
  exact sub_zero x ▸ c.sub r (c.coboundary ht)

theorem boundary_zero_of_unitDegree (q : Path C i j) (hq : q.UnitDegree) (p : Path C i j) :
    p.bd q = 0 := by
  by_contra ne
  by_cases hp : p.Positive
  · rw [bd_positive p hp] at ne
    obtain ⟨l, e, _⟩ := p.len_intDegree_μ q ne
    have := p.len_le_intDegree hp
    rw [l, e, hq.intDegree] at this
    omega
  · exact bd_degenerate p hp q ne hq.positive

theorem unitDegree_isCocycle (f : Path C i j → ℂ) (hf : ∀ p, f p ≠ 0 → p.UnitDegree) :
    IsCocycle f := by

  intro p
  exact extend_vanish fun q hq => not_not.mp fun ne =>
    hq (boundary_zero_of_unitDegree q (hf q ne) p)

def pathIndicator (p : Path C i j) (r : Path C i j) : ℂ :=
  if p.UnitDegree then ⌜p⌝ r else 0

theorem pathIndicator_rep (p : Path C i j) : ∃ x, c.rep x (pathIndicator p) := by
  have h (r) (ne : pathIndicator p r ≠ 0) : p = r ∧ p.UnitDegree := by
    simpa [pathIndicator, basisVec_apply, and_comm] using ne
  exact c.make (g := -p.degree)
    (fun r ne => by rw [neg_neg, (h r ne).1])
    (unitDegree_isCocycle _ (fun r ne => (h r ne).1 ▸ (h r ne).2))

def pathClass (p : Path C i j) : E.cohomHom i j := (c.pathIndicator_rep p).choose

theorem toPathPresentation (p : Path C i j) : c.rep (c.pathClass p) (pathIndicator p) :=
  (c.pathIndicator_rep p).choose_spec

theorem zero_pathClass (p : Path C i j) (h : ¬p.UnitDegree) : c.pathClass p = 0 := by
  refine c.uniq (c.toPathPresentation p) ?_
  have : pathIndicator p = 0 := by funext r; simp [pathIndicator,h]
  rw [this]; exact c.zero

set_option backward.isDefEq.respectTransparency false in
theorem nil_pathClass : c.pathClass (nil : Path C i i) = E.one i := by
  refine c.uniq (c.toPathPresentation _) ?_
  unfold pathIndicator; simp only [UnitDegree, ite_true]
  exact c.unit

theorem read_basisVec {X : Type} (a : Coefficients X) (p : X) :
    (⨍ₘ r ← a, ⌜p⌝ r) = a p := by
  induction a using coefficients_ind
  case ket => simp [basisVec_apply,eq_comm]
  all_goals simp [*]

theorem dotProduct_comm {X : Type} (a b : Coefficients X) : (⨍ₘ x ← a, b x) = ⨍ₘ x ← b, a x := by
  induction a using coefficients_ind
  case ket => simp [read_basisVec]
  all_goals simp [*, -smul_eq_mul]

theorem by_pathIndicator (a : Coefficients (Path C i j)) (p : Path C i j) :
    extend a (pathIndicator p) = if p.UnitDegree then a p else 0 := by
  unfold pathIndicator
  split
  · exact read_basisVec ..
  · exact extend_const_zero _

theorem prepend (a : C.A i j) (p : Path C j k) (h : C.q a = 1) :
    (fun q => extend (removeLeading a q) (pathIndicator p)) = pathIndicator (cons a p) := by
  funext q
  rw [by_pathIndicator, removeLeading_at]
  simp [pathIndicator, h]

theorem cons_pathClass (a : C.A i j) (p : Path C j k) :
    c.pathClass (cons a p) = c.pathClass p ⋄ c.pathClass (cons a nil) := by
  by_cases h : C.q a = 1
  · obtain ⟨x, hx⟩ := c.prepend_degree_one a h
    have e1 := hx _ _ (c.toPathPresentation p)
    rw [prepend _ _ h] at e1
    have e2 := hx _ _ (c.toPathPresentation nil)
    rw [prepend _ _ h, c.nil_pathClass, Morita.id_cohomComp] at e2
    rw [c.uniq (c.toPathPresentation _) e2]
    exact c.uniq (c.toPathPresentation _) e1

  · rw [c.zero_pathClass _ (by simp [h]), c.zero_pathClass (cons a nil) (by simp [h]), map_zero]

theorem join_pathClass (p : Path C i j) (q : Path C j k) :
    c.pathClass (p.join q) = c.pathClass q ⋄ c.pathClass p := by
  induction p with
  | nil => simp [c.nil_pathClass]
  | cons a p ih =>
    rw [cons_join, c.cons_pathClass, ih, Morita.cohomComp_assoc, ←c.cons_pathClass]

theorem rep_linearCombination (b : Coefficients (Path C i j)) :
    c.rep (extend b c.pathClass) (fun p => if p.UnitDegree then b p else 0) := by
  induction b using coefficients_ind with
  | zero => simp; exact c.zero
  | add x y a b =>
    rw [extend_add]
    convert c.add a b using 1
    funext p
    simp only [Pi.add_apply, Finsupp.add_apply]
    split <;> simp
  | smul d x h =>
    rw [extend_smul]
    convert c.scale d h using 1
    funext p
    simp only [Pi.smul_apply, Finsupp.smul_apply]
    split <;> simp
  | ket p =>
    rw [extend_basisVec]
    convert c.toPathPresentation p using 1
    funext q
    by_cases h : p = q <;> simp [pathIndicator, h]

variable [Finite I] [∀ i j, Finite (C.A i j)]

theorem span
    (kos : ∀ i j g (x : E.cohomHom i j), Morita.Homogeneous g x → x ≠ 0 → totalDegree g = 0)
    (x : E.cohomHom i j) : ∃ a, extend a c.pathClass = x := by
  induction x using (E.homComplex i j).coh.cx.toGrading.induction with
  | A =>
    rename_i a b ha hb
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := hb
    exact ⟨s+r, extend_add ..⟩
  | H g x hx =>
    by_cases e : x = 0
    · exact ⟨0, by simp [e]⟩
    have hδ := kos i j g x hx e
    obtain ⟨f, hf, n, r⟩ := c.normalized hx
    have good (p) (h : f p ≠ 0) : p.UnitDegree ∧ p.len = g.1.toNat := by
      have pl := not_not.mp (mt (n p) h)
      rw [unitDegree_iff]
      have w := hf p h
      have := congrArg Prod.fst w
      have := congrArg Prod.snd w
      simp [Path.degree] at *
      unfold totalDegree at hδ
      exact ⟨⟨pl, by omega⟩, by omega⟩

    let a := Finsupp.ofSupportFinite f
      ((finite_len g.1.toNat).subset fun p h => (good p h).2)
    refine ⟨a, c.uniq (c.rep_linearCombination a) ?_⟩
    convert r using 1
    funext p
    split
    · rfl
    · by_contra ne
      exact ‹¬_› (good p (Ne.symm ne)).1

-- Evaluate dual classes on diagonal cycles.
theorem read
    (kos : ∀ i j g (x : E.cohomHom i j), Morita.Homogeneous g x → x ≠ 0 → totalDegree g = 0)
    (a : Coefficients (Path C i j)) (ha : SupportedOn a UnitDegree) (cy : extend a μ = 0) :
    ∃ f : E.cohomHom i j →ₗ[ℂ] ℂ, ∀ p, f (c.pathClass p) = a p := by
  have cy' : extend a bd = 0 :=
    (extend_congr (fun p hp => bd_positive p (ha p hp).positive)).trans cy
  let L : Coefficients (Path C i j) →ₗ[ℂ] ℂ := extendL (fun p => a p)
  have kill (b : Coefficients (Path C i j)) (h : extend b c.pathClass = 0) : L b = 0 := by
    have r := c.rep_linearCombination b
    rw [h] at r
    obtain ⟨t, ht⟩ := c.exact_d r
    calc
      L b = ⨍ₘ p ← a, b p := dotProduct_comm b a
      _ = (⨍ₘ p ← a, extend p.bd t) :=
        extend_congr fun p hp => by rw [←ht p,ite_eq_left (ha p hp)]
      _ = 0 := by rw [←extend_extend,cy',extend_zero]
  obtain ⟨g, hg⟩ := (extendL (c.pathClass (i := i) (j := j))).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fun x => c.span kos x))

  refine ⟨L.comp g, fun p => ?_⟩
  have r := kill (g (c.pathClass p) - ⌜p⌝) (by
    rw [extend_sub, extend_basisVec]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hg (c.pathClass p)))
  rw [map_sub, sub_eq_zero] at r
  rw [LinearMap.comp_apply, r]
  exact extend_basisVec _ p

theorem write
    (a : Coefficients (Path C i j)) (m : ℕ) (f : E.cohomHom i j →ₗ[ℂ] ℂ)
    (h : ∀ p, a p = if p.len = m then f (c.pathClass p) else 0) :
    extend a μ = 0 := by
  have good (p) (hp : a p ≠ 0) : p.UnitDegree ∧ p.len = m := by
    rw [h p] at hp
    split at hp
    next e =>
      refine ⟨?_, e⟩
      by_contra n
      rw [c.zero_pathClass p n, map_zero] at hp
      exact hp rfl
    next => exact (hp rfl).elim
  ext q
  rw [extend_apply]
  change _ = (0 : ℂ)
  by_contra ne
  obtain ⟨p, hp, ge⟩ : ∃ p, a p ≠ 0 ∧ p.μ q ≠ 0 := by
    by_contra! h
    exact ne (extend_vanish h)
  obtain ⟨pt, plen⟩ := good p hp
  obtain ⟨l, w, t, _⟩ := p.len_intDegree_μ _ ge
  have plus := t pt.positive
  let r (u : Path C i j) := u.bd q
  have pos (u) (hu : r u ≠ 0) : u.UnitDegree ∧ u.len = m := by
    have up : u.Positive := by by_contra n; exact bd_degenerate u n q hu plus
    unfold r at hu
    rw [bd_positive _ up] at hu
    obtain ⟨l₂, w₂, _⟩ := u.len_intDegree_μ _ hu
    have := pt.intDegree
    rw [unitDegree_iff]
    exact ⟨⟨up, by omega⟩, by omega⟩

  let b := Finsupp.ofSupportFinite r ((finite_len m).subset (fun u hu => (pos u hu).2))
  have e : extend b c.pathClass = 0 := by
    refine c.uniq (c.rep_linearCombination b) ?_
    have wt : CochainDegree (-q.degree) (fun p => ⌜q⌝ p) := by
      intro u hu
      have : q = u := by by_contra h; exact hu (basisVec_ne h)
      rw [neg_neg, this]
    convert c.coboundary wt using 1
    funext p
    rw [read_basisVec]
    split
    · rfl
    · by_contra ne
      exact ‹¬_› (pos p (Ne.symm ne)).1
  apply ne
  calc
    _ = (⨍ₘ p ← a, b p) :=
      extend_congr fun u hu =>
        (congrArg (fun v : Coefficients _ => v q) (bd_positive u (good u hu).1.positive)).symm
    _ = (⨍ₘ p ← b, a p) := dotProduct_comm _ _
    _ = (⨍ₘ p ← b, f (c.pathClass p)) :=
      extend_congr fun u hu => by rw [h u,ite_eq_left (pos u hu).2]
    _ = 0 := by rw [←extend_post,e,map_zero]

def pathPresentation (kos : ∀ i j g (x : E.cohomHom i j), Morita.Homogeneous g x → x ≠ 0 →
      totalDegree g = 0) :
    PathPresentation C E where
  pathClass := c.pathClass
  unit := c.nil_pathClass
  join := c.join_pathClass
  zero := c.zero_pathClass
  span := c.span kos
  read := c.read kos
  write := c.write

end CochainPresentation

end

end OAI.Algebra.Graded.KoszulDuality
