module

public import OAI.Analysis.AsymptoticField.StandardScale.Calculus
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.NI

/-!
# Parametric calculus at standard scale

* Compactness for the standard-neighborhood filter on limited ksets;
  extending local estimates uniformly over such sets.
* Tangent of the affine calculus on limited directions.
* Closure under parameter integrals.
* The chord formula for finite differences.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)] [FiniteDimensional ℝ Y₀]

-- Uniform model hypotheses
open scoped Topology FastNormed FastCol FastAv

/-! ## Compacts -/

section

/-- Limited KSets. In addition to KSet methods (such as extrema), they admit uniformity
arguments at ordinary scales. -/
structure ACompact (S : Set X) : Prop where
  kset : KSet S
  limited : ∀ {x}, x ∈ S → Limited x

variable {S : Set X} {a b : 𝓡} {x : X}

omit [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] in
lemma ACompact.prod {T : Set Y} (hs : ACompact S) (ht : ACompact T) :
    ACompact (S ×ˢ T) :=
  ⟨hs.kset.prod ht.kset, fun h => (hs.limited h.1).prod (ht.limited h.2)⟩

omit [FiniteDimensional ℝ Y₀] in
lemma ACompact.imageAt {f : X → Y} (hs : ACompact S) (hf : ∀ x ∈ S, AvRegAt f x) :
    ACompact (f '' S) where
  kset := hs.kset.image (regularOn_of_av (fun _ => hs.limited) hf).ni
  limited := by rintro _ ⟨x, hx, rfl⟩; exact (hf x hx).limited

omit [FiniteDimensional ℝ Y₀] in
lemma ACompact.image {f : X → Y} (hs : ACompact S) (hf : AvReg f) :
    ACompact (f '' S) :=
  hs.imageAt fun _ hx => hf (hs.limited hx)

lemma aCompact_uIcc (ha : Limited a) (hb : Limited b) : ACompact (uIcc a b) :=
  ⟨kSet_uIcc, fun {_} => ha.uIcc hb⟩

lemma aCompact_Icc (ha : Limited a) (hb : Limited b) : ACompact (Icc a b) :=
  ⟨kSet_Icc, fun h => ha.uIcc hb (Icc_subset_uIcc h)⟩

section

omit [FiniteDimensional ℝ X₀]

lemma aCompact_ball (hx : Limited x) (ha : Limited a) :
    ACompact {y | cmag (y - x) ≤ a} := by
  refine ⟨kSet_cmag_ball .., fun {y} (hy : cmag (y - x) ≤ a) => ?_⟩
  have hd : Limited (y - x) := ha.mono (by rw [cmag_real]; exact hy.trans (le_abs_self _))
  simpa using hd.add hx

lemma aCompact_cmag (ha : Limited a) : ACompact {x : X | cmag x ≤ a} := by
  simpa using aCompact_ball (limited_zero (X := X)) ha

lemma Limited.aCompact_mem (hx : Limited x) (h : S ∈ aNhd x) :
    ∃ K, ACompact K ∧ K ∈ aNhd x ∧ K ⊆ S := by
  obtain ⟨r, hr, hS⟩ := (aNhd_basis_closed x).mem_iff.mp h
  exact ⟨_, aCompact_ball hx (limited_fixed r), (aNhd_basis_closed x).mem_of_mem hr, hS⟩

lemma ACompact.bounded (hs : ACompact S) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, cmag x < fixed r := by
  obtain ⟨r, hp, h⟩ := KSet.fixed_bound hs.kset NearlyInternalOn.id (fun _ => hs.limited)
  obtain ⟨s, h'⟩ := exists_gt r
  exact ⟨s, hp.trans h', fun _ hx => (h _ hx).trans_lt (fixed_lt.mpr h')⟩

end

omit [FiniteDimensional ℝ Y₀] in
lemma ACompact.bound {f : X → Y} (hs : ACompact S) (hf : AvReg f) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, cmag (f x) < fixed r := by
  obtain ⟨r, hr, h⟩ := (hs.image hf).bounded
  exact ⟨r, hr, fun _ hx => h _ (mem_image_of_mem _ hx)⟩

lemma ACompact.compact_residue (hs : ACompact S) : IsCompact (residue '' S) := by
  obtain h | h := S.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨R, _, hb⟩ := hs.bounded
  refine (isCompact_closedBall (0 : X₀) R).of_isClosed_subset ?_ ?_
  · refine isClosed_of_closure_subset ?_
    intro c hc
    obtain ⟨x, hx, hmin⟩ := hs.kset.exists_isMinOn h
      (ni_cmag.after (f := fun y => sfixed X c - y) (by fun_prop))
    refine ⟨x, hx, Eq.symm (dist_eq_zero.mp (le_antisymm ?_ dist_nonneg))⟩
    by_contra! hp
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := Metric.mem_closure_iff.mp hc _ hp
    have hc' := limited_sfixed (X := X) c
    have he z (hz : z ∈ S) : residue (cmag (sfixed X c - z)) = dist c (residue z) := by
      rw [residue_cmag (hc'.sub (hs.limited hz)), residue_sub hc' (hs.limited hz),
        residue_sfixed, dist_eq_norm]
    rw [← he _ hx, ← he _ hy] at hy'
    exact hy'.not_ge (residue_mono (limited_cmag.mpr (hc'.sub (hs.limited hx)))
      (limited_cmag.mpr (hc'.sub (hs.limited hy))) (hmin hy))
  · rintro _ ⟨x, hx, rfl⟩
    have := residue_mono (limited_cmag.mpr (hs.limited hx)) (limited_fixed R) (hb x hx).le
    simpa [residue_cmag (hs.limited hx)] using this

/-- Uniformization over a limited compact. -/
lemma ACompact.uniform {α : Type*} {l : Filter α} {P : α → X → Prop} (hs : ACompact S)
    (h : ∀ x ∈ S, ∀ᶠ p in l ×ˢ aNhd x, P p.1 p.2) :
    ∀ᶠ y in l, ∀ x ∈ S, P y x := by
  let p (s : Set X₀) := ∀ᶠ a in l, ∀ x, Limited x → residue x ∈ s → P a x
  suffices hp : p (residue '' S) from hp.mono fun _ ha x hx => ha _ (hs.limited hx) ⟨x, hx, rfl⟩
  refine hs.compact_residue.induction_on (p := p) (by simp [p])
    (fun _ _ hsub ht => ht.mono fun _ ha x hx hr => ha x hx (hsub hr)) ?_ ?_
  · exact fun _ _ hs ht => (hs.and ht).mono fun _ ⟨h1, h2⟩ x hx hr => hr.elim (h1 x hx) (h2 x hx)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨A, hA, U, hU, hp⟩ := mem_prod_iff.mp (h x hx)
    obtain ⟨r, hr, hu⟩ := (aNhd_residue_basis (hs.limited hx)).mem_iff.mp hU
    exact ⟨Metric.ball _ r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),
      eventually_of_mem hA fun a ha y hy hr' => @hp (a, y) ⟨ha, hu ⟨hy, hr'⟩⟩⟩

omit [FiniteDimensional ℝ Y₀] in
lemma ACompact.uniform_aNhd {P : Y → X → Prop} {y : Y} (hs : ACompact S)
    (h : ∀ x ∈ S, ∀ᶠ p in aNhd (y, x), P p.1 p.2) :
    ∀ᶠ z in aNhd y, ∀ x ∈ S, P z x :=
  hs.uniform (by simpa only [aNhd_prod] using h)

end

/-! ## Tangent -/

section Tangent

variable {f : X → Y} {x : X}

variable {P : Set X} {v : VScale} {A : 𝓡} {d : X}

omit [FiniteDimensional ℝ X₀]

omit [FiniteDimensional ℝ Y₀] in
theorem VJetOffset.tangent (hf : VJetOffset v P f x A) (hd : d ∈ P) :
    VJet v (P ×ˢ P) (cdir f) (x, d) A :=
  ⟨hf.reg.cdir d, fun ds hs =>
    cds_cdir_mem (R := v.ball A) hf.reg v.add_ball
      hd ds hs (fun ws hw h _ _ => hf.map.maps ws hw h)⟩

theorem AvMapAt.tangent (hf : AvMapAt f x) (hd : Limited d) :
    AvRegAt (cdir f) (x, d) := by
  obtain ⟨U, hu, hr⟩ := hf.around
  have ho := (aopen_aInterior U).isOpen
  refine .intro ⟨_, ?_, (hr.mono (fun _ => mem_of_aNhd)).cdir ho⟩ ?_
  · rw [aNhd_prod]
    exact prod_mem_prod (aNhd_eventually hu) univ_mem
  · rw [aNhd_prod]
    filter_upwards [prod_mem_prod hf.eventually hd.eventually] with p hp
    exact ((hp.1.jetNorm_ball .arch).tangent hp.2).mono_set
      (fun _ h => limited_prod.mp h)

theorem AvMapAt.lipschitz (hf : AvMapAt f x) :
    ∃ V ∈ aNhd x, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ V, ∀ z ∈ V,
      cmag (f y - f z) ≤ fixed C * cmag (y - z) := by
  obtain ⟨_, hu, hr⟩ := hf.around
  exact a_lipschitz hu hr (hf.eventually.mono fun _ h _ => h.fderiv)

end Tangent

section Composition
variable {Z Z₀ : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [Model Z (fun _ => Z₀)] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [ModelNorm Z (fun _ => Z₀)] [FiniteDimensional ℝ Z₀]
variable {f : X → Y} {g : Y → Z} {x : X}

omit [FiniteDimensional ℝ X₀]

omit [FiniteDimensional ℝ Z₀] in
@[elab_without_expected_type] theorem AvMapAt.thenMap
    (hf : AvMapAt f x) (hg : AvMapAt g (f x)) : AvMapAt (fun y => g (f y)) x :=
  hg.comp hf

@[elab_without_expected_type] theorem AvMapAt.thenAv
    (hf : AvMapAt f x) (hg : AvRegAt g (f x)) : AvRegAt (fun y => g (f y)) x :=
  hg.comp_map hf

@[elab_without_expected_type] theorem AvRegAt.thenAv
    (hf : AvRegAt f x) (hg : AvRegAt g (f x)) : AvRegAt (fun y => g (f y)) x :=
  hg.comp hf

@[elab_without_expected_type] theorem AvReg.thenAv
    (hf : AvReg f) (hg : AvReg g) : AvReg (fun y => g (f y)) :=
  hg.comp hf

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]
    [FiniteDimensional ℝ Y₀] [FiniteDimensional ℝ Z₀] in
@[elab_without_expected_type] theorem CJetMap.thenVJet {P : Set X} {Q : Set Y} {A : 𝓡} {v : VScale}
    (hf : PositiveOrderJetBound P f x Q) (hg : VJet v Q g (f x) A) :
      VJet v P (fun y => g (f y)) x A :=
  hg.comp hf

end Composition

/-! ## Parameter integrals -/

variable {x : X} {P S : Set X} {v : VScale} {a b A : 𝓡}

variable {f : X → 𝓡 → Y}

omit [FiniteDimensional ℝ Y₀] in
theorem VJet.ci (hf : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b))
    (hs : IsOpen S) (hx : x ∈ S)
    (hb : ∀ t ∈ uIcc a b, VJet v P (fun y => f y t) x A) :
    VJet v P (fun y => intervalIntegral a b (f y)) x ((b - a) * A) := by
  have := av_finite X
  refine ⟨(hf.intervalIntegral_const_open hs).regAt (hs.mem_nhds hx), fun ds hd => ?_⟩
  rw [hf.cds_intervalIntegral_const_open hs hx]
  obtain ⟨t, ht, h⟩ := NearlyInternalOn.exists_cmag_intervalIntegral_le
    ((hf.sliceCds_left_prod hs ds).ni.holdLeft hx)
  exact (v.of_le (cmag_nonneg _) h).trans
    ((VScale.abs_left.mpr (v.refl _)).mul ((hb t ht).bound ds hd))

theorem regularOn_of_av_shift {g : X → Y} (hs : ∀ y ∈ S, Limited (y - x))
    (hf : ∀ y ∈ S, AvRegAt g y) : RegularOn g S := by
  have h : RegularOn (fun y => g (y + x)) {y | y + x ∈ S} :=
    regularOn_of_av (fun _ hy => by simpa using hs _ hy)
      (fun _ hy => (hf _ hy).comp_map (f := fun y => y + x) (.add .id (.const _)))
  simpa using h.comp (S := S) (f := fun y => y - x) (by fun_prop)
    (fun _ hy => by simpa)

omit [FiniteDimensional ℝ X₀] in
theorem aopen_mem_of_mem {U : Set X} (h : U ∈ aNhd x) :
    ∃ V ∈ aNhd x, AOpen V ∧ V ⊆ U :=
  ⟨_, aNhd_eventually h, aopen_aInterior U, fun _ => mem_of_aNhd⟩

omit [FiniteDimensional ℝ X₀] in
theorem limited_sub_eventually (x : X) : ∀ᶠ y in aNhd x, Limited (y - x) :=
  eventually_of_mem (cmag_mem_aNhd x zero_lt_one)
    fun _ h => limited_iff.mpr ⟨_, le_of_lt h⟩

theorem av_slice_uniform (ha : Limited a) (hb : Limited b)
    (hf : ∀ t ∈ uIcc a b, AvRegAt (fun p : X × 𝓡 => f p.1 p.2) (x, t)) :
    ∃ S ∈ aNhd x, IsOpen S ∧
      RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b) ∧
      ∀ y ∈ S, ∀ t ∈ uIcc a b, AvRegAt (fun p : X × 𝓡 => f p.1 p.2) (y, t) := by
  have h : ∀ᶠ y in aNhd x, ∀ t ∈ uIcc a b, AvRegAt (fun p : X × 𝓡 => f p.1 p.2) (y, t) :=
    (aCompact_uIcc ha hb).uniform_aNhd fun t ht => (hf t ht).eventually
  obtain ⟨S, hS, ho, hsub⟩ := aopen_mem_of_mem ((limited_sub_eventually x).and h)
  refine ⟨S, hS, ho.isOpen, regularOn_of_av_shift (x := (x, a)) ?_ ?_, fun y hy => (hsub hy).2⟩
  · exact fun p hp => (hsub hp.1).1.prod ((ha.uIcc hb hp.2).sub ha)
  · exact fun p hp => (hsub hp.1).2 _ hp.2

theorem AvRegAt.intervalIntegral_const (ha : Limited a) (hb : Limited b)
    (hf : ∀ t ∈ uIcc a b, AvRegAt (fun p : X × 𝓡 => f p.1 p.2) (x, t)) :
    AvRegAt (fun y => intervalIntegral a b (f y)) x := by
  obtain ⟨S, hS, ho, hreg, h⟩ := av_slice_uniform ha hb hf
  have := av_finite X
  refine ⟨S, hS, hreg.intervalIntegral_const_open ho,
    fun y hy => (VJet.ci hreg ho hy (A := 1) ?_).mono ?_⟩
  · exact fun t ht => ((h y hy t ht).comp_map (f := fun y => (y, t)) (.prod .id (.const _))).vjet
  · rw [mul_one]
    exact limited_real.mp (hb.sub ha)

theorem cds_intervalIntegral_const_av (ha : Limited a) (hb : Limited b)
    (hf : ∀ t ∈ uIcc a b, AvRegAt (fun p : X × 𝓡 => f p.1 p.2) (x, t))
    (ds : List X) :
    cds univ ds (fun y => intervalIntegral a b (f y)) x =
      intervalIntegral a b (fun t => cds univ ds (fun y => f y t) x) := by
  obtain ⟨S, hS, ho, hreg, _⟩ := av_slice_uniform ha hb hf
  have := av_finite X
  exact hreg.cds_intervalIntegral_const_open ho (mem_of_aNhd hS) ds

theorem av_uIcc_image (a b : 𝓡) :
    uIcc a b = (fun t => a + t * (b - a)) '' uIcc 0 1 := by
  rw [uIcc_of_le zero_le_one, ← segment_eq_uIcc, segment_eq_image']
  rfl

omit [FiniteDimensional ℝ Y₀] in
theorem intervalIntegral_from_unit {g : 𝓡 → Y}
    (hg : NearlyInternalOn (fun t => g (a + t * (b - a))) (uIcc 0 1)) :
    intervalIntegral a b g = (b - a) • intervalIntegral 0 1 (fun t => g (a + t * (b - a))) := by
  by_cases h : b = a
  · simp [h]
  have hd : b - a ≠ 0 := sub_ne_zero.mpr h
  refine intervalIntegral_unit
    ((hg.comp (f := fun t => (t - a) * (b - a)⁻¹) (by fun_prop) ?_).congr ?_)
  · rw [av_uIcc_image a b]
    rintro _ ⟨t, ht, rfl⟩
    simpa [hd] using ht
  · intro t _
    simp [hd]

private lemma AvMapAt.line {p q : X → Y} {t : 𝓡}
    (hp : AvMapAt p x) (hq : AvMapAt q x) (hl : Limited (q x - p x)) (ht : t ∈ uIcc 0 1) :
    AvMapAt (fun y : X × 𝓡 => p y.1 + y.2 • (q y.1 - p y.1)) (x, t) := by
  have h1 : AvMapAt Prod.fst (x, t) := .fst .id
  have h2 : AvRegAt Prod.snd (x, t) :=
    AvMapAt.av (.snd .id) (limited_zero.uIcc limited_one ht)
  exact (h1.thenMap hp).add (h2.smul (h1.thenAv ((hq.sub hp).av hl))).map

theorem AvRegAt.intervalIntegral_map {l r : X → 𝓡}
    (hl : AvMapAt l x) (hr : AvMapAt r x) (hd : Limited (r x - l x))
    (hf : ∀ t ∈ uIcc (l x) (r x), AvRegAt (fun p : X × 𝓡 => f p.1 p.2) (x, t)) :
    AvRegAt (fun y => intervalIntegral (l y) (r y) (f y)) x := by
  have ha := (hr.sub hl).av hd
  let τ y t := l y + t * (r y - l y)
  have he (t) (ht : t ∈ uIcc 0 1) :
      AvRegAt (fun p : X × 𝓡 => f p.1 (τ p.1 p.2)) (x, t) := by
    have h1 : AvMapAt Prod.fst (x, t) := .fst .id
    have hτ : τ x t ∈ uIcc (l x) (r x) := by rw [av_uIcc_image]; exact ⟨_, ht, rfl⟩
    exact (h1.prod (hl.line hr hd ht)).thenAv (hf _ hτ)
  refine (ha.smul (.intervalIntegral_const
    (f := fun y t => f y (τ y t)) limited_zero limited_one he)).congr ?_
  obtain ⟨_, hS, _, hreg, _⟩ :=
    av_slice_uniform (f := fun y t => f y (τ y t)) limited_zero limited_one he
  filter_upwards [hS] with y hy
  exact intervalIntegral_from_unit (hreg.ni.holdLeft hy)

theorem AvRegAt.ci {l r : X → 𝓡}
    (hl : AvRegAt l x) (hr : AvRegAt r x)
    (hf : ∀ t ∈ uIcc (l x) (r x), AvRegAt (fun p : X × 𝓡 => f p.1 p.2) (x, t)) :
    AvRegAt (fun y => intervalIntegral (l y) (r y) (f y)) x :=
  intervalIntegral_map hl.map hr.map (hr.limited.sub hl.limited) hf

theorem AvReg.ci {l r : X → 𝓡} (hl : AvReg l) (hr : AvReg r)
    (hf : AvReg (fun p : X × 𝓡 => f p.1 p.2)) :
    AvReg (fun y => intervalIntegral (l y) (r y) (f y)) :=
  fun _ hx => .ci (hl hx) (hr hx) fun _ ht => hf (hx.prod ((hl hx).limited.uIcc (hr hx).limited ht))

/-! ## Integral difference formula -/

/-- Chord linearization. -/
def chordAvg (g : X → Y) (x y d : X) : Y :=
  intervalIntegral 0 1 (fun t => cdir g (x + t • (y - x), d))

omit [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] in
theorem RegOn.chordAvg {g : X → Y} {y d : X}
    (hg : RegularOn g S) (hs : IsOpen S)
    (h : ∀ t ∈ uIcc (0 : 𝓡) 1, x + t • (y - x) ∈ S)
    (a : 𝓡) (hd : d = a • (y - x)) :
    chordAvg g x y d = a • (g y - g x) := by
  simpa only [StandardScale.chordAvg, cdir_apply, hd, add_sub_cancel] using
    intervalIntegral_chord hg.ni (fun _ hz =>
      (hg.regAt (hs.mem_nhds hz)).diff.hasFDerivAt.hasFDerivWithinAt) h a

variable {Z Z₀ : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [Model Z (fun _ => Z₀)] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [ModelNorm Z (fun _ => Z₀)] [FiniteDimensional ℝ Z₀]
variable {g : Y → Z} {p q d : X → Y}

theorem chordAvg_av
    (hp : AvMapAt p x) (hq : AvMapAt q x) (hl : Limited (q x - p x))
    (hd : AvRegAt d x)
    (hf : ∀ t ∈ uIcc (0 : 𝓡) 1, AvMapAt g (p x + t • (q x - p x))) :
    AvRegAt (fun y => chordAvg g (p y) (q y) (d y)) x := by
  apply AvRegAt.intervalIntegral_const (f := fun y t => cdir g
    (p y + t • (q y - p y), d y)) limited_zero limited_one
  intro t ht
  have h1 : AvMapAt Prod.fst (x, t) := .fst .id
  exact ((hp.line hq hl ht).prod (h1.thenAv hd).map).thenAv ((hf t ht).tangent hd.limited)

/-- Finite differences of compositions: if `c • (q-p)` is smooth and limited,
so is `c • (g∘q-g∘p)` (for infinitely close input values). No assumptions on `c`. -/
theorem av_smul_sub_comp {c : X → 𝓡}
    (hp : AvMapAt p x) (hq : AvMapAt q x) (hg : AvMapAt g (p x))
    (hn : q x ≈ₛ p x) (hd : AvRegAt (fun y => c y • (q y - p y)) x) :
    AvRegAt (fun y => c y • (g (q y) - g (p y))) x := by
  obtain ⟨U, hu, hr⟩ := hg.around
  obtain ⟨V, hV, ho, hsub⟩ := aopen_mem_of_mem (inter_mem hu hg.eventually)
  obtain ⟨r, hr', hball⟩ := (aNhd_basis_closed _).mem_iff.mp hV
  have h : ∀ᶠ y in aNhd x, ∀ t ∈ uIcc (0 : 𝓡) 1, p y + t • (q y - p y) ∈ V := by
    have hp' := (aNhd_basis_closed (p x)).mem_of_mem hr'
    filter_upwards [hp.tendsto hp', hq.tendsto (hn.aNhd_eq.symm ▸ hp')] with y hp'' hq' t ht
    rw [uIcc_of_le zero_le_one] at ht
    let S := {z | cmag (z - p x) ≤ fixed r}
    exact hball ((convex_cmag_ball ..).add_smul_sub_mem
      (show p y ∈ S from hp'') (show q y ∈ S from hq') ht)
  refine (chordAvg_av hp hq (hn.mem (limited_sub_eventually _)) hd
    (fun t ht => (hsub (of_aNhd h t ht)).2)).congr ?_
  exact h.mono fun _ hh =>
    (RegOn.chordAvg (hr.mono (fun _ hy => (hsub hy).1)) ho.isOpen hh _ rfl).symm

end StandardScale

end

end OAI.Analysis.AsymptoticField
