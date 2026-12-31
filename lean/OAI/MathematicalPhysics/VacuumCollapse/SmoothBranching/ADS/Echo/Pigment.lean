module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteBasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.WaveScreenChannelStain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Algebra of phase palettes

Provider of `PhasePaletteTheory` (at the end). Three parts:

* Linear operations
* Spectral structure, multiplication
* Taylor operations

The face calculus is typically shorter than the bulk calculus because there's
no boundary; the two cases have parallel code.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Pigment

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

variable {P : Plan} {k v w : ℝ}
variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {X R Y S : Type} [Reps X R] [Reps Y S] {F : Family X}
variable {μ : MeasureZ Y} [μ.Finite]

/-!
# Linear operations on phase palettes

ADS qecho. First part toward `PhasePaletteTheory`: vector spaces, through-width
and extension calculus, finite integrals and uniform closure, for both a single plan
and family fields. Most proofs for bulk and face run in parallel; through-width
saturation and extension are special to bulk (closed disk domain).

In particular, finite integrals require joint lifting only on the physical domain;
through regularity then closes by analytic extension (Kman).
-/

section

/-! ## Scalar algebra -/

namespace Bulk

variable {f g : TField K}

lemma zero : P.Bulk k (fun _ _ => (0 : K)) := by
  refine Plan.BulkScalar.toBulk ⟨⟨fun _ _ => .const _, fun _ _ _ _ _ _ => rfl⟩,
    .const _, fun _ _ => .zero _, fun ν _ => ?_⟩
  simp only [KC.ofK_zero, Phase.coeff_zero]
  exact .zero

lemma add (h : P.Bulk k f) (g' : P.Bulk k g) :
    P.Bulk k (fun θ x => f θ x + g θ x) := by
  refine Plan.BulkScalar.toBulk ⟨⟨fun x hx =>
      (h.perT.phase x hx).add (g'.perT.phase x hx), ?_⟩,
    h.regularZ.add g'.regularZ, fun x hx => (h.order x hx).add (g'.order x hx), ?_⟩
  · intro θ t x hx j hj
    rw [h.perT.time θ t x hx j hj, g'.perT.time θ t x hx j hj]
  · intro ν hν
    simp only [KC.ofK_add, Phase.coeff_add]
    exact (h.scalar.paint ν hν).add (g'.scalar.paint ν hν)

lemma const_smul (h : P.Bulk k f) (c : K) :
    P.Bulk k (fun θ x => c • f θ x) := by
  refine Plan.BulkScalar.toBulk ⟨⟨fun x hx =>
      (h.perT.phase x hx).comp (c • ·), ?_⟩,
    (RegularZ.const c).mul h.regularZ, ?_, ?_⟩
  · intro θ t x hx j hj
    rw [h.perT.time θ t x hx j hj]
  · intro x hx
    exact (Phase.Order.const 0 c).smul (h.order x hx)
  · intro ν hν
    simp only [smul_eq_mul c, KC.ofK_mul, ← smul_eq_mul (α := KC), Phase.coeff_smul]
    exact (h.scalar.paint ν hν).const_mul _

end Bulk

namespace Face

variable {f g : WField K}

lemma zero : P.Face k (fun _ _ => (0 : K)) := by
  refine Plan.FaceScalar.toFace ⟨⟨fun _ => .const _, fun _ _ _ _ _ => rfl⟩,
    .const _, fun _ => .zero _, fun ν _ => ?_⟩
  simp only [KC.ofK_zero, Phase.coeff_zero]
  exact .zero

lemma add (h : P.Face k f) (g' : P.Face k g) :
    P.Face k (fun θ x => f θ x + g θ x) := by
  refine Plan.FaceScalar.toFace ⟨⟨fun x =>
      (h.perW.phase x).add (g'.perW.phase x), ?_⟩,
    h.regularZ.add g'.regularZ, fun x => (h.order x).add (g'.order x), ?_⟩
  · intro θ t x j hj
    rw [h.perW.time θ t x j hj, g'.perW.time θ t x j hj]
  · intro ν hν
    simp only [KC.ofK_add, Phase.coeff_add]
    exact (h.scalar.brush ν hν).add (g'.scalar.brush ν hν)

lemma const_smul (h : P.Face k f) (c : K) :
    P.Face k (fun θ x => c • f θ x) := by
  refine Plan.FaceScalar.toFace ⟨⟨fun x =>
      (h.perW.phase x).comp (c • ·), ?_⟩,
    (RegularZ.const c).mul h.regularZ, ?_, ?_⟩
  · intro θ t x j hj
    rw [h.perW.time θ t x j hj]
  · intro x
    exact (Phase.Order.const 0 c).smul (h.order x)
  · intro ν hν
    simp only [smul_eq_mul c, KC.ofK_mul, ← smul_eq_mul (α := KC), Phase.coeff_smul]
    exact (h.scalar.brush ν hν).const_mul _

end Face

/-! ## Uniform prices via compactness -/

section
omit [Loom]

lemma ktx_mem {t : K} {x : KV 3} : ktx t x ∈ kTube ↔ x ∈ kDisk := by
  change space (ktx t x) ∈ kDisk ↔ _
  rw [show space (ktx t x) = x by ext i; fin_cases i <;> rfl]

lemma mk_ktx (x : KV 4) : ktx (x 0) (space x) = x := by
  ext i
  fin_cases i <;> rfl

lemma ktx_shift {t : K} {x : KV 3} (hx : ktx t x ∈ kTube) (v : K) : ktx v x ∈ kTube :=
  ktx_mem.mpr (ktx_mem.mp hx)

lemma compact_disk [KmanTheory] [GenericTheory] : CompactZ kDisk := by
  have : kDisk = KS3.xyz '' Set.univ := by
    apply Set.Subset.antisymm
    · intro x hx
      have e := K.sq_sqrt (sub_nonneg.mpr (show x ⬝ᵥ x ≤ 1 from hx))
      refine ⟨⟨packQ x (K.sqrt (1 - x ⬝ᵥ x)), ?_⟩, trivial, imQ_packQ ..⟩
      rw [dot_packQ, ← sq, e, add_sub_cancel]
    · rintro _ ⟨q, _, rfl⟩
      have e := KS3.sq_xyz_add_sq_z q
      rw [krad_sq] at e
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq e
  rw [this]
  exact (compactZ_ksph _).image (tightZ_xyz.lifts.mono subset_kThick)

end

section
variable [GenericTheory] [TorusTheory]

lemma Bulk.price_aux [KmanTheory] {f : TField K} (h : P.Bulk k f) :
    ∃ p, ∀ θ x, x ∈ kTube → Price p (f θ x) := by
  have compact := Phase.cube_compact.prod
    ((KModel.compactZ_Icc (-K.pi) K.pi).prod compact_disk)
  obtain ⟨p, hp⟩ := compact.exists_price_image
    (f := fun z => f z.1 (ktx z.2.1 z.2.2)) (by
      refine h.regularZ.liftsOn.comp (LiftsOn.id.fst.pair ?_)
        (fun _ hz => ⟨trivial, ktx_mem.mpr hz.2.2⟩)
      refine LiftsOn.pi (Fin.cases ?_ ?_)
      · exact LiftsOn.id.snd.fst
      · intro i
        exact LiftsOn.id.snd.snd.apply i)
  refine ⟨p, ?_⟩
  intro θ y
  rw [← mk_ktx y]
  generalize y 0 = t; generalize space y = x
  intro hx
  obtain ⟨ψ, hψ, e⟩ := (h.perT.phase _ hx).exists_cube θ
  obtain ⟨j, hj, he⟩ := K.exists_reduce_two_pi t
  rw [mul_comm j, sub_eq_add_neg, ← mul_neg] at he
  rw [e, ← h.perT.time ψ t x hx _ hj.neg]
  exact hp (ψ, _, x) ⟨hψ, abs_le.mp he, ktx_mem.mp hx⟩

lemma Bulk.exists_price [KmanTheory] {f : TField A} (h : P.Bulk k f) :
    ∃ p, ∀ θ x, x ∈ kTube → Price p (f θ x) := by
  choose p hp using fun i => Bulk.price_aux (h.coord i)
  obtain ⟨q, hq⟩ := (Set.finite_range p).bddBelow
  exact ⟨q, fun θ x hx => Cart.price_iff.mpr fun i =>
    (hp i θ x hx).mono (hq (Set.mem_range_self i))⟩

lemma Face.price_aux {f : WField K} (h : P.Face k f) :
    ∃ p, ∀ θ x, Price p (f θ x) := by
  have compact := Phase.cube_compact.prod
    ((KModel.compactZ_Icc (-K.pi) K.pi).prod (compactZ_ksph 2))
  obtain ⟨p, hp⟩ := compact.exists_price_image
    (h.regularZ.liftsOn.mono (Set.subset_univ _))
  refine ⟨p, ?_⟩
  rintro θ ⟨t, x⟩
  obtain ⟨ψ, hψ, e⟩ := (h.perW.phase (t, x)).exists_cube θ
  obtain ⟨j, hj, he⟩ := K.exists_reduce_two_pi t
  rw [mul_comm j, sub_eq_add_neg, ← mul_neg] at he
  rw [e, ← h.perW.time ψ t x _ hj.neg]
  exact hp (ψ, _, x) ⟨hψ, abs_le.mp he, trivial⟩

lemma Face.exists_price {f : WField A} (h : P.Face k f) :
    ∃ p, ∀ θ x, Price p (f θ x) := by
  choose p hp using fun i => Face.price_aux (h.coord i)
  obtain ⟨q, hq⟩ := (Set.finite_range p).bddBelow
  exact ⟨q, fun θ x => Cart.price_iff.mpr fun i =>
    (hp i θ x).mono (hq (Set.mem_range_self i))⟩

end

/-! ## Fourier coefficients and uniform closure -/

section
variable {f : Phase → X → K} {s : Set X}

lemma lifts_point (h : LiftsOn (Function.uncurry f) (Set.univ ×ˢ s)) {x} (hx : x ∈ s) :
    Lifts (fun θ => f θ x) :=
  h.comp (LiftsOn.id.pair (.const x)) (fun _ _ => ⟨trivial, hx⟩)

variable [TorusTheory]

lemma lifts_coeff (h : LiftsOn (Function.uncurry f) (Set.univ ×ˢ s)) (ν) :
    LiftsOn (fun x => Phase.coeff (fun θ => (f θ x : KC)) ν) s :=
  Phase.liftsOn_coeff (h.ofK.comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
    (fun _ hz => ⟨trivial, hz.1⟩)) (.const ν)

lemma coeff_regular [KClose X] [Arcs X]
    (h : RegularZ k (Function.uncurry f) (Set.univ ×ˢ s)) (ν) :
    RegularZ k (fun x => Phase.coeff (fun θ => (f θ x : KC)) ν) s := by
  have l := h.lifts
  rw [kThick_prod, kThick_univ] at l
  refine ⟨lifts_coeff l ν, fun x hx _ a m => Phase.arc_coeff
    (fun _ ht => (lifts_point l ⟨x, hx, m ht⟩).ofK)
    (fun θ => (h.hol (θ, x) ⟨trivial, hx⟩ ((Arc.const θ).pair a) ?_).ofK) ν⟩
  rw [kBall_prod]
  exact fun _ ht => ⟨mem_kBall, m ht⟩

lemma coeff_price_sub {f g : Phase → K} (h : Lifts f) (h' : Lifts g)
    (hp : ∀ θ, Price w (f θ - g θ)) (ν) :
    Price w (Phase.coeff (fun θ => (f θ : KC)) ν - Phase.coeff (fun θ => (g θ : KC)) ν) := by
  rw [← Phase.coeff_sub]
  exact Phase.price_coeff (h.ofK.sub h'.ofK)
    (fun θ => by rw [← KC.ofK_sub]; exact (hp θ).ofK) ν

lemma order_limit {g : ℝ → Phase → K} {f : Phase → K}
    (o : ∀ p, Phase.Order 2 (g p)) (h : ∀ p θ, Price p (g p θ - f θ)) :
    Phase.Order 2 f := by
  refine Phase.order_limit (fun (n : ℕ) => o n) (fun θ p => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt p
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn =>
    (h n θ).mono (hN.le.trans (Nat.cast_le.mpr hn))⟩

end

omit [Loom] in
lemma same_limit {a b : K} {x y : ℝ → K}
    (h : ∀ p, Price p (x p - a)) (g : ∀ p, Price p (y p - b)) (e : ∀ p, x p = y p) :
    a = b := by
  refine eq_of_price fun p => ?_
  have t := (g p).sub (h p)
  rwa [e, sub_sub_sub_cancel_left] at t

section
variable [TorusTheory]

namespace Bulk

lemma coeff_regularZ {f : TField A} (h : P.Bulk k f) (i) (ν) :
    RegularZ (2*k) (fun x => Phase.coeff (fun θ => (Cart.coord (f θ x) i : KC)) ν)
      kTube :=
  coeff_regular (h i).regular ν

variable [BasicPaletteTheory] [KmanTheory]

lemma limit_aux {f : TField K} (hP : P.Valid k)
    (lim : ∀ p, ∃ g, P.Bulk k g ∧
      ∀ θ x, x ∈ kThick (2*k) kTube → Price p (g θ x - f θ x)) :
    P.Bulk k f := by
  choose g hg he using lim
  have hc p θ x (hx : x ∈ kTube) := he p θ x (subset_kThick hx)
  have r : RegularZ (2*k) (Function.uncurry f) (Set.univ ×ˢ kTube) :=
    RegularZ.limit (fun p => ⟨_, (hg p).regularZ,
      by rw [kThick_prod]; exact fun z hz => he p _ _ hz.2⟩)
  refine Plan.BulkScalar.toBulk ⟨⟨?_, ?_⟩, r, fun x hx =>
    order_limit (fun p => (hg p).order x hx) (fun p θ => hc p θ x hx), ?_⟩
  · intro x hx θ ν hν
    exact same_limit (fun p => hc p _ x hx) (fun p => hc p _ x hx)
      (fun p => (hg p).perT.phase x hx θ ν hν)
  · intro θ t x hx j hj
    exact same_limit (fun p => hc p θ _ (ktx_shift hx _)) (fun p => hc p θ _ hx)
      (fun p => (hg p).perT.time θ t x hx j hj)
  · intro ν hν
    refine Plan.Paint.limit hP fun p => ⟨_, (hg p).scalar.paint ν hν, ?_, ?_⟩
    · exact (coeff_regularZ (hg p) () ν).liftsOn.comp
        (tightZ_kesu_stereo.lifts.mono subset_kThick) KESU.mapsTo_stereo
    · intro x hx
      have m := KESU.mapsTo_stereo hx
      exact coeff_price_sub (lifts_point (hg p).regularZ.liftsOn m)
        (lifts_point r.liftsOn m) (fun θ => hc p θ _ m) ν

lemma limit {f : TField A} (hP : P.Valid k)
    (lim : ∀ p, ∃ g, P.Bulk k g ∧
      ∀ θ x, x ∈ kThick (2*k) kTube → Price p (g θ x - f θ x)) :
    P.Bulk k f := by
  refine Plan.Bulk.of_coord fun i => limit_aux hP fun p => ?_
  obtain ⟨g, h, e⟩ := lim p
  refine ⟨_, h.coord i, fun θ x hx => ?_⟩
  simpa only [map_sub, Pi.sub_apply] using Cart.price_iff.mp (e θ x hx) i

end Bulk

namespace Face

lemma coeff_regularZ {f : WField A} (h : P.Face k f) (i) (ν) :
    RegularZ (2*k) (fun x => Phase.coeff (fun θ => (Cart.coord (f θ x) i : KC)) ν)
      Set.univ :=
  coeff_regular (by rw [Set.univ_prod_univ]; exact (h i).regular) ν

variable [BasicPaletteTheory]

lemma limit_aux {f : WField K} (hP : P.Valid k)
    (lim : ∀ p, ∃ g, P.Face k g ∧
      ∀ θ x, Price p (g θ x - f θ x)) :
    P.Face k f := by
  choose g hg he using lim
  have r : RegularZ (2*k) (Function.uncurry f) Set.univ :=
    RegularZ.limit (fun p => ⟨_, (hg p).regularZ,
      fun _ _ => he p _ _⟩)
  refine Plan.FaceScalar.toFace ⟨⟨?_, ?_⟩, r, fun x =>
    order_limit (fun p => (hg p).order x) (fun p θ => he p θ x), ?_⟩
  · intro x θ ν hν
    exact same_limit (fun p => he p _ x) (fun p => he p _ x)
      (fun p => (hg p).perW.phase x θ ν hν)
  · intro θ t x j hj
    exact same_limit (fun p => he p θ _) (fun p => he p θ _)
      (fun p => (hg p).perW.time θ t x j hj)
  · intro ν hν
    refine Plan.Brush.limit hP fun p => ⟨_, (hg p).scalar.brush ν hν, ?_, ?_⟩
    · exact (coeff_regularZ (hg p) () ν).liftsOn
    · intro x
      exact coeff_price_sub
        ((hg p).regularZ.liftsOn.comp (LiftsOn.id.pair (.const x)) (fun _ _ => trivial))
        (r.liftsOn.comp (LiftsOn.id.pair (.const x)) (fun _ _ => trivial))
        (fun θ => he p θ x) ν

lemma limit {f : WField A} (hP : P.Valid k)
    (lim : ∀ p, ∃ g, P.Face k g ∧
      ∀ θ x, Price p (g θ x - f θ x)) :
    P.Face k f := by
  refine Plan.Face.of_coord fun i => limit_aux hP fun p => ?_
  obtain ⟨g, h, e⟩ := lim p
  refine ⟨_, h.coord i, fun θ x => ?_⟩
  simpa only [map_sub, Pi.sub_apply] using Cart.price_iff.mp (e θ x) i

end Face

end

/-! ## Through-width calculus in the bulk -/

omit [Block] [Loom] in
lemma nonneg (h : 10 * Jj ≤ k) : 0 ≤ 2*k :=
  mul_nonneg (by norm_num) (le_trans (by unfold Jj; positivity) h)

namespace Bulk

variable {u v : TField A}

lemma hol (h : P.Bulk k u) (θ x) (hx : x ∈ kTube) : Hol (u θ) (kBall (2*k) x) := by
  intro y a m
  refine Cart.arc_iff.mpr fun i =>
    (h i).regular.hol (θ, x) ⟨trivial, hx⟩ ((Arc.const θ).pair a) ?_
  rw [kBall_prod]
  exact fun _ ht => ⟨mem_kBall, m ht⟩

omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] in
lemma per_transfer (h : PerT u kTube)
    (e : ∀ θ x, x ∈ kTube → u θ x = v θ x) : PerT v kTube where
  phase x hx θ ν hν :=
    (e _ x hx).symm.trans ((h.phase x hx θ ν hν).trans (e _ x hx))
  time θ t x hx j hj := by rw [← e _ _ hx, ← e _ _ (ktx_shift hx _), h.time θ t x hx j hj]

variable [KmanTheory]

lemma extend_eq (h : P.Bulk k u) (hP : P.Valid k) (θ) :
    Set.EqOn (kExtend (u θ)) (u θ) (kThick (2*k) kTube) :=
  (throughSet_tube (nonneg hP.lower)).eqOn (hol h θ)

lemma price_thick (h : P.Bulk k u) (hP : P.Valid k)
    (hp : ∀ θ x, x ∈ kTube → Price w (u θ x)) :
    ∀ θ x, x ∈ kThick (2*k) kTube → Price w (u θ x) :=
  fun θ y ⟨x, hx, hy⟩ => ((throughSet_tube (nonneg hP.lower)).through x hx).price_of
    (hol h θ x hx) (fun _ hz => hp _ _ hz.2) y hy

lemma joint_thick [GenericTheory]
    [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    {P : X → Plan} {u : X → TField A} {s : Set X} (hk : 10 * Jj ≤ k)
    (h : ∀ a ∈ s, (P a).Bulk k (u a)) (j : JointT u s kTube) :
    JointT u s (kThick (2*k) kTube) := by
  have h' := (throughSet_tube (nonneg hk)).liftsOn_param_of
    (f := fun z : (X × Phase) × KV 4 => u z.1.1 z.1.2 z.2) (w := s ×ˢ Set.univ)
    (LiftsOn.comp j (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      (fun _ hz => ⟨hz.1.1, trivial, hz.2⟩))
    (fun z hz => hol (h _ hz.1) z.2)
  exact h'.comp ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
    (fun _ hz => ⟨⟨hz.1, trivial⟩, hz.2.2⟩)

lemma eq_thick [Reps A T] (h : P.Bulk k u) (hP : P.Valid k)
    (e : ∀ θ x, x ∈ kTube → u θ x = v θ x)
    (r : RegularZ (2*k) (Function.uncurry v) (Set.univ ×ˢ kTube)) :
    ∀ θ x, x ∈ kThick (2*k) kTube → u θ x = v θ x := by
  rintro θ y ⟨x, hx, hy⟩
  refine ((throughSet_tube (nonneg hP.lower)).through x hx).unique
    (hol h θ x hx) ?_ (fun _ hz => e θ _ hz.2) hy
  intro z a m
  refine r.hol (θ, x) ⟨trivial, hx⟩ ((Arc.const θ).pair a) ?_
  rw [kBall_prod]
  exact fun _ ht => ⟨mem_kBall, m ht⟩

variable [BasicPaletteTheory] [TorusTheory]

lemma congr (h : P.Bulk k u) (hP : P.Valid k)
    (e : ∀ θ x, x ∈ kThick (2*k) kTube → u θ x = v θ x) : P.Bulk k v :=
  limit hP (fun _ => ⟨_, h, fun θ x hx => by rw [e θ x hx, sub_self]; exact .zero⟩)

end Bulk

/-! ## Finite integrals -/

section
variable [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

lemma coeff_integral [TorusTheory] {f : Y → Phase → A}
    (h : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (i) (ν) :
    Phase.coeff (fun θ => (Cart.coord (∫ᶻ y, f y θ ∂μ) i : KC)) ν =
      ∫ᶻ y, Phase.coeff (fun θ => (Cart.coord (f y θ) i : KC)) ν ∂μ := by
  refine (Phase.coeff_congr ?_ ν).trans
    (Phase.coeff_integralZ ((LiftsOn.coord_iff.mp h i).ofK) ν)
  intro θ _
  beta_reduce
  rw [Cart.coord_integralZ]
  exact map_integralZ μ (fun y => Cart.coord (f y θ) i) (Algebra.linearMap K KC)

variable [GenericTheory] [IntegrationTheory]

omit [Loom] in
lemma regular_integral [Arcs X] [KClose X] {s : Set X} {f : Y → X → A}
    (h : ∀ y ∈ μ.set, RegularZ k (f y) s)
    (l : LiftsOn (Function.uncurry f) (μ.set ×ˢ kThick k s)) :
    RegularZ k (fun x => ∫ᶻ y, f y x ∂μ) s where
  lifts := LiftsOn.integralZ_finite
    (l.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ hz => ⟨hz.2, hz.1⟩))
  hol x hx z a m :=
    arc_integralZ_finite (fun y hy => (h y hy).hol x hx a m) (fun t ht =>
      l.comp (LiftsOn.id.pair (.const (z t))) (fun _ hy => ⟨hy, _, hx, m ht⟩))

variable [TorusTheory] [BasicPaletteTheory]

lemma Bulk.integral [KmanTheory] {f : Y → TField A} (hP : P.Valid k)
    (h : ∀ y ∈ μ.set, P.Bulk k (f y)) (j : JointT f μ.set kTube) :
    P.Bulk k (fun θ x => ∫ᶻ y, f y θ x ∂μ) := by
  refine .mk ⟨?_, ?_⟩ ?_ ?_ ?_
  · exact fun x hx => .integralZ (fun y hy => (h y hy).perT.phase x hx)
  · exact fun θ t x hx n hn =>
      integralZ_congr (fun y hy => (h y hy).perT.time θ t x hx n hn)
  · refine regular_integral (fun y hy => (h y hy).regularZ) ?_
    rw [kThick_prod, kThick_univ]
    exact joint_thick hP.lower h j
  · exact fun x hx => .integralZ (fun y hy => (h y hy).order x hx)
  · intro i ν hν
    unfold JointT at j
    have hp := Plan.Paint.integralZ hP (μ := μ) (fun y hy => (h y hy).paint i ν hν) (by
      refine lifts_coeff (f := fun θ (z : Y × KESU) =>
        Cart.coord (f z.1 θ (KESU.stereo z.2)) i) ?_ ν
      exact (LiftsOn.coord_iff.mp j i).comp
        (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair
          (tightZ_kesu_stereo.lifts.comp LiftsOn.id.snd.snd
            (fun _ hz => subset_kThick hz.2.2))))
        (fun _ hz => ⟨hz.2.1, trivial, KESU.mapsTo_stereo hz.2.2⟩))
    exact hp.congr_half hP (fun x hx => (coeff_integral
      (f := fun y θ => f y θ (KESU.stereo x))
      (j.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const (KESU.stereo x))))
        (fun _ hz => ⟨hz.1, trivial, KESU.mapsTo_stereo hx⟩))
      i ν).symm)

lemma Face.integral {f : Y → WField A} (hP : P.Valid k)
    (h : ∀ y ∈ μ.set, P.Face k (f y)) (j : JointW f μ.set) :
    P.Face k (fun θ x => ∫ᶻ y, f y θ x ∂μ) := by
  refine .mk ⟨?_, ?_⟩ ?_ ?_ ?_
  · exact fun x => .integralZ (fun y hy => (h y hy).perW.phase x)
  · exact fun θ t x n hn =>
      integralZ_congr (fun y hy => (h y hy).perW.time θ t x n hn)
  · refine regular_integral (fun y hy => (h y hy).regularZ) ?_
    rw [kThick_univ]
    exact j
  · exact fun x => .integralZ (fun y hy => (h y hy).order x)
  · intro i ν hν
    unfold JointW at j
    have hp := Plan.Brush.integralZ hP (μ := μ) (fun y hy => (h y hy).brush i ν hν) (by
      refine lifts_coeff (f := fun θ (z : Y × KCyl) =>
        Cart.coord (f z.1 θ z.2) i) ?_ ν
      exact (LiftsOn.coord_iff.mp j i).comp
        (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd))
        (fun _ hz => ⟨hz.2.1, trivial⟩))
    apply (congrArg (P.Brush ν) _).mp hp
    exact funext fun x => (coeff_integral (f := fun y θ => f y θ x)
      (j.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const x)))
        (fun _ hz => ⟨hz.1, trivial⟩))
      i ν).symm

end

/-! ## First providers -/

section
variable [BasicPaletteTheory] [TorusTheory] [GenericTheory] [IntegrationTheory]

lemma foundationBulk [KmanTheory] : Plan.Bulk.Foundation where
  zeroK := Bulk.zero
  addK := Bulk.add
  const_smulK := Bulk.const_smul
  exists_price := Bulk.exists_price
  coeff_regularZ := Bulk.coeff_regularZ
  limit := Bulk.limit
  integralZ := Bulk.integral
  price_thick := Bulk.price_thick
  congr := Bulk.congr
  congr_closed h hp e r := Bulk.congr h hp (Bulk.eq_thick h hp e r)
  kExtend h hp := Bulk.congr h hp (fun θ _ hx => (Bulk.extend_eq h hp θ hx).symm)

lemma foundationFace : Plan.Face.Foundation where
  zeroK := Face.zero
  addK := Face.add
  const_smulK := Face.const_smul
  exists_price := Face.exists_price
  coeff_regularZ := Face.coeff_regularZ
  limit := Face.limit
  integralZ := Face.integral

end

/-! ## Closure for families -/

lemma turn [Box.StepTheory] (hF : F.Valid) {α f} (hp : F.paths α f) {t} (ht : t ∈ delta) :
    Set.MapsTo (Box.turnT (f t)) kTube kTube :=
  ((hF.slide hp).step.ok ht).turnT_maps

namespace FamBulk
variable [Plan.Bulk.Foundation] [Box.StepTheory]

lemma limit {u : X → TField A} (hF : F.Valid)
    (lim : ∀ p, ∃ g, F.Bulk w g ∧ ∀ a ∈ F.dom, ∀ θ x,
      x ∈ kThick (2*F.k) kTube → Price p (g a θ x - u a θ x)) :
    F.Bulk w u := by
  choose g hg he using lim
  have h a (ha : a ∈ F.dom) : (F.plan a).Bulk F.k (u a) :=
    Plan.Bulk.limit (hF.plan a ha)
      (fun p => ⟨_, (hg p).bulk a ha, he p a ha⟩)
  intro i
  have c p a (ha : a ∈ F.dom) θ x (hx : x ∈ kTube) :
      Price p (Cart.coord (g p a θ x) i - Cart.coord (u a θ x) i) := by
    have b := he p a ha θ x (subset_kThick hx)
    simpa only [map_sub, Pi.sub_apply] using Cart.price_iff.mp b i
  refine ⟨fun a ha => h a ha i, ?_, ?_, ?_⟩
  · intro a ha θ x hx
    simpa only [sub_sub_cancel] using
      ((hg w i).price a ha θ x hx).sub (c w a ha θ x hx)
  · exact LiftsOn.limit fun p =>
      ⟨_, (hg p i).joint, fun _ hz => c p _ hz.1 _ _ hz.2.2⟩
  · intro α f hp θ x hx
    refine arc_of_approx fun r hr p => ⟨_, (hg p i).arc hp θ x hx, fun t ht => ?_⟩
    have hd : t ∈ delta := ht.high hr
    rw [← neg_sub]
    exact (c p _ (hF.mapsTo hp hd) _ _ (turn hF hp hd hx)).neg

lemma congr {u g : X → TField A} (h : F.Bulk w u) (hF : F.Valid)
    (e : ∀ a ∈ F.dom, ∀ θ x, x ∈ kThick (2*F.k) kTube → u a θ x = g a θ x) :
    F.Bulk w g :=
  limit hF (fun _ => ⟨_, h, fun a ha θ x hx => by
    rw [e a ha θ x hx, sub_self]; exact .zero⟩)

lemma integral [GenericTheory] [IntegrationTheory]
    [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    {u : X → Y → TField A} (hF : F.Valid)
    (h : ∀ y ∈ μ.set, F.Bulk w (fun a => u a y))
    (j : JointT (Function.uncurry u) (F.dom ×ˢ μ.set) kTube)
    (hv : Price v μ.mass) :
    F.Bulk (v+w) (fun a θ x => ∫ᶻ y, u a y θ x ∂μ) := by
  unfold JointT at j
  have l a (ha : a ∈ F.dom) θ x (hx : x ∈ kTube) :
      LiftsOn (fun y => u a y θ x) μ.set :=
    j.comp (((LiftsOn.const a).pair LiftsOn.id).pair (.const (θ, x)))
      (fun _ hy => ⟨⟨ha, hy⟩, trivial, hx⟩)
  refine .mk ?_ ?_ ?_ ?_
  · intro a ha
    exact Plan.Bulk.integralZ (hF.plan a ha) (fun y hy => (h y hy).bulk a ha)
      (j.comp (((LiftsOn.const a).pair LiftsOn.id.fst).pair LiftsOn.id.snd)
        (fun _ hz => ⟨⟨ha, hz.1⟩, hz.2⟩))
  · exact fun a ha θ x hx => price_integralZ_finite hv (l a ha θ x hx)
      (fun y hy => (h y hy).price a ha θ x hx)
  · exact LiftsOn.integralZ_finite
      (j.comp ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd)
        (fun _ hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩))
  · exact fun hp θ x hx => arc_integralZ_finite (fun y hy => (h y hy).arc hp θ x hx)
      (fun _ ht => l _ (hF.mapsTo hp ht) _ _ (turn hF hp ht hx))

end FamBulk

namespace FamFace
variable [Plan.Face.Foundation]

lemma limit {u : X → WField A} (hF : F.Valid)
    (lim : ∀ p, ∃ g, F.Face w g ∧ ∀ a ∈ F.dom, ∀ θ x,
      Price p (g a θ x - u a θ x)) :
    F.Face w u := by
  choose g hg he using lim
  have h a (ha : a ∈ F.dom) : (F.plan a).Face F.k (u a) :=
    Plan.Face.limit (hF.plan a ha)
      (fun p => ⟨_, (hg p).face a ha, he p a ha⟩)
  intro i
  have c p a (ha : a ∈ F.dom) θ x :
      Price p (Cart.coord (g p a θ x) i - Cart.coord (u a θ x) i) := by
    have b := he p a ha θ x
    simpa only [map_sub, Pi.sub_apply] using Cart.price_iff.mp b i
  refine ⟨fun a ha => h a ha i, ?_, ?_, ?_⟩
  · intro a ha θ x
    simpa only [sub_sub_cancel] using
      ((hg w i).price a ha θ x).sub (c w a ha θ x)
  · exact LiftsOn.limit fun p =>
      ⟨_, (hg p i).joint, fun _ hz => c p _ hz.1 _ _⟩
  · intro α f hp θ x
    refine arc_of_approx fun r hr p => ⟨_, (hg p i).arc hp θ x, fun t ht => ?_⟩
    have hd : t ∈ delta := ht.high hr
    rw [← neg_sub]
    exact (c p _ (hF.mapsTo hp hd) _ _).neg

lemma congr {u g : X → WField A} (h : F.Face w u) (hF : F.Valid)
    (e : ∀ a ∈ F.dom, ∀ θ x, u a θ x = g a θ x) :
    F.Face w g :=
  limit hF (fun _ => ⟨_, h, fun a ha θ x => by
    rw [e a ha θ x, sub_self]; exact .zero⟩)

lemma integral [GenericTheory] [IntegrationTheory]
    [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    {u : X → Y → WField A} (hF : F.Valid)
    (h : ∀ y ∈ μ.set, F.Face w (fun a => u a y))
    (j : JointW (Function.uncurry u) (F.dom ×ˢ μ.set))
    (hv : Price v μ.mass) :
    F.Face (v+w) (fun a θ x => ∫ᶻ y, u a y θ x ∂μ) := by
  unfold JointW at j
  have l a (ha : a ∈ F.dom) θ x :
      LiftsOn (fun y => u a y θ x) μ.set :=
    j.comp (((LiftsOn.const a).pair LiftsOn.id).pair (.const (θ, x)))
      (fun _ hy => ⟨⟨ha, hy⟩, trivial⟩)
  refine .mk ?_ ?_ ?_ ?_
  · intro a ha
    exact Plan.Face.integralZ (hF.plan a ha) (fun y hy => (h y hy).face a ha)
      (j.comp (((LiftsOn.const a).pair LiftsOn.id.fst).pair LiftsOn.id.snd)
        (fun _ hz => ⟨⟨ha, hz.1⟩, hz.2⟩))
  · exact fun a ha θ x => price_integralZ_finite hv (l a ha θ x)
      (fun y hy => (h y hy).price a ha θ x)
  · exact LiftsOn.integralZ_finite
      (j.comp ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd)
        (fun _ hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩))
  · exact fun hp θ x => arc_integralZ_finite (fun y hy => (h y hy).arc hp θ x)
      (fun _ ht => l _ (hF.mapsTo hp ht) _ _)

end FamFace

/-! ### Closure on the closed tube

To extend a limit taken only on the physical domain, first pass the through-width
on each closed ball to the limit. Extension gives that width across the wall.
Thus uniform precision upgrades automatically.
-/

lemma extend_limit [Box.StepTheory] [KmanTheory] [Plan.Bulk.Foundation]
    {u : X → TField A} (hF : F.Valid)
    (lim : ∀ p, ∃ g, F.Bulk w g ∧ ∀ a ∈ F.dom, ∀ θ x,
      x ∈ kTube → Price p (g a θ x - u a θ x)) :
    F.Bulk w (fun a θ => kExtend (u a θ)) := by
  choose g hg he using lim
  refine FamBulk.limit hF fun p => ⟨_, hg p, ?_⟩
  rintro a ha θ y ⟨x, hx, hy⟩
  have d := (throughSet_tube (nonneg hF.lower)).through x hx
  have b q := Bulk.hol ((hg q).bulk a ha) θ x hx
  have h : Hol (u a θ) (kBall (2*F.k) x ∩ kTube) := by
    intro z hz m
    refine arc_of_approx fun _ hr q =>
      ⟨_, b q hz (fun _ ht => (m ht).1), fun t ht => ?_⟩
    rw [← neg_sub]
    exact (he q a ha θ _ (m (ht.high hr)).2).neg
  have c : Hol (kExtend (u a θ)) (kBall (2*F.k) x) := d.hol h
  refine d.price_of ((b p).sub c) (fun z hz => ?_) _ hy
  rw [kExtend_of_mem _ hz.2]
  exact he p a ha θ _ hz.2

section
variable [GenericTheory] [IntegrationTheory]

lemma completionBulk [Plan.Bulk.Foundation] [Box.StepTheory] [KmanTheory] :
    Family.Bulk.Completion where
  limit := FamBulk.limit
  integralZ := FamBulk.integral
  congr := FamBulk.congr
  price_thick h hF a ha :=
    (h.bulk a ha).price_thick (hF.plan a ha) (h.price a ha)
  joint_thick h hF :=
    Bulk.joint_thick hF.lower h.bulk h.joint
  congr_closed h hF e r :=
    FamBulk.congr h hF (fun a ha => Bulk.eq_thick (h.bulk a ha) (hF.plan a ha) (e a ha) (r a ha))
  kExtend h hF :=
    FamBulk.congr h hF (fun a ha θ _ hx =>
      (Bulk.extend_eq (h.bulk a ha) (hF.plan a ha) θ hx).symm)
  kExtend_limit := extend_limit

lemma completionFace [Plan.Face.Foundation] : Family.Face.Completion where
  limit := FamFace.limit
  integralZ := FamFace.integral
  congr := FamFace.congr

end

end

/-!
# Spectral structure of echo palettes

ADS qecho.

* At a spacetime point, sparse Fourier theory reduces phase dependence to the
  **hit sites**. Finite difference order needn't be postulated uniform: the ray
  geometry upgrades to order two everywhere. All active charges are short.
* Thus we can test arcs on each coefficient; phase shifts moving at price zero
  along arcs are harmless. Recover width for data given on the closed domain.
* Multiplication: stain a phase translate to split charge and patch frequency.
  In particular this works across an entire patch, without trying to choose
  charge splittings point by point.
-/

section

/-! ## Pointwise spectra -/

/-- Closed-domain information at a single point. No uniform spectral order assumed. -/
structure Spot (P : Plan) (k : ℝ) (x : KESU) (f : Phase → A) : Prop where
  valid : P.Valid k
  per : Phase.Per f
  lifts (i) : Lifts (fun θ => Cart.coord (f θ) i)
  spectral : Phase.Spectral f
  allow (i ν) : Phase.Label ν →
    Phase.coeff (fun θ => (Cart.coord (f θ) i : KC)) ν ≠ 0 →
    ∃ v, Rays.Allow P x ν v

lemma order_coord {f : Phase → A} {n} (h : Phase.Order n f) (i) :
    Phase.Order n (fun θ => Cart.coord (f θ) i) :=
  h.map ((LinearMap.proj i).comp Cart.coord.toLinearMap)

lemma order_coe {f : Phase → K} {n} (h : Phase.Order n f) :
    Phase.Order n (fun θ => (f θ : KC)) :=
  h.map (Algebra.linearMap K KC)

lemma signal_coord {f : Phase → A} {ν} (h : Phase.Signal f ν) :
    ∃ i, Phase.coeff (fun θ => (Cart.coord (f θ) i : KC)) ν ≠ 0 := by
  let := Fintype.ofFinite (Cart.Index A)
  obtain ⟨e, he⟩ := h
  by_contra! hn
  apply he
  have sm (c : K) (b : KC) : (c : KC) • b = c • b :=
    (Algebra.smul_def c b).symm
  have eq : (fun θ => e (f θ)) =
      (fun θ => ∑ i, (Cart.coord (f θ) i : KC) • e (Cart.unit i)) := by
    simp only [sm, ← map_smul, ← map_sum, Cart.sum_coord]
  rw [eq]
  simp only [Phase.coeff_sum, Phase.coeff_smul_const, hn, zero_smul, Finset.sum_const_zero]

namespace Spot

section
variable {x : KESU} {f : Phase → A}

lemma frequency (h : Spot P k x f) {ν} (hν : Phase.Label ν) (s : Phase.Signal f ν) :
    ∃ v, Rays.Allow P x ν v :=
  (signal_coord s).elim (fun i => h.allow i ν hν)

lemma price (h : Spot P k x f) (i ν) (hν : Phase.Label ν)
    (s : Phase.coeff (fun θ => (Cart.coord (f θ) i : KC)) ν ≠ 0) :
    Price 0 ν :=
  (h.allow i ν hν s).elim fun _ v => Phase.price_iff.mpr (fun j => (v.short j).price)

variable [TorusTheory]

lemma depends (h : Spot P k x f) {θ φ : Phase}
    (e : ∀ i, Rays.Hit P x i → θ i = φ i) : f θ = f φ := by
  refine Cart.coord.injective (funext fun i => ?_)
  obtain ⟨_, o⟩ := h.spectral
  refine (Phase.depends_iff (s := {i | Rays.Hit P x i})
    (h.lifts i) (h.per.comp (fun z => Cart.coord z i)) (order_coord o i).spectral).2 ?_ θ φ e
  intro ν hν hs j hj
  exact (h.allow i ν hν (Phase.signal_k.mp hs)).elim fun _ v => v.hit hj

lemma order [Rays.Theory] (h : Spot P k x f) : Phase.Order 2 f := by
  classical
  obtain ⟨i, j, hp⟩ := Rays.Theory.hit_pair h.valid x
  have c : ({i, j} : Finset Site).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by rw [Finset.card_singleton])
  exact Phase.Order.of_depends c (fun _ _ e => h.depends fun l hl =>
    e l (by rw [Finset.mem_insert, Finset.mem_singleton]; exact hp l hl))

end

variable [TorusTheory] [Rays.Theory]
variable {P : K → Plan} {x : K → KESU} {f : K → Phase → A}

lemma arc_iff (h : ∀ t ∈ delta, Spot (P t) k (x t) (f t)) :
    (∀ θ, Arc (fun t => f t θ)) ↔
      ∀ i ν, Phase.Label ν → Arc (fun t =>
        Phase.coeff (fun θ => (Cart.coord (f t θ) i : KC)) ν) := by
  constructor
  · exact fun a i ν _ => Phase.arc_coeff (fun t ht => ((h t ht).lifts i).ofK)
      (fun θ => (Cart.arc_iff.mp (a θ) i).ofK) ν
  · intro c θ
    exact Cart.arc_iff.mpr fun i =>
      (Phase.arc_of_coeff (fun t ht => ((h t ht).lifts i).ofK)
        (fun t ht => (h t ht).per.comp (fun z => (Cart.coord z i : KC)))
        (fun t ht => order_coe (order_coord (h t ht).order i))
        (fun t ht => (h t ht).price i)
        (c i) θ).re.congr (fun _ _ => KC.ofK_re _)

lemma arc_shift (h : ∀ t ∈ delta, Spot (P t) k (x t) (f t)) (a : ∀ θ, Arc (fun t => f t θ))
    {θ : K → Phase} (hθ : Arc θ) (p : ∀ t ∈ delta, Price 0 (θ t - θ 0)) :
    Arc (fun t => f t (θ t)) :=
  Cart.arc_iff.mpr fun i => Phase.arc_shift (fun t ht => (h t ht).lifts i)
    (fun t ht => (h t ht).per.comp (fun z => Cart.coord z i))
    (fun t ht => order_coord (h t ht).order i)
    (fun t ht ν hν s => (h t ht).price i ν hν (Phase.signal_k.mp s))
    (fun φ => Cart.arc_iff.mp (a φ) i)
    hθ p

end Spot

/-! ## The palette on the closed domain

`Closed` uses just lifts, periods, finite order, and single-label paint.
Individual amplitudes have width by the box rules; recover joint phase/point
width since spectral theory now lets us test arcs on each amplitude.
-/

lemma price_phase_ball
    {r : ℝ} {ψ θ φ : Phase}
    (hr : 0 ≤ r) (h : θ ∈ kBall r ψ) (g : φ ∈ kBall r ψ) :
    Price 0 (θ - φ) := by
  rw [kBall_eq_disc, mem_disc] at h g
  simpa only [sub_sub_sub_cancel_right] using (h.price.sub g.price).mono hr

namespace Bulk

structure Closed (P : Plan) (k : ℝ) (u : TField A) : Prop where
  valid : P.Valid k
  per : PerT u kTube
  lifts (i) : LiftsOn (fun z : Phase × KV 4 => Cart.coord (u z.1 z.2) i)
    (Set.univ ×ˢ kTube)
  spectral (x) : x ∈ kTube → Phase.Spectral (fun θ => u θ x)
  paint (i ν) : Phase.Label ν → P.Paint ν (fun x =>
    Phase.coeff (fun θ => (Cart.coord (u θ (KESU.stereo x)) i : KC)) ν)

variable {u : TField A}

lemma closed (h : P.Bulk k u) (hP : P.Valid k) : Closed P k u :=
  ⟨hP, h.perT, fun i => (h i).regular.liftsOn, fun x hx => (h.order x hx).spectral,
    h.paint⟩

namespace Closed
variable [TorusTheory] [KmanTheory]

lemma coeff (h : Closed P k u) (i ν) :
    LiftsOn (fun x => Phase.coeff
      (fun θ => (Cart.coord (u θ (KESU.stereo x)) i : KC)) ν) KESU.half :=
  lifts_coeff ((h.lifts i).comp (LiftsOn.id.fst.pair
    (tightZ_kesu_stereo.lifts.comp LiftsOn.id.snd (fun _ hz => subset_kThick hz.2)))
    (fun _ hz => ⟨trivial, KESU.mapsTo_stereo hz.2⟩)) ν

variable [BasicPaletteTheory]

lemma spot (h : Closed P k u) (x) (hx : x ∈ kTube) :
    Spot P k (KESU.unstereo x) (fun θ => u θ x) where
  valid := h.valid
  per := h.per.phase x hx
  lifts i := (h.lifts i).comp (LiftsOn.id.pair (.const x)) (fun _ _ => ⟨trivial, hx⟩)
  spectral := h.spectral x hx
  allow i ν hν e := (h.paint i ν hν).value h.valid (h.coeff i ν)
    (KESU.mapsTo_unstereo hx)
    (by rwa [KESU.stereo_unstereo])

variable [Rays.Theory]

lemma hol (h : Closed P k u) (θ x) (hx : x ∈ kTube) :
    Hol (Function.uncurry u)
      (kBall (2*k) θ ×ˢ (kBall (2*k) x ∩ kTube)) := by
  intro z hz m
  have hk := nonneg h.valid.lower
  have d := fun t (ht : t ∈ delta) => h.spot (z t).2 (m ht).2.2
  refine Spot.arc_shift d ((Spot.arc_iff d).mpr ?_) hz.fst
    (fun _ ht => price_phase_ball hk (m ht).1 (m zero_mem_delta).1)
  intro i ν hν
  have c := (h.paint i ν hν).hol_ball h.valid (h.coeff i ν) (KESU.mapsTo_unstereo hx)
  have u' := tightZ_kesu_unstereo
  have arc := (u'.regularZ hk).hol x hx hz.snd (fun _ ht => (m ht).2.1)
  have a' := c arc (fun _ ht =>
    ⟨u'.mapsTo hk x hx (m ht).2.1, KESU.mapsTo_unstereo (m ht).2.2⟩)
  simpa only [KESU.stereo_unstereo] using a'

variable [Reps A T] [AddCommGroup T] [Module ℝ T] [rc : RepsCart A T]
include rc

lemma closed_width [GenericTheory] [ArcTheory] (h : Closed P k u) :
    P.Bulk k (fun θ => kExtend (u θ)) := by
  have e θ x (hx : x ∈ kTube) := (kExtend_of_mem (u θ) hx).symm
  refine .mk (per_transfer h.per e) ?_ ?_ ?_
  · exact (throughSet_tube (nonneg h.valid.lower)).regularZ_param
      (by rw [kThick_univ]; exact LiftsOn.coord_iff.mpr h.lifts)
      (fun θ _ => h.hol θ)
  · intro x hx
    rw [← show (fun θ => u θ x) = _ from funext fun θ => e θ x hx]
    exact (h.spot x hx).order
  · exact fun i ν hν => (h.paint i ν hν).congr_half h.valid (fun x hx =>
      Phase.coeff_congr (fun _ _ => by
        rw [kExtend_of_mem _ (KESU.mapsTo_stereo hx)]) ν)

lemma of_regular (h : Closed P k u)
    (r : RegularZ (2*k) (Function.uncurry u) (Set.univ ×ˢ kTube)) :
    P.Bulk k u :=
  .mk h.per r (fun x hx => (h.spot x hx).order) h.paint

end Closed
end Bulk

namespace Face

structure Closed (P : Plan) (k : ℝ) (u : WField A) : Prop where
  valid : P.Valid k
  per : PerW u
  lifts (i) : LiftsOn (fun z : Phase × KCyl => Cart.coord (u z.1 z.2) i)
    Set.univ
  spectral (x) : Phase.Spectral (fun θ => u θ x)
  brush (i ν) : Phase.Label ν → P.Brush ν (fun x =>
    Phase.coeff (fun θ => (Cart.coord (u θ x) i : KC)) ν)

variable {u : WField A}

lemma closed (h : P.Face k u) (hP : P.Valid k) : Closed P k u :=
  ⟨hP, h.perW, fun i => (h i).regular.liftsOn, fun x => (h.order x).spectral,
    h.brush⟩

namespace Closed
variable [TorusTheory]

lemma coeff (h : Closed P k u) (i ν) :
    LiftsOn (fun x => Phase.coeff
      (fun θ => (Cart.coord (u θ x) i : KC)) ν) Set.univ :=
  lifts_coeff ((h.lifts i).mono (Set.subset_univ _)) ν

variable [BasicPaletteTheory]

lemma spot (h : Closed P k u) (x) :
    Spot P k (x.1, KS3.equator x.2) (fun θ => u θ x) where
  valid := h.valid
  per := h.per.phase x
  lifts i := (h.lifts i).comp (LiftsOn.id.pair (.const x)) (fun _ _ => trivial)
  spectral := h.spectral x
  allow i ν hν e := (h.brush i ν hν).value h.valid (h.coeff i ν)
    (KS3.z_equator _)
    (by simpa only [KS3.xyz_equator, KSph.toSph_val_self] using e)

variable [Rays.Theory]

lemma hol (h : Closed P k u) (θ x) :
    Hol (Function.uncurry u)
      (kBall (2*k) θ ×ˢ kBall (2*k) x) := by
  intro z hz m
  have hk := nonneg h.valid.lower
  have d := fun t (_ : t ∈ delta) => h.spot (z t).2
  refine Spot.arc_shift d ((Spot.arc_iff d).mpr ?_) hz.fst
    (fun _ ht => price_phase_ball hk (m ht).1 (m zero_mem_delta).1)
  intro i ν hν
  have c := (h.brush i ν hν).hol_ball h.valid (h.coeff i ν) x
  exact c hz.snd (fun _ ht => (m ht).2)

variable [Reps A T] [AddCommGroup T] [Module ℝ T] [rc : RepsCart A T]
include rc

lemma closed_width (h : Closed P k u) :
    P.Face k u := by
  refine .mk h.per ⟨?_, ?_⟩ (fun x => (h.spot x).order) h.brush
  · rw [kThick_univ]
    exact LiftsOn.coord_iff.mpr h.lifts
  · intro z _
    rw [kBall_prod]
    exact h.hol z.1 z.2

lemma of_regular (h : Closed P k u)
    (r : RegularZ (2*k) (Function.uncurry u) Set.univ) :
    P.Face k u :=
  .mk h.per r (fun x => (h.spot x).order) h.brush

end Closed
end Face

/-! ## Products on a patch -/

open Rays Box

/-- Testing region. -/
@[expose] def patch (P : Plan) (x : KESU) : Set KESU :=
  {y ∈ KESU.half | Rim P.s.L P.p x → y.z = x.z}

/-- Localized hypotheses for the product test. It is essential that each fixed charge
satisfies the rule *throughout the patch*. -/
structure Probe (P : Plan) (x : KESU) (u : KESU → Phase → KC) : Prop where
  lifts : LiftsOn (Function.uncurry u) (patch P x ×ˢ Set.univ)
  per (y) : y ∈ patch P x → Phase.Per (u y)
  order (y) : y ∈ patch P x → Phase.Order 2 (u y)
  test (ν) : Phase.Label ν → ∀ η,
    Saw P.s.L P.p x (fun y => Phase.coeff (u y) ν) η →
    Allow P x ν (dual P.s.L P.p x η)

namespace Probe

variable {x : KESU} {u v : KESU → Phase → KC} {ν : Phase}

omit [AddCommGroup A] [Module K A] [Arcs A] [Cart A] in
lemma lifts_patch [Reps A T] (h : Probe P x u) {g : A → KESU} (l : LiftsOn g (tile A))
    (m : Set.MapsTo g (tile A) (patch P x)) :
    LiftsOn (Function.uncurry (fun a => u (g a))) (tile A ×ˢ Set.univ) :=
  h.lifts.comp ((l.comp LiftsOn.id.fst (fun _ hz => hz.1)).pair LiftsOn.id.snd)
    (fun _ hz => ⟨m hz.1, trivial⟩)

lemma mul [StainTheory] [ChartTheory] (h : Probe P x u) (g : Probe P x v)
    (hP : P.Valid k) (hx : x ∈ KESU.half) (hν : Phase.Label ν) {η}
    (s : Saw P.s.L P.p x (fun y => Phase.coeff (fun θ => u y θ * v y θ) ν) η) :
    Allow P x ν (dual P.s.L P.p x η) := by
  have l := (chart_lens hP.width hP.pos x).quiet.lifts
  by_cases hr : Rim P.s.L P.p x
  · have m : Set.MapsTo (edge P.s.L P.p x) (tile Vec) (patch P x) := by
      intro v hv
      have e : (edge P.s.L P.p x v).z = x.z := by
        rw [← cos_χ, χ_edge hP.width hP.pos hr hv, cos_χ]
      exact ⟨(show 0 ≤ x.z from hx).trans_eq e.symm, fun _ => e⟩
    have l' : LiftsOn (edge P.s.L P.p x) (tile Vec) :=
      l.comp ((LiftsOn.const 0).pair LiftsOn.id) (fun _ hz => ⟨.zero, hz⟩)
    have t := (saw_rim hr).mp s
    obtain ⟨α, β, a, b, hα, hβ, e₁, e₂, wa, wb⟩ :=
      wf_stain_mul (h.lifts_patch l' m) (g.lifts_patch l' m)
        (fun _ hz => h.per _ (m hz)) (fun _ hz => h.order _ (m hz)) hν t.2
    have e : η = ((0, a) : Patch) + (0, b) :=
      Prod.ext (t.1.trans (zero_add _).symm) e₂.symm
    rw [← e₁, e, dual_add]
    exact (h.test α hα _ ((saw_rim hr).mpr ⟨rfl, wa⟩)).add
      (g.test β hβ _ ((saw_rim hr).mpr ⟨rfl, wb⟩))
  · have m : Set.MapsTo (chart P.s.L P.p x) (tile Patch) (patch P x) :=
      fun _ hz => ⟨((adj_chart hP.width hP.pos hz).z_pos hP.width hP.pos hr hx).le,
        fun e => (hr e).elim⟩
    obtain ⟨α, β, a, b, hα, hβ, e₁, e₂, wa, wb⟩ :=
      wf_stain_mul (h.lifts_patch l m) (g.lifts_patch l m)
        (fun _ hz => h.per _ (m hz)) (fun _ hz => h.order _ (m hz)) hν
        ((saw_not_rim hr).mp s)
    rw [← e₁, ← e₂, dual_add]
    exact (h.test α hα _ ((saw_not_rim hr).mpr wa)).add
      (g.test β hβ _ ((saw_not_rim hr).mpr wb))

end Probe

section
variable [KmanTheory]

lemma Bulk.probe {u : TField K} (h : P.Bulk k u) {x}
    (hx : x ∈ KESU.half) (hc : ¬ Core P.s.L x) :
    Probe P x (fun y θ => (u θ (KESU.stereo y) : KC)) where
  lifts := h.regularZ.liftsOn.ofK.comp
    (LiftsOn.id.snd.pair (tightZ_kesu_stereo.lifts.comp LiftsOn.id.fst
      (fun _ hz => subset_kThick hz.1.1)))
    (fun _ hz => ⟨trivial, KESU.mapsTo_stereo hz.1.1⟩)
  per _ hy := (h.perT.phase _ (KESU.mapsTo_stereo hy.1)).comp (fun z => (z : KC))
  order _ hy := order_coe (h.order _ (KESU.mapsTo_stereo hy.1))
  test ν hν := (h.scalar.paint ν hν).allow x hx hc

@[expose] def foot (x : KESU) : KCyl := (x.1, KSph.toSph (KS3.xyz x.2))

lemma lifts_foot {x} (hx : KESU.z x = 0) : LiftsOn foot (patch P x) := by
  refine LiftsOn.id.fst.pair ((tightZ_toSph 2).lifts.comp
    (tightZ_xyz.lifts.comp LiftsOn.id.snd (fun _ _ => subset_kThick trivial)) ?_)
  intro y hy
  have hz : KS3.z y.2 = 0 := (hy.2 (rim_of_zero hx)).trans hx
  have e := KS3.sq_xyz_add_sq_z y.2
  rw [hz, krad_sq, sq, zero_mul, add_zero] at e
  exact subset_kThick (exactPrice_ksph_val (⟨_, e⟩ : KS2))

lemma Face.probe {u : WField K} (h : P.Face k u) {x} (hx : KESU.z x = 0) :
    Probe P x (fun y θ => (u θ (foot y) : KC)) where
  lifts := h.regularZ.liftsOn.ofK.comp
    (LiftsOn.id.snd.pair ((lifts_foot (P := P) hx).comp LiftsOn.id.fst (fun _ hz => hz.1)))
    (fun _ _ => trivial)
  per y _ := (h.perW.phase (foot y)).comp (fun z => (z : KC))
  order y _ := order_coe (h.order (foot y))
  test ν hν := h.scalar.brush ν hν x hx

end

/-! ## Special widths -/

namespace Bulk
variable [TorusTheory] [KmanTheory] [BasicPaletteTheory]
variable {f : TField A}

lemma spot (h : P.Bulk k f) (hP : P.Valid k) {x} (hx : x ∈ KESU.half) :
    Spot P k x (fun θ => f θ (KESU.stereo x)) := by
  have s := (closed h hP).spot _ (KESU.mapsTo_stereo hx)
  rwa [KESU.unstereo_stereo_thick (le_refl 0) (subset_kThick hx)] at s

variable [Theory] {x : KESU}

lemma constant (h : P.Bulk k f) (hP : P.Valid k) (hx : x ∈ KESU.half)
    (hc : Core P.s.L x) (θ) : f θ (KESU.stereo x) = f 0 (KESU.stereo x) :=
  (spot h hP hx).depends (fun _ hi => (hi.not_core hP hc).elim)

lemma core (h : P.Bulk k f) (hP : P.Valid k) (hx : x ∈ KESU.half)
    (hc : Core P.s.L x) (θ) :
    Hol (fun y => f θ (KESU.stereo y)) (P.coreDisc x) :=
  fun _ a m => (Spot.arc_iff (fun _ ht => spot h hP (m ht).1)).mpr
    (fun i ν hν => (h.paint i ν hν).core x hx hc a m) θ

lemma rim (h : P.Bulk k f) (hP : P.Valid k) (hx : x ∈ KESU.half)
    (hr : Rim P.s.L P.p x) (θ) :
    Hol (fun y => f θ (KESU.stereo y)) (P.rimDisc x) :=
  fun _ a m => (Spot.arc_iff (fun _ ht => spot h hP (m ht).1)).mpr
    (fun i ν hν => (h.paint i ν hν).rim x hx hr a m) θ

end Bulk

/-! ## Multiplication -/

section
variable [TorusTheory] [KmanTheory] [BasicPaletteTheory] [Rays.Theory]
variable [StainTheory] [ChartTheory]

lemma Bulk.mul {u v : TField K} (h : P.Bulk k u) (g : P.Bulk k v) (hP : P.Valid k) :
    P.Bulk k (fun θ x => u θ x * v θ x) := by
  have r := h.regularZ.mul g.regularZ
  refine Closed.of_regular
    ⟨hP, ⟨fun x hx => (h.perT.phase x hx).mul (g.perT.phase x hx), ?_⟩,
      fun _ => r.liftsOn,
      fun x hx => ((h.order x hx).mul (g.order x hx)).spectral, ?_⟩ r
  · intro θ t x hx j hj
    rw [h.perT.time θ t x hx j hj, g.perT.time θ t x hx j hj]
  intro _ ν hν
  change P.Paint ν (fun x => Phase.coeff (fun θ =>
    ((u θ (KESU.stereo x) * v θ (KESU.stereo x) : K) : KC)) ν)
  simp only [KC.ofK_mul]
  have l x (hx : x ∈ KESU.half) :=
    ((spot h hP hx).lifts ()).ofK.mul ((spot g hP hx).lifts ()).ofK
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx hc s
    by_contra e
    apply s
    refine (Phase.coeff_congr (g := fun _ =>
      (u 0 (KESU.stereo x) : KC) * v 0 (KESU.stereo x)) ?_ ν).trans
      ((Phase.coeff_const _ hν).trans (ite_eq_right e))
    intro θ _
    beta_reduce
    rw [constant h hP hx hc θ, constant g hP hx hc θ]
  · exact fun x hx hc _ a m =>
      Phase.arc_coeff (fun _ ht => l _ (m ht).1)
        (fun θ => (core h hP hx hc θ a m).ofK.mul (core g hP hx hc θ a m).ofK) ν
  · exact fun _ hx hc _ =>
      (probe h hx hc).mul (probe g hx hc) hP hx hν
  · exact fun x hx hr _ a m =>
      Phase.arc_coeff (fun _ ht => l _ (m ht).1)
        (fun θ => (rim h hP hx hr θ a m).ofK.mul (rim g hP hx hr θ a m).ofK) ν

lemma Face.mul {u v : WField K} (h : P.Face k u) (g : P.Face k v) (hP : P.Valid k) :
    P.Face k (fun θ x => u θ x * v θ x) := by
  have r := h.regularZ.mul g.regularZ
  refine Closed.of_regular
    ⟨hP, ⟨fun x => (h.perW.phase x).mul (g.perW.phase x), ?_⟩,
      fun _ => r.liftsOn,
      fun x => ((h.order x).mul (g.order x)).spectral, ?_⟩ r
  · intro θ t x j hj
    rw [h.perW.time θ t x j hj, g.perW.time θ t x j hj]
  intro _ ν hν
  change P.Brush ν (fun x => Phase.coeff (fun θ =>
    ((u θ x * v θ x : K) : KC)) ν)
  simp only [KC.ofK_mul]
  exact fun _ hx _ => (probe h hx).mul (probe g hx) hP (ge_of_eq hx) hν

end

/-! ## Phase translations -/

lemma arc_add {θ φ : K → Phase} (h : Arc θ) (g : Arc φ) :
    Arc (fun t => θ t + φ t) :=
  Phase.arc_iff.mpr (fun i => (Phase.arc_iff.mp h i).add (Phase.arc_iff.mp g i))

lemma regular_translate {X R : Type} [Reps X R] [Arcs X] [KClose X]
    {u : Phase → X → K} {s : Set X}
    (h : RegularZ k (Function.uncurry u) (Set.univ ×ˢ s)) (b : Phase) :
    RegularZ k (fun z => u (z.1 + b) z.2) (Set.univ ×ˢ s) where
  lifts := h.lifts.comp ((LiftsOn.id.fst.add (.const b)).pair LiftsOn.id.snd) (by
    rw [kThick_prod, kThick_univ]
    exact fun _ hz => ⟨trivial, hz.2⟩)
  hol z hz _ a m :=
    h.hol (z.1 + b, z.2) ⟨trivial, hz.2⟩ ((arc_add a.fst (.const b)).pair a.snd) (by
      rw [kBall_prod, kBall_eq_disc] at m ⊢
      intro t ht
      refine ⟨?_, (m ht).2⟩
      rw [mem_disc, add_sub_add_right_eq_sub]
      exact (m ht).1)

variable [TorusTheory]

lemma Bulk.shift [BasicPaletteTheory] {u : TField A}
    (h : P.Bulk k u) (hP : P.Valid k) (b : Phase) : P.Bulk k (fun θ => u (θ + b)) := by
  intro i
  have d := h i
  refine ⟨⟨fun x hx => (d.perT.phase x hx).translate b, fun _ => d.perT.time _⟩,
    ?_, fun x hx => (d.order x hx).translate b, fun ν hν => ?_⟩
  · exact regular_translate d.regular b
  · have c := (d.paint ν hν).const_mul (ν.wave b)
    refine c.congr_half hP fun x hx => ?_
    have hx' := KESU.mapsTo_stereo hx
    exact (Phase.coeff_translate
      (d.regular.liftsOn.comp (LiftsOn.id.pair (.const (KESU.stereo x)))
        (fun _ _ => ⟨trivial, hx'⟩)).ofK
      ((d.perT.phase _ hx').comp (fun z => (z : KC))) hν b).symm

lemma Bulk.const [BasicPaletteTheory] (hP : P.Valid k) (c : K) :
    P.Bulk k (fun _ _ => c) := by
  refine Plan.BulkScalar.toBulk ⟨⟨fun _ _ => .const _, fun _ _ _ _ _ _ => rfl⟩,
    .const _, fun _ _ => .const _ _, fun ν hν => ?_⟩
  simp only [Phase.coeff_const _ hν]
  split
  · subst ν; exact .const hP _
  · exact .zero

lemma Face.shift {u : WField A}
    (h : P.Face k u) (_hP : P.Valid k) (b : Phase) : P.Face k (fun θ => u (θ + b)) := by
  intro i
  have d := h i
  refine ⟨⟨fun x => (d.perW.phase x).translate b, fun _ => d.perW.time _⟩,
    ?_, fun x => (d.order x).translate b, fun ν hν => ?_⟩
  · have r := d.regular
    rw [← Set.univ_prod_univ] at r ⊢
    exact regular_translate r b
  · have c := (d.brush ν hν).const_mul (ν.wave b)
    apply (congrArg (P.Brush ν) _).mp c
    refine funext fun x => ?_
    exact (Phase.coeff_translate
      (d.regular.liftsOn.comp (LiftsOn.id.pair (.const x))
        (fun _ _ => trivial)).ofK
      ((d.perW.phase x).comp (fun z => (z : KC))) hν b).symm

lemma Face.const [BasicPaletteTheory] (hP : P.Valid k) (c : K) :
    P.Face k (fun _ _ => c) := by
  refine Plan.FaceScalar.toFace ⟨⟨fun _ => .const _, fun _ _ _ _ _ => rfl⟩,
    .const _, fun _ => .const _ _, fun ν hν => ?_⟩
  simp only [Phase.coeff_const _ hν]
  split
  · subst ν; exact .const hP _
  · exact .zero

/-! ## Providers -/

variable [KmanTheory] [BasicPaletteTheory] [Rays.Theory]
variable [StainTheory] [ChartTheory]

lemma spectrumBulk [GenericTheory] [ArcTheory] : Plan.Bulk.Spectrum where
  constK := Bulk.const
  mulK := Bulk.mul
  of_spectral hP p r s c := Bulk.Closed.of_regular
    ⟨hP, p, LiftsOn.coord_iff.mp r.liftsOn, s, c⟩ r
  of_closed hP p l s c := Bulk.Closed.closed_width
    ⟨hP, p, LiftsOn.coord_iff.mp l, s, c⟩
  depends h hP hx := ((Bulk.closed h hP).spot _ hx).depends
  frequency h hP hx := ((Bulk.closed h hP).spot _ hx).frequency
  shift := Bulk.shift
  core := Bulk.core
  rim := Bulk.rim
  arc_iff h hP hx := Spot.arc_iff
    (fun t ht => (Bulk.closed (h t ht) (hP t ht)).spot _ (hx t ht))
  arc_shift h hP hx a b := Spot.arc_shift
    (fun t ht => (Bulk.closed (h t ht) (hP t ht)).spot _ (hx t ht)) a b

lemma spectrumFace : Plan.Face.Spectrum where
  constK := Face.const
  mulK := Face.mul
  of_spectral hP p r s c := Face.Closed.of_regular
    ⟨hP, p, LiftsOn.coord_iff.mp r.liftsOn, s, c⟩ r
  of_closed hP p l s c := Face.Closed.closed_width
    ⟨hP, p, LiftsOn.coord_iff.mp l, s, c⟩
  depends h hP := ((Face.closed h hP).spot _).depends
  frequency h hP := ((Face.closed h hP).spot _).frequency
  shift := Face.shift
  arc_iff h hP := Spot.arc_iff
    (fun t ht => (Face.closed (h t ht) (hP t ht)).spot _)
  arc_shift h hP a b := Spot.arc_shift
    (fun t ht => (Face.closed (h t ht) (hP t ht)).spot _) a b

end

/-!
# Taylor operations on phase palettes

ADS qecho. This finishes the phase-palette algebra.

* Coefficients via finite interpolation and uniform closure.
* Directional phase differentiation is one such coefficient after normalizing
  the direction: short bandwidth permits phase shifts at price zero.
* The priced family algebra is stable under analytic scalar substitution.
-/

/-! ## Coefficients -/

variable [ArcTheory]

omit [ArcTheory] in
lemma arc_thick [KmanTheory] {u : K → TField A}
    (hP : P.Valid k) (h : ∀ t ∈ delta, P.Bulk k (u t))
    (a : ∀ θ x, x ∈ kTube → Arc (fun t => u t θ x)) (θ x) :
    x ∈ kThick (2*k) kTube → Arc (fun t => u t θ x) :=
  fun ⟨y, hy, hx⟩ => ((throughSet_tube (nonneg hP.lower)).through y hy).arc_of
    (fun t ht => Bulk.hol (h t ht) θ y hy)
    (fun z hz => a θ z hz.2) x hx

section
variable [Plan.Bulk.Foundation] [KmanTheory]

lemma Bulk.coeff {u : K → TField A}
    (hP : P.Valid k) (h : ∀ t ∈ delta, P.Bulk k (u t))
    (a : ∀ θ x, x ∈ kTube → Arc (fun t => u t θ x)) (n) :
    P.Bulk k (fun θ x => coeffZ (fun t => u t θ x) n) := by
  refine Plan.Bulk.limit hP fun p => ?_
  obtain ⟨m, z, c, hz, _, pe⟩ := arc_interp_coeffZ
    (f := fun (y : Phase × kThick (2*k) kTube) t => u t y.1 y.2)
    (fun y => arc_thick hP h a _ _ y.2.2)
    (fun t ht =>
      let ⟨w, hw⟩ := Plan.Bulk.exists_price (h t ht)
      ⟨w, fun y => (h t ht).price_thick hP hw _ _ y.2.2⟩)
    zero_lt_one p n
  refine ⟨_, Plan.Bulk.sum (s := Finset.univ) (fun j _ =>
    (h _ ((hz j).high zero_lt_one)).const_smul (c j)), fun θ x hx => ?_⟩
  rw [← neg_sub]
  exact (pe (θ, ⟨x, hx⟩)).neg

variable [Family.Bulk.Completion]

lemma FamBulk.coeff {u : K → X → TField A}
    (hF : F.Valid) (h : ∀ t ∈ delta, F.Bulk w (u t))
    (a : ∀ b ∈ F.dom, ∀ θ x, x ∈ kTube → Arc (fun t => u t b θ x)) (n) :
    F.Bulk w (fun b θ x => coeffZ (fun t => u t b θ x) n) := by
  refine Family.Bulk.limit hF fun p => ?_
  obtain ⟨m, z, c, hz, hc, pe⟩ := arc_interp_coeffZ
    (f := fun (y : F.dom × Phase × kThick (2*F.k) kTube) t => u t y.1 y.2.1 y.2.2)
    (fun y => arc_thick (hF.plan _ y.1.2) (fun t ht => (h t ht).bulk _ y.1.2)
      (a _ y.1.2) _ _ y.2.2.2)
    (fun t ht => ⟨w, fun y => (h t ht).price_thick hF _ y.1.2 _ _ y.2.2.2⟩)
    zero_lt_one (max p w) n
  have g := Family.Bulk.sum (s := Finset.univ) (fun j _ =>
    (h _ ((hz j).high zero_lt_one)).const_smul (hc j))
  refine ⟨_, g.reprice (fun b hb θ x hx => ?_), fun b hb θ x hx => ?_⟩
  · have e := pe (⟨b, hb⟩, θ, ⟨x, subset_kThick hx⟩)
    have q := (a b hb θ x hx).price_coeffZ (fun t ht => (h t ht).price b hb θ x hx) n
    simpa only [sub_sub_cancel] using q.sub (e.mono (le_max_right ..))
  · rw [← neg_sub]
    exact (pe (⟨b, hb⟩, θ, ⟨x, hx⟩)).neg.mono (le_max_left ..)

end

section
variable [Plan.Face.Foundation]

lemma Face.coeff {u : K → WField A}
    (hP : P.Valid k) (h : ∀ t ∈ delta, P.Face k (u t))
    (a : ∀ θ x, Arc (fun t => u t θ x)) (n) :
    P.Face k (fun θ x => coeffZ (fun t => u t θ x) n) := by
  refine Plan.Face.limit hP fun p => ?_
  obtain ⟨m, z, c, hz, _, pe⟩ := arc_interp_coeffZ
    (f := fun (y : Phase × KCyl) t => u t y.1 y.2)
    (fun y => a _ _)
    (fun t ht =>
      let ⟨w, hw⟩ := Plan.Face.exists_price (h t ht)
      ⟨w, fun _ => hw _ _⟩)
    zero_lt_one p n
  refine ⟨_, Plan.Face.sum (s := Finset.univ) (fun j _ =>
    (h _ ((hz j).high zero_lt_one)).const_smul (c j)), fun θ x => ?_⟩
  rw [← neg_sub]
  exact (pe (θ, x)).neg

variable [Family.Face.Completion]

lemma FamFace.coeff {u : K → X → WField A}
    (hF : F.Valid) (h : ∀ t ∈ delta, F.Face w (u t))
    (a : ∀ b ∈ F.dom, ∀ θ x, Arc (fun t => u t b θ x)) (n) :
    F.Face w (fun b θ x => coeffZ (fun t => u t b θ x) n) := by
  refine Family.Face.limit hF fun p => ?_
  obtain ⟨m, z, c, hz, hc, pe⟩ := arc_interp_coeffZ
    (f := fun (y : F.dom × Phase × KCyl) t => u t y.1 y.2.1 y.2.2)
    (fun y => a _ y.1.2 _ _)
    (fun t ht => ⟨w, fun y => (h t ht).price _ y.1.2 _ _⟩)
    zero_lt_one (max p w) n
  have g := Family.Face.sum (s := Finset.univ) (fun j _ =>
    (h _ ((hz j).high zero_lt_one)).const_smul (hc j))
  refine ⟨_, g.reprice (fun b hb θ x => ?_), fun b hb θ x => ?_⟩
  · have e := pe (⟨b, hb⟩, θ, x)
    have q := (a b hb θ x).price_coeffZ (fun t ht => (h t ht).price b hb θ x) n
    simpa only [sub_sub_cancel] using q.sub (e.mono (le_max_right ..))
  · rw [← neg_sub]
    exact (pe (⟨b, hb⟩, θ, x)).neg.mono (le_max_left ..)

end

/-! ## Phase motion and differentiation -/

omit [ArcTheory] in
lemma arc_smul {z : K → K} {b : K → Phase} (h : Arc z) (g : Arc b) :
    Arc (fun t => z t • b t) :=
  Phase.arc_iff.mpr fun i => h.smul (Phase.arc_iff.mp g i)

omit [ArcTheory] in
lemma price_step {b : Phase} (h : Price 0 b) (θ : Phase) {t} (ht : t ∈ delta) :
    Price 0 ((θ + t • b) - (θ + (0 : K) • b)) := by
  rw [zero_smul, add_zero, add_sub_cancel_left]
  simpa only [zero_add] using (mem_delta.mp ht).price.smul h

omit [ArcTheory] in
lemma item_smul {b : X → Phase} (h : F.Item v b) {c : K} (hc : Price w c) :
    F.Item (w + v) (fun a => c • b a) :=
  ⟨fun a ha => hc.smul (h.price a ha), (LiftsOn.const c).smul h.lifts,
    fun hp => arc_smul (.const c) (h.arc hp)⟩

lemma d_coeff {f : Phase → A} {b c θ : Phase} {z : K} (e : z • c = b)
    (h : Arc (fun t : K => f (θ + t • c))) :
    z • coeffZ (fun t : K => f (θ + t • c)) 1 = difZ f θ b := by
  rw [coeffZ_one, difZ_line, ← e]
  exact ((hasDifZ_of_arc h).dir_smul z).difZ.symm

section
variable [Plan.Bulk.Spectrum]

omit [ArcTheory] in
lemma Bulk.arc_phase {u : TField A} (h : P.Bulk k u) (hP : P.Valid k)
    {b : Phase} (hb : Price 0 b) (θ x) (hx : x ∈ kTube) :
    Arc (fun t : K => u (θ + t • b) x) :=
  Plan.Bulk.arc_shift (x := fun _ => x) (fun _ _ => h) (fun _ _ => hP) (fun _ _ => hx)
    (fun _ => .const _) (arc_add (.const θ) (arc_smul Arc.id (.const b)))
    (fun _ ht => price_step hb θ ht)

variable [Box.StepTheory]

namespace FamBulk
omit [ArcTheory]

lemma shift_of {u : X → TField A} (h : F.Bulk w u) (hF : F.Valid)
    {b : X → Phase} (l : LiftsOn b F.dom)
    (a : ∀ {α f}, F.paths α f → Arc (fun t => b (α t)))
    (p : ∀ {α f}, F.paths α f → ∀ t ∈ delta, Price 0 (b (α t) - b (α 0))) :
    F.Bulk w (fun y θ => u y (θ + b y)) := by
  intro i
  have d := h.coord i
  refine ⟨fun y hy => ((d.bulk y hy).shift (hF.plan y hy) _).scalar, fun y hy _ => d.price y hy _,
    LiftsOn.comp d.joint (LiftsOn.id.fst.pair ((LiftsOn.id.snd.fst.add
      (l.comp LiftsOn.id.fst (fun _ hz => hz.1))).pair LiftsOn.id.snd.snd)) (fun _ hz => hz), ?_⟩
  intro α f hp θ x hx
  exact Plan.Bulk.arc_shift (fun _ ht => d.bulk _ (hF.mapsTo hp ht))
    (fun _ ht => hF.plan _ (hF.mapsTo hp ht)) (fun _ ht => turn hF hp ht hx)
    (fun φ => d.arc hp φ x hx) (arc_add (.const θ) (a hp))
    (fun _ ht => by rw [add_sub_add_left_eq_sub]; exact p hp _ ht)

lemma shift {u : X → TField A} {b : X → Phase} (h : F.Bulk w u) (hb : F.Item 0 b)
    (hF : F.Valid) : F.Bulk w (fun y θ => u y (θ + b y)) :=
  shift_of h hF hb.lifts hb.arc (fun hp _ ht =>
    (hb.price _ (hF.mapsTo hp ht)).sub (hb.price _ (hF.mapsTo hp zero_mem_delta)))

lemma shift_const {u : X → TField A} (h : F.Bulk w u) (hF : F.Valid) (b : Phase) :
    F.Bulk w (fun y θ => u y (θ + b)) :=
  shift_of h hF (.const b) (fun _ => .const b) (fun _ _ _ => by rw [sub_self]; exact .zero)

end FamBulk

variable [Plan.Bulk.Foundation] [Family.Bulk.Completion] [KmanTheory]

lemma FamBulk.d_phase {u : X → TField A} {b : X → Phase}
    (h : F.Bulk w u) (hb : F.Item v b) (hF : F.Valid) :
    F.Bulk (w+v) (fun a => dPhase (b a) (u a)) := by
  let c := fun a => mon (-v) • b a
  have hc : F.Item 0 c := by
    simpa only [neg_add_cancel] using item_smul hb (Price.mon (-v))
  let U := fun (t : K) a θ => u a (θ + t • c a)
  have g t (ht : t ∈ delta) : F.Bulk w (U t) :=
    shift h (by simpa only [zero_add] using item_smul hc (mem_delta.mp ht).price) hF
  have a y (hy : y ∈ F.dom) := Bulk.arc_phase (h.bulk y hy) (hF.plan y hy) (hc.price y hy)
  rw [add_comm]
  refine ((coeff hF g a 1).const_smul (Price.mon v)).congr hF ?_
  intro y hy θ x hx
  refine d_coeff (c := c y) (f := fun φ => u y φ x) ?_ ?_
  · rw [show c y = mon (-v) • b y from rfl, smul_smul, ← mon_add, add_neg_cancel,
      mon_zero, one_smul]
  · exact arc_thick (hF.plan y hy) (fun t ht => (g t ht).bulk y hy) (a y hy) θ x hx

lemma Bulk.d_phase [TorusTheory] {u : TField A} (h : P.Bulk k u) (hP : P.Valid k) (b) :
    P.Bulk k (dPhase b u) := by
  obtain ⟨_, hw⟩ := Plan.Bulk.exists_price h
  obtain ⟨_, hb⟩ := PriceFinite.exists_price b
  exact (Family.bulk_singleton.mp (FamBulk.d_phase
    (Family.bulk_singleton.mpr ⟨h, hw⟩) (Family.item_singleton.mpr hb)
    (Family.valid_singleton.mpr hP))).1

end

section
variable [Plan.Face.Spectrum]

omit [ArcTheory] in
lemma Face.arc_phase {u : WField A} (h : P.Face k u) (hP : P.Valid k)
    {b : Phase} (hb : Price 0 b) (θ x) :
    Arc (fun t : K => u (θ + t • b) x) :=
  Plan.Face.arc_shift (x := fun _ => x) (fun _ _ => h) (fun _ _ => hP)
    (fun _ => .const _) (arc_add (.const θ) (arc_smul Arc.id (.const b)))
    (fun _ ht => price_step hb θ ht)

namespace FamFace
omit [ArcTheory]

lemma shift_of {u : X → WField A} (h : F.Face w u) (hF : F.Valid)
    {b : X → Phase} (l : LiftsOn b F.dom)
    (a : ∀ {α f}, F.paths α f → Arc (fun t => b (α t)))
    (p : ∀ {α f}, F.paths α f → ∀ t ∈ delta, Price 0 (b (α t) - b (α 0))) :
    F.Face w (fun y θ => u y (θ + b y)) := by
  intro i
  have d := h.coord i
  refine ⟨fun y hy => ((d.face y hy).shift (hF.plan y hy) _).scalar, fun y hy _ => d.price y hy _,
    LiftsOn.comp d.joint (LiftsOn.id.fst.pair ((LiftsOn.id.snd.fst.add
      (l.comp LiftsOn.id.fst (fun _ hz => hz.1))).pair LiftsOn.id.snd.snd)) (fun _ hz => hz), ?_⟩
  intro α f hp θ x
  exact Plan.Face.arc_shift (fun _ ht => d.face _ (hF.mapsTo hp ht))
    (fun _ ht => hF.plan _ (hF.mapsTo hp ht))
    (fun φ => d.arc hp φ x) (arc_add (.const θ) (a hp))
    (fun _ ht => by rw [add_sub_add_left_eq_sub]; exact p hp _ ht)

lemma shift {u : X → WField A} {b : X → Phase} (h : F.Face w u) (hb : F.Item 0 b)
    (hF : F.Valid) : F.Face w (fun y θ => u y (θ + b y)) :=
  shift_of h hF hb.lifts hb.arc (fun hp _ ht =>
    (hb.price _ (hF.mapsTo hp ht)).sub (hb.price _ (hF.mapsTo hp zero_mem_delta)))

lemma shift_const {u : X → WField A} (h : F.Face w u) (hF : F.Valid) (b : Phase) :
    F.Face w (fun y θ => u y (θ + b)) :=
  shift_of h hF (.const b) (fun _ => .const b) (fun _ _ _ => by rw [sub_self]; exact .zero)

end FamFace

variable [Plan.Face.Foundation] [Family.Face.Completion]

lemma FamFace.d_phase {u : X → WField A} {b : X → Phase}
    (h : F.Face w u) (hb : F.Item v b) (hF : F.Valid) :
    F.Face (w+v) (fun a => dPhase (b a) (u a)) := by
  let c := fun a => mon (-v) • b a
  have hc : F.Item 0 c := by
    simpa only [neg_add_cancel] using item_smul hb (Price.mon (-v))
  let U := fun (t : K) a θ => u a (θ + t • c a)
  have g t (ht : t ∈ delta) : F.Face w (U t) :=
    shift h (by simpa only [zero_add] using item_smul hc (mem_delta.mp ht).price) hF
  have a y (hy : y ∈ F.dom) := Face.arc_phase (h.face y hy) (hF.plan y hy) (hc.price y hy)
  rw [add_comm]
  refine ((coeff hF g a 1).const_smul (Price.mon v)).congr hF ?_
  intro y hy θ x
  refine d_coeff (c := c y) (f := fun φ => u y φ x) ?_ (a y hy θ x)
  · rw [show c y = mon (-v) • b y from rfl, smul_smul, ← mon_add, add_neg_cancel,
      mon_zero, one_smul]

lemma Face.d_phase [TorusTheory] {u : WField A} (h : P.Face k u) (hP : P.Valid k) (b) :
    P.Face k (dPhase b u) := by
  obtain ⟨_, hw⟩ := Plan.Face.exists_price h
  obtain ⟨_, hb⟩ := PriceFinite.exists_price b
  exact (Family.face_singleton.mp (FamFace.d_phase
    (Family.face_singleton.mpr ⟨h, hw⟩) (Family.item_singleton.mpr hb)
    (Family.valid_singleton.mpr hP))).1

end

/-! ## Analytic scalar functions -/

omit [Loom] in
lemma inverse_arc :
    Arc (fun t : K => (1+t)⁻¹) ∧ ∀ t ∈ delta, Price 0 ((1+t)⁻¹) := by
  have l : Low 0 ((1 : K) + 0) := by rw [add_zero]; exact ExactPrice.one.low
  refine ⟨((Arc.const _).add Arc.id).inv
    (fun _ ht => Price.one.add (mem_delta.mp ht).price) l, fun t ht => ?_⟩
  have g : Low 0 (1+t) := by
    intro h
    apply l
    simpa only [add_zero, add_sub_cancel_right] using h.sub (mem_delta.mp ht)
  simpa only [neg_zero] using g.inv

omit [Loom] [ArcTheory] in
lemma sqrt_arc [ElemTheory] :
    Arc (fun t : K => K.sqrt (1+t)) ∧ ∀ t ∈ delta, Price 0 (K.sqrt (1+t)) := by
  refine ⟨hol_sqrt ExactPrice.one.low ((Arc.const _).add Arc.id) ?_, fun t ht => ?_⟩
  · intro t ht
    rw [mem_disc, add_sub_cancel_left]
    exact ht
  · simpa only [zero_div] using (Price.one.add (mem_delta.mp ht).price).sqrt

section
variable [Plan.Bulk.Foundation] [Plan.Bulk.Spectrum] [Family.Bulk.Completion]

lemma FamBulk.analytic {u : X → TField K} (h : F.Bulk w u) (hF : F.Valid) (hw : 0 < w)
    {f : K → K} (a : Arc f) (hp : ∀ t ∈ delta, Price 0 (f t)) :
    F.Bulk w (fun b θ x => f (u b θ x) - f 0) := by
  have pow (n : ℕ) : F.Bulk w (fun b θ x => u b θ x ^ (n+1)) := by
    induction n with
    | zero => simpa only [zero_add, pow_one] using h
    | succ n ih =>
      simp only [pow_succ _ (n+1)]
      exact (ih.mulK h hF).mono (le_add_of_nonneg_right hw.le)
  refine Family.Bulk.limit hF fun p => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (p / w)
  have le : p ≤ 0 + (↑(n+1 : ℕ) : ℝ) * w := by
    rw [zero_add]
    exact (div_le_iff₀ hw).mp
      (hn.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))
  rw [← add_zero w]
  refine ⟨_, Family.Bulk.sum (s := Finset.range n) (fun i _ =>
    (pow i).smul_const (a.price_coeffZ hp (i+1))), ?_⟩
  intro b hb θ x hx
  have e := a.price_sub_sum_range hp hw (h.price_thick hF b hb θ x hx) (n+1)
  rw [Finset.sum_range_succ', pow_zero, one_smul, coeffZ_zero,
      add_comm _ (f 0), ← sub_sub] at e
  rw [← neg_sub]
  exact (e.mono le).neg

end

section
variable [Plan.Face.Foundation] [Plan.Face.Spectrum] [Family.Face.Completion]

lemma FamFace.analytic {u : X → WField K} (h : F.Face w u) (hF : F.Valid) (hw : 0 < w)
    {f : K → K} (a : Arc f) (hp : ∀ t ∈ delta, Price 0 (f t)) :
    F.Face w (fun b θ x => f (u b θ x) - f 0) := by
  have pow (n : ℕ) : F.Face w (fun b θ x => u b θ x ^ (n+1)) := by
    induction n with
    | zero => simpa only [zero_add, pow_one] using h
    | succ n ih =>
      simp only [pow_succ _ (n+1)]
      exact (ih.mulK h hF).mono (le_add_of_nonneg_right hw.le)
  refine Family.Face.limit hF fun p => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (p / w)
  have le : p ≤ 0 + (↑(n+1 : ℕ) : ℝ) * w := by
    rw [zero_add]
    exact (div_le_iff₀ hw).mp
      (hn.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))
  rw [← add_zero w]
  refine ⟨_, Family.Face.sum (s := Finset.range n) (fun i _ =>
    (pow i).smul_const (a.price_coeffZ hp (i+1))), ?_⟩
  intro b hb θ x
  have e := a.price_sub_sum_range hp hw (h.price b hb θ x) (n+1)
  rw [Finset.sum_range_succ', pow_zero, one_smul, coeffZ_zero,
      add_comm _ (f 0), ← sub_sub] at e
  rw [← neg_sub]
  exact (e.mono le).neg

end

/-! ## Providers -/

variable [GenericTheory] [IntegrationTheory] [KmanTheory] [ElemTheory]
variable [BasicPaletteTheory] [Rays.Theory] [Box.ChartTheory] [Box.StainTheory]
variable [TorusTheory] [Box.StepTheory]

theorem paletteTheory : PhasePaletteTheory := by
  let := foundationBulk
  let := foundationFace
  let := completionBulk
  let := completionFace
  let := spectrumBulk
  let := spectrumFace
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ⟨Bulk.coeff, Bulk.d_phase⟩, ⟨Face.coeff, Face.d_phase⟩⟩
  · refine ⟨FamBulk.shift, FamBulk.shift_const, FamBulk.coeff, FamBulk.d_phase,
      fun h hF w => ?_, fun h hF w => ?_⟩
    · simpa only [add_zero, inv_one] using FamBulk.analytic h hF w inverse_arc.1 inverse_arc.2
    · simpa only [add_zero, K.sqrt_one] using FamBulk.analytic h hF w sqrt_arc.1 sqrt_arc.2
  · refine ⟨FamFace.shift, FamFace.shift_const, FamFace.coeff, FamFace.d_phase,
      fun h hF w => ?_, fun h hF w => ?_⟩
    · simpa only [add_zero, inv_one] using FamFace.analytic h hF w inverse_arc.1 inverse_arc.2
    · simpa only [add_zero, K.sqrt_one] using FamFace.analytic h hF w sqrt_arc.1 sqrt_arc.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Pigment.paletteTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Pigment
