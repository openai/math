module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Comparisons
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Rosen

/-!
# Chords and scaling for the one-packet analysis of ADS bchirp

On a slab the hinge between endpoints gives a longitudinal
primitive operator `take`. We give algebraic, differential
and pricing tools for it and the induced averaging operator.

We apply this to the exact fixed point in null channels. This gives
the playback result (assuming the later `BuilderTheory`).

We set up a scaling method for the cheapness bootstrap of
`BuilderTheory`, and obtain bounds (again assuming `BuilderTheory`)
including vanishing.

Finally we use approximate TT transport to read the null steps;
see the second half of the file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc
open scoped Matrix

open SW.Rosen (Vec2)

variable [Zoom]

section Chords

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {z : K4} {T : Tariff}

namespace Slab

variable (d : Slab)

theorem here_mem (z : K4) : z 3 ∈ d.chord z :=
  .inl Set.right_mem_uIcc

theorem left_mem (z : K4) : d.left z ∈ d.chord z :=
  .inl Set.left_mem_uIcc

theorem right_mem (z : K4) : d.right z ∈ d.chord z :=
  .inr Set.left_mem_uIcc

theorem uIcc_subset (z : K4) : Set.uIcc (d.left z) (d.right z) ⊆ d.chord z := by
  unfold chord
  rw [Set.uIcc_comm (d.right z)]
  exact Set.uIcc_subset_uIcc_union_uIcc

/-! ## Algebra -/

theorem take_congr {f g : K4 → A} (e : ∀ s ∈ d.chord z, f (put z s) = g (put z s)) :
    d.take f z = d.take g z := by
  unfold take
  refine congrArg₂ _ (integralZ_congr' ?_) (integralZ_congr' ?_) <;> rw [boxZ_set_k] <;> intro s h
  · rw [e s (.inl h)]
  · rw [e s (.inr h)]

theorem average_congr {f g : K4 → A} (e : ∀ s ∈ d.chord z, f (put z s) = g (put z s)) :
    d.average f z = d.average g z := by
  unfold average
  dsimp only
  rw [e _ (d.left_mem z), e _ (d.right_mem z)]
  refine congrArg₂ _ rfl (integralZ_congr' ?_)
  rw [boxZ_set_k]
  intro s h
  rw [e s (d.uIcc_subset z h)]

variable (z)

theorem take_zero : d.take (fun _ => (0 : A)) z = 0 := by
  simp [take]

theorem take_add (f g : K4 → A) :
    d.take (fun x => f x + g x) z = d.take f z + d.take g z := by
  simp only [take, smul_add, integralZ_add]
  rw [add_add_add_comm]

theorem take_sub (f g : K4 → A) :
    d.take (fun x => f x - g x) z = d.take f z - d.take g z := by
  simp only [take, smul_sub, integralZ_sub]
  rw [sub_add_sub_comm]

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem map_take (f : K4 → A) (e : A →ₗ[K] B) :
    e (d.take f z) = d.take (fun x => e (f x)) z := by
  simp only [take, map_add, map_integralZ, map_smul]

theorem map_average (f : K4 → A) (e : A →ₗ[K] B) :
    e (d.average f z) = d.average (fun x => e (f x)) z := by
  simp only [average, map_add, map_integralZ, map_smul]
end

section
variable {R : Type} [Monoid R] [DistribMulAction R A] [SMulCommClass K R A]

theorem take_smul (f : K4 → A) (a : R) :
    d.take (fun x => a • f x) z = a • d.take f z :=
  (d.map_take z f (a • (LinearMap.id : A →ₗ[K] A))).symm

theorem average_smul (f : K4 → A) (a : R) :
    d.average (fun x => a • f x) z = a • d.average f z :=
  (d.map_average z f (a • (LinearMap.id : A →ₗ[K] A))).symm
end

variable {z d}

namespace Good

variable {f : K4 → A}

theorem average_put (h : d.Good T) (hz : z ∈ d.D) {s : K} (hs : put z s ∈ d.D) :
    d.average f (put z s) = d.average f z := by
  simp only [average, h.left hz hs, h.right hz hs, put_put]

omit [Arcs A] [Cart A] in
theorem hasDifZ_put' {a : A} (hf : HasDifZ (fun s => f (put z s)) (z 3) 1 a) :
    HasDifZ f z (Pi.single 3 1) a :=
  hf.congr_line (Filter.Eventually.of_forall (fun _ => by
    rw [put_eq, smul_eq_mul, mul_one, add_sub_cancel_left]))

theorem hasDifZ_average (h : d.Good T) (hz : z ∈ d.D) :
    HasDifZ (d.average f) z (Pi.single 3 1) 0 := by
  apply hasDifZ_put'
  exact (HasDifZ.const (d.average f z)).congr <|
    ⟨T.g, fun _ hs => (h.average_put hz (h.stable.put_maps hz hs)).symm⟩

variable [IntegrationTheory]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem take_eq (h : d.Good T) (hz : z ∈ d.D) (hf : LiftsOn f d.D) :
    d.take f z =
      (∫ᶻ s in d.left z..d.right z, d.hinge (put z s) • f (put z s)) +
      ∫ᶻ s in d.right z..(z 3), f (put z s) := by
  rw [take, ← boxZ_add_k (b := d.right z)]
  · simp only [sub_smul, one_smul, integralZ_sub]
    abel
  exact (h.hinge.lifts.smul hf).comp (lifts_put z)
    ((h.maps hz).mono_left (Set.union_subset (d.uIcc_subset z) (Set.subset_union_right)))

omit [IntegrationTheory] in
private theorem right_subset (h : d.Good T) (hz : z ∈ d.D) :
    Set.uIcc (d.right z) (z 3) ⊆ put z ⁻¹' d.D :=
  fun _ hx => h.maps hz (.inr hx)

omit [IntegrationTheory] in
private theorem put_subset (h : d.Good T) (hz : z ∈ d.D) {s : K} (hs : put z s ∈ d.D) :
    Set.uIcc (z 3) s ⊆ put z ⁻¹' d.D := by
  refine Set.uIcc_subset_uIcc_union_uIcc (b := d.right z) |>.trans (Set.union_subset ?_ ?_)
  · rw [Set.uIcc_comm]; exact h.right_subset hz
  have e : put (put z s) = put z := funext (put_put z s)
  simpa only [h.right hz hs, put_here, e] using h.right_subset hs

theorem take_put (h : d.Good T) (hz : z ∈ d.D) {s : K} (hs : put z s ∈ d.D)
    (hf : LiftsOn f d.D) :
    d.take f (put z s) = d.take f z + ∫ᶻ t in (z 3)..s, f (put z t) := by
  simp only [h.take_eq hs hf, h.take_eq hz hf, h.left hz hs, h.right hz hs, put_here, put_put]
  rw [add_assoc, boxZ_add_k]
  exact hf.comp (lifts_put z) (Set.union_subset (h.right_subset hz) (h.put_subset hz hs))

theorem hasDifZ_take (h : d.Good T) (hz : z ∈ d.D) (hf : LiftsOn f d.D) :
    HasDifZ (d.take f) z (Pi.single 3 1) (f z) := by
  apply hasDifZ_put'
  have hm := h.stable.put_maps hz
  have g := hasDifZ_primitive (a := z 3) (b := z 3) (hf.comp (lifts_put z) hm)
    (by rw [Set.uIcc_self]; exact Set.singleton_subset_iff.mpr mem_disc_self) (NearZ.disc ..)
  simpa only [put_self, zero_add] using
    ((HasDifZ.const (d.take f z)).add g).congr (g := fun s => d.take f (put z s))
      ⟨T.g, fun _ hs => (h.take_put hz (hm hs) hf).symm⟩

theorem long_take (h : d.Good T) (hz : z ∈ d.D) (hf : LiftsOn f d.D)
    {p : ℝ} (hp : T.g ≤ p) (hl : Long p z f) : Long p z (d.take f) := by
  have hm := (h.stable.put_maps hz).mono_left (disc_anti hp)
  unfold Long
  refine Hol.congr ?_ (fun _ hs => (h.take_put hz (hm hs) hf).symm)
  refine (Hol.const _).add ?_
  intro g hg mg
  refine arc_boxZ (.const _) hg ?_ ?_
  · intro t ht
    rw [boxZ_set_k]
    exact hf.comp (lifts_put z) (h.put_subset hz (hm (mg ht)))
  intro x hx
  rw [unitZ_set_k] at hx
  change Arc (fun t => f (put z (z 3 + (g t - z 3) * x)))
  refine hl (.add (.const _) (.mul (hg.sub (.const _)) (.const _))) ?_
  intro t ht
  rw [mem_disc, add_sub_cancel_left]
  simpa only [add_zero] using (mem_disc.mp (mg ht)).mul_price (Price.one.of_le hx.1 hx.2)

section FTC

variable [ArcTheory]

omit [IntegrationTheory] in
theorem slope_eq (h : d.Good T) (hz : z ∈ d.D) :
    d.slope z = Cal.D 3 d.hinge z := by
  have hz' : put z (z 3) ∈ d.D := by simpa
  simpa only [put_self, slope] using (hasDifZ_long (h.hinge.width.atZ hz')).difZ

theorem take_D (h : d.Good T) (hz : z ∈ d.D) {p q : ℝ} (hp : T.g ≤ p)
    (hf : Quality d.D T.R p q f) :
    d.take (Cal.D 3 f) z = f z - d.average f z := by
  have dfl := (hf.diff (h.stable.mono le_rfl hp) 3).lifts
  have m := h.right_subset hz
  have tail := integralZ_eq_sub (hf.lifts.comp (lifts_put z) m)
    (dfl.comp (lifts_put z) m) (fun _ hs => hasDifZ_long
      (hf.width.atZ (m (Set.Ioo_subset_Icc_self hs))))
  have map := (h.maps hz).mono_left (d.uIcc_subset z)
  have sl : LiftsOn d.slope d.D := (h.hinge.diff h.stable 3).lifts.congr
    (fun _ hx => (h.slope_eq hx).symm)
  have g := h.hinge.lifts
  have edge := integralZ_eq_sub ((g.smul hf.lifts).comp (lifts_put z) map)
    (((sl.smul hf.lifts).add (g.smul dfl)).comp (lifts_put z) map) (fun s hs => by
      have hx := map (Set.Ioo_subset_Icc_self hs)
      rw [h.slope_eq hx]
      exact (hasDifZ_long (h.hinge.width.atZ hx)).smul (hasDifZ_long (hf.width.atZ hx)))
  rw [integralZ_add] at edge
  rw [h.take_eq hz dfl, tail]
  rw [← sub_eq_iff_eq_add'.mpr edge.symm]
  simp only [put_self, average, sub_smul, one_smul]
  abel

end FTC

/-! ## Paying for the primitive -/

variable [GenericTheory] {p : ℝ}

theorem price_take (h : d.Good T) (t : T.Good) (hz : z ∈ d.D)
    (hf : LiftsOn f d.D) (hp : ∀ s ∈ d.chord z, Price p (f (put z s))) :
    Price (p - 2 * T.g) (d.take f z) := by
  have m := h.maps hz
  have pay (a : K) (ha : Set.uIcc a (z 3) ⊆ d.chord z) (pa : Price (-T.g) (z 3 - a))
      (r : K4 → K) (rl : LiftsOn r d.D) (rp : ∀ x ∈ d.D, Price (-T.g) (r x)) :
      Price (p - 2 * T.g) (∫ᶻ s in a..(z 3), r (put z s) • f (put z s)) := by
    rw [show p - 2*T.g = -T.g + (-T.g + p) by ring]
    apply price_integralZ_finite (by rwa [boxZ_mass_k]) <;> rw [boxZ_set_k]
    · exact (rl.smul hf).comp (lifts_put z) (m.mono_left ha)
    · exact fun s hs => (rp _ (m (ha hs))).smul (hp s (ha hs))
  exact (pay _ Set.subset_union_left (h.left_price hz)
    _ h.hinge.lifts (fun _ hx => h.hinge.price hx)).add
    (pay _ Set.subset_union_right (h.right_price hz)
      _ ((LiftsOn.const _).sub h.hinge.lifts) (fun _ hx =>
        (Price.one.mono (by sfee t)).sub (h.hinge.price hx)))

theorem cyan_take {ι : Type} [Fintype ι] {s : Swatch ι}
    (h : d.Good T) (t : T.Good) (hz : z ∈ d.D) {g : ι → K4 → A}
    (hg : ∀ i, LiftsOn (g i) d.D)
    (hp : ∀ x ∈ d.chord z, Cyan s p (fun i => g i (put z x))) :
    Cyan s (p - 2 * T.g) (fun i => d.take (g i) z) := by
  let L : (K4 → A) →ₗ[K] A :=
    { toFun := fun f => d.take f z
      map_add' := d.take_add z
      map_smul' := fun a f => d.take_smul z f a }
  intro j
  change Price _ (∑ i, s.row j i • L (g i))
  simp only [← map_smul L, ← map_sum L, sub_add_eq_add_sub]
  refine h.price_take t hz ?_ ?_
  · simp_rw [show (∑ i, s.row j i • g i) = fun x => ∑ i, s.row j i • g i x by ext; simp]
    exact LiftsOn.sum (fun i _ => (LiftsOn.const _).smul (hg i))
  intro x hx
  rw [Finset.sum_apply]
  exact hp x hx j

end Good

end Slab

end Chords

variable {c : Scene} {z : K4}

/-! ## Tokens

On a plateau, equality of input and token gives the exact driving equation.
-/

namespace Scene.Good

variable {v : Vec2 KC} {w : KC} {y f : MF} {a : K4 → SW.Lane KC}

theorem lifts_drive (h : c.Good) (v : Vec2 KC) (w : KC) (hf : LiftsOn f c.D) :
    LiftsOn (c.drive v w f) c.D := by
  have r := h.room_lifts LiftsOn.id (Set.mapsTo_id c.D)
  exact (LiftsOn.const _).smul (r.omega (p := 0) (LiftsOn.const _) (LiftsOn.const _) hf)

variable [IntegrationTheory]

theorem hasDifZ_token (h : c.Good) (hz : z ∈ c.D) (hf : LiftsOn f c.D) :
    HasDifZ (c.token v w y f) z (Pi.single 3 1) (c.drive v w f z) := by
  rw [← zero_add (c.drive v w f z)]
  exact (h.slab.hasDifZ_average hz).add (h.slab.hasDifZ_take hz (h.lifts_drive _ _ hf))

theorem drive_eq (h : c.Good)
    (e : ∀ ⦃x⦄, x ∈ c.D → c.SoloNull v w y f x (a x))
    (hz : z ∈ c.D) (hf : LiftsOn f c.D) (t : NearZ z {x | c.taper x = 1}) :
    HasDifZ a z (Pi.single 3 1) (c.drive v w f z) :=
  (h.hasDifZ_token hz hf).congr <|
    (t.inter (h.wide.near hz)).mono (fun _ hx => ((e hx.2).token hx.1).symm)

end Scene.Good

variable {σ : Type} [Fintype σ] {b : Band σ} {l : Line σ}

namespace Line.Good

omit [Fintype σ] in
theorem lifts_theta_prod {A B : Type} [Reps A B] {f : σ → A → KC} {D : Set A}
    (h : ∀ i, LiftsOn (f i) D) (I : Finset σ) :
    LiftsOn (fun x => ∏ i ∈ I, f i x) D := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i I hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem gold_pay (h : l.Good c b) :
    Quality c.D c.R c.p 0 l.payment where
  width := h.pitch.payment
  lifts := lifts_theta_prod h.pitch.lifts _
  price _ hz := (h.payment hz).price

variable [BuilderTheory] [RecipeTheory] [SW.Theory] [FineTheory] [IntegrationTheory]

theorem playback (h : l.Good c b) : l.Playback c b where
  virtual _ _ hv hz := (h.virt hv hz).slice
  single i _ hz := (h.single_null hz i).slice
  opp s i _ hz := (h.opp_null s hz i).slice
  drive i _ hz t :=
    h.scene.drive_eq (fun _ hx => h.single_null hx i) hz
      (h.receipt.f (h.band.singleton i).ne_univ).lifts t

theorem opp_drive (h : l.Good c b) (s : Fintype.card σ = 24) (i : σ)
    (hz : z ∈ c.D) (t : NearZ z {x | c.taper x = 1}) :
    c.drive (b.v i) (-l.tune i) (l.fOpp c i) z = 0 :=
  (h.scene.drive_eq (a := fun _ => 0) (fun _ hx => h.opp_null s hx i) hz
    (h.gold_pay.lifts.smul (h.receipt.f (h.band.proper_rest i).ne_univ).lifts)
    t).difZ.symm.trans (HasDifZ.const 0).difZ

end Line.Good

/-! ## Scaling waves

We may scale the seeds arbitrarily (individually or together) as
long as their input price bound is preserved. The solution step
is homogeneous and scales in the same way.
-/

namespace Scene

theorem virtualStep_scale (p v : SW.Vec KC) (iq : KC) (y f : KM) (a : KC) :
    c.virtualStep z p v iq (a • y) (a • f) = a • c.virtualStep z p v iq y f := by
  rw [virtualStep, virtualStep, (SW.lin_cut ..).map_smul, (SW.lin_virtual ..).map_smul,
    smul_comm (c.ν z)⁻¹ a, ← smul_sub, smul_comm]

theorem Good.nullStep_scale (h : c.Good) (hz : z ∈ c.D)
    (v : Vec2 KC) (w a : KC) (d : SW.Lane KC) (y : MF) {f g : MF}
    (e : ∀ x ∈ c.D, g x = a • f x) :
    c.nullStep v w (fun x => a • y x) g z (a • d) = a • c.nullStep v w y f z d := by
  have drive : c.take (c.drive v w g) z = a • c.take (c.drive v w f) z := by
    rw [← Slab.take_smul]
    refine c.toSlab.take_congr (fun s hs => ?_)
    rw [Scene.drive, Scene.drive, e _ (h.slab.maps hz hs), (c.lin_omega ..).map_smul, smul_comm]
  unfold nullStep
  dsimp only
  simp only [(c.lin_label _ _).map_smul, Slab.average_smul]
  rw [drive, e _ hz, ← smul_add, (c.lin_render ..).map_smul, (c.lin_render ..).map_smul,
    (SW.lin_cut ..).map_smul, (SW.lin_complement ..).map_smul]
  rw [smul_comm (c.ν z)⁻¹ a, ← smul_sub, ← smul_sub, smul_comm (c.taper z) a, ← smul_add]

end Scene

namespace Line

variable (l c)

omit [Fintype σ] in
theorem y_reweight (a : σ → KC) (I : Finset σ) :
    (l.scale a).y c I = fun z => (∏ i ∈ I, a i) • l.y c I z :=
  funext fun _ => smul_comm ..

theorem yOpp_reweight (a : σ → KC) (i : σ) :
    (l.scale a).yOpp c i = fun z => (∏ j ∈ rest i, a j) • l.yOpp c i z := by
  funext z
  rw [yOpp, y_reweight, smul_comm]
  rfl

variable {l c}

namespace Good

variable [RecipeTheory]

theorem f_reweight (h : l.Good c b) (hz : z ∈ c.D) (a : σ → KC) (I : Finset σ) :
    (l.scale a).f c I z = (∏ i ∈ I, a i) • l.f c I z := by
  rw [f, h.exact.scale hz, smul_comm]
  rfl

theorem fOpp_reweight (h : l.Good c b) (hz : z ∈ c.D) (a : σ → KC) (i : σ) :
    (l.scale a).fOpp c i z = (∏ j ∈ rest i, a j) • l.fOpp c i z := by
  rw [fOpp, h.f_reweight hz, smul_comm]
  rfl

theorem scale (h : l.Good c b) (a : σ → KC)
    (ha : ∀ i z, z ∈ c.D → Price (-c.p) (a i • l.input i z)) :
    (l.scale a).Good c b where
  band := h.band
  pitch := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h.pitch
    constructor <;> assumption
  input i z := ha i z
  input_lifts i := (LiftsOn.const _).smul (h.input_lifts i)
  bg z hz := by simp [Line.scale, h.bg hz]
  top z hz := by simp [Line.scale, h.top hz]
  symm I _ hz := (h.symm I hz).smul _
  y I hI := by
    rw [y_reweight]
    obtain ⟨_, hy⟩ := h.y hI
    obtain ⟨_, hp⟩ := exists_price (∏ i ∈ I, a i)
    exact ⟨_, (Quality.const hp).smul hy⟩
  virtual _ _ hv hz := by rw [y_reweight, h.f_reweight hz, Scene.virtualStep_scale, ← h.virtual hv hz]
  single i z hz := by
    have e := h.scene.nullStep_scale hz (b.v i) (l.tune i) _ (l.input i z)
      (l.y c {i}) (fun _ hx => h.f_reweight hx a {i})
    rw [← h.single i hz, Finset.prod_singleton] at e
    rw [y_reweight, Finset.prod_singleton]
    exact e.symm
  opp s i _ hz := by
    have e := h.scene.nullStep_scale hz (b.v i) (-l.tune i) _ 0 (l.yOpp c i)
      (fun _ hx => h.fOpp_reweight hx a i)
    rw [← h.opp s i hz, smul_zero] at e
    rw [yOpp_reweight]
    exact e.symm

variable [BuilderTheory]

theorem crude (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ) :
    Price (-2 * c.N) (l.y c I z) ∧ Price (-2 * c.N) (l.f c I z) := by
  refine ⟨((h.receipt.y I).price hz).mono (by sfee h.scene.tariff), ?_⟩
  by_cases e : I = Finset.univ
  · rw [e]
    exact (h.receipt.top.price hz).mono (by sfee h.scene.tariff)
  exact ((h.receipt.f e).price hz).mono (by sfee h.scene.tariff)

theorem vanish (h : l.Good c b) (i : σ) (e : ∀ z ∈ c.D, l.input i z = 0)
    {I : Finset σ} (hi : i ∈ I) (hz : z ∈ c.D) :
    l.Y I z = 0 ∧ l.F c I z = 0 := by
  classical
  have step (p : ℝ) : Price p (l.y c I z) ∧ Price p (l.f c I z) := by
    let m : KC := mon (-2 * c.N - p)
    have pm : ExactPrice (-2 * c.N - p) m := (ExactPrice.mon _).ofK
    let a := fun j => if i = j then m else 1
    have ha : (l.scale a).Good c b := by
      refine h.scale a (fun j x hx => ?_)
      dsimp [a]
      split
      · subst j; rw [e x hx, smul_zero]; exact Price.zero
      · rw [one_smul]; exact h.input j hx
    obtain ⟨y, f⟩ := ha.crude hz I
    have prod : ∏ j ∈ I, a j = m := by simp [a, hi]
    rw [y_reweight, prod] at y
    rw [h.f_reweight hz, prod] at f
    have rev {u : KM} (r : Price (-2 * c.N) (m • u)) : Price p u := by
      simpa only [inv_smul_smul₀ pm.ne_zero, neg_sub, sub_add_cancel] using pm.low.inv.smul r
    exact ⟨rev y, rev f⟩
  rw [← h.factor_y hz, ← h.factor_f hz,
    zero_of_price (fun p => (step p).1), zero_of_price (fun p => (step p).2)]
  simp

theorem bounds (h : l.Good c b) : l.Bounds c where
  y := h.receipt.y
  f := h.receipt.f
  top := h.receipt.top
  u := h.receipt.u
  up_top := h.receipt.up_top
  vanish i e _ _ := h.vanish i e

end Good
end Line

variable {ι : Type} [Fintype ι] {s : Swatch ι} {b : ι → Band σ} {l : ι → Line σ}

theorem Inked.scale [RecipeTheory] (h : Inked s c b l) (a : σ → KC)
    (ha : ∀ i, Price 0 (a i)) :
    Inked s c b (fun t => (l t).scale a) where
  good t := (h.good t).scale a (fun i _ hz => by
    simpa only [zero_add] using (ha i).smul ((h.good t).input i hz))
  v := h.v
  refHz := h.refHz
  refHz_inv := h.refHz_inv
  gauge := h.gauge
  iq := h.iq
  hz := h.hz
  tune := h.tune
  tune_inv := h.tune_inv
  detune := h.detune
  payment := h.payment
  input i _ hz := ((Cyan.const (ha i)).smul (h.input i hz)).mono (by simp)

/-! ## Damping principle

Our aim is to price fields in proper channels well enough that the
error terms in our approximate recursion are all negligible. Prior
to this we have no good bounds for them (and even if we did, they
might be for individual lines, not stencils).

Suppose we have a boost estimate: very small wave fields with still
smaller inputs force improved smallness of the wave fields. Then by
damping and gradually undamping we obtain a cheapness bound on
the original (not necessarily small) waves.
-/

/-- Damping unit. -/
def Tariff.damp (t : Tariff) : ℝ :=
  10 ^ 16 * t.p

namespace Damping

section
variable (s : Swatch ι) (c : Scene) (l : ι → Line σ)

/-- Cyan cost for inputs. -/
def Input (p : ℝ) : Prop :=
  ∀ i, ∀ ⦃z⦄, z ∈ c.D → Cyan s p (fun t => (l t).input i z)

/-- Cyan cost for proper waves. -/
def Wave (p : ℝ) : Prop :=
  ∀ ⦃I⦄, Proper I → ∀ ⦃z⦄, z ∈ c.D →
    Cyan s p (fun t => (l t).y c I z)

end

theorem exists_bound (h : Inked s c b l) : ∃ p, Wave s c l p := by
  let f := fun it : {I : Finset σ // Proper I} × ι =>
    ((h.good it.2).y it.1.property).choose
  obtain ⟨p, hp⟩ := (Set.finite_range f).bddBelow
  refine ⟨p - s.δ * Fintype.card ι, fun I hI _ hz => .of_price (fun t => ?_)⟩
  rw [sub_add_cancel]
  exact (((h.good t).y hI).choose_spec.price hz).mono (hp ⟨(⟨I,hI⟩, t), rfl⟩)

private def Graded (s : Swatch ι) (c : Scene) (l : ι → Line σ) (p r : ℝ) : Prop :=
  ∀ ⦃I⦄, Proper I → ∀ ⦃z⦄, z ∈ c.D →
    Cyan s (p - I.card * r) (fun t => (l t).y c I z)

private theorem wave_iff {a : KC} {p r : ℝ} (ha : ExactPrice r a) :
    Wave s c (fun t => (l t).scale (fun _ => a)) p ↔ Graded s c l p r := by
  simp only [Wave, Line.y_reweight, Finset.prod_const]
  constructor <;> intro h I hI _ hz
  · have u := ha.pow I.card
    have := (Cyan.const u.low.inv).smul (h hI hz)
    simpa only [inv_smul_smul₀ u.ne_zero, neg_add_eq_sub] using this
  · simpa only [add_sub_cancel] using (Cyan.const (ha.pow I.card).price).smul (h hI hz)

/-- Boosting assumption, for one family of bands. -/
def Gain (s : Swatch ι) (c : Scene) (b : ι → Band σ) : Prop :=
  ∀ ⦃l⦄, Inked s c b l → Input s c l (2 * c.damp) →
    Wave s c l c.damp → Wave s c l (3 * c.damp / 2)

variable [Nonempty ι] [RecipeTheory]

private theorem step (h : Inked s c b l) (g : Gain s c b)
    {r : ℝ} (hr : 3 * c.damp ≤ r) (w : Graded s c l c.damp r) :
    Graded s c l (3 * c.damp / 2) r := by
  have t := h.scene.tariff
  have p := (ExactPrice.mon r).ofK
  have d : c.p ≤ c.damp := by unfold Tariff.damp; sfee t
  refine (wave_iff p).mp (g (h.scale _ (fun _ => p.price.mono (by sfee t [d, hr])))
    ?_ ((wave_iff p).mpr w))
  intro i z hz
  exact ((Cyan.const p.price).smul (h.input i hz)).mono (by rarith [d, hr])

/-- Iteratively undamp. -/
theorem cheap (h : Inked s c b l) (g : Gain s c b) : CheapSet s c l := by
  have t := h.scene.tariff
  have d : 0 < c.damp := by unfold Tariff.damp; sfee t
  have small (I : Finset σ) : (I.card : ℝ) ≤ 24 := by
    have := (h.good (Classical.arbitrary ι)).band.size
    exact_mod_cast I.card_le_univ.trans (show Fintype.card σ ≤ 24 by omega)
  let r (n : ℕ) := 3 * c.damp + n • (c.damp / 100)
  have hr (n) : 3 * c.damp ≤ r n :=
    le_add_of_nonneg_right (by positivity)
  have loop (n : ℕ) : Graded s c l c.damp (r n) → CheapSet s c l := by
    induction n with
    | zero =>
      intro w I hI _ hz
      refine (w hI hz).mono ?_
      simp only [r, zero_smul, add_zero]
      apply le_trans _ (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (small I) (by positivity)) _)
      unfold Tariff.damp
      sfee t
    | succ n ih =>
      intro w
      apply ih
      intro I hI _ hz
      refine (step h g (hr _) w hI hz).mono ?_
      rw [show r (n+1) = r n + c.damp / 100 by unfold r; rw [succ_nsmul, add_assoc],
        mul_add _ (r n)]
      have e := mul_le_mul_of_nonneg_right (small I)
        (show 0 ≤ c.damp / 100 by positivity)
      rarith [e, d]
  obtain ⟨p, hp⟩ := exists_bound h
  obtain ⟨n, hn⟩ := Archimedean.arch (-p) (show 0 < c.damp / 100 by positivity)
  apply loop n
  intro I hI _ hz
  refine (hp hI hz).mono ?_
  have k : (1 : ℝ) ≤ I.card := by exact_mod_cast hI.1
  apply le_trans (sub_le_sub_left
    (le_mul_of_one_le_left ((by positivity : 0 ≤ 3 * c.damp).trans (hr n)) k) _)
  unfold r
  rarith [d, hn]

end Damping

end

/-!
# The null steps of the one-packet analysis (ADS bchirp)

This is the delicate part of reading the leading interaction tree: a
**transport** equation. In our fixed-point solutions we have the
complement and label identities of `SoloNull`. We already know how
to compare the linearized Einstein operator to the principal and
middle terms. Here we combine the two.

* The complement of the wave (the difference from label-rendered
  wave) must be small. This readily follows by the principal-order
  comparison. Then we can compare also with derivatives of the
  label-rendered wave.
* Transverse derivatives are very inexpensive. The paired middle
  term on the label-rendered wave can be read, up to small error, as
  a longitudinal derivative of the label. For this comparison we
  should subtract the principal term very precisely, so we use the
  actual detuned frequency in that subtraction.
* A chord calculation then gives the label, hence wave, in terms of
  lower interactions and inputs up to small error.

As we need the same analysis along a stencil, and for boosted-small
waves, we phrase the results for Cyan families and with the
interaction compared against an arbitrary prediction. We work in
one channel throughout these estimates; our hypotheses cover both
singleton and complementary channels.
-/

open ZoomCalc
open scoped Matrix
open SW.Rosen (Vec2 gauge)

variable [Zoom]

/-! ## A null channel -/

structure Bell where
  v : Vec2 KC
  /-- The frequency for solving the step. -/
  w : KC
  /-- Actual detuned frequency. -/
  hz : KC
  k : K4 → SW.Vec KC

structure Signal extends Bell where
  y : MF
  f : MF
  input : K4 → SW.Lane KC

namespace Signal

variable (a : Signal) (c : Scene)

def read (z : K4) : SW.Lane KC :=
  c.label a.v z (a.y z)

def play (z : K4) : KM :=
  c.render a.v z (a.read c z)

/-- Interaction source (including the frequency factor). -/
def product (z : K4) : KM :=
  c.n • (a.f z - c.linearCost a.k a.y z)

/-- Driving term minus label derivative, to be compared to `omega`
of the interaction. -/
def noise (z : K4) : SW.Lane KC :=
  c.drive a.v a.w a.f z - Cal.D 3 (a.read c) z

end Signal

variable {ι : Type} [Fintype ι]

structure Tuned (s : Swatch ι) (c : Scene) (m : ι → Bell) : Prop where
  w_ne (t) : (m t).w ≠ 0
  hz_ne (t) : (m t).hz ≠ 0
  v : Cyan s (-c.g) (fun t => (m t).v)
  w : Cyan s (-c.g) (fun t => (m t).w)
  inv : Cyan s (-c.g) (fun t => (m t).w⁻¹)
  k : Mild s c (fun t => (m t).k)
  gap : Cyan s (c.N - c.p) (fun t => (m t).hz - (m t).w)
  near : ∀ ⦃z⦄, z ∈ c.D →
    Cyan s (2 * c.N) (fun t => (m t).k z - c.mom (m t).v (m t).hz z)

/-- Mild waves and interactions, satisfying the exact single-channel
fixed-point identities. -/
structure Heard (s : Swatch ι) (c : Scene) (a : ι → Signal) : Prop where
  scene : c.Good
  tuned : Tuned s c (fun t => (a t).toBell)
  y : Mild s c (fun t => (a t).y)
  y_lifts (t) : LiftsOn (a t).y c.D
  f_lifts (t) : LiftsOn (a t).f c.D
  step (t) : ∀ ⦃z⦄, z ∈ c.D →
    c.SoloNull (a t).v (a t).w (a t).y (a t).f z ((a t).input z)
  product : ∀ ⦃z⦄, z ∈ c.D → Cyan s (-2 * c.w) (fun t => (a t).product c z)

variable {s : Swatch ι} {c : Scene} {z : K4} {a : ι → Signal}

namespace Heard

theorem gold_read (h : Heard s c a) (t : ι) :
    Quality c.D c.R c.w (-2 * c.w - 7 * c.g) ((a t).read c) :=
  (h.scene.room_quality h.scene.tariff.g_lt_w.le).label
    (Quality.const (h.tuned.v.price t))
    ⟨h.y.width t, h.y_lifts t, fun _ hz => (h.y.cyan hz).price t⟩

theorem width_play (h : Heard s c a) (t : ι) :
    Width c.D c.R c.w ((a t).play c) :=
  Quality.width <| (h.scene.room_quality h.scene.tariff.g_lt_w.le).render
    (Quality.const (h.tuned.v.price t)) (h.gold_read t)

/-- For the rough comparison and middle term we can update
the momentum to that at the solving frequency. -/
theorem near_w (h : Heard s c a) (hz : z ∈ c.D) :
    Cyan s (9 * c.N / 10)
      (fun t => (a t).k z - c.mom (a t).v (a t).w z) := by
  have g := h.scene.tariff
  refine ((h.tuned.near hz).mono (by sfee g)).sub_trans ?_
  simp_rw [← c.mom_sub]
  exact Cyan.mono ((h.scene.room_cyan s hz).mom h.tuned.v h.tuned.gap) (by sfee g)

variable [ArcTheory]

theorem noise_lifts (h : Heard s c a) (t : ι) :
    LiftsOn ((a t).noise c) c.D :=
  (h.scene.lifts_drive _ _ (h.f_lifts t)).sub
    (((h.gold_read t).diff h.scene.stable_w 3).lifts)

/-- Chord transport identity by parts. -/
theorem read_eq [IntegrationTheory] (h : Heard s c a) (t : ι) (hz : z ∈ c.D) :
    (a t).read c z = (a t).input z - c.taper z • c.take ((a t).noise c) z := by
  refine (h.step t hz).label.trans ?_
  change (a t).input z + c.taper z •
    ((a t).read c z - (c.average ((a t).read c) z + _)) = _
  unfold Signal.noise
  rw [Slab.take_sub,
    h.scene.slab.take_D hz h.scene.tariff.g_lt_w.le (h.gold_read t)]
  rw [← sub_sub, ← neg_sub, smul_neg, ← sub_eq_add_neg]

variable [FineTheory]

/-- Complement improvement on the whole slab. -/
theorem complement (h : Heard s c a) (hz : z ∈ c.D) :
    Cyan s (2 * c.h) (fun t => (a t).y z - (a t).play c z) := by
  have g := h.scene.tariff
  have r := h.scene.room_cyan s hz
  have err : Cyan s (c.N / 2) (fun t =>
      (a t).f z - c.major z (c.mom (a t).v (a t).w z) ((a t).y z)) := by
    have cmp := h.scene.linear_major h.tuned.k h.y hz (h.near_w hz)
    refine Cyan.sub_trans ?_ (cmp.mono (by sfee g))
    refine (((h.scene.cyan_n_inv s).smul (h.product hz)).mono (by sfee g)).congr ?_
    exact fun _ => inv_smul_smul₀ h.scene.n.ne_zero _
  have fee : -c.g - 3*c.g ≤ -c.g := by sfee g
  have gau := (Meter.cyan s).gauge h.tuned.inv
  have cmp := (Meter.cyan s).complement (by sfee g) (Cyan.mono r.m fee)
    (r.mom h.tuned.v h.tuned.w) (Cyan.mono gau fee) err
  have tap := Cyan.const (s := s) (h.scene.ready hz).taper
  exact ((tap.smul (Cyan.smul r.ν_inv cmp)).neg.mono (by sfee g)).congr
    (fun t => (h.step t hz).rem.symm)

omit [ArcTheory] in
theorem width_mom (h : Heard s c a) (t : ι) :
    Width c.D c.R c.w (c.mom (a t).v (a t).w) :=
  (h.scene.fine.mom (h.tuned.v.price t) (h.tuned.w.price t)).width.mono
    le_rfl h.scene.tariff.g_lt_w.le

variable [SW.Theory]

private theorem minor (h : Heard s c a) (hz : z ∈ c.D) (t : ι) :
    c.omega (a t).v (a t).w z
        (c.minor (c.mom (a t).v (a t).w) ((a t).play c) z) =
      Cal.D 3 ((a t).read c) z := by
  -- Work at the longitudinal coordinate through z.
  let s₀ := z 3
  rw [show z = put z s₀ from (put_self _).symm]
  have hx : put z s₀ ∈ c.D := by simpa only [s₀, put_self]
  have g := h.scene
  have r := g.ready hx
  let P : SW.Rosen.Profile :=
    ⟨fun u => c.Γ (put z u), fun u => c.G (put z u),
      fun u => c.pol (put z u), fun u => c.amp (put z u)⟩
  have rΓ := g.Γ.width.atZ hx
  have rp := g.pol.width.atZ hx
  have dΓ : HasDifZ P.Γ s₀ 1 _ := hasDifZ_long rΓ
  have dG : HasDifZ P.G s₀ 1 _ := hasDifZ_long (g.G.width.atZ hx)
  have dp : HasDifZ P.pol s₀ 1 _ := hasDifZ_long rp
  have da : HasDifZ P.amp s₀ 1 _ := hasDifZ_long (g.amp.width.atZ hx)
  have atP : P.At s₀ := by
    refine ⟨?_, dΓ.congr_value dΓ.difZ.symm, dG.congr_value dG.difZ.symm,
      da.congr_value da.difZ.symm, dp.congr_value ?_, ?_⟩
    · refine eventually_nhdsZ_iff.mpr ⟨c.p, fun u hu => ?_⟩
      have a := g.ready (g.slab.stable.put_maps hz (hu.high g.tariff.g_lt_p))
      exact ⟨a.symm, a.inv, a.pol, a.amp_ne⟩
    · rw [dΓ.difZ, ← dm_D rΓ, ← dm_D rp]
      exact r.dpol
    · rw [da.difZ, dΓ.difZ, ← dm_D rΓ]
      exact r.damp
  -- Derivatives identifying the longitudinal mid.
  let v := (a t).v
  let w := (a t).w
  let label := fun u => (a t).read c (put z u)
  have dm : HasDifZ P.m s₀ 1 _ := hasDifZ_long (g.fine.m.width.atZ hx)
  have dk : HasDifZ (P.p v w) s₀ 1 _ := hasDifZ_long ((h.width_mom t).atZ hx)
  have dy : HasDifZ (P.y v label) s₀ 1 _ := hasDifZ_long ((h.width_play t).atZ hx)
  have dl : HasDifZ label s₀ 1 _ := hasDifZ_long ((h.gold_read t).width.atZ hx)
  have ne : w ≠ 0 := h.tuned.w_ne t
  have ν := (g.model hx).ν_ne
  funext j
  have pair := atP.pair_mid v ne dl j
  rw [dm.difZ, dk.difZ, dy.difZ] at pair
  rw [Scene.omega, Scene.minor, (SW.lin_pair _).map_smul, smul_eq_mul]
  have cancel (w a u p d : KC) (hw : w ≠ 0) (ha : a ≠ 0) (hu : u ≠ 0)
      (hp : p = 4 * a * w * d) :
      -KC.I / (4 * a * w * u) * (KC.I * u * p) = d := by
    rw [hp]
    field_simp
    rw [pow_two, KC.I_mul_I]
    ring
  exact cancel _ _ _ _ _ ne r.amp_ne ν pair

/-- Driving transfer pointwise to the true interaction. -/
theorem noise (h : Heard s c a) (hz : z ∈ c.D) :
    Cyan s (5 * c.h / 4) (fun t =>
      (a t).noise c z - c.omega (a t).v (a t).w z ((a t).product c z)) := by
  have g := h.scene.tariff
  have cmp := h.scene.linear_minor h.tuned.k h.y h.width_mom h.width_play
    (fun _ hx => (h.near_w hx).mono (by sfee g)) (fun _ => h.complement) hz (h.tuned.near hz)
  have r := (h.scene.room_cyan s hz).omega h.tuned.v h.tuned.inv cmp
  refine (Cyan.mono r (by sfee g)).congr fun t => ?_
  have L := c.lin_omega (a t).v (a t).w z
  rw [L.map_sub, h.minor hz, L.map_smul, L.map_sub,
    h.scene.omega_major hz _ (h.tuned.hz_ne t) _ (h.step t hz).slice.1, sub_zero,
    Signal.noise, Scene.drive, Signal.product, L.map_smul, L.map_sub, smul_sub]
  abel

end Heard

/-! ## Transfer to current approximations -/

theorem Scene.Good.omega_sub (h : c.Good) (hz : z ∈ c.D)
    (v : Vec2 KC) {w u : KC} (hw : w ≠ 0) (hu : u ≠ 0) (y : KM) :
    c.omega v w z y - c.omega v u z y =
      ((u - w) * w⁻¹) • c.omega v u z y := by
  have a := (h.ready hz).amp_ne
  have n : c.ν z ≠ 0 := inv_ne_zero (pow_ne_zero _ a)
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, omega]
  field_simp
  ring

namespace Heard

variable [ArcTheory] [FineTheory] [SW.Theory]
    {u : ι → KC} {q : ℝ}

private theorem transfer (h : Heard s c a) (hz : z ∈ c.D)
    (ne : ∀ t, u t ≠ 0)
    (hw : Cyan s (c.N - c.p) (fun t => (a t).w - u t))
    (hu : Cyan s (-c.g) (fun t => (u t)⁻¹))
    {x : ι → KM} (hq : q ≤ 5 * c.h / 4)
    (he : Cyan s q (fun t => (a t).product c z - x t)) :
    Cyan s (q - 8 * c.g) (fun t =>
      (a t).noise c z - c.omega (a t).v (u t) z (x t)) := by
  have g := h.scene.tariff
  have r := h.scene.room_cyan s hz
  refine ((h.noise hz).mono (by sfee g [hq])).sub_trans ?_
  refine Cyan.sub_trans ?_ (Cyan.congr (r.omega h.tuned.v hu he)
    (fun t => (c.lin_omega ..).map_sub _ _))
  have fee := (hw.sub_symm.mul h.tuned.inv).smul (r.omega h.tuned.v hu (h.product hz))
  exact (fee.mono (by sfee g [hq])).congr
    (fun t => (h.scene.omega_sub hz _ (h.tuned.w_ne t) (ne t) _).symm)

variable [IntegrationTheory] [GenericTheory]

/-- Transfer an approximation for the interaction into an
approximation for the wave. For the prediction we may also use
a slightly different frequency. -/
theorem hear (h : Heard s c a) (hz : z ∈ c.D)
    (ne : ∀ t, u t ≠ 0)
    (hw : Cyan s (c.N - c.p) (fun t => (a t).w - u t))
    (hu : Cyan s (-c.g) (fun t => (u t)⁻¹))
    {x : ι → MF} (hq : q ≤ 5 * c.h / 4)
    (hx : ∀ t, LiftsOn (fun w => c.omega (a t).v (u t) w (x t w)) c.D)
    (he : ∀ r ∈ c.chord z, Cyan s q (fun t =>
      (a t).product c (put z r) - x t (put z r))) :
    Cyan s (q - 100 * c.g) (fun t =>
      (a t).y z - c.render (a t).v z
        ((a t).input z - c.taper z • c.take (fun w => c.omega (a t).v (u t) w (x t w)) z)) := by
  have g := h.scene.tariff
  have d := h.scene.slab
  refine ((h.complement hz).mono (by sfee g [hq])).sub_trans ?_
  have e := d.cyan_take g hz (fun t => (h.noise_lifts t).sub (hx t)) (fun r hr =>
    h.transfer (d.maps hz hr) ne hw hu hq (he r hr))
  have fee := (h.scene.room_cyan s hz).render h.tuned.v
    (((Cyan.const (h.scene.ready hz).taper).smul e).neg)
  refine (Cyan.mono fee (by sfee g)).congr fun t => ?_
  rw [Slab.take_sub, Signal.play, h.read_eq t hz,
    ← (c.lin_render ..).map_sub, sub_sub_sub_cancel_left, smul_sub, neg_sub]

/-- Special case of no interaction. -/
theorem pure (h : Heard s c a) (hz : z ∈ c.D)
    (e : ∀ t, ∀ ⦃w⦄, w ∈ c.D → (a t).product c w = 0) :
    Cyan s c.h (fun t => (a t).y z - c.render (a t).v z ((a t).input z)) := by
  have p := h.hear (x := fun _ _ => 0) hz h.tuned.w_ne
    (by simp only [sub_self]; exact .zero) h.tuned.inv le_rfl
    (fun t => by simp_rw [(c.lin_omega ..).map_zero]; exact .const _)
    (fun _ hr => Cyan.zero.congr fun t => by rw [e t (h.scene.slab.maps hz hr), sub_zero])
  simp only [(c.lin_omega ..).map_zero, Slab.take_zero, smul_zero, sub_zero] at p
  exact p.mono (by sfee h.scene.tariff)

end Heard

/-! ## The null channels of a line -/

def Bell.negative (m : Bell) : Bell :=
  { m with w := -m.w, hz := -m.hz, k := -m.k }

theorem Tuned.negative {m : ι → Bell} (h : Tuned s c m) :
    Tuned s c (fun t => (m t).negative) where
  w_ne t := neg_ne_zero.mpr (h.w_ne t)
  hz_ne t := neg_ne_zero.mpr (h.hz_ne t)
  v := h.v
  w := h.w.neg
  inv := by simpa only [Bell.negative, inv_neg] using h.inv.neg
  k := ⟨fun t => (h.k.width t).neg, fun _ hz => (h.k.cyan hz).neg⟩
  gap := by simpa only [Bell.negative, neg_sub_neg] using h.gap.sub_symm
  near _ hz := by
    simp only [Bell.negative, Pi.neg_apply, c.mom_neg, neg_sub_neg]
    exact (h.near hz).sub_symm

variable {σ : Type} [Fintype σ]

namespace Line

variable (l : Line σ) (c : Scene) (b : Band σ) (i : σ)

def bell : Bell :=
  ⟨b.v i, l.tune i, l.hz i, l.k i⟩

def launch : Signal :=
  ⟨l.bell b i, l.y c {i}, l.f c {i}, l.input i⟩

def response : Signal :=
  ⟨(l.bell b i).negative, l.yOpp c i, l.fOpp c i, fun _ => 0⟩

/-- Predicted payload, based on a current approximation. -/
def payload (x : MF) (z : K4) : SW.Lane KC :=
  c.omega (b.v i) (-b.refHz i) z ((l.payment z * c.ν z) • x z)

end Line

namespace Warm

variable {b : ι → Band σ} {l : ι → Line σ}
variable [Nonempty ι] [FineTheory]

theorem tuned (h : Warm s c b l) (i : σ) :
    Tuned s c (fun t => (l t).bell (b t) i) where
  w_ne t := (h.good t).tune_ne i
  hz_ne t := ((h.good t).pitch.hz_low i).ne_zero
  v := h.ink.v i
  w := h.ink.tune_price i
  inv := h.ink.tune_inv i
  k := h.mild_k i
  gap := (h.ink.hz i).sub_trans (h.ink.tune i).sub_symm
  near := h.ink.detune i

variable [SW.Theory] [RecipeTheory]

section Launch
variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem single (h : Warm s c b l) (hz : z ∈ c.D) (i : σ) :
    Cyan s c.h (fun t => (l t).y c {i} z - (l t).seed c (b t) z i) := by
  have hi := h.singleton i
  have e (t : ι) ⦃w⦄ (hw : w ∈ c.D) :
      ((l t).launch c (b t) i).product c w = 0 := by
    simp only [Line.launch, Line.bell, Signal.product, (h.good t).exact.singleton hw,
      sub_self, smul_zero]
  have launch : Heard s c (fun t => (l t).launch c (b t) i) :=
    ⟨h.scene, h.tuned i, h.mild_y hi,
      fun t => ((h.receipt t).y _).lifts,
      fun t => ((h.receipt t).f hi.ne_univ).lifts,
      fun t _ hw => (h.good t).single_null hw i,
      fun _ hw => Cyan.zero.congr fun t => (e t hw).symm⟩
  exact launch.pure hz e

end Launch

variable {i : σ}

omit [FineTheory] [SW.Theory] in
private theorem towards (h : Warm s c b l) (size : Fintype.card σ = 24)
    (hz : z ∈ c.D) {q : ℝ} (hq : q ≤ c.h) {x : ι → KM}
    (he : Cyan s q (fun t => (l t).current c (b t) (rest i) z - x t)) :
    Cyan s (q - 2 * c.g) (fun t =>
      ((l t).response c (b t) i).product c z - ((l t).payment z * c.ν z) • x t) := by
  have r := h.split.remOpp i hz
  have card : (rest i).card = 23 := by rw [rest_card, size]
  simp only [Line.remOpp, Scene.enh, ite_eq_left card] at r
  refine (r.mono (by sfee h.scene.tariff [hq])).sub_trans ?_
  have err := ((h.ink.payment hz).mul (h.scene.room_cyan s hz).ν).smul he
  exact (err.mono (by rarith)).congr (fun t => smul_sub _ _ _)

private theorem response (h : Warm s c b l) (size : Fintype.card σ = 24)
    (rough : ∀ ⦃z⦄, z ∈ c.D →
      Cyan s (-c.w) (fun t => (l t).current c (b t) (rest i) z)) :
    Heard s c (fun t => (l t).response c (b t) i) := by
  have hi := h.proper_rest i
  have g := h.scene.tariff
  have pay (t) := ((h.good t).gold_pay).narrow le_rfl g.p_lt_w.le
  have y (t) := (pay t).smul ((h.receipt t).y (rest i))
  have f (t) := (pay t).lifts.smul ((h.receipt t).f hi.ne_univ).lifts
  have cheap := h.mild_y hi
  refine ⟨h.scene, (h.tuned i).negative, ⟨fun t => (y t).width, fun _ hz => ?_⟩,
    fun t => (y t).lifts, f, fun t _ hz => (h.good t).opp_null size hz i,
    fun _ hz => ?_⟩
  · exact ((h.ink.payment hz).smul (cheap.cyan hz)).mono (by rw [zero_add])
  have p := h.towards (i := i) (q := -c.w) (x := fun _ => 0) size hz (by sfee g)
    ((rough hz).congr fun _ => (sub_zero _).symm)
  simp only [smul_zero, sub_zero] at p
  exact p.mono (by sfee g)

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

/-- Transfer an approximation for the current into an approximation
for the wave, for the complementary channels. We assume also a
rough price on the current throughout the slab. -/
theorem opp (h : Warm s c b l) (size : Fintype.card σ = 24)
    (rough : ∀ ⦃w⦄, w ∈ c.D → Cyan s (-c.w) (fun t => (l t).current c (b t) (rest i) w))
    (hz : z ∈ c.D) {q : ℝ} (hq : q ≤ c.h) {x : ι → MF}
    (hx : ∀ t, LiftsOn ((l t).payload c (b t) i (x t)) c.D)
    (he : ∀ r ∈ c.chord z, Cyan s q (fun t =>
      (l t).current c (b t) (rest i) (put z r) - x t (put z r))) :
    Cyan s (q - 1000 * c.g) (fun t =>
      (l t).yOpp c i z -
        c.render ((b t).v i) z (-(c.taper z • c.take ((l t).payload c (b t) i (x t)) z))) := by
  have g := h.scene.tariff
  have hit := (h.response size rough).hear
    (u := fun t => -(b t).refHz i) hz
    (fun t => neg_ne_zero.mpr ((h.good t).band.refHz_low i).ne_zero)
    ((h.ink.tune i).sub_symm.congr (fun t => (neg_sub_neg ..).symm))
    ((h.ink.refHz_inv i).neg.congr (fun t => inv_neg.symm))
    (by sfee g [hq]) hx
    (fun r hr => h.towards size (h.scene.slab.maps hz hr) hq (he r hr))
  simp only [Line.response, zero_sub] at hit
  exact hit.mono (by sfee g)

theorem opp_zero (h : Warm s c b l) (size : Fintype.card σ = 24)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ c.h)
    (p : ∀ ⦃w⦄, w ∈ c.D → Cyan s q (fun t => (l t).current c (b t) (rest i) w))
    (hz : z ∈ c.D) :
    Cyan s (q - 1000 * c.g) (fun t => (l t).y c (rest i) z) := by
  have zero (t : ι) :
      (l t).payload c (b t) i (fun _ => 0) = fun _ => 0 := by
    funext w
    rw [Line.payload, smul_zero, (c.lin_omega ..).map_zero]
  have rough := (neg_nonpos.mpr h.scene.tariff.w_pos.le).trans hq
  have o := h.opp (x := fun _ _ => 0) size (fun _ hw => (p hw).mono rough) hz hq'
    (fun t => by rw [zero]; exact .const _)
    (fun _ hr => by simp only [sub_zero]; exact p (h.scene.slab.maps hz hr))
  simp only [zero, Slab.take_zero, smul_zero, neg_zero,
    (c.lin_render ..).map_zero, sub_zero, Line.yOpp] at o
  have ep (t : ι) := (h.good t).payment hz
  have inv := (h.ink.payment hz).inv_exact (fun t => (ep t).low)
  exact ((inv.smul o).mono (by rarith)).congr fun t =>
    inv_smul_smul₀ (ep t).ne_zero _

end Warm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
