module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinMsg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Surface calculus in the zoom field

Regularity and variation of the boundary densities, also uniformly for
unbounded times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Surf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext WAction Filter Cal Ext.EE.Spot WAction.Skin
open scoped Matrix

variable [Zoom] [GenericTheory] [ElemTheory] [ArcTheory] [KmanTheory] [ZoomTheory]
variable [AxK.Theory]

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

/-! ## Uniform control via a compact cell -/

section

variable {A B C R S T : Type} [Arcs A] [Reps A R] [KClose A] {s : Set A}

/-- The range, including the range on each sufficiently small ball,
is reproduced in a compact cell (e.g. by periodicity). -/
def Wrap (s : Set A) (f : A → B) : Prop :=
  ∃ c ⊆ s, CompactZ c ∧ ∀ᶠ q in atTop, ∀ x ∈ s,
    ∃ x' ∈ c, f x = f x' ∧ ∀ y ∈ kBall q x, ∃ y' ∈ kBall q x', f y = f y'

variable {f : A → B}

lemma Wrap.compact (hs : CompactZ s) : Wrap s f :=
  ⟨s, Set.Subset.rfl, hs, .of_forall fun _ x hx =>
    ⟨x, hx, rfl, fun y hy => ⟨y, hy, rfl⟩⟩⟩

lemma Wrap.post (hf : Wrap s f) (g : B → C) : Wrap s (fun x => g (f x)) := by
  obtain ⟨c, hc, h, r⟩ := hf
  refine ⟨c, hc, h, r.mono fun q t x hx => ?_⟩
  obtain ⟨x', hx', e, H⟩ := t x hx
  exact ⟨x', hx', congrArg g e, fun y hy =>
    (H y hy).imp fun _ => And.imp_right (congrArg g)⟩

variable [Arcs B] [Reps B S] [KClose B]

lemma Wrap.image (hf : Wrap s f) (hl : LiftsOn f s) : CompactZ (f '' s) := by
  obtain ⟨c, hc, h, r⟩ := hf
  have e : f '' s = f '' c := Set.Subset.antisymm (by
    obtain ⟨_, t⟩ := r.exists
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', e, _⟩ := t x hx
    exact ⟨x', hx', e.symm⟩) (Set.image_mono hc)
  rw [e]
  exact h.image (hl.mono hc)

variable [KModel A] [KModel B]

lemma Wrap.uniform (hf : Wrap s f) (hl : SmoothZ f s) (p : ℝ) :
    ∀ᶠ r in atTop, ∀ x ∈ s, Set.MapsTo f (kBall r x) (kBall p (f x)) := by
  obtain ⟨c, hc, h, w⟩ := hf
  obtain ⟨a, l⟩ := hl.mono hc
  obtain ⟨q, _, m⟩ := KModel.mapsTo_ball h l.lifts p
  filter_upwards [w, eventually_ge_atTop q] with r t hr
  intro x hx y hy
  obtain ⟨x', hx', e, H⟩ := t x hx
  obtain ⟨y', hy', g⟩ := H y hy
  rw [g, e]
  exact m _ hx' (kBall_anti hr hy')

lemma Wrap.smooth [Arcs C] [Reps C T] (hf : Wrap s f) (hl : SmoothZ f s)
    {g : B → C} (hg : SmoothZ g (f '' s)) : SmoothZ (fun x => g (f x)) s := by
  obtain ⟨q, h⟩ := hg
  obtain ⟨r, L, w⟩ := (hl.eventually.and (hf.uniform hl q)).exists
  exact ⟨r, h.comp L (Set.mapsTo_image ..) w⟩

variable {u : A → K}

lemma Wrap.inv (h : Wrap s u) (hl : SmoothZ u s) (hn : ∀ x ∈ s, u x ≠ 0) :
    SmoothZ (fun x => (u x)⁻¹) s :=
  h.smooth hl (SmoothZ.id'.inv (h.image hl.liftsOn) (Set.forall_mem_image.2 hn))

lemma Wrap.sqrt (h : Wrap s u) (hl : SmoothZ u s) (hn : ∀ x ∈ s, u x ≠ 0) :
    SmoothZ (fun x => (u x).sqrt) s :=
  h.smooth hl (SmoothZ.id'.sqrt (h.image hl.liftsOn) (Set.forall_mem_image.2 hn))

lemma Wrap.root (h : Wrap s u) (hl : SmoothZ u s) (hn : ∀ x ∈ s, u x ≠ 0) :
    SmoothZ (fun x => rt (u x)) s := by
  have e (a : K) : rt a = a.sqrt + (-a).sqrt := by
    change K.sqrt |a| = _
    rcases le_total a 0 with ha|ha
    · rw [abs_of_nonpos ha, K.sqrt_nonpos ha, zero_add]
    · rw [abs_of_nonneg ha, K.sqrt_nonpos (neg_nonpos.mpr ha), add_zero]
  simp only [e]
  exact (h.sqrt hl hn).add ((h.post Neg.neg).sqrt hl.neg (fun x hx => neg_ne_zero.mpr (hn x hx)))

/-! ## Matrix operations -/

variable {M : A → KMat 4 4} {x y : A → KV 4}

lemma trSm (h : SmoothZ M s) : SmoothZ (fun a => (M a)ᵀ) s :=
  .matrix fun i j => h.entry j i

lemma dotSm (h : SmoothZ x s) (k : SmoothZ y s) :
    SmoothZ (fun a => x a ⬝ᵥ y a) s :=
  .sum fun i _ => (h.apply i).mul (k.apply i)

lemma mvSm (h : SmoothZ M s) (k : SmoothZ x s) :
    SmoothZ (fun a => M a *ᵥ x a) s :=
  .pi fun i => .sum (t := Finset.univ) fun j _ => (h.entry i j).mul (k.apply j)

lemma outerSm (h : SmoothZ x s) (k : SmoothZ y s) :
    SmoothZ (fun a => Matrix.vecMulVec (x a) (y a)) s :=
  .matrix fun i j => (h.apply i).mul (k.apply j)

lemma pairSm {L : A → KMat 4 4} (h : SmoothZ M s) (k : SmoothZ L s) :
    SmoothZ (fun a => EE.pair (M a) (L a)) s :=
  .sum fun i _ => .sum fun j _ => (h.entry i j).mul (k.entry i j)

lemma detSm (h : SmoothZ M s) : SmoothZ (fun a => (M a).det) s := by
  simp only [Matrix.det_apply']
  exact .sum fun _ _ => .mul (.const _) (.prod fun _ _ => h.entry _ _)

lemma minvSm (w : Wrap s M) (h : SmoothZ M s) (hn : ∀ a ∈ s, (M a).det ≠ 0) :
    SmoothZ (fun a => (M a)⁻¹) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ((w.post Matrix.det).inv (detSm h) hn).smul (.matrix fun i j => ?_)
  simp only [Matrix.adjugate_apply]
  refine detSm (.matrix fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact .const _
  exact h.entry k l

end

/-! ## Families of surfaces -/

variable {s : Set (K × KV 4)} {g : K → Inn} {ξ : KV 4 → KV 4}

lemma dmSm (h : SmoothZ (Function.uncurry g) s) :
    SmoothZ (fun z => dm (g z.1) z.2) s :=
  .pi fun i => .matrix fun j k => (h.entry j k).difZ_snd (.const (Pi.single i 1))

lemma dvSm (h : SmoothZ (fun z => ξ z.2) s) :
    SmoothZ (fun z => dv ξ z.2) s :=
  .pi fun i => .pi fun j => (h.apply j).difZ_snd (.const (Pi.single i 1))

structure Medium (s : Set (K × KV 4)) (g : K → Inn) : Prop where
  sm : SmoothZ (Function.uncurry g) s
  det (z) : z ∈ s → (g z.1 z.2).det ≠ 0
  wrap : Wrap s (Function.uncurry g)

lemma christPoly {u : K × KV 4 → KMat 4 4}
    {D : K × KV 4 → Fin 4 → KMat 4 4}
    (h : SmoothZ u s) (k : SmoothZ D s) (i j l) :
    SmoothZ (fun z => EE.christ (u z) (D z) i j l) s :=
  let d a b c := (k.apply a).entry b c
  .mul (.const EE.half) (.sum fun a _ => (h.entry i a).mul
    (((d j l a).add (d l j a)).sub (d a j l)))

namespace Medium

variable (m : Medium s g)
include m

lemma inverse : SmoothZ (fun z => (g z.1 z.2)⁻¹) s :=
  minvSm m.wrap m.sm m.det

lemma volume : SmoothZ (fun z => vol (g z.1) z.2) s :=
  (m.wrap.post Matrix.det).root (detSm m.sm) m.det

lemma christSm (i j k) : SmoothZ (fun z => christ (g z.1) z.2 i j k) s :=
  christPoly m.inverse (dmSm m.sm) i j k

end Medium

structure Sheet (s : Set (K × KV 4)) (g : K → Inn) (ξ : KV 4 → KV 4) : Prop where
  sm : SmoothZ (Function.uncurry g) s
  det (z) : z ∈ s → (g z.1 z.2).det ≠ 0
  form : SmoothZ (fun z => ξ z.2) s
  nonnull (z) : z ∈ s → lsq (g z.1) ξ z.2 ≠ 0
  wrap : Wrap s (fun z => (g z.1 z.2, ξ z.2))

namespace Sheet

variable (h : Sheet s g ξ)
include h

lemma medium : Medium s g :=
  ⟨h.sm, h.det, h.wrap.post Prod.fst⟩

lemma wSm : SmoothZ (fun z => w (g z.1) ξ z.2) s :=
  mvSm h.medium.inverse h.form

lemma lsqSm : SmoothZ (fun z => lsq (g z.1) ξ z.2) s :=
  dotSm h.form h.wSm

lemma lsqWrap : Wrap s (fun z => lsq (g z.1) ξ z.2) :=
  h.wrap.post fun a => a.2 ⬝ᵥ a.1⁻¹ *ᵥ a.2

lemma unitSm : SmoothZ (fun z => unitLen (g z.1) ξ z.2) s :=
  h.lsqWrap.root h.lsqSm h.nonnull

lemma areaSm : SmoothZ (fun z => area (vol (g z.1)) (g z.1) ξ z.2) s :=
  h.medium.volume.mul h.unitSm

lemma tangentSm : SmoothZ (fun z => tangent (g z.1) ξ z.2) s :=
  h.medium.inverse.sub ((h.lsqWrap.inv h.lsqSm h.nonnull).smul (outerSm h.wSm h.wSm))

lemma secondSm : SmoothZ (fun z => second (g z.1) ξ z.2) s :=
  .matrix fun i j => (((dvSm h.form).apply i).apply j).sub (.sum (t := Finset.univ) fun k _ =>
    (h.medium.christSm k i j).mul (h.form.apply k))

lemma numSm : SmoothZ (fun z => meanNum (g z.1) ξ z.2) s :=
  pairSm h.tangentSm h.secondSm

lemma meanSm : SmoothZ (fun z => mean (g z.1) ξ z.2) s := by
  simp only [mean, div_eq_mul_inv]
  exact h.numSm.mul ((h.lsqWrap.post rt).inv h.unitSm fun z hz =>
    (K.sqrt_pos.mpr (abs_pos.mpr (h.nonnull z hz))).ne')

lemma momSm : SmoothZ (fun z => mom (vol (g z.1)) (g z.1) ξ z.2) s :=
  let p := h.tangentSm
  .smul (.mul (.const 2) h.medium.volume)
    (((p.mul h.secondSm).mul p).sub (h.numSm.smul p))

end Sheet

/-! ## Variations at a point -/

variable {x : KV 4}

lemma germ_val {E : Type} {f g : KV 4 → E} (h : f =ᶠ[nhdsZ x] g) : f x = g x :=
  mem_of_mem_nhdsZ (S := {y | f y = g y}) h

lemma dm_germ {g h : Inn} (e : g =ᶠ[nhdsZ x] h) : dm g x = dm h x := by
  ext i j k
  exact difZ_congr (e.mono fun _ h => congrArg (fun a => a j k) h) _

lemma dmom_germ (μ : KV 4 → K) (G : Inn) {u v : Inn} (e : u =ᶠ[nhdsZ x] v) :
    dMom μ G ξ u x = dMom μ G ξ v x := by
  simp only [dMom, mom, dVol, dMeanNum, dSecond, dTangent, linChrist, germ_val e, dm_germ e]

lemma atZ {A B R S : Type} [Arcs A] [AddCommGroup A] [Prices A] [PriceGroup A]
    [Arcs B] [Reps A R] [Reps B S] {u : Set A} {f : A → B}
    (h : SmoothZ f u) {a : A} (ha : a ∈ u) : HolAt f a :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.hol a ha⟩

lemma atTime {B S : Type} [Arcs B] [Reps B S] {f : K × KV 4 → B}
    (h : SmoothZ f s) (hx : (0, x) ∈ s) : HolAt (fun z => f (z, x)) 0 :=
  HolAt.comp (atZ h hx) (.pair .id (.const x))

lemma timeEventually (hg : HolAt (Function.uncurry g) (0, x)) :
    ∀ᶠ y in nhdsZ x, HolAt (fun z => g z y) 0 := by
  obtain ⟨p, h⟩ := mem_nhdsZ_iff.mp hg.eventually
  apply mem_nhdsZ_iff.mpr
  refine ⟨p, fun y hy => ?_⟩
  have k : HolAt (Function.uncurry g) (0, y) := h _ ⟨by simp, hy⟩
  exact HolAt.comp (f := fun z : K => (z, y)) k (.pair .id (.const y))

/-- Metric velocity computed through germs. -/
def Velocity (g : K → Inn) (v : Inn) (x : KV 4) : Prop :=
  ∀ᶠ y in nhdsZ x, difZ (fun z => g z y) 0 1 = v y

variable {v : Inn}

lemma Velocity.old (hv : Velocity g v x) (hg : HolAt (Function.uncurry g) (0, x)) :
    (fun y => dotM (fun z => g z y) 0) =ᶠ[nhdsZ x] v := by
  filter_upwards [timeEventually hg, hv] with y h e
  rw [dotM_zoom (niceAtM_zoom.mpr h), e]

variable [Skin.Theory]

lemma Sheet.var (h : Sheet s g ξ) (hx : (0, x) ∈ s) (hg : Good (g 0) ξ x)
    (hs : ∀ᶠ z in nhdsZ 0, (g z x).IsSymm)
    (hv : Velocity g v x) :
    HasDifZ (fun z => mom (vol (g z)) (g z) ξ x) 0 1 (dMom (vol (g 0)) (g 0) ξ v x) ∧
    HasDifZ (fun z => area (vol (g z)) (g z) ξ x) 0 1 (dArea (vol (g 0)) (g 0) ξ v x) ∧
    HasDifZ (fun z => tangent (g z) ξ x) 0 1 (dTangent (g 0) ξ v x) := by
  have d := Skin.vary hg (niceJointM_zoom.mpr (atZ h.sm hx)) ((hoodAt_zoom _).symm ▸ hs)
  have e := hv.old (atZ h.sm hx)
  have A := atTime h.momSm hx
  have B := atTime h.areaSm hx
  have C := atTime h.tangentSm hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← dmom_germ _ _ e, ← d.mom_dot, dotM_zoom (niceAtM_zoom.mpr A)]
    exact A.hasDifZ 1
  · have t := d.area_dot
    rw [dot_zoom, dArea, germ_val e] at t
    rw [dArea, ← t]
    exact B.hasDifZ 1
  · have t := d.tangent_dot
    rw [dotM_zoom (niceAtM_zoom.mpr C), dTangent, germ_val e] at t
    rw [dTangent, ← t]
    exact C.hasDifZ 1

/-! ## Radial geometry -/

lemma radial_pos_ball {p : ℝ} (hx : Low p (srad x)) {y} (hy : y ∈ kBall p x) :
    0 < srad y := by
  apply lt_of_le_of_ne (srad_nonneg y)
  intro h
  obtain ⟨q, hq, e⟩ := kBall_symm hy
  have a := price_srad_sub e
  rw [← h, sub_zero] at a
  exact hx ⟨q, hq, a⟩

lemma radial_pos (hx : 0 < srad x) : ∀ᶠ y in nhdsZ x, 0 < srad y :=
  let ⟨p, h⟩ := exists_low hx.ne'
  let ⟨q, hq⟩ := exists_gt p
  mem_nhdsZ_iff.mpr ⟨q, fun _ hy => radial_pos_ball h ⟨q, hq, hy⟩⟩

lemma formSm {u : Set (KV 4)} {p : ℝ} (h : ∀ x ∈ u, Low p (srad x)) :
    SmoothZ conormal u := by
  suffices r : RegularZ p dr u from r.smoothZ.neg
  refine ⟨⟨_, model_dr.mono ?_⟩, fun x hx => hol_dr (h x hx)⟩
  rintro y ⟨x, hx, hy⟩
  exact radial_pos_ball (h _ hx) hy

lemma nice_dr (hx : 0 < srad x) : niceV dr x :=
  let ⟨p, h⟩ := exists_low hx.ne'
  niceV_zoom.mpr ⟨p, hol_dr h⟩

lemma nice_rad (hx : 0 < srad x) : nice srad x :=
  let ⟨p, h⟩ := exists_low hx.ne'
  nice_zoom.mpr ⟨p, hol_srad h⟩

lemma formNice (hx : 0 < srad x) : niceV conormal x :=
  niceV_zoom.mpr (niceV_zoom.mp (nice_dr hx)).neg

lemma formClosed (hx : 0 < srad x) : (Jac conormal x).IsSymm := by
  have e (i j) : Jac conormal x i j = -D j (D i srad) x := by
    change D j (fun y => -dr y i) x = _
    have h := nice_dr hx i
    rw [D_neg h, D_congr h (g := D i srad)]
    rw [hood_zoom]
    exact (radial_pos hx).mono fun _ h => (D_srad h i).symm
  ext i j
  rw [Matrix.transpose_apply, e, e, D_comm (nice_rad hx)]

lemma good {G : Inn} (hx : 0 < srad x) (hm : IsMetricAt G x)
    (hn : lsq G conormal x ≠ 0) : Good G conormal x :=
  ⟨hm, formNice hx, by
    rw [hood_zoom]
    exact (radial_pos hx).mono fun _ => formClosed, hn⟩

/-! ## Parameter derivative and angular integration -/

section

variable {A B R S : Type}
  [Arcs A] [KClose A] [Reps A R]
  [AddCommGroup B] [Module K B] [Arcs B] [Prices B] [Cart B] [Reps B S]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

variable {u : Set A} {f : K × A → B}

/-- Joint regularity through the zero section gives uniform regularity
of the first variation. -/
lemma varSm (h : SmoothZ f ({0} ×ˢ u)) :
    SmoothZ (fun x => difZ (fun z => f (z, x)) 0 1) u :=
  let k := h.pre (s := u ×ˢ {0}) (.pair (.snd .id) (.fst .id)) (fun _ e => ⟨e.2, e.1⟩)
  (k.difZ_snd (.const 1)).left (fun _ e => ⟨e, rfl⟩)

/-- Pointwise derivative. -/
lemma varHas (h : SmoothZ f ({0} ×ˢ u)) {x} (hx : x ∈ u) :
    HasDifZ (fun z => f (z, x)) 0 1 (difZ (fun z => f (z, x)) 0 1) :=
  (atZ (h.left (s := {0}) (fun _ e => ⟨e, hx⟩)) rfl).hasDifZ 1

variable [IntegrationTheory] [KBridgeTheory]

lemma integralHas {μ : MeasureZ A} [μ.Finite] (h : SmoothZ f ({0} ×ˢ μ.set)) :
    HasDifZ (fun z => ∫ᶻ a, f (z, a) ∂μ) 0 1 (∫ᶻ a, difZ (fun z => f (z, a)) 0 1 ∂μ) := by
  obtain ⟨p, h⟩ := h
  refine hasDifZ_integralZ_finite_hol (f := fun z a => f (z, a)) ?_ ?_ (.disc p _) 1
  · exact fun a ha => (h.left (s := {0}) (fun _ e => ⟨e, ha⟩)).hol _ rfl
  intro z hz
  exact (h.thick.right (fun a ha =>
    ⟨(0, a), ⟨rfl, ha⟩, mem_kBall_prod.mpr ⟨hz, mem_kBall⟩⟩)).liftsOn

lemma argMean {F : K × A × KS2 → B}
    (h : SmoothZ F ({0} ×ˢ u ×ˢ Set.univ)) :
    SmoothZ (fun p => ∫ᶻ n, F (p.1, p.2, n) ∂kArea2) ({0} ×ˢ u) :=
  (h.pre (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
    (fun _ e => ⟨e.1.1, e.1.2, trivial⟩)).integralZ_finite

end

/-! ## Taking traces -/

lemma tightFace : TightZ (fun p : K × KS2 => face p.1 p.2) := by
  let fn (p : K × KV 3) := ktx p.1 ((3 : K) • p.2)
  suffices h : TightZ fn from
    h.comp_univ (.pair (.fst .id) ((tightZ_ksph_val _).comp_univ (.snd .id)))
  refine ⟨.pi ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.cases
    · exact LiftsOn.id.fst
    · exact (LiftsOn.const (3 : K)).mul (LiftsOn.id.snd.apply _)
  · intro _ h _ i
    induction i using Fin.cases
    · exact h.fst
    · exact (Arc.const (3 : K)).mul (h.snd.apply _)
  · rintro r _ p _ a ⟨q, hq, e⟩
    refine ⟨q, hq, fun i => ?_⟩
    induction i using Fin.cases
    · exact e.1
    · rename_i i
      change Price q ((3 : K) * a.2 i - 3 * p.2 i)
      rw [← mul_sub]
      simpa only [zero_add] using! (Price.ofNat 3).mul (e.2 i)

def lineSet (u : Set K) : Set (KV 4) := {x | ∃ T ∈ u, ∃ n, face T n = x}

lemma line_mem {u : Set K} {T} (h : T ∈ u) (n) : face T n ∈ lineSet u :=
  ⟨T, h, n, rfl⟩

def faceRange (u : Set K) : Set (K × KV 4) := {0} ×ˢ lineSet u

def traceRange (u : Set K) : Set (K × K × KS2) := {0} ×ˢ u ×ˢ Set.univ

variable {u : Set K}

section
variable {A R : Type} [Reps A R] [Arcs A] {f : K × KV 4 → A}

lemma traceSm (h : SmoothZ f (faceRange u)) :
    SmoothZ (fun t => f (t.1, face t.2.1 t.2.2)) (traceRange u) :=
  h.pre (.pair (.fst .id) (tightFace.comp_univ (.snd .id)))
    (fun _ e => ⟨e.1, line_mem e.2.1 _⟩)

lemma faceSm {T : K} (h : SmoothZ f (faceRange {T})) :
    SmoothZ (fun n => f (0, face T n)) Set.univ :=
  (traceSm h).pre (.pair (.const 0) (.pair (.const T) .id)) (fun _ _ => ⟨rfl, rfl, trivial⟩)

lemma angSm {F : KS2 → A} (h : SmoothZ F Set.univ) :
    SmoothZ (fun t => F t.2.2) (traceRange u) :=
  h.pre (.snd (.snd .id)) (fun _ _ => trivial)

end

lemma axisSm : SmoothZ (fun n => axis (face 0 n)) Set.univ := by
  have h := (tightFace.comp_univ (s := Set.univ) (.pair (.const 0) .id)).smoothZ
  apply SmoothZ.pi
  intro i
  fin_cases i
  · exact .const _
  · exact (h.apply 2).neg
  · exact h.apply 1
  · exact .const _

lemma spokeSm : SmoothZ (fun n : KS2 => ktx 0 n.1) Set.univ := by
  apply SmoothZ.pi; intro i
  induction i using Fin.cases
  · exact .const _
  exact SmoothZ.id'.ksph_val.apply _

lemma tangSm : SmoothZ tang Set.univ :=
  (SmoothZ.const 1).sub (outerSm spokeSm spokeSm)

/-! ## Smooth families of adjustments and work densities -/

/-- A regular family of instantaneous adjustments (two scalar knobs
and the conformal factor), in the family parameter and spacetime.
We require regularity near z = 0, time in u. -/
def Wire (u : Set K) (a : K → K → Knob) : Prop :=
  SmoothZ (fun r => Knob.point r.2.2 (a r.1 r.2.1)) (traceRange u)

variable {a b : K → K → Knob}

namespace Wire

lemma add (ha : Wire u a) (hb : Wire u b) : Wire u (a+b) :=
  SmoothZ.add ha hb

lemma sub (ha : Wire u a) (hb : Wire u b) : Wire u (a-b) :=
  SmoothZ.sub ha hb

lemma linear (ha : Wire u a) (hb : Wire u b) : Wire u (fun z => a z + z • b z) :=
  SmoothZ.add ha (.smul (.fst .id') hb)

lemma const {c : Knob} (h : SmoothZ c.1 Set.univ) : Wire u (fun _ _ => c) :=
  .pair (angSm h) (.const c.2)

lemma dframeSm (ha : Wire u a) :
    SmoothZ (fun r => dframe (a r.1 r.2.1) r.2.2) (traceRange u) :=
  let h := SmoothZ.snd ha
  outerSm ((h.fst.smul (.const dt)).add (h.snd.smul (angSm axisSm))) (.const dt)

lemma frameSm (ha : Wire u a) :
    SmoothZ (fun r => frame (a r.1 r.2.1) r.2.2) (traceRange u) :=
  .add (angSm tangSm) (ha.sub (const (c := stand) (.const 0))).dframeSm

lemma at_time (ha : Wire u a) {T : K} (ht : T ∈ u) :
    SmoothZ (a 0 T).1 Set.univ :=
  (SmoothZ.fst ha).pre (.pair (.const 0) (.pair (.const T) .id))
    (fun _ _ => ⟨rfl, ht, trivial⟩)

variable [IntegrationTheory] [KBridgeTheory]

lemma of_collect (F : K → K → Knob → KS2 → K)
    (h : ∀ c : Knob, SmoothZ c.1 Set.univ →
      SmoothZ (fun r => F r.1 r.2.1 c r.2.2) (traceRange u)) :
    Wire u (fun z T => collect (F z T)) :=
  let ha := argMean (h (0, 1, 0) (.const 0))
  let hb := argMean (h (0, 0, 1) (.const 0))
  .pair (h (1, 0, 0) (.const 1))
    ((ha.pair hb).pre (.pair (.fst .id) (.fst (.snd .id))) (fun _ e => ⟨e.1, e.2.1⟩))

end Wire

/-- Regular data at T = 0 for the pilot terms of the work density. -/
def PanelZero (p : Pilot) : Prop :=
  Sheet (faceRange {0}) (fun _ => p.g) conormal

namespace PanelZero

variable {p : Pilot} (hp : PanelZero p)
include hp

lemma gSm : SmoothZ (fun r => p.g (face 0 r.2.2)) (traceRange u) :=
  angSm (faceSm (Sheet.sm hp))

lemma pinSm (ha : Wire u a) :
    SmoothZ (fun r => pin p (a r.1 r.2.1) r.2.2) (traceRange u) :=
  .smul (.add (.const 1) (.fst ha)) (((trSm ha.frameSm).mul hp.gSm).mul ha.frameSm)

lemma dpinSm (ha : Wire u a) (hb : Wire u b) :
    SmoothZ (fun r => dpin p (a r.1 r.2.1) (b r.1 r.2.1) r.2.2) (traceRange u) :=
  let A := ha.frameSm
  let B := hb.dframeSm
  let C := (trSm A).mul hp.gSm
  .add (.smul (.fst hb) (C.mul A))
    (.smul (.add (.const 1) (.fst ha)) ((((trSm B).mul hp.gSm).mul A).add (C.mul B)))

lemma plasticSm (hg : Sheet (faceRange u) g conormal) :
    SmoothZ (fun r => plastic p (g r.1) r.2.1 r.2.2) (traceRange u) :=
  let H := faceSm (Sheet.meanSm hp)
  .add (traceSm hg.momSm) (.smul (.mul (.mul (.const (4/3)) (angSm H)) (traceSm hg.areaSm))
    (traceSm hg.tangentSm))

lemma fieldSm (hg : Sheet (faceRange u) g conormal) (ha : Wire u a) (hb : Wire u b) :
    SmoothZ (fun r => field p (g r.1) (a r.1 r.2.1) (b r.1 r.2.1) r.2.1 r.2.2) (traceRange u) :=
  .mul (.const 9) (pairSm (hp.plasticSm hg) (hp.dpinSm ha hb))

variable [IntegrationTheory] [KBridgeTheory]

lemma draftWire (hg : Sheet (faceRange u) g conormal) (ha : Wire u a) :
    Wire u (fun z T => draft p (g z) (a z T) T) := by
  simp only [draft]
  apply Wire.of_collect
  intro c hc
  exact hp.fieldSm (b := fun _ _ => c) hg ha (Wire.const (c := c) hc)

lemma msgWire (hg : Sheet (faceRange u) g conormal) (ha : Wire u a) :
    Wire u (fun z T => msg p (g z) (a z T) T) :=
  let j := (hp.draftWire hp (Wire.const (c := stand) (.const 0))).at_time
    (T := 0) (Set.mem_singleton _)
  (hp.draftWire hg ha).sub (Wire.const (c := draft p p.g stand 0) j)

end PanelZero

/-! ## Adjustment velocities -/

section Speeds

variable {t : K}

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : K → A} {x : A} {c : K → K} {d : K}

lemma dLeftAdd (a : A) (h : HasDifZ f t 1 x) :
    HasDifZ (fun z => a + f z) t 1 x := by
  simpa only [zero_add] using (HasDifZ.const a).add h

lemma dSubRight (h : HasDifZ f t 1 x) (a : A) :
    HasDifZ (fun z => f z - a) t 1 x := by
  simpa only [sub_zero] using h.sub (.const a)

lemma dScale (r : K) (h : HasDifZ f t 1 x) :
    HasDifZ (fun z => r • f z) t 1 (r • x) := by
  simpa only [zero_smul, zero_add] using (HasDifZ.const r).smul h

lemma dScaled (h : HasDifZ c t 1 d) (a : A) :
    HasDifZ (fun z => c z • a) t 1 (d • a) := by
  simpa only [smul_zero, add_zero] using h.smul (.const a)

lemma dLine (a b : A) : HasDifZ (fun z : K => a + z • b) t 1 b := by
  simpa only [one_smul] using dLeftAdd a (dScaled (HasDifZ.id (x := t)) b)

end

variable {f g : K → KMat 4 4} {A B : KMat 4 4}

lemma dLeftMul (M : KMat 4 4) (h : HasDifZ f t 1 A) :
    HasDifZ (fun z => M * f z) t 1 (M * A) := by
  simpa only [zero_mul, zero_add] using (HasDifZ.const M).mul h

lemma dRightMul (h : HasDifZ f t 1 A) (M : KMat 4 4) :
    HasDifZ (fun z => f z * M) t 1 (A * M) := by
  simpa only [mul_zero, add_zero] using h.mul (.const M)

lemma dTr (h : HasDifZ f t 1 A) :
    HasDifZ (fun z => (f z)ᵀ) t 1 Aᵀ :=
  h.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap

lemma dEntry (h : HasDifZ f t 1 A) (i j) :
    HasDifZ (fun z => f z i j) t 1 (A i j) :=
  (HasDifZ.apply (f := fun z i j => f z i j) h i).apply j

lemma dPair (hf : HasDifZ f t 1 A) (hg : HasDifZ g t 1 B) :
    HasDifZ (fun z => EE.pair (f z) (g z)) t 1
      (EE.pair A (g t) + EE.pair (f t) B) := by
  simp only [EE.pair, ← Finset.sum_add_distrib]
  exact .sum fun i _ => .sum fun j _ => (dEntry hf i j).mul (dEntry hg i j)

lemma dOuterLeft {V : K → KV 4} {x} (h : HasDifZ V t 1 x) (y : KV 4) :
    HasDifZ (fun z => Matrix.vecMulVec (V z) y) t 1 (Matrix.vecMulVec x y) :=
  h.linear {
    toFun := fun v => Matrix.vecMulVec v y
    map_add' := by intros; ext; simp [Matrix.vecMulVec_apply, add_mul]
    map_smul' := by intros; ext; simp
  }

/-- Velocity of the knobs (pointwise in angle). -/
def Dial (a : K → Knob) (t : K) (b : Knob) : Prop :=
  ∀ n, HasDifZ (fun z => (a z).point n) t 1 (b.point n)

namespace Dial

variable {a : K → Knob} {b : Knob}

lemma line (a b : Knob) : Dial (fun z => a + z • b) t b :=
  fun n => dLine (a.point n) (b.point n)

lemma sub_const (h : Dial a t b) (c : Knob) : Dial (fun z => a z - c) t b :=
  fun n => dSubRight (h n) (c.point n)

lemma dframeHas (h : Dial a t b) (n : KS2) :
    HasDifZ (fun z => dframe (a z) n) t 1 (dframe b n) :=
  dOuterLeft ((dScaled (h n).snd.fst dt).add (dScaled (h n).snd.snd _)) dt

lemma frameHas (h : Dial a t b) (n : KS2) :
    HasDifZ (fun z => frame (a z) n) t 1 (dframe b n) :=
  dLeftAdd _ ((h.sub_const stand).dframeHas n)

lemma pinHas (h : Dial a t b) (p : Pilot) (n : KS2) :
    HasDifZ (fun z => pin p (a z) n) t 1 (dpin p (a t) b n) :=
  let A := h.frameHas n
  (dLeftAdd (1 : K) (h n).fst).smul ((dRightMul (dTr A) _).mul A)

variable [IntegrationTheory] [KBridgeTheory]

lemma of_collect {F : K → Knob → KS2 → K} {G : Knob → KS2 → K}
    (hf : ∀ c : Knob, SmoothZ c.1 Set.univ →
      SmoothZ (fun p => F p.1 c p.2) ({0} ×ˢ Set.univ))
    (hd : ∀ c n, HasDifZ (fun z => F z c n) 0 1 (G c n)) :
    Dial (fun z => collect (F z)) 0 (collect G) := by
  have h (c : Knob) (hc : SmoothZ c.1 Set.univ) :
      HasDifZ (fun z => integralZ kArea2 (F z c)) 0 1 (integralZ kArea2 (G c)) := by
    rw [show G c = _ from (funext fun n => (hd c n).difZ).symm]
    exact integralHas (μ := kArea2) (f := fun p => F p.1 c p.2)
      ((hf c hc).mono (fun _ e => ⟨e.1, trivial⟩))
  exact fun n => (hd (1, 0, 0) n).pair ((h (0, 1, 0) (.const 0)).pair (h (0, 0, 1) (.const 0)))

end Dial
end Speeds

/-! ## Integrating the work densities -/

def Rows (F : Knob → KS2 → K) : Prop :=
  ∀ c n, F c n =
    F (1, 0, 0) n * c.1 n + F (0, 1, 0) n * c.2.1 + F (0, 0, 1) n * c.2.2

lemma Rows.payment {F : Knob → KS2 → K} (h : Rows F) (c : Knob) :
    pair (collect F) c = integralZ kArea2 (F c) := by
  rw [funext (h c), integralZ_add, integralZ_add, integralZ_mul_const, integralZ_mul_const]
  rfl

lemma Rows.dif {F : K → Knob → KS2 → K} {G : Knob → KS2 → K}
    (h : ∀ z, Rows (F z)) (hd : ∀ c n, HasDifZ (fun z => F z c n) 0 1 (G c n)) : Rows G := by
  intro c n
  have scale (x : Knob) (a : K) : HasDifZ (fun z => F z x n * a) 0 1 (G x n * a) :=
    dScaled (hd x n) a
  rw [← (hd c n).difZ, funext (fun z => h z c n)]
  exact (((scale _ _).add (scale _ _)).add (scale _ _)).difZ

lemma Rows.y_cost {F : Knob → KS2 → K} (h : Rows F) (r : K) (n) :
    F (0, r, 0) n = F (0, 1, 0) n * r := by
  rw [h (0, r, 0)]
  simp

lemma Rows.z_cost {F : Knob → KS2 → K} (h : Rows F) (r : K) (n) :
    F (0, 0, r) n = F (0, 0, 1) n * r := by
  rw [h (0, 0, r)]
  simp

lemma dpin_add (p : Pilot) (a b c : Knob) (n : KS2) :
    dpin p a (b+c) n = dpin p a b n + dpin p a c n := by
  have e : dframe (b+c) n = dframe b n + dframe c n := by
    unfold dframe
    simp only [Prod.snd_add, Prod.fst_add, add_smul, Matrix.add_vecMulVec]
    abel
  simp only [dpin, Prod.fst_add, Pi.add_apply, add_smul, e, Matrix.transpose_add, add_mul, mul_add,
    smul_add]
  abel

lemma dpin_smul (p : Pilot) (a b : Knob) (t : K) (n : KS2) :
    dpin p a (t • b) n = t • dpin p a b n := by
  have e : dframe (t • b) n = t • dframe b n := by
    unfold dframe
    simp only [Prod.smul_snd, Prod.smul_fst, smul_assoc, ← smul_add, Matrix.smul_vecMulVec]
  simp only [dpin, e, Prod.smul_fst, Pi.smul_apply, Matrix.transpose_smul, smul_mul_assoc,
    mul_smul_comm, smul_assoc]
  rw [← smul_add, smul_comm _ t, ← smul_add]

lemma dpin_eq (p : Pilot) (a b c : Knob) (n : KS2) (he : b.point n = c.point n) :
    dpin p a b n = dpin p a c n := by
  obtain ⟨e, f⟩ := Prod.mk.inj he
  simp only [dpin, dframe, e, f]

lemma field_rows (p : Pilot) (g : Inn) (a : Knob) (T : K) :
    Rows (fun c => field p g a c T) := by
  intro c n
  let d : Knob := c.1 n • (1, 0, 0) + c.2.1 • (0, 1, 0) + c.2.2 • (0, 0, 1)
  have he : c.point n = d.point n := by simp [Knob.point, d, Prod.smul_mk]
  simp only [field]
  rw [dpin_eq _ _ c d n he]
  simp only [d, dpin_add, dpin_smul, EE.pair_eq_trace, mul_add, mul_smul_comm, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  ring

lemma collect_add (F G : Knob → KS2 → K) :
    collect (fun c n => F c n + G c n) = collect F + collect G := by
  simp only [collect, integralZ_add]
  rfl

lemma collect_scale (t : K) (F : Knob → KS2 → K) :
    collect (fun c n => t * F c n) = t • collect F := by
  simp only [collect, integralZ_const_mul]
  rfl

/-! ## Tangential algebra -/

/-- A transverse tensor. -/
structure Both (v : KV 4) (M : KMat 4 4) : Prop where
  right : M *ᵥ v = 0
  left : Mᵀ *ᵥ v = 0

namespace Both
open Matrix

variable {v : KV 4} {M N : KMat 4 4}

lemma add (h : Both v M) (k : Both v N) : Both v (M + N) := by
  constructor <;> simp only [transpose_add, add_mulVec, h.left, h.right, k.left, k.right, zero_add]

lemma sub (h : Both v M) (k : Both v N) : Both v (M - N) := by
  constructor <;> simp only [transpose_sub, sub_mulVec, h.left, h.right, k.left, k.right, sub_zero]

lemma smul (h : Both v M) (t : K) : Both v (t • M) := by
  constructor <;> simp only [transpose_smul, smul_mulVec, h.left, h.right, smul_zero]

lemma neg (h : Both v M) : Both v (-M) := neg_one_smul K M ▸ h.smul (-1)

lemma sand (h : Both v M) (B : KMat 4 4) (k : Both v N) :
    Both v (M * B * N) := by
  constructor <;>
    simp only [transpose_mul, ← mulVec_mulVec, h.left, k.right, mulVec_zero]

lemma neg_arg (h : Both (-v) M) : Both v M := by
  constructor
  · simpa [mulVec_neg] using h.right
  · simpa [mulVec_neg] using h.left

lemma tan_side {n : KS2} (h : Both (ktx 0 n.1) M) :
    M * tang n = M ∧ tang n * M = M := by
  simp only [tang, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, h.right, h.left,
    zero_vecMulVec, vecMulVec_zero, sub_zero, and_self]

end Both

section

open Matrix

lemma pair_transfer (A B C : KMat 4 4) :
    EE.pair A (Bᵀ * C * B) = EE.pair (B * A * Bᵀ) C := by
  rw [EE.pair_eq_trace, EE.pair_eq_trace, transpose_mul, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc, trace_mul_comm _ B]
  simp only [Matrix.mul_assoc]

lemma Both.pair_cut {n : KS2} {M : KMat 4 4} (h : Both (ktx 0 n.1) M) (B : KMat 4 4) :
    EE.pair M (cut n B) = EE.pair M B := by
  have e : (tang n)ᵀ = tang n := by
    simp only [tang, transpose_sub, transpose_one, transpose_vecMulVec]
  have k := pair_transfer M (tang n) B
  rw [e, h.tan_side.2, h.tan_side.1] at k
  exact k

lemma pair_add (A B C : KMat 4 4) :
    EE.pair (A+B) C = EE.pair A C + EE.pair B C := by
  simp only [EE.pair_eq_trace, transpose_add, Matrix.add_mul, trace_add]

lemma pair_sub (A B C : KMat 4 4) :
    EE.pair (A-B) C = EE.pair A C - EE.pair B C := by
  simp only [EE.pair_eq_trace, transpose_sub, Matrix.sub_mul, trace_sub]

lemma pair_smul (t : K) (A B : KMat 4 4) : EE.pair (t • A) B = t * EE.pair A B := by
  simp only [EE.pair_eq_trace, transpose_smul, smul_mul_assoc, trace_smul, smul_eq_mul]

lemma pair_smul_right (t : K) (A B : KMat 4 4) : EE.pair A (t • B) = t * EE.pair A B := by
  rw [EE.pair_comm, pair_smul, EE.pair_comm]

variable {G : Inn} (h : Good G ξ x)
include h

lemma tangent_symm : (tangent G ξ x)ᵀ = tangent G ξ x := by
  simp only [tangent, transpose_sub, transpose_smul, transpose_vecMulVec, h.metric.isSymm.inv.eq]

lemma tangent_both : Both (ξ x) (tangent G ξ x) := by
  suffices e : tangent G ξ x *ᵥ ξ x = 0 from ⟨e, by rw [tangent_symm h, e]⟩
  simp only [tangent, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  rw [dotProduct_comm]
  erw [inv_smul_smul₀ h.nonnull]
  exact sub_self _

lemma tangent_metric :
    tangent G ξ x * G x =
      1 - (lsq G ξ x)⁻¹ • vecMulVec (w G ξ x) (ξ x) := by
  let d := h.metric.det_ne.isUnit
  simp only [tangent, Matrix.sub_mul, nonsing_inv_mul _ d, smul_mul_assoc, vecMulVec_mul]
  rw [← mulVec_transpose, h.metric.isSymm.eq]
  rw [show G x *ᵥ w G ξ x = ξ x by rw [w, mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec]]

lemma left_project {B : KMat 4 4} (hb : Both (ξ x) B) :
    tangent G ξ x * G x * B = B := by
  rw [tangent_metric h, Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc, vecMulVec_mul,
      ← mulVec_transpose, hb.left, vecMulVec_zero, smul_zero, sub_zero]

lemma tangent_trace : EE.pair (tangent G ξ x) (G x) = 3 := by
  rw [EE.pair_eq_trace, tangent_symm h, tangent_metric h, trace_sub, trace_one, trace_smul,
    smul_eq_mul, trace_vecMulVec]
  rw [dotProduct_comm]
  change _ - (lsq G ξ x)⁻¹ * lsq G ξ x = _
  rw [inv_mul_cancel₀ h.nonnull]
  norm_num

variable (μ : KV 4 → K)

lemma mom_both : Both (ξ x) (mom μ G ξ x) :=
  let b := tangent_both h
  ((b.sand _ b).sub (b.smul _)).smul _

lemma dtangent_both (v : Inn) : Both (ξ x) (dTangent G ξ v x) :=
  ((tangent_both h).sand _ (tangent_both h)).neg

lemma dmom_both (v : Inn) : Both (ξ x) (dMom μ G ξ v x) :=
  let b := tangent_both h
  let c := dtangent_both h v
  (mom_both h _).add ((((((c.sand _ b).add (b.sand _ b)).add (b.sand _ c)).sub
    (b.smul _)).sub (c.smul _)).smul _)

lemma mom_trace : EE.pair (mom μ G ξ x) (G x) = -4 * area μ G ξ x * mean G ξ x := by
  let P := tangent G ξ x
  let B := second G ξ x
  have k := pair_transfer B P (G x)
  rw [tangent_symm h, left_project h (tangent_both h), EE.pair_comm B] at k
  change meanNum G ξ x = EE.pair _ _ at k
  have e : unitLen G ξ x ≠ 0 := (K.sqrt_pos.mpr (abs_pos.mpr h.nonnull)).ne'
  simp only [mom, pair_smul, pair_sub, tangent_trace h, area, mean]
  rw [← k]
  field_simp
  ring

end

/-! ## Stability of nondegeneracy -/

section

variable {E R : Type} [Reps E R] [Arcs E] [KClose E] [KModel E] {v : Set E}

lemma Wrap.nz {f : K × E → K}
    (w : Wrap ({0} ×ˢ v) f) (h : SmoothZ f ({0} ×ˢ v))
    (h0 : ∀ p ∈ {0} ×ˢ v, f p ≠ 0) :
    ∀ᶠ z in nhdsZ 0, ∀ y ∈ v, f (z, y) ≠ 0 := by
  obtain ⟨a, l⟩ := SmoothZ.id'.exists_low (w.image h.liftsOn) (Set.forall_mem_image.2 h0)
  obtain ⟨q, t⟩ := (w.uniform h a).exists
  obtain ⟨p, hp⟩ := exists_gt q
  apply mem_nhdsZ_iff.mpr
  refine ⟨p, fun z hz y hy e => ?_⟩
  have i : (0, y) ∈ ({0} : Set K) ×ˢ v := ⟨rfl, hy⟩
  have j : High a (f (z, y) - f (0, y)) :=
    t _ i (mem_kBall_prod.mpr ⟨⟨p, hp, hz⟩, mem_kBall⟩)
  apply l _ (Set.mem_image_of_mem f i)
  simpa only [e, sub_zero] using j.sub_symm

end

variable {v : Set (KV 4)}

lemma Medium.nz (h : Medium ({0} ×ˢ v) g) :
    ∀ᶠ z in nhdsZ 0, ∀ x ∈ v, (g z x).det ≠ 0 :=
  (h.wrap.post Matrix.det).nz (detSm h.sm) h.det

lemma Sheet.nz (h : Sheet ({0} ×ˢ v) g ξ) :
    ∀ᶠ z in nhdsZ 0, ∀ x ∈ v, lsq (g z) ξ x ≠ 0 :=
  h.lsqWrap.nz h.lsqSm h.nonnull

/-! ## Single point lemmas -/

/-- A symmetric perturbation. -/
structure Soft (G : Inn) (x : KV 4) : Prop where
  sm : SmoothZ G {x}
  symm : ∀ᶠ y in nhdsZ x, (G y).IsSymm

/-- Point conditions for applying skin identities. -/
structure Ripe (G : Inn) (x : KV 4) : Prop extends Soft G x where
  radius : 0 < srad x
  det : (G x).det ≠ 0
  nonnull : lsq G conormal x ≠ 0

namespace Ripe

variable {G H : Inn}

lemma goodAt (h : Ripe G x) : Good G conormal x :=
  good h.radius
    ⟨niceM_zoom.mpr (atZ h.sm rfl), by rw [hood_zoom]; exact h.symm, h.det⟩ h.nonnull

lemma line (h : Ripe G x) (k : Soft H x) :
    Sheet ({0} ×ˢ {x}) (fun z => G+z • H) conormal where
  sm :=
    .add (h.sm.pre_snd (fun _ e => e.2))
      (.smul (.fst .id') (k.sm.pre_snd (fun _ e => e.2)))
  det := by
    rintro ⟨z, y⟩ ⟨(e : z = 0), (f : y = x)⟩
    simpa only [e, f, zero_smul, add_zero] using h.det
  nonnull := by
    rintro ⟨z, y⟩ ⟨(e : z = 0), (f : y = x)⟩
    simpa only [e, f, zero_smul, add_zero] using h.nonnull
  form :=
    let ⟨_, m⟩ := exists_low h.radius.ne'
    (formSm (u := {x}) (fun _ e => (Set.mem_singleton_iff.mp e).symm ▸ m)).pre_snd
      (fun _ e => e.2)
  wrap := Wrap.compact ((CompactZ.singleton _).prod (CompactZ.singleton _))

lemma along (h : Ripe G x) (k : Soft H x) :
    ∀ᶠ z in nhdsZ (0 : K), Ripe (G+z • H) x := by
  have s := h.line k
  filter_upwards [s.medium.nz, s.nz] with z d n
  refine ⟨⟨h.sm.add ((SmoothZ.const z).smul k.sm), ?_⟩, h.radius, d x rfl, n x rfl⟩
  filter_upwards [h.symm, k.symm] with y a b
  exact a.add (b.smul z)

def momentum (G : Inn) (x : KV 4) : KMat 4 4 :=
  mom (vol G) G conormal x

lemma momHas (h : Ripe G x) (k : Soft H x) :
    HasDifZ (fun z : K => momentum (G+z • H) x) 0 1 (dMom (vol G) G conormal H x) := by
  have i := ((h.line k).var (x := x) ⟨rfl, rfl⟩ (by simpa using h.goodAt)
    ((h.along k).mono fun _ m => m.goodAt.metric.isSymm)
    (v := H) (.of_forall fun y => (dLine (G y) (H y)).difZ)).1
  simpa only [zero_smul, add_zero] using! i

variable {G' H' : Inn} {φ : KV 4 → KV 4}

/-- Differentiated coordinate change for the unadjusted momentum. -/
lemma dmom_transfer (hφ : niceV φ x) (hd : (Jac φ x).det ≠ 0) {c b : K} (hc : 0 < c) (hb : 0 < b)
    (ht : Touch conormal conormal φ b x)
    (h : Ripe G (φ x)) (h' : Ripe G' x) (k : Soft H (φ x)) (k' : Soft H' x)
    (hg : ∀ᶠ y in nhdsZ x, G' y = c^2 • ((Jac φ y)ᵀ * G (φ y) * Jac φ y))
    (hk : ∀ᶠ y in nhdsZ x, H' y = c^2 • ((Jac φ y)ᵀ * H (φ y) * Jac φ y)) :
    Jac φ x * dMom (vol G') G' conormal H' x * (Jac φ x)ᵀ =
      (|(Jac φ x).det| / b) • dMom (vol G) G conormal H (φ x) := by
  let J := Jac φ x
  rw [← (dRightMul (dLeftMul J (h'.momHas k')) Jᵀ).difZ,
      ← (dScale _ (h.momHas k)).difZ]
  refine difZ_congr ?_ 1
  filter_upwards [h.along k] with z hz
  have t := (Skin.covariance (g' := G'+z • H') hz.goodAt h'.goodAt.nice hφ hd hc hb ?_ ht).mom_eq
  · rw [Fintype.card_fin,
      show |J.det| * c^4 / (c^4*b) = |J.det| / b by field_simp] at t
    exact t
  · rw [hood_zoom]
    filter_upwards [hg, hk] with y g l
    simp only [Pi.add_apply, Pi.smul_apply, g, l, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      smul_add]
    rw [smul_comm z]

end Ripe

open Matrix

lemma minv_scale (c : K) (M : KMat 4 4) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases h : c = 0
  · simp [h]
  have d : (c • (1 : KMat 4 4))⁻¹ = c⁻¹ • 1 := by
    apply inv_eq_left_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ h, one_smul, Matrix.one_mul]
  rw [show c • M = (c • (1 : KMat 4 4)) * M by rw [smul_mul_assoc, Matrix.one_mul],
    Matrix.mul_inv_rev, d, mul_smul_comm, Matrix.mul_one]

/-- The squared conormal length changes by a square under a scaled
pullback. Here the conormal multiplier is `b`. -/
lemma lsq_pull {J : KMat 4 4} {y : KV 4} {G G' : Inn} {b c : K}
    (hJ : J.det ≠ 0)
    (h : G' x = c^2 • (Jᵀ * G y * J)) (hv : Jᵀ *ᵥ conormal y = b • conormal x) :
    b^2 * lsq G' conormal x = (c^2)⁻¹ * lsq G conormal y := by
  have d := hJ.isUnit
  have d' : IsUnit Jᵀ.det := by rw [det_transpose]; exact d
  calc
    _ = (b • conormal x) ⬝ᵥ (G' x)⁻¹ *ᵥ (b • conormal x) := by
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]
      rfl
    _ = _ := by
      rw [← hv, h, minv_scale, Matrix.mul_inv_rev, Matrix.mul_inv_rev, smul_mulVec, dotProduct_smul,
        mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ d', Matrix.mul_one,
        mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv _ d, Matrix.one_mul]
      rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Surf
