module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKCurlbackAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.FluxTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Weyl fields and gauge primitives

## Returning a Weyl field

Use the local Cartan identities and cylinder geometry; control widths via peeling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix
open WCart

variable [Zoom]

section Coordinates

open Cal
variable [Cal.ZoomTheory] [Hyp.ZoomAPI]

lemma stereod
    {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {x} (hx : x ∈ KESU.half) {f : V4 K → E} (hf : nice f (KESU.stereo x))
    (i : Fin 4) :
    kEderiv i (f ∘ KESU.stereo) x = ∑ j, Hyp.frame (KESU.stereo x) j i • D j f (KESU.stereo x) := by
  let y := KESU.stereo x
  have e : (f ∘ KESU.stereo) ∘ KESU.unstereo = f := by
    funext u; simp only [Function.comp_apply, KESU.stereo_unstereo]
  have g := Hyp.kEderiv_unstereo (f := f ∘ KESU.stereo) (x := y) (e.symm ▸ hf) i
  rw [e, show KESU.unstereo y = x from KESU.unstereo_stereo x (KESU.low_denom hx).ne_zero] at g
  exact g.trans (difZ_eq_sum_D hf _)

lemma fdM_stereo {x} (hx : x ∈ KESU.half) {f : V4 K → WCart.M3 KC}
    (hf : niceM f (KESU.stereo x)) :
    TT.kJet (f ∘ KESU.stereo) x = fdM f (KESU.stereo x) := by
  funext i
  rw [TT.kJet, stereod hx (niceM_zoom.mp hf)]
  ext i' j' : 1
  unfold fdM fd
  rw [Matrix.of_apply]
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => congrArg (Hyp.frame (KESU.stereo x) k i • ·) (hf.difZ_D k i' j'))

lemma fd_unstereo_aux [KmanTheory] {f : KESU → KC} {x}
    (hx : x ∈ kTube) (hf : ∃ p, Hol f (kBall p (KESU.unstereo x))) (i) :
    fd (f ∘ KESU.unstereo) x i = kEderiv i f (KESU.unstereo x) := by
  have g : nice (f ∘ KESU.unstereo) x := by
    obtain ⟨p, hp⟩ := hf
    have le := le_max_left (0 : ℝ) p
    exact ⟨_, hp.comp ((tightZ_kesu_unstereo.regularZ le).hol _ hx)
      (fun _ hy => kBall_anti (le_max_right ..) (tightZ_kesu_unstereo.mapsTo le x hx hy))⟩
  rw [Hyp.kEderiv_unstereo g, difZ_eq_sum_D g]
  rfl

end Coordinates

lemma z_put_zero (t : K) (u : KS2) : z (put t u.1) = 0 := by
  simp [z, Collar.factor, u.2]
  norm_num

lemma unstereo_put [Hyp.ZoomAPI] (t : K) (u : KS2) :
    KESU.unstereo (put t u.1) = (t, KS3.equator u) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [Hyp.val_kUnstereo, z_put_zero]
  congr 1
  simp [Hyp.spatial, Collar.factor, u.2]
  norm_num

omit [Zoom] in
private lemma mirrorO_equator (u : S2) (i j : Fin 3) :
    -S3.rotate (S3.equator u)⁻¹ i j =
      (if i = j then 1 else 0) - 2 * (u.val i * u.val j) := by
  have e := ESU.mirrorO_wall (p := (0, S3.equator u)) (S3.z_equator u) (Pi.single j 1)
  have a := congrFun e i
  simp [ESU.mirrorO, S3.xyz_equator] at a
  rw [a, Pi.single_apply]
  ring

open Ultra in
lemma flipO_equator (u : KS2) :
    KS3.mirror (KS3.equator u) = KS3.equator u ∧
    TT.kFlipO (KS3.equator u) = refM (algebraMap K KC ∘ u.1) := by
  obtain ⟨v, h⟩ := exists_reads u
  refine ⟨h.equator.ks3_mirror.eq h.equator (.of_forall (S3.mirror_equator _)), ?_⟩
  ext i j : 1
  have r : Reads (if i = j then (1 : K) else 0) (if i = j then 1 else 0) := by
    split
    · exact .one
    · exact .zero
  have e := (h.equator.ks3_inv.rotate_entry i j).neg.eq
    (r.sub ((Reads.ofNat 2).mul
      ((h.ksph_val.apply i).mul (h.ksph_val.apply j))))
    (.of_forall (mirrorO_equator _ _ _))
  rw [TT.kFlipO, Matrix.map_apply, Matrix.neg_apply, e]
  simp [refM, Matrix.one_apply, Matrix.vecMulVec, apply_ite KC.ofK]

lemma tube_side {x} : ∀ᶠ y in side x, y ∈ kTube :=
  side_pos.mono fun y hy => (kTube_iff y).mpr hy.le

lemma tube_pos {x} (hx : x ∈ kTube) : 0 ≤ z x := (kTube_iff _).mp hx

lemma put_tube (t : K) (u : KS2) : put t u.1 ∈ kTube :=
  (kTube_iff _).mpr (z_put_zero _ _).ge

open Cal

section Fabric

variable {E Re : Type} [Field E] [Algebra K E]
  [Prices E] [Arcs E] [Reps E Re]

/-- A compact smooth symmetric tensor in zoom calculus. -/
structure Fabric (h : Disk K E) : Prop where
  smooth : SmoothZ h kTube
  symm : ∀ x ∈ kTube, (h x).IsSymm

namespace Fabric

variable {h H : Disk K E}

omit [Algebra K E] [Prices E] in
lemma zero : Fabric (0 : Disk K E) where
  smooth := (RegularZ.const (r := 0) 0).smoothZ
  symm _ _ := rfl

lemma nice (f : Fabric h) {x} (hx : x ∈ kTube) : niceM h x := by
  obtain ⟨p, hp⟩ := f.smooth
  exact niceM_zoom.mpr ⟨_, hp.hol _ hx⟩

lemma sym (f : Fabric h) {x} (hx : x ∈ kTube) : SymSide h x :=
  ⟨f.nice hx, tube_side.mono f.symm⟩

variable [Cal.ZoomTheory] [Cal.Laws K E] [Cal.Factor K E] [Collar.Theory]

lemma order (f : Fabric h) (q : ∀ t (v : KS2), Quiet h t v.1)
    {x} (hx : x ∈ kTube) : OrderM 3 h x := by
  refine OrderM.of_vanish (f.nice hx) (Eventually.of_forall fun y hy => ?_)
  let v : KS2 := ⟨_, z_eq_zero.mp hy⟩
  exact (q _ v).vanish v.2 (f.nice (put_tube _ v))

variable [Algebra ℚ E] [FG.Theory] [Hyp.ZoomAPI]

lemma wall_normal (f : Fabric h) (b : Fabric H)
    (eqn : ∀ x ∈ kTube, dB z (base E) h x = z x ^ 4 • H x)
    (rad : ∀ t (v : KS2), RadialVar3 h t v.1)
    (w : ∀ t (v : KS2), wall h t v.1 = 0)
    (t : K) (u : KS2) : Quiet h t u.1 ∧ CubicTF (base E) h t u.1 :=
  quiet_solution u.2 (f.sym (put_tube t u)) (b.nice (put_tube t u))
    (tube_side.mono eqn) (.of_forall fun t _ hv => rad t ⟨_, hv⟩)
    (.of_forall fun t _ hv => w t ⟨_, hv⟩)

lemma dB_of_dN (f : Fabric h) (eqn : ∀ x ∈ kTube, dN z (base E) h x = 0) :
    ∀ x ∈ kTube, dB z (base E) h x = z x ^ 4 • (0 : Disk K E) x := by
  intro x hx
  rw [dB, convert_dT _ _ _ (Fintype.card_fin _) metric_base.isMetric
      (f.symm x hx) (congrFun (T_base .ric 0) x), eqn x hx]
  simp [Raw.convertOut_zero]

end Fabric
end Fabric

lemma divC_zero [Cal.ZoomTheory] (x : V4 K) : divC z (base KC) 0 x = 0 := by
  funext i
  simp [divC, EE.Spot.divCov, EE.divCov, EE.nabla, EE.Spot.dm, EE.pair, D_const]

lemma eq_equator [Hyp.ZoomAPI] {x} (hx : KESU.z x = 0) :
    ∃ t u, x = (t, KS3.equator u) := by
  let y := KESU.stereo x
  have e : KESU.unstereo y = x := KESU.unstereo_stereo x (by rw [hx, add_zero]; exact one_ne_zero)
  have hy : kZ y = 0 := by rw [← KESU.z_unstereo, e, hx]
  refine ⟨y 0, ⟨_, z_eq_zero.mp hy⟩, ?_⟩
  rw [← unstereo_put]
  simpa only [Collar.put_tail] using e.symm

section Reg
variable {ι E R : Type} [Fintype ι] [DecidableEq ι]
  [Field E] [Algebra ℚ E] [Algebra K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
  {g h : (ι → K) → Matrix ι ι E} {s : Set (ι → K)} {p : ℝ}

/-- Zoom analytic width preserved by linearized Weyl. -/
lemma regularZ_linWeyl [KmanTheory]
    (rg : RegularZ p g s) (ru : RegularZ p (fun x => (g x)⁻¹) s)
    (rh : RegularZ p h s) (i j k l) :
    RegularZ p (fun x => EE.Spot.linWeyl g h x i j k l) s := by
  let rel : EE.Rel ℚ ((ι → K) → E) := {
    r := fun _ _ f => RegularZ p f s
    mono := fun h _ => h
    zero := RegularZ.const _
    one := RegularZ.const _
    half := RegularZ.const _
    add := RegularZ.add
    neg := RegularZ.neg
    mul := RegularZ.mul
  }
  have d {f : (ι → K) → E} (r : RegularZ p f s) i : RegularZ p (D i f) s :=
    r.difZ_self (.const _)
  exact rel.linWeyl_pi (g := 0) (u := 0) (dg := 0) (ddg := 0)
    (h := 0) (dh := 0) (ddh := 0) (p := 0)
    (g' := g) (u' := fun x => (g x)⁻¹) (h' := h)
    (dg' := EE.Spot.dm g) (ddg' := EE.Spot.ddm g)
    (dh' := EE.Spot.dm h) (ddh' := EE.Spot.ddm h)
    (RegularZ.const _)
    rg.entry ru.entry (fun i a b => d (rg.entry a b) i)
    (fun i j a b => d (d (rg.entry a b) j) i)
    rh.entry (fun i a b => d (rh.entry a b) i)
    (fun i j a b => d (d (rh.entry a b) j) i) i j k l

end Reg

lemma regular_extraction [KmanTheory] [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory]
    [FluxTheory] [KStripTheory]
    {h : Disk K KC} {p : ℝ} (hp : 0 ≤ p)
    (rh : RegularZ p h kTube)
    (o : ∀ x ∈ kTube, OrderM 3 h x) :
    RegularZ p (extract h ∘ KESU.stereo) KESU.half := by
  have rg : RegularZ p (base KC) kTube :=
    .matrix fun i j => ((tightZ_kBg.regularZ hp).entry i j).ofK
  have ru : RegularZ p (fun x => (base KC x)⁻¹) kTube := by
    have e (x : V4 K) : (base KC x)⁻¹ = ((kBg x)⁻¹).map KC.ofK :=
      EE.inv_map (algebraMap K KC) (metric_base (E := K) (x := x)).isMetric.isUnit_det
    simp_rw [e]
    exact .matrix fun i j => ((bill_kBg_inv.reg.weaken hp).entry i j).ofK
  have g i j k l : RegularZ p (strip 1 fun y => curvature h y i j k l) kTube :=
    KStripTheory.regularZ_strip hp (regularZ_linWeyl rg ru rh i j k l)
      (fun t u => ((extract_nice (o _ (put_tube t u))).1 i j k l).vanish u.2)
  have f a i := ((bill_frame.reg.weaken hp).entry a i).ofK
  refine (regularZ_stereo_iff hp).mpr ?_
  unfold extract frameR WCart.pull
  exact .pi fun i => .pi fun j => .pi fun k => .pi fun l =>
    .sum fun a _ => .sum fun b _ => .sum fun c _ => .sum fun d _ =>
      ((((f a i).mul (f b j)).mul (f c k)).mul (f d l)).mul (g a b c d)

section Extraction

variable [KmanTheory] [KStripTheory]
  [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [Hyp.API] [FluxTheory]
  {h H : Disk K KC}

lemma forcing (f : Fabric h) (b : Fabric H)
    (div : ∀ x ∈ kTube, divC z (base KC) H x = 0)
    (eqn : ∀ x ∈ kTube, dB z (base KC) h x = z x ^ 4 • H x)
    (q : ∀ t (u : KS2), Quiet h t u.1)
    (tf : ∀ t (u : KS2), CubicTF (base KC) h t u.1) :
    ∃ w, HalfForcedW H w ∧ ReturnsW h w := by
  let w := extract h ∘ KESU.stereo
  have w_put (t) (u : KS2) : w (t, KS3.equator u) = extract h (put t u.1) := by
    simp only [← unstereo_put, w, Function.comp_apply, KESU.stereo_unstereo]
  have corner t (u : KS2) : CornerLaw h (w (t, KS3.equator u)) t u.1 := by
    rw [w_put]
    exact corner_law u.2 (f.order q (put_tube t u)) (f.sym (put_tube t u)) (q t u) (tf t u)
  have isW x (hx : x ∈ KESU.half) : IsW (w x) :=
    let hx := KESU.mapsTo_stereo hx
    extract_isW (tube_pos hx) (f.order q hx) (f.sym hx)
  have chiral_eq χ (hc : χ^2 = -1) (x) (hx : x ∈ KESU.half) :
      TT.kD χ (chiral χ ∘ w) x = source χ H (KESU.stereo x) := by
    have hy := KESU.mapsTo_stereo hx
    have nice := nice_chiral χ (extract_nice (f.order q hy)).2.1
    change dirac _ _ (TT.kJet ((fun y => chiral χ (extract h y)) ∘ KESU.stereo) x) = _
    rw [fdM_stereo hx nice]
    exact chiral_extract (tube_pos hy) (f.sym hy) (f.order q hy) (b.sym hy)
      (tube_side.mono div) (tube_side.mono eqn) hc
  have smooth : SmoothZ w KESU.half := by
    obtain ⟨p, hp, r⟩ := f.smooth.exists_regularZ_ge 0
    exact (regular_extraction hp r (fun _ => f.order q)).smoothZ
  refine ⟨w, ⟨smooth, isW, chiral_eq _ KC.I_sq, chiral_eq _ (by rw [neg_sq, KC.I_sq]), ?_⟩,
    ⟨?_, fun x => ((corner x.1 x.2).angular _).symm,
      fun x => ((corner x.1 x.2).angular _).symm⟩⟩
  · intro x hx
    obtain ⟨t, u, rfl⟩ := eq_equator hx
    have hu : (algebraMap K KC ∘ u.1) ⬝ᵥ (algebraMap K KC ∘ u.1) = 1 := by
      simpa [dotProduct] using congrArg (algebraMap K KC) u.2
    have hw := (FluxTheory.reflects_iff KC.I_sq hu (isW _ hx.ge)).mp (corner t u).reflects
    change _ = pullC (TT.kFlipO (KS3.equator u))
      (chiral _ (w (t, KS3.mirror (KS3.equator u))))
    rw [(flipO_equator u).1, (flipO_equator u).2]
    exact hw
  · intro x hx
    simp only [w, Function.comp_apply, KESU.stereo_unstereo]
    exact (extract_nice (f.order q hx)).2.2

lemma freeback [FG.Theory] (f : Fabric h)
    (eqn : ∀ x ∈ kTube, dN z (base KC) h x = 0)
    (rad : ∀ t (v : KS2), RadialVar3 h t v.1)
    (w : ∀ t (v : KS2), wall h t v.1 = 0) :
    ∃ w, TT.KWeakFree w ∧ ReturnsW h w := by
  have eq := f.dB_of_dN eqn
  have n := f.wall_normal .zero eq rad w
  obtain ⟨v, F, r⟩ := forcing f .zero (fun x _ => divC_zero x) eq
    (fun t u => (n t u).1) (fun t u => (n t u).2)
  exact ⟨v, ⟨F.smooth, F.isW,
    fun x hx => (F.plus x hx).trans (source_zero _ _),
    fun x hx => (F.minus x hx).trans (source_zero _ _),
    F.matching⟩, r⟩

end Extraction

section Real
variable {h H : Disk K K}
  [Cal.ZoomTheory] [Collar.Theory]

open Ext.EE.Spot

local notation "φ" => algebraMap K KC
local notation "S" => scalarMap_algebraMap K KC

abbrev ik (h : Disk K K) : Disk K KC := fun x => (h x).map φ

omit [Cal.ZoomTheory] [Collar.Theory] in
lemma Fabric.ik (f : Fabric h) : Fabric (ik h) where
  symm x hx := (f.symm x hx).map _
  smooth :=
    let ⟨_, p⟩ := f.smooth
    (RegularZ.matrix (fun i j => (p.entry i j).ofK)).smoothZ

lemma returnsK {w} (f : Fabric h) (r : ReturnsW (ik h) w) : ReturnsWK h w := by
  have atf3 (x : KCyl) := (congrArg (atf x.2.1)
    ((S).coef_map (f.nice (put_tube x.1 x.2)) 3)).trans (atf_map (S).commutes ..)
  refine ⟨?_, fun x => (r.trace x).trans (atf3 x),
    fun x => (r.trace_other x).trans (atf3 x)⟩
  intro x hx
  rw [← r.weyl x hx, ← (S).base_map]
  funext i j k l
  exact ((S).linWeyl_map nice_base (f.nice hx) i j k l).symm

omit [Collar.Theory] in
lemma mapRad (f : Fabric h) (r : ∀ t (v : KS2), RadialVar3 h t v.1)
    (t : K) (v : KS2) : RadialVar3 (ik h) t v.1 := by
  intro n hn i
  unfold ik; rw [(S).packCoef_map (f.nice (put_tube _ v)), Matrix.map_apply, r t v n hn i, map_zero]

omit [Collar.Theory] in
lemma mapWall (w : ∀ t (v : KS2), wall h t v.1 = 0) (t) (v : KS2) :
    wall (ik h) t v.1 = 0 := by
  unfold ik; rw [(S).wall_map, w t v]; ext : 1; simp

lemma map_dT (f : Fabric h) (o) {x} (hx : x ∈ kTube) :
    dT o z 0 (base KC) (ik h) x = (dT o z 0 kBg h x).map φ := by
  simpa only [(S).base_map, Pi.zero_apply, map_zero] using!
    (S).dT_map o 0 (Collar.nice_z _) nice_base (f.nice hx)

variable [Hyp.ZoomAPI] [KmanTheory] [KStripTheory] [Hyp.API] [FluxTheory] [FG.Theory]

lemma freeK (f : Fabric h)
    (eqn : ∀ x ∈ kTube, dN z kBg h x = 0)
    (rad : ∀ t (v : KS2), RadialVar3 h t v.1)
    (w : ∀ t (v : KS2), wall h t v.1 = 0) :
    ∃ w, TT.KWeakFree w ∧ ReturnsWK h w := by
  obtain ⟨w, F, r⟩ := freeback f.ik (fun x hx => by
    unfold dN at eqn; rw [dN, map_dT f _ hx, eqn x hx]; ext : 1; simp) (mapRad f rad) (mapWall w)
  exact ⟨w, F, returnsK f r⟩

lemma forcedK (f : Fabric h) (b : Fabric H)
    (div : ∀ x ∈ kTube, divC z kBg H x = 0)
    (eqn : ∀ x ∈ kTube, dB z kBg h x = z x ^ 4 • H x)
    (q : ∀ t (v : KS2), Quiet h t v.1) :
    ∃ w, HalfForcedW (ik H) w ∧ ReturnsWK h w := by
  have eq x (hx : x ∈ kTube) : dB z (base KC) (ik h) x = z x ^ 4 • ik H x := by
    unfold dB at eqn; rw [dB, map_dT f _ hx, eqn x hx]
    ext i j : 1; exact (S).map_smul _ _
  have n := f.ik.wall_normal b.ik eq (mapRad f fun t v => (q t v).radial3)
    (mapWall fun t v => (q t v).wall)
  have dv x (hx : x ∈ kTube) : divC z (base KC) (ik H) x = 0 := by
    unfold ik; rw [← (S).base_map, (S).divC_map (Collar.nice_z _) nice_base (b.nice hx)]
    change φ ∘ divC z kBg H x = 0
    rw [div x hx]; ext : 1; simp
  obtain ⟨w, F, r⟩ := forcing f.ik b.ik dv eq (fun t v => (n t v).1)
    (fun t v => (n t v).2)
  exact ⟨w, F, returnsK f r⟩

end Real

omit [Zoom] in
theorem makeCurlbackTheory [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [KmanTheory]
    [KStripTheory] [Hyp.API] [FluxTheory] [FG.Theory] : CurlbackTheory where
  forced z y d x w := forcing ⟨x, w⟩ ⟨z, y⟩ d
  free x w := freeback ⟨x, w⟩
  free_real x w := freeK ⟨x, w⟩
  forced_real z y d f e := forcedK ⟨f.smooth, f.symm⟩ ⟨z, y⟩ d e f.quiet
  fd_unstereo := fd_unstereo_aux
  kEderiv_stereo hx f i := stereod hx f i

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.makeCurlbackTheory

end

/-!
## Relative primitive for a gauge transformation

For a homogeneous linearized solution with zero Weyl, return a compactly supported
(in space) gauge vector, assuming exact radial gauge on a collar.

We take a primitive of a closed form vanishing at the wall. Use spatial segments
from a fixed wall direction. This is also a primitive in time, by closure and vanishing.
Choosing spatial segments rather than spacetime segments gives uniform bounds
and preserves time periodicity.

Main results near the end: for a `Key`, gauge vanishing and the weighted Lie
identity (`Key.compact`, `Key.lie`), width and price control even in families
(`bill_gauge`), compatibility with period shifts (`Key.shift`). The vanishing
on the collar follows from a radial constancy law (`gaugeConst_deriv`) and
vanishing of our relative primitive at the wall.
-/

open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix

namespace Primitive

open WCart
open Hyp (M5)

variable [Zoom]

abbrev pole : V3 K := Pi.single 0 1

lemma pole_unit : pole ⬝ᵥ pole = 1 := by simp [pole]

def disp (x : V4 K) : V4 K := put 0 (tail x)
def chord (x : V4 K) : V4 K := disp x - put 0 pole
def line (x : V4 K) (r : K) : V4 K := x + (r-1) • chord x
def jet (v : V4 K) (r : K) : V4 K := v + (r-1) • disp v

lemma line_zero (x : V4 K) : line x 0 = put (x 0) pole := by
  funext i
  cases i using Fin.cases <;>
    simp [line, chord, disp, Collar.put_succ, tail]

lemma line_one (x : V4 K) : line x 1 = x := by simp [line]
lemma jet_one (x : V4 K) : jet x 1 = x := by simp [jet]

abbrev interval := (unitZ : MeasureZ K).set

lemma line_mem {x : V4 K} (hx : x ∈ kTube) {r : K} (hr : r ∈ interval) : line x r ∈ kTube := by
  change tail x ⬝ᵥ tail x ≤ 1 at hx
  change tail (line x r) ⬝ᵥ tail (line x r) ≤ 1
  rw [interval, unitZ_set_k] at hr
  have e : tail (line x r) = tail x + (r-1) • (tail x - pole) := by
    funext i; simp [line, chord, disp, tail, Collar.put_succ]
  have sq : 0 ≤ (tail x - pole) ⬝ᵥ (tail x - pole) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have pos := mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) sq
  rw [e]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_sub, sub_dotProduct, pole_unit] at pos ⊢
  linear_combination (mul_le_mul_of_nonneg_left hx hr.1) + pos

lemma bill_id : Bill 0 0 (fun x => x) interval :=
  ⟨.id', fun y ⟨x, hx, hy⟩ => by
    rw [interval, unitZ_set_k] at hx
    have a : Price 0 x :=
      Price.one.of_abs_le (by rw [abs_one, abs_of_nonneg hx.1]; exact hx.2)
    simpa using (mem_disc.mp hy).price.add a⟩

section

variable [KmanTheory]

lemma bill_chord : Bill 0 0 chord kTube :=
  (Bill.zero.cons bill_tail).sub (Bill.zero.cons (.const (price_axis 0)))

lemma shift_bill : Bill 0 0 (fun x => (x.2-1) • chord x.1) (kTube ×ˢ interval) :=
  (((bill_id.atSnd (fun _ hx => hx.2)).sub .one).smul
    (bill_chord.pre TightZ.id.fst le_rfl (fun _ hx => hx.1))).zL

lemma reg_line : RegularZ 0 (fun x => line x.1 x.2) (kTube ×ˢ interval) :=
  RegularZ.id'.fst.add shift_bill.reg

lemma moves_line [ArcTheory] {p : ℝ} (hp : 0 ≤ p) (x) (hx : x ∈ kTube ×ˢ interval) :
    Set.MapsTo (fun y => line y.1 y.2) (kBall p x) (kBall p (line x.1 x.2)) := by
  intro y hy
  have a := shift_bill.moves (d := p) hp (by simp) x hx hy
  rw [kBall_eq_disc, mem_disc]
  change High p (line y.1 y.2 - _)
  rw [line, line, add_sub_add_comm]
  exact (mem_disc.mp (mem_kBall_prod.mp hy).1).add (mem_disc.mp a)

end

abbrev Input := V4 K → Form1 K

def integrand (a : Input) (x : V4 K) (r : K) : M5 K :=
  eval1 (a (line x r)) (chord x)

def lift (a : Input) (x : V4 K) : M5 K :=
  ∫ᶻ r, integrand a x r ∂unitZ

section Control

variable [KmanTheory] [ArcTheory]
  {A R : Type} [Reps A R] [Arcs A] [KClose A] {p q : ℝ} {u : A → Input}

lemma bill_integrand (hp : 0 ≤ p) (h : Bill p q (Function.uncurry u) (Belt A)) :
    Bill p q (fun x => integrand (u x.1.1) x.1.2 x.2) (Belt A ×ˢ interval) := by
  let s := Belt A ×ˢ interval
  have second : TightZ (fun x => x.1.2) s := TightZ.id.fst.snd
  have field : Bill p q (fun x => u x.1.1 (line x.1.2 x.2)) s := by
    refine h.comp
      (RegularZ.id'.fst.fst.pair ((reg_line.weaken hp).pre (second.pair TightZ.id.snd) hp
        (fun _ hx => ⟨hx.1.2, hx.2⟩)))
      (fun _ hx => ⟨trivial, line_mem hx.1.2 hx.2⟩) ?_
    intro x hx y hy
    obtain ⟨h1, h2⟩ := mem_kBall_prod.mp hy
    obtain ⟨h11, h12⟩ := mem_kBall_prod.mp h1
    exact mem_kBall_prod.mpr ⟨h11, moves_line hp (x.1.2, _)
      ⟨hx.1.2, hx.2⟩ (mem_kBall_prod.mpr ⟨h12, h2⟩)⟩
  have c := (bill_chord.weaken hp).pre second hp (fun _ hx => hx.1.2)
  unfold integrand eval1
  exact Bill.sum fun i _ => ((c.apply i).smul (field.apply i)).zL

lemma reg_integrand {a : Input} (hp : 0 ≤ p) (h : Bill p q a kTube) :
    RegularZ p (Function.uncurry (integrand a)) (kTube ×ˢ interval) := by
  have h' := bill_integrand (u := fun _ : K => a) hp (h.atSnd (fun _ hx => hx.2))
  exact h'.reg.pre (((TightZ.const 0).pair TightZ.id.fst).pair TightZ.id.snd) hp
    (fun _ hx => ⟨⟨trivial, hx.1⟩, hx.2⟩)

lemma bill_lift [GenericTheory] [IntegrationTheory]
    (hp : 0 ≤ p) (h : Bill p q (Function.uncurry u) (Belt A)) :
    Bill p q (fun x => lift (u x.1) x.2) (Belt A) := by
  have j := bill_integrand hp h
  refine .of_belt (j.reg.integralZ_finite (μ := unitZ)) hp fun x hx => ?_
  have k := j.slice (v := interval) (x := x) fun _ hr => ⟨hx, hr⟩
  rw [← zero_add q]
  exact price_integralZ_finite (by simp; exact .one) k.reg.liftsOn k.price

end Control

open Cal

lemma d0_dif [Cal.ZoomTheory] {b : V4 K → M5 K} {x} (hx : HolAt b x) (i) :
    D i b x = d0 b x i := by
  ext j k
  exact (niceM_zoom.mpr hx).difZ_D i j k

lemma chord_dif (x v : V4 K) : HasDifZ chord x v (disp v) := by
  have h : HasDifZ disp x v (disp v) := by
    rw [hasDifZ_pi_iff]
    intro i
    cases i using Fin.cases
    · exact .const _
    · simp only [disp, Collar.put_succ]
      exact HasDifZ.id.apply _
  simpa only [sub_zero] using! h.sub (.const (put 0 pole))

def across (a : Input) (x : V4 K) (v w : V4 K) : M5 K :=
  ∑ i, ∑ j, w i • v j • d0 (fun y => a y i) x j

lemma across_comm {a : Input} {x} (h : d1 a x = 0) (v w) :
    across a x v w = across a x w v := by
  unfold across
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : d0 (fun y => a y j) x i - d0 (fun y => a y i) x j = 0 :=
    congrArg (fun M => M i j) h
  rw [sub_eq_zero.mp e, smul_comm]

lemma eval_dif [ArcTheory] [Cal.ZoomTheory]
    {X : Type} [Add X] [SMul K X]
    {x v : X} {φ ψ : X → V4 K} {u w}
    (dφ : HasDifZ φ x v u) (dψ : HasDifZ ψ x v w)
    {a : Input} (ha : HolAt a (φ x)) :
    HasDifZ (fun y => eval1 (a (φ y)) (ψ y)) x v
      (eval1 (a (φ x)) w + across a (φ x) u (ψ x)) := by
  rw [eval1, across, ← Finset.sum_add_distrib]
  refine HasDifZ.sum fun i _ => ?_
  have n : HolAt (fun z => a z i) (φ x) := ha.apply i
  have h := (dψ.apply i).smul (dφ.comp n)
  rw [difZ_eq_sum_D n, Finset.smul_sum] at h
  simp_rw [d0_dif n] at h
  exact h

lemma line_homotopy [ArcTheory] [Cal.ZoomTheory]
    {a : Input} (x v : V4 K) (r : K)
    (ha : HolAt a (line x r)) (dc : d1 a (line x r) = 0) :
    HasDifZ (fun t => eval1 (a (line x t)) (jet v t)) r 1
      (difZ (fun y => integrand a y r) x v) := by
  have fast : HasDifZ (fun y => line y r) x v (jet v r) :=
    .add .id (((HasDifZ.const _).smul (chord_dif x v)).congr_value
      (by rw [zero_smul, zero_add]))
  have e := (eval_dif fast (chord_dif x v) ha).difZ
  change difZ (fun y => integrand a y r) x v = _ at e
  have slow (b c : V4 K) : HasDifZ (fun t : K => b + (t - 1) • c) r 1 c :=
    ((HasDifZ.const b).add ((HasDifZ.id.sub (.const 1)).smul (.const c))).congr_value (by simp)
  rw [e, across_comm dc]
  exact eval_dif (slow x (chord x)) (slow v (disp v)) ha

structure ClosedWall (a : Input) : Prop where
  reg : ∃ p q, 0 ≤ p ∧ Bill p q a kTube
  closed : ∀ x ∈ kTube, d1 a x = 0
  wall : ∀ x, z x = 0 → a x = 0

section
variable [ArcTheory] [KmanTheory] [IntegrationTheory] [GenericTheory] {a : Input}

lemma ClosedWall.smooth (h : ClosedWall a) : SmoothZ (lift a) kTube := by
  obtain ⟨p, _, hp, r⟩ := h.reg
  exact ((reg_integrand hp r).integralZ_finite (μ := unitZ)).smoothZ

omit [GenericTheory] in
lemma ClosedWall.derivative [Cal.ZoomTheory] (h : ClosedWall a)
    {x} (hx : x ∈ kTube) (v) :
    difZ (lift a) x v = eval1 (a x) v := by
  obtain ⟨p, _, hp, r⟩ := h.reg
  have ir := reg_integrand hp r
  have near : NearZ x (disc p x) := ⟨_, Set.Subset.rfl⟩
  have hol t (ht : t ∈ interval) : Hol (fun y => integrand a y t) (disc p x) :=
    (ir.left (fun _ hy => ⟨hy, ht⟩)).hol _ hx
  have int y (hy : y ∈ disc p x) : IntegrableZ (integrand a y) unitZ :=
    (ir.thick.right (t := interval)
      (fun t ht => ⟨(x, t), ⟨hx, ht⟩, mem_kBall_prod.mpr ⟨hy, mem_kBall⟩⟩)).liftsOn.integrableZ
  have df := (hasDifZ_integralZ_hol hol int near v).difZ
  let g t := difZ (fun y => integrand a y t) x v
  let b t := eval1 (a (line x t)) (jet v t)
  have i : Set.uIcc 0 1 = interval := by rw [interval, unitZ_set_k, Set.uIcc_of_le zero_le_one]
  have bl : LiftsOn b interval := by
    have j : LiftsOn (jet v) interval :=
      (LiftsOn.const v).add ((LiftsOn.id.sub (.const 1)).smul (.const (disp v)))
    have l : LiftsOn (line x) interval :=
      (LiftsOn.const x).add ((LiftsOn.id.sub (.const 1)).smul (.const (chord x)))
    have m := r.reg.liftsOn.comp l (fun _ ht => line_mem hx ht)
    exact LiftsOn.sum fun k _ => (j.apply k).smul (m.apply k)
  have gl : LiftsOn g interval := (integrableZ_difZ_hol hol int near v).lifts
  have bg : ∀ t ∈ Set.uIoo (0 : K) 1, HasDifZ b t 1 (g t) := by
    intro t ht
    have m := line_mem hx (i ▸ Set.uIoo_subset_uIcc_self ht)
    exact line_homotopy x v t ⟨_, r.reg.hol _ m⟩ (h.closed _ m)
  have e := df.trans (integralZ_eq_sub (i.symm ▸ bl) (i.symm ▸ gl) bg)
  have az : a (line x 0) = 0 := h.wall _ (by
    rw [line_zero]
    exact z_put_zero _ ⟨_, pole_unit⟩)
  change difZ (lift a) x v = b 1 - b 0 at e
  simpa [b, line_one, jet_one, az, eval1] using e

end

lemma lift_skew {a : Input} (h : ∀ x ∈ kTube, Skew1 (a x))
    {x} (hx : x ∈ kTube) : Skew (lift a x) := by
  let L : M5 K →ₗ[K] M5 K := (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  change L (lift a x) = -lift a x
  rw [lift, map_integralZ, ← integralZ_neg]
  refine integralZ_congr' fun r hr => ?_
  change (integrand a x r)ᵀ = -integrand a x r
  have g := h _ (line_mem hx hr)
  unfold Skew1 Skew at g
  simp only [integrand, eval1, Matrix.transpose_sum, Matrix.transpose_smul, g,
    smul_neg, Finset.sum_neg_distrib]

lemma lift_pole (a : Input) (t : K) : lift a (put t pole) = 0 := by
  simp [lift, integrand, eval1, chord, disp]

lemma walk [KmanTheory] [ArcTheory] (t : K) (w : KS2) :
    ∃ g, RegularZ 0 g interval ∧ (∀ r, z (g r) = 0) ∧
      g 0 = put t pole ∧ g 1 = put t w.1 := by
  let v : KS2 := ⟨_, pole_unit⟩
  obtain ⟨b, hw⟩ : ∃ b, 1 ≤ KSph.denom b w := by
    cases le_total 0 (w.1 (Fin.last 2)) with
    | inl h => exact ⟨true, by simpa [KSph.denom, KSph.sign]⟩
    | inr h => exact ⟨false, by simpa [KSph.denom, KSph.sign]⟩
  have hv : 1 ≤ KSph.denom b v := by simp [KSph.denom, v, pole]
  have price (u : KS2) (h : 1 ≤ KSph.denom b u) : Price 0 (KSph.stereo b u) := by
    have lo : Low 0 (KSph.denom b u) :=
      ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact h.trans (le_abs_self _))
    intro i
    simpa only [zero_add, neg_zero] using! lo.inv.mul ((exactPrice_ksph_val u).price.apply i.castSucc)
  let p := KSph.stereo b v
  let q := KSph.stereo b w
  let seg (r : K) := p + r • (q - p)
  have reg : Bill 0 0 seg interval :=
    (Bill.const (price v hv)).add
      (bill_id.smul (Bill.const ((price w hw).sub (price v hv)))).zL
  refine ⟨fun r => put t (KSph.unstereo b (seg r)).1, ?_, fun _ => z_put_zero _ _, ?_, ?_⟩
  · have g := ((tightZ_unstereo 2 b).regularZ le_rfl).comp reg.reg
      (fun _ hr => reg.price _ hr) (reg.moves le_rfl (by simp))
    apply RegularZ.pi; intro i
    cases i using Fin.cases
    · exact .const _
    · simp only [Collar.put_succ]; exact g.ksph_val.apply _
  · simp only [seg, p, zero_smul, add_zero, KSph.unstereo_stereo _ _ (one_pos.trans_le hv).ne']
    rfl
  · simp only [seg, q, one_smul, add_sub_cancel,
      KSph.unstereo_stereo _ _ (one_pos.trans_le hw).ne']

section

variable [KmanTheory] [Cal.ZoomTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] {a : Input}

omit [Cal.ZoomTheory] in
lemma ClosedWall.nice (h : ClosedWall a) {x} (hx : x ∈ kTube) :
    niceM (lift a) x := by
  obtain ⟨_, r⟩ := h.smooth
  exact niceM_zoom.mpr ⟨_, r.hol _ hx⟩

lemma ClosedWall.d (h : ClosedWall a) {x} (hx : x ∈ kTube) :
    d0 (lift a) x = a x := by
  funext i
  rw [← d0_dif (niceM_zoom.mp (h.nice hx)), D_zoom, h.derivative hx]
  simp [eval1, Pi.single_apply]

lemma ClosedWall.vanish (h : ClosedWall a) (t : K) (w : KS2) :
    lift a (put t w.1) = 0 := by
  obtain ⟨g, r, wall, g0, g1⟩ := walk t w
  have m y : g y ∈ kTube := (kTube_iff _).mpr (wall y).ge
  have e : Set.uIcc 0 1 = interval := by rw [interval, unitZ_set_k, Set.uIcc_of_le zero_le_one]
  rw [← g1, ← lift_pole a t, ← g0]
  refine eq_of_hasDifZ_zero (f := fun y => lift a (g y)) ?_ ?_
  · rw [e]
    exact h.smooth.liftsOn.comp r.liftsOn (fun y _ => m y)
  · intro y hy
    have gh : HolAt g y := ⟨_, r.hol y (e ▸ Set.uIoo_subset_uIcc_self hy)⟩
    simpa [h.derivative (m y), h.wall _ (wall y), eval1] using
      (gh.hasDifZ 1).comp (niceM_zoom.mp (h.nice (m y)))
end

/-! ### Gauge recovery -/

def carrier (h : Disk K K) := generator (lift (form h))

def extend (v : V4 K → V4 K) (x : V4 K) : V4 K :=
  if 0 ≤ z x then v x else 0

/-- Gauge vector (before imposing discrete symmetries). -/
def gauge (h : Disk K K) := extend (carrier h)

/-- Input has vanishing curvature; it is normalizable and radial on the indicated collar. -/
structure Key (p : ℝ) (h : Disk K K) : Prop extends Fabric h where
  bill : Bill p (-p) h kTube
  pos : 0 < p
  quiet : ∀ t (u : KS2), Quiet h t u.1
  vac : ∀ x ∈ kTube, dN z (base K) h x = 0
  flat : ∀ x ∈ kTube, curvature h x = 0
  radial : ∀ x ∈ kTube, z x ≤ mon p → RadialVar h x

section Control

variable [KmanTheory] [ArcTheory]

lemma bill_christ : Bill 0 0 (EE.Spot.christ (base K)) kTube := by
  have d i j k := (bill_kBg.entry j k).diff (price_axis i)
  simp only [sub_zero] at d
  apply Bill.pi; intro i
  apply Bill.pi; intro j
  apply Bill.pi; intro k
  unfold EE.Spot.christ EE.christ
  have hp : Price 0 (EE.half : K) := by simpa [EE.half] using price_halfK
  exact ((Bill.const hp).mul (Bill.sum fun a _ => ((bill_kBg_inv.entry i a).mul
    (((d j k a).add (d k j a)).sub (d a j k))).zL)).zL

variable {A RA : Type} [Arcs A] [KClose A] [Reps A RA]
  {p q : ℝ} {h : A → Disk K K}

omit [KmanTheory] [ArcTheory] in
lemma here {E R : Type} [Arcs E] [Prices E] [Reps E R] {f : V4 K → E} (hp : 0 ≤ p)
    (b : Bill 0 0 f kTube) : Bill p 0 (fun x => f x.2) (Belt A) :=
  (b.weaken hp).atSnd (fun _ hx => hx.2)

lemma bill_nabla (hp : 0 ≤ p) (b : Bill p q (Function.uncurry h) (Belt A)) :
    Bill p (q-p) (fun x => EE.Spot.nabla (base K) (h x.1) x.2) (Belt A) := by
  have c i j k := (((here (A := A) hp bill_christ).apply i).apply j).apply k
  have low := b.mono (sub_le_self _ hp)
  apply Bill.pi; intro i
  apply Bill.matrix; intro j k
  refine Bill.sub ((b.entry j k).diff_right (price_axis i))
    (Bill.sum fun a _ => (((c a i j).mul (low.entry a k)).zL.add
      ((c a i k).mul (low.entry j a)).zL))

lemma bill_beta (hp : 0 ≤ p) (b : Bill p q (fun x => alpha (h x.1) x.2) (Belt A))
    (i : Fin 4) : Bill p (q-p) (fun x => beta (h x.1) x.2 i) (Belt A) := by
  have low := b.mono (sub_le_self _ hp)
  have av := (low.mv (here hp bill_vsharp)).zR
  unfold beta
  apply fun {B : A × V4 K → M4 K} (hB : Bill p (q-p) B (Belt A)) => hB.sub hB.transpose
  apply Bill.matrix; intro j k
  exact (((here hp bill_z).mul (((bill_nabla (h := fun a => alpha (h a)) hp b).apply k).entry i j)).zL.add
    ((((here hp bill_v).apply k).mul (low.entry i j)).zL)).sub
    ((((here hp bill_kBg).entry k i).mul (av.apply j)).zL)

variable [ElemTheory]

lemma bill_form_aux (hp : 0 ≤ p) (b : Bill p q (fun x => alpha (h x.1) x.2) (Belt A)) :
    Bill p (q-p) (fun x => form (h x.1) x.2) (Belt A) := by
  have low := b.mono (sub_le_self _ hp)
  have e := here (A := A) hp bill_eta
  have n := (e.mv (here hp bill_n)).zL
  have u := ((e.mm (here hp bill_dn)).zL.mm (here hp bill_kBg_inv)).zL
  let V := fun x : A × V4 K =>
    Matrix.vecMulVec (Hyp.eta *ᵥ Hyp.n x.2) (Hyp.vsharp x.2)
  have v0 : Bill p 0 V (Belt A) :=
    .matrix fun j k => ((n.apply j).mul ((here hp bill_vsharp).apply k)).zL
  have v := ((((here hp bill_z).mul (.const price_halfK)).zL.smul u).zL).sub v0
  apply Bill.pi; intro i
  have w := (u.mv (low.row i)).zL
  have b2 := ((v.mm (bill_beta hp b i)).zL.mm u.transpose).zR
  unfold form push
  simp only [div_eq_mul_inv]
  refine Bill.add ?_ (b2.sub b2.transpose)
  apply fun {B : A × V4 K → M5 K} (hB : Bill p (q-p) B (Belt A)) => hB.sub hB.transpose
  exact .matrix fun j k => ((n.apply j).mul (w.apply k)).zL

variable [Cal.ZoomTheory] [Collar.Theory]

lemma bill_form (hp : 0 ≤ p) (b : Bill p (-p) (Function.uncurry h) (Belt A))
    (k : ∀ a, Key p (h a)) : Bill p (-4*p) (fun x => form (h x.1) x.2) (Belt A) := by
  rw [show -4*p = (-p - ((2 : ℕ) : ℝ)*p) - p by push_cast; ring]
  apply bill_form_aux hp
  unfold alpha
  refine ((Bill.const price_halfK).smul ?_).zL
  apply Bill.matrix; intro i j
  exact Bill.peeling (u := fun a x => h a x i j) hp (b.entry i j) fun a t w l hl =>
    congrArg (fun M => M i j)
      (((k a).quiet t w).vanish w.2 ((k a).nice (put_tube t w)) l (Nat.lt_succ_of_lt hl))

lemma bill_carrier [IntegrationTheory] [GenericTheory]
    (hp : 0 ≤ p) (b : Bill p (-p) (Function.uncurry h) (Belt A)) (k : ∀ a, Key p (h a)) :
    Bill p (-4*p) (fun x => carrier (h x.1) x.2) (Belt A) := by
  have m := bill_lift (u := fun a => form (h a)) hp (bill_form hp b k)
  exact ((here hp bill_kBg_inv).mv
    ((here hp bill_dn).transpose.mv (m.mv (here hp bill_n)).zR).zL).zL

end Control

section Key

variable {p : ℝ} {h : Disk K K}
variable [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [Hyp.API] [FluxTheory] [FG.Theory]
  [KmanTheory] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

omit [GenericTheory] [IntegrationTheory] in
lemma Key.closed (k : Key p h) : ClosedWall (form h) where
  reg := by
    have b := bill_form (h := fun _ : K => h) k.pos.le
      (k.bill.atSnd (fun _ hx => hx.2)) (fun _ => k)
    exact ⟨_, _, k.pos.le, b.slice (x := 0) (fun _ hx => ⟨trivial, hx⟩)⟩
  wall x hx := (form_nice (k.order k.quiet ((kTube_iff x).mpr hx.ge))).2 hx
  closed x hx := by
    have o := k.order k.quiet hx
    have ex : extract h x = 0 := by
      apply extract_eq (W := fun _ => 0) (tube_pos hx) o (fun _ _ _ _ => nice_const _)
      filter_upwards [tube_side] with y hy
      have e := disk_smul y (0 : K) 0
      rw [zero_smul, zero_smul] at e
      rw [k.flat _ hy, e, smul_zero]
    rw [form_identity (tube_pos hx) o (k.sym hx) (Fabric.zero.sym hx)
      (tube_side.mono (k.dB_of_dN k.vac)), flux, ex]
    simp

end Key

lemma gauge_in {h : Disk K K} {x} (hx : x ∈ kTube) : gauge h x = carrier h x :=
  ite_eq_left (tube_pos hx)

lemma polar_form {x} (hx : x ∈ kTube) :
    ∃ t, ∃ w : KS2, ∃ r : K, 0 ≤ r ∧ r ≤ 1 ∧ x = put t (r • w.1) := by
  refine ⟨x 0, KSph.toSph (tail x), krad (tail x), krad_nonneg _, ?_,
    by rw [KSph.krad_smul_toSph, Collar.put_tail]⟩
  change tail x ⬝ᵥ tail x ≤ 1 at hx
  rw [← krad_sq] at hx
  exact le_of_sq_le_sq (by simpa using hx) zero_le_one

lemma radial_lt (t : K) (w : KS2) {r s : K} (hr : 0 ≤ r) (hs : r < s) :
    z (put t (s • w.1)) < z (put t (r • w.1)) := by
  have pos : 0 < 1 + r*r := add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg _)
  simp only [z, Collar.tail_put, Collar.factor, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, w.2, mul_one]
  exact sub_lt_sub_right
    (div_lt_div_of_pos_left zero_lt_two pos
      ((add_lt_add_iff_left _).mpr (mul_self_lt_mul_self hr hs))) _

variable [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [Hyp.API] [FluxTheory] [FG.Theory]
  [KmanTheory] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  {p : ℝ} {h : Disk K K}

lemma Key.vanish_carrier (k : Key p h) {x} (hx : x ∈ kTube) (hz : z x ≤ mon p) :
    carrier h x = 0 := by
  let b := lift (form h)
  suffices b x *ᵥ Hyp.n x = 0 by
    change (kBg x)⁻¹ *ᵥ ((Hyp.dn x)ᵀ *ᵥ (b x *ᵥ Hyp.n x)) = 0
    rw [this, Matrix.mulVec_zero, Matrix.mulVec_zero]
  obtain ⟨t, w, r, hr, le, rfl⟩ := polar_form hx
  let g (s : K) := put t (s • w.1)
  have rg : RegularZ 0 g Set.univ := by
    apply RegularZ.pi; intro i
    cases i using Fin.cases
    · exact .const _
    · simp only [g, Collar.put_succ]
      exact (RegularZ.id'.smul (.const w.1)).apply _
  have z1 : z (g 1) = 0 := by simpa [g] using z_put_zero t w
  have wall s (hs : s ∈ Set.uIcc r 1) : g s ∈ kTube := by
    rw [Set.uIcc_of_le le] at hs
    refine (kTube_iff _).mpr ?_
    rcases hs.2.lt_or_eq with lt|rfl
    · exact z1 ▸ (radial_lt t w (hr.trans hs.1) lt).le
    · exact z1.ge
  have l := k.closed.smooth.liftsOn.comp (rg.liftsOn.mono (Set.subset_univ _)) (fun s => wall s)
  funext i
  let f (s : K) := ∑ j, b (g s) i j * Hyp.n (g r) j
  have f1 : f 1 = 0 := by
    have van : b (put t w.1) = 0 := k.closed.vanish t w
    simp [f, g, van]
  refine (eq_of_hasDifZ_zero (a := r) (f := f) ?_ ?_).symm.trans f1
  · unfold f; exact .sum fun j _ => (l.entry i j).mul (.const _)
  · intro s hs
    have m := wall s (Set.uIoo_subset_uIcc_self hs)
    have gb : niceM b (g s) := k.closed.nice m
    have fa : HolAt f s := by
      unfold f
      exact .sum fun j _ =>
        (HolAt.comp (gb i j) ⟨_, rg.hol s trivial⟩).mul (.const _)
    refine (fa.hasDifZ 1).congr_value ?_
    rw [Set.uIoo_of_le le] at hs
    rw [← dot_zoom]
    change dot (gaugeConst b t w.1 r i) s = 0
    apply gaugeConst_deriv (hr.trans_lt hs.1) hs.2 w.2 gb (k.sym m) (k.closed.d m)
    have pos : 0 < z (g s) := z1 ▸ radial_lt t w (hr.trans hs.1.le) hs.2
    have near : z (g s) < mon p := (radial_lt t w hr hs.1).trans_le hz
    filter_upwards [(Collar.nice_z _).eventually_pos pos,
      ((nice_const (mon p)).sub (Collar.nice_z _)).eventually_pos (sub_pos.mpr near)]
      with y hy hsmall
    exact k.radial y ((kTube_iff _).mpr hy.le) (sub_pos.mp hsmall).le

lemma Key.compact (k : Key p h) (x) (hz : z x ≤ mon p) : gauge h x = 0 := by
  unfold gauge extend
  split
  · exact k.vanish_carrier ((kTube_iff _).mpr ‹_›) hz
  · rfl

lemma bill_gauge {A R : Type} [Reps A R] [Arcs A] [KClose A] {u : A → Disk K K}
    (hp : 0 ≤ p) (b : Bill p (-p) (Function.uncurry u) (Belt A)) (k : ∀ a, Key p (u a)) :
    Bill p (-4*p) (fun (x : A × V4 K) => gauge (u x.1) x.2) Set.univ := by
  have r := bill_carrier hp b k
  refine .univ ⟨?_, ?_⟩ ?_
  · have zn (s : Set (A × V4 K)) : LiftsOn (fun x => z x.2) s := by
      have j := (LiftsOn.id (U := s)).snd
      exact ((LiftsOn.const 2).div
        ((LiftsOn.const 1).add (.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
          (j.apply i.succ).mul (j.apply i.succ)))
        (fun x _ => (KSph.one_add_dot_pos (tail x.2)).ne')).sub (.const 1)
    refine .glue₂ (.lt (.const 0) (zn _)) (.lt (zn _) (.const (mon p)))
      (fun x _ => (lt_or_ge (0 : K) _).imp_right fun h => h.trans_lt (mon_pos p)) ?_ ?_
    · exact (r.reg.liftsOn.mono
        (fun x hx => ⟨trivial, (kTube_iff _).mpr hx.2.le⟩)).congr
        (fun _ hx => (gauge_in ((kTube_iff _).mpr hx.2.le)).symm)
    · exact (LiftsOn.const 0).congr (fun x hx => ((k x.1).compact _ hx.2.le).symm)
  · intro x _
    by_cases e : ∃ y ∈ kBall p x, mon p < z y.2
    · obtain ⟨y, hy, hz⟩ := e
      have m := (kTube_iff y.2).mpr ((mon_pos p).trans hz).le
      rw [← kBall_eq hy]
      refine (r.reg.hol y ⟨trivial, m⟩).congr fun a ha => (gauge_in ((kTube_iff _).mpr ?_)).symm
      have w := tightZ_kZ.mapsTo hp _ m (mem_kBall_prod.mp ha).2
      have d := (mem_disc.mp (kBall_symm w)).abs_lt (ExactPrice.mon p).low
      rw [abs_of_pos (mon_pos p)] at d
      exact (sub_lt_self_iff _ |>.mp (((le_abs_self _).trans_lt d).trans hz)).le
    · exact (Hol.const 0).congr fun y hy =>
        ((k y.1).compact _ (le_of_not_gt fun h => e ⟨y, hy, h⟩)).symm
  · intro x
    unfold gauge extend
    split
    · exact r.price x ⟨trivial, (kTube_iff _).mpr ‹_›⟩
    · exact .zero

def lieDisk (X : V4 K → V4 K) : Disk K K :=
  wLie .ric X (fun x => (dz K z x ⬝ᵥ X x) / z x) (base K)

lemma Key.lie (k : Key p h) {x} (hx : 0 < z x) : lieDisk (gauge h) x = h x := by
  let b := lift (form h)
  have t := (kTube_iff x).mpr hx.le
  have sk y : y ∈ kTube → Skew (b y) := lift_skew (fun _ _ => skew1_form h _)
  have l := gauge_generator hx.le (k.closed.nice t) (tube_side.mono sk)
    (k.order k.quiet t) (k.sym t) (k.closed.d t)
  have d : generator b =ᶠ[hood x] gauge h :=
    ((Collar.nice_z _).eventually_pos hx).mono fun _ hy =>
      (gauge_in ((kTube_iff _).mpr hy.le)).symm
  have e : generator b x = gauge h x := (gauge_in t).symm
  have dv := EE.Spot.dv_congr (nice_generator (k.closed.nice t)) d
  simp only [lieDisk, wLie, EE.Spot.lieCov]
  rw [← dv, ← e, generator_rate (sk x t), smul_eq_mul, mul_div_cancel_left₀ _ hx.ne']
  exact l

omit [GenericTheory] [IntegrationTheory] in
lemma Key.shift {g} {v : V4 K} (k : Key p h) (l : Key p g)
    (vt : tail v = 0) (unit : KC.phase (v 0) = 1)
    (shift : ∀ x ∈ kTube, h (x+v) = g x) :
    ∀ x, gauge h (x+v) = gauge g x := by
  have t x : tail (x+v) = tail x := by
    change tail x + tail v = _
    rw [vt, add_zero]
  have ze x : z (x+v) = z x := by rw [z, t]; rfl
  have trig x : KC.phase ((x+v) 0) = KC.phase (x 0) := by
    rw [Pi.add_apply, KC.phase_add, unit, mul_one]
  have cc x : Circle.cos ((x+v) 0) = Circle.cos (x 0) := by
    simpa using! congrArg KC.re (trig x)
  have ss x : Circle.sin ((x+v) 0) = Circle.sin (x 0) := by
    simpa using! congrArg KC.im (trig x)
  have n x : Hyp.n (x+v) = Hyp.n x := by simp only [Hyp.n, cc, ss, Hyp.spatial, t]
  have vn x : Hyp.v (x+v) = Hyp.v x := by simp only [Hyp.v, t]
  have vs x : Hyp.vsharp (x+v) = Hyp.vsharp x := by simp only [Hyp.vsharp, t]
  have dn x : Hyp.dn (x+v) = Hyp.dn x := by simp only [Hyp.dn, cc, ss, t, vn]
  have bg x : base K (x+v) = base K x := by simp only [base, Collar.g, t]
  have al x (hx : 0 < z x) : alpha h (x+v) = alpha g x := by
    rw [alpha, alpha, stripM_of_ne (by rw [ze]; exact hx.ne'), stripM_of_ne hx.ne',
      shift x ((kTube_iff _).mpr hx.le), ze]
  have f x (hx : x ∈ kTube) : form h (x+v) = form g x := by
    rcases (tube_pos hx).lt_or_eq with hp | he
    · have d {a b : Disk K K} (e : ∀ y, 0 < z y → a (y+v) = b y) :
          EE.Spot.dm a (x+v) = EE.Spot.dm b x := by
        ext i j r
        refine difZ_congr_line
          (((limZ_line x (Pi.single i 1)).tendsto.eventually ((Collar.nice_z _).eventually_pos hp)).mono ?_)
        intro s hs
        rw [add_right_comm, e _ hs]
      funext i
      simp only [form, push, beta, EE.Spot.nabla, EE.Spot.christ, n, vn, dn, vs,
        ze, bg, al x hp, d al,
        d (a := base K) (b := base K) (fun y _ => bg y)]
    · rw [k.closed.wall _ ((ze _).trans he.symm), l.closed.wall x he.symm]
  intro x
  unfold gauge extend
  rw [ze]
  split
  · rename_i hx
    have ch : chord (x+v) = chord x := by simp only [chord, disp, t]
    have path r : line (x+v) r = line x r + v := by
      rw [line, line, ch, add_right_comm]
    have j : lift (form h) (x+v) = lift (form g) x := by
      refine integralZ_congr' fun y hy => ?_
      rw [integrand, integrand, path, f _ (line_mem ((kTube_iff _).mpr hx) hy), ch]
    rw [carrier, generator, pitch, j, n, dn, bg]
    rfl
  · rfl

end Primitive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
