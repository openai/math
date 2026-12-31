module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish.BridgeProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Stable.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish.Design
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI

/-!
# Sweeping a countable atlas and selecting a distinguished family

For VI §21.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish

set_option autoImplicit false

section
open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open SmoothBranching.Lor

/-!
## Sweep

A countable atlas for a whole family: sweep each development with
geodesics from the slice. Their labels use components in the frame of
normal and slice tangents, so make sense across the family.
Here we check coverage and compatibility with marked charts.
-/

section

abbrev Label := V 3 × V 4

def bed (X : Mission) (x : V 3) : Mat 4 4 :=
  let A := jac (flat 3) X.M X.σ x
  prependCol ((X.g.cone (X.σ x)).normal A) A

def address (X : Mission) (l : Label) : X.M :=
  X.g.exp X.U ⟨X.σ l.1, bed X l.1 *ᵥ l.2⟩

def inject (m : Mat 4 4) : Mat 4 4 := prependCol (sliceNormal m) (sliceIncl 3)

def start (g : V 4 → Mat 4 4) (l : Label) : Tangent (flat 4) :=
  ⟨tx 0 l.1, inject (g (tx 0 l.1)) *ᵥ l.2⟩

def Here (g : V 4 → Mat 4 4) (U : Set (V 4)) (l : Label) :=
  (ofSlice g).Lives U (start g l) 1

lemma cd_inject {m : Mat 4 4} (h : Sliced m) : ContDiffAt ℝ ∞ inject m :=
  (contDiffAt_id.sliceNormal h).prependCol contDiffAt_const

private lemma inject_det {m : Mat 4 4} (h : Sliced m) : (inject m).det ≠ 0 := by
  rw [inject, ← h.normal_sliceIncl]
  exact h.good.prepend_det_ne h.sliceIncl_posDef (h.good.normal_time h.sliceIncl_posDef)

variable {X : Mission} {U : Set (V 4)} {g : V 4 → Mat 4 4} {f : V 4 → X.M}

private lemma map_inject (h : X.Valid) (b : Stable.Book X U g f) {x : V 3}
    (hx : tx 0 x ∈ U) :
    jac (flat 4) X.M f (tx 0 x) * inject (g (tx 0 x)) = bed X x := by
  have e : f ∘ tx 0 =ᶠ[𝓝 x] X.σ :=
    ((continuous_const.tx continuous_id).continuousAt.eventually
      (b.reg.isOpen.mem_nhds hx)).mono fun _ hz => b.mark _ hz
  have d : CdAt (flat 3) (flat 4) 1 (tx 0) x :=
    cdAt_flat_iff.mpr (contDiffAt_const.tx contDiffAt_id)
  have j : jac (flat 3) X.M X.σ x = jac (flat 4) X.M f (tx 0 x) * sliceIncl 3 := by
    rw [← jac_congr e, jac_comp (M := flat 3) x
      ((b.iso.cdAt hx).of_le (by decide)) d,
      ← jacmat_eq_jac, jacmat_tx_eq_sliceIncl]
  have c := b.iso.cone _ hx
  rw [b.mark _ hx] at c
  rw [inject, mul_prependCol, bed, ← (b.sliced _ hx).normal_sliceIncl]
  change _ = Cone.ofSlice (g _) at c
  have mem := b.iso.mapsTo hx
  rw [b.mark _ hx] at mem
  rw [← c, (h.good _ mem).normal_pull (b.iso.det _ hx), ← j]
  · rw [← j]
    exact h.spacelike _

lemma address_book [GeoCore] (h : X.Valid) (b : Stable.Book X U g f)
    {l : Label} (hl : Here g U l) :
    f ((ofSlice g).exp U (start g l)) = address X l := by
  rw [(b.iso.toLocalIso.of_le (by decide)).map_exp (b.reg.of_le (by decide))
    (h.toRegular.of_le (by decide)) hl]
  apply congrArg
  have hx := Lives.base_mem hl
  refine Tangent.ext (b.mark _ hx) ?_
  rw [← map_inject h b hx, ← Matrix.mulVec_mulVec]
  rfl

variable [GeoAPI] [PathTheory] [LimitAPI]

private lemma reach (h : X.Valid) {y : X.M} (hy : y ∈ X.U) :
    ∃ p : Tangent X.M, p.base ∈ range X.σ ∧ X.g.Lives X.U p 1 ∧ X.g.exp X.U p = y := by
  have r := h.toRegular.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have c := h.good y hy
  obtain ⟨v,hv⟩ := c.exists_time
  obtain ⟨t,ht,hm⟩ := h.cauchy.exists_pos_mem (p := ⟨y,v⟩) r hy
    (c.causal_of_time hv) (c.ne_zero hv)
  have l := ht.back r
  refine ⟨_, ?_, l.smul_one, (l.exp_smul r).trans (congrArg Tangent.base (ht.flow_back r))⟩
  exact hm

variable [Stable.API]

lemma sweep (h : X.Valid) (p : Split X.g X.U X.σ) {y : X.M} (hy : y ∈ X.U) :
    ∃ l, Here p.lor.mat univ l ∧ address X l = y := by
  obtain ⟨v,⟨x,hx⟩,hv,e⟩ := reach h hy
  have b := Stable.API.whole h p
  have hi := b.iso.inverse (s := p.e.symm) (fun z _ => p.left z)
  have eq : p.e '' univ = X.U :=
    le_antisymm (image_subset_iff.mpr (fun z _ => p.mem z))
      (fun z hz => ⟨_, trivial, p.right hz⟩)
  rw [eq] at hi
  let w := tangentMap X.M (flat 4) p.e.symm v
  let l : Label := (x, (inject (p.lor.mat (tx 0 x)))⁻¹ *ᵥ w.vec)
  have hw : start p.lor.mat l = w := by
    apply Tangent.ext
    · change tx 0 x = p.e.symm v.base
      rw [← hx, ← p.mark, p.left]
    · exact mulVec_inv_mulVec₀ (inject_det (b.sliced _ trivial)) _
  have hi' := hi.toLocalIso.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
  have r := h.toRegular.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have s := b.reg.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have hl : Here p.lor.mat univ l := by rw [Here, hw]; exact hi'.lives r s hv
  refine ⟨l, hl, ?_⟩
  rw [← address_book h b hl, hw, ← hi'.map_exp r s hv, e, p.right hy]

end

/-!
## Atlas

Countably many target chart families.

Stable comparison around a compact (here a geodesic segment) gives
one chart family covering the geodesic address throughout a neighborhood
of (data parameter, geodesic label). This parameter space is second
countable, and addresses suffice by `sweep`.
-/

section

variable {n : ℕ}

def Shows (k : V n → Field) (b : V n) (X : Mission) (y : X.M) : Prop :=
  ∃ U f, Stable.Book X U (k b) f ∧ ∃ z ∈ U, f z = y ∧ Family k b z

def Atlas (d : V n → Data) (S : Set (V n)) (T : Set (V n → Field)) : Prop :=
  ∀ b ∈ S, ∀ X : Mission, X.Valid → X.data = d b →
    ∀ y ∈ X.U, ∃ k ∈ T, Shows k b X y

variable {k : V n → Field} {g : Field} {b : V n} {l : Label} {U : Set (V 4)}

private lemma tends {x : V 4} (h : Family k b x) : TendsCAt 2 (𝓝 b) k (k b) x where
  contDiffAt := h.cd.of_le (by decide)
  eventually_contDiffAt s _ := by
    rw [← nhds_prod_eq]
    exact (h.smooth 2).mono fun _ hz => hz.of_le s
  tendsto_jet i _ := by
    rw [← nhds_prod_eq]
    exact (h.iter i).continuousAt

private lemma start_limit (hs : Sliced (g (tx 0 l.1)))
    (h : TendsCAt 2 (𝓝 b) k g (tx 0 l.1)) :
    Tendsto (fun z => start (k z.1) z.2) (𝓝 (b,l)) (𝓝 (start g l)) := by
  have base : Tendsto (fun z => tx 0 z.2.1) (𝓝 (b,l)) (𝓝 (tx 0 l.1)) :=
    (continuous_const.tx continuous_snd.fst).continuousAt
  refine (Tangent.tendsto_iff (tx 0 l.1) (by trivial)).mpr ⟨base, ?_⟩
  have e : Tangent.coord (flat 4) ((flat 4).chart (tx 0 l.1)) = Tangent.vec := by
    funext p
    change jac (flat 4) (flat 4) id _ *ᵥ _ = _
    rw [jac_id, Matrix.one_mulVec]
  rw [e]
  exact ((cd_inject hs).continuousAt.tendsto.comp
    (h.tendsto.comp (continuous_fst.continuousAt.tendsto.prodMk base))).matrix_mulVec
      continuous_snd.snd.continuousAt

variable [GeoConvergenceAPI]

private lemma nearby (hr : (ofSlice g).Regular 2 U) (hs : ∀ x ∈ U, Sliced (g x))
    (hl : Here g U l) (ht : ∀ x ∈ U, TendsCAt 2 (𝓝 b) k g x)
    (hk : ∀ᶠ a in 𝓝 b, (ofSlice (k a)).Regular 2 U) :
    ∀ᶠ z in 𝓝 (b,l), Here (k z.1) U z.2 := by
  have x : tx 0 l.1 ∈ U := Lives.base_mem hl
  have t := continuous_fst.continuousAt.tendsto.prodMk
    ((start_limit (hs _ x) (ht _ x)).prodMk_nhds (tendsto_const_nhds (x := (1 : ℝ))))
  refine t.eventually (GeoConvergenceAPI.flow_limit (k := 1) hl hr le_rfl (by decide)
    hk ?_ ?_).1
  · exact fun _ hx => tendsto_snd.eventually (hr.isOpen.mem_nhds hx)
  · intro z hz a _
    have e (v : Field) :
        (flat 4).inChart (ofSlice v).mat ((flat 4).chart a) = v :=
      congrArg Lor.mat (inChart_flat (a := ofSlice v) a)
    simp only [e]
    exact ht z hz

private def witness (d : V n → Data) (k : V n → Field) : Set (V n × Label) :=
  {z | ∀ X : Mission, X.Valid → X.data = d z.1 → Shows k z.1 X (address X z.2)}

variable {d : V n → Data} {S : Set (V n)} (ho : IsOpen S)
    (hd : ContDiffOn ℝ ∞ (Function.uncurry d) (S ×ˢ univ))
    (hv : ∀ b ∈ S, (d b).SmoothVac)
    [Split.API] [Stable.API] [Cau.DevSeed] [Cau.CBG] [GeoAPI] [PathTheory] [LimitAPI]
include ho hd hv

private lemma cover (hb : b ∈ S) {X : Mission} (h : X.Valid) (e : X.data = d b)
    {y : X.M} (hy : y ∈ X.U) :
    ∃ l, address X l = y ∧ ∃ k, (b,l) ∈ interior (witness d k) := by
  obtain ⟨p⟩ := Split.split h.toDev
  obtain ⟨l,hl,ey⟩ := sweep h p hy
  let G := p.lor.mat
  have B := Stable.API.whole h p
  have R : (ofSlice G).Regular 2 univ := B.reg.of_le (by decide)
  have C : IsCompact ((ofSlice G).pos univ (start G l) '' (uIcc 0 1)) :=
    isCompact_uIcc.image_of_continuousOn fun _ ht =>
      ((Lives.of_mem hl ht).continuousAt_path R).continuousWithinAt
  obtain ⟨U,L,k,hU,hK,hL,hbL,hS,he,hLip,hbook⟩ :=
    Stable.API.family h p C ho hd hv hb e.symm
  refine ⟨l, ey, k, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hreg (a) (ha : a ∈ L) : (ofSlice (k a)).Regular ∞ U := by
    obtain ⟨M,g,σ,hg,he⟩ := (hv a (hS ha)).exists_mg
    obtain ⟨_,H⟩ := hbook a ha { M, g, U := univ, σ } hg he
    exact H.reg
  have F (a) (ha : a ∈ L) (x) (hx : x ∈ U) : Family k a x := by
    have N : L ×ˢ U ∈ 𝓝 (a,x) := (hL.prod hU).mem_nhds ⟨ha,hx⟩
    constructor
    · intro i
      filter_upwards [N] with z hz
      exact contDiffAt_infty.mp ((hreg _ hz.1).isMetricAt_flat hz.2).contDiffAt i
    · intro i
      have p := hLip i (x := (a,x)) ⟨ha,hx⟩
      rw [nhdsWithin_eq_nhds.mpr N] at p
      exact p
  have lU : Here G U l := Lives.restrict hl R (image_subset_iff.mp hK)
  have ht (x) (hx : x ∈ U) := (tends (F b hbL x hx)).congr
    (Eventually.of_forall fun _ => rfl) (he.eventuallyEq_of_mem (hU.mem_nhds hx))
  have n := nearby (R.mono hU (subset_univ _)) (fun _ _ => B.sliced _ trivial) lU ht
    ((show ∀ᶠ a in 𝓝 b, a ∈ L from hL.mem_nhds hbL).mono fun _ ha =>
      (hreg _ ha).of_le (by decide))
  filter_upwards [n, continuous_fst.continuousAt (hL.mem_nhds hbL)] with z hl hz Y h e
  obtain ⟨f,B⟩ := hbook _ hz Y h e
  have m := Lives.pos_mem hl
  exact ⟨_, _, B, _, m, address_book h B hl, F _ hz _ m⟩

lemma atlas : ∃ T : Set (V n → Field), T.Countable ∧ Atlas d S T := by
  obtain ⟨T,hT,eT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun k => interior (witness d k)) (fun _ => isOpen_interior)
  refine ⟨T,hT,?_⟩
  intro b hb X h e y hy
  obtain ⟨l,rfl,k,hl⟩ := cover ho hd hv hb h e hy
  obtain ⟨k,hk,m⟩ := mem_iUnion₂.mp (eT.symm.subset (mem_iUnion.mpr ⟨k,hl⟩))
  exact ⟨k,hk,interior_subset m X h e⟩

end

/-!
## Exclude

Apply the decoder using the countable atlas.
-/

section

section

variable {M N P : Mfd 4}

private structure Rich (g : Lor M) (h : Lor N) (f : M → N) (x : M) : Prop where
  cd : CdAt M N ∞ f x
  det : (jac M N f x).det ≠ 0
  scale : ∃ c : ℝ, 0 < c ∧ pull (h.mat (f x)) (jac M N f x) = c ^ 2 • g.mat x

variable {g : Lor M} {h : Lor N} {k : Lor P} {f : M → N} {q : N → P} {x : M}

private lemma rich_iso {S : Set M} {U : Set N} (hf : g.LocalIso h ∞ S U f)
    (hx : x ∈ S) : Rich g h f x := by
  refine ⟨(hf.cdAt hx).of_le le_self_add, hf.det _ hx, 1, one_pos, ?_⟩
  rw [one_pow, one_smul]
  exact congrArg Cone.g (hf.cone _ hx)

private lemma Rich.after (hf : Rich g h f x) (hq : Rich h k q (f x)) :
    Rich g k (q ∘ f) x := by
  have e := jac_comp x (hq.cd.of_le (by decide)) (hf.cd.of_le (by decide))
  refine ⟨hq.cd.comp _ hf.cd, ?_, ?_⟩
  · rw [e, Matrix.det_mul]
    exact mul_ne_zero hq.det hf.det
  · obtain ⟨c,hc,h⟩ := hf.scale
    obtain ⟨d,hd,h'⟩ := hq.scale
    refine ⟨d * c, mul_pos hd hc, ?_⟩
    rw [Function.comp_apply, e, pull_mul, h', smul_pull, h, smul_smul, mul_pow]

private lemma rich_comp (hf : ∀ᶠ z in 𝓝 x, Rich g h f z)
    (hq : ∀ᶠ z in 𝓝 (f x), Rich h k q z) :
    ∀ᶠ z in 𝓝 x, Rich g k (q ∘ f) z := by
  filter_upwards [hf, hf.self_of_nhds.cd.continuousAt.eventually hq]
  exact fun _ => Rich.after

private lemma rich_near {S : Set M} {U : Set N} (hf : g.LocalIso h ∞ S U f)
    (hx : x ∈ S) : ∀ᶠ z in 𝓝 x, Rich g h f z :=
  mem_of_superset (hf.isOpen.mem_nhds hx) (fun _ => rich_iso hf)

end

variable {X Y : Mission} {g : Field} {f : V 4 → X.M}

private lemma live [CurvatureAPI] {U : Set (V 4)} (h : X.Valid)
    (b : Stable.Book X U g f) {x : V 4} (hx : x ∈ U) : Live g x := by
  have r := b.iso.toLocalIso.ricciFlat (by decide) h.toRicciFlat b.reg.reg₂
  filter_upwards [b.reg.isOpen.mem_nhds hx] with z hz
  rw [← Mfd.ricci_flat]
  exact ⟨(b.reg.isMetricAt_flat hz).contDiffAt, b.sliced _ hz, r.ricci _ hz⟩

private lemma data [SecondAPI] [SurfaceAPI] (h : X.Valid)
    (b : Stable.Book X univ g f) :
    Coord.sliceData g 0 = X.data := by
  funext x
  rw [Coord.sliceData_eq_induced (b.sliced _ trivial)]
  have ht : CdAt (flat 3) (flat 4) 2 (tx 0) x :=
    cdAt_flat_iff.mpr (contDiffAt_const.tx contDiffAt_id)
  have em : f ∘ tx 0 = X.σ := funext fun _ => b.mark _ trivial
  have eh := SurfaceAPI.first_comp b.iso.toLocalIso (ht.of_le (by decide)) trivial
  rw [em] at eh
  have ek := SurfaceAPI.dataK_comp (b.iso.toLocalIso.of_le (by decide))
    (h.toRegular.of_le (by decide)) ht trivial (eh ▸ h.spacelike _)
  rw [em] at ek
  exact Prod.ext eh.symm ek.symm

variable [CurvatureAPI] [SecondAPI] [SurfaceAPI] [Cartan.GeometryAPI] [Cartan.GaugeAPI]
  [Split.API] [Stable.API]
  {n : ℕ} {c : V 3} {a b : V n}

private lemma obstruction (hx : X.Valid) (hy : Y.Valid) (ht : Tagged c a X.data)
    {q : X.M → Y.M} (hr : ∀ᶠ z in 𝓝 (X.σ c), Rich X.g Y.g q z)
    {k : V n → Field} (hk : Shows k b Y (q (X.σ c))) :
    ∃ w, Lip (decode k) (b,w) ∧ a = decode k (b,w) := by
  obtain ⟨p⟩ := Split.split hx.toDev
  have s := Stable.API.whole hx p
  obtain ⟨U,e,u,y,hyU,eq,F⟩ := hk
  let r := Function.invFunOn e U
  let w := (r ∘ q) ∘ p.e
  have ew : w (tx 0 c) = y := by
    change r (q (p.e _)) = _
    rw [p.mark, ← eq]
    exact u.iso.injOn.leftInvOn_invFunOn hyU
  have R : ∀ᶠ z in 𝓝 (tx 0 c),
      Rich (ofSlice p.lor.mat) (ofSlice (k b)) w z := by
    apply rich_comp (rich_near s.iso.toLocalIso trivial)
    rw [p.mark]
    exact rich_comp hr (rich_near u.iso.invFunOn.toLocalIso ⟨_,hyU,eq⟩)
  rw [← data hx s] at ht
  revert F
  rw [← ew]
  apply recover ht
  refine ⟨live hx s trivial, ew.symm ▸ live hy u hyU, ?_⟩
  filter_upwards [R] with z hz
  rw [Coord.pullback, jacmat_eq_jac]
  exact ⟨cdAt_flat_iff.mp hz.cd, hz.det, hz.scale⟩

lemma Atlas.excludes {d : V n → Data} {S : Set (V n)} {T : Set (V n → Field)}
    (h : Atlas d S T) (hb : b ∈ S) {u : Data} (ht : Tagged c a u)
    (ha : ∀ k ∈ T, ∀ w, Lip (decode k) (b,w) → a ≠ decode k (b,w)) :
    Excludes c u (d b) := by
  intro M N g k U W σ τ hx ex hy ey P hc _ q hq
  let X : Mission := { M, g, U, σ }
  let Y : Mission := { M := N, g := k, U := W, σ := τ }
  rw [← ex] at ht
  have hr : ∀ᶠ z in 𝓝 (σ c), Rich g k q z := by
    filter_upwards [hq.isOpen.mem_nhds hc] with z hz
    exact ⟨hq.cd.cdAt (hq.isOpen.mem_nhds hz), hq.det z hz, hq.pull z hz⟩
  obtain ⟨k,hk,s⟩ := h b hb Y hy ey _ (hq.mapsTo hc)
  obtain ⟨w,l,e⟩ := obstruction (X := X) (Y := Y) hx hy ht hr s
  exact ha k hk w l e

end

/-!
## Assembly

Distinguish: select the family.
-/

section

public theorem provider [Split.API] [Stable.API] [Cau.DevSeed] [Cau.CBG]
    [GeoAPI] [GeoConvergenceAPI] [PathTheory] [LimitAPI]
    [CurvatureAPI] [SecondAPI] [SurfaceAPI] [Cartan.GeometryAPI] [Cartan.GaugeAPI] : API := by
  constructor
  intro w K ι B m ε hw hp v hv d
  -- Mark and insert.
  let n := 2 * (d+1) + Module.finrank ℝ State + 1
  obtain ⟨S,o,s,u,cd,h⟩ := marker n hp v hv
  -- Countably many target decoders.
  obtain ⟨T,hT,t⟩ := atlas o cd (fun x hx => (h x hx).1.vac)
  obtain ⟨U,hU,r⟩ := atlas (d := fun _ => w) o
    ((hw.cd.comp contDiff_snd).contDiffOn) (fun _ _ => hw)
  -- Select affine disk.
  obtain ⟨a,c,hc,da,g,ha⟩ := avoid (d := d) (by exact Nat.lt_succ_self _)
    (o.mem_nhds s) ((hT.union hU).image decode)
  refine ⟨u ∘ a, ?_, fun x => ?_⟩
  · exact contDiffOn_univ.mp (cd.comp
      (((da.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun _ _ => ⟨g _,trivial⟩))
  · obtain ⟨over,agree,tag⟩ := h _ (g x)
    exact ⟨over, agree,
      r.excludes hc tag (fun k hk => ha x c (.inl rfl) _ ⟨k,.inr hk,rfl⟩),
      fun y xy => t.excludes (g y) tag (fun k hk => ha x _ (.inr ⟨y,xy,rfl⟩) _
        ⟨k,.inl hk,rfl⟩)⟩

end

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Distinguish.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish
