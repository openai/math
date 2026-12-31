module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge.Mask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.DiagDiagonalLeg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil.APIAlgebraGraph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Sector estimate: defect gain

Three pieces of algebra for ADS Xray:

* A defect tests an exact property of a wave at a given real null
  covector. We'll use the phase polarization defect `flaw`, testing
  at either sense (important: we don't decompose actual fields into
  sense parts here); the current test of a connection, `glint`;
  and the state transversality test, `dent`. Exact cancellation
  follows from the pencil identities (`Light`, then `Along.shines`
  on labels including the full scale factors).
* Polarized null bound: we can estimate the actual cell contraction
  in terms of such defects (`Lucid.null_cost`).
* The tests have regular coefficients when seen as functions of
  position and normalized covector (`Glass`). So the defects
  vanish to first order in angle, on a wave differing only by the
  spatial frequency direction. Biased by an interior stripe mask,
  this matters: for a given ray, that angle has a power gain in L²
  (in time, `Compass.vine`).

Combining with the post calculation gives an actual sector gain
for these tests: inside one of the stripes, testing at the direction
of that stripe, we can bill those defects at a discount.
See `Manifest.flaw`, `.dent`, `.glint`.

Notation:
* `View` for a configuration (spatial position, solder, direction).
* `scope` given site and direction; `arrow` for stripe direction.
* `cell` for the bare tensor, `plaque` when contracted with
  a connection, `punch` for the trilinear contraction.
* `daily`: ordinary packet, `news`: post
  (`sea` state, `foam` phase, `knot` connection with p factor).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow

section
open scoped Extensions.Matrix

open _root_.Filter Topology Ultra RM Action Matrix WGeo.Ray
open scoped Matrix.Norms.Elementwise _root_.ContDiff

sb_fix_matrix

/-- Directional configuration. Canonical ray is of positive sense. -/
structure View where
  q : S3
  e : Mat 4 4
  h : V 3

abbrev Seed := WaveIx → ℂ
abbrev Grain := Ix.State → ℂ
abbrev Petal := Ix.Phase → ℂ
abbrev Rind := Ix.a → ℂ

namespace View

variable (v : View)

def g := solderMetric v.e

def brow (s : Sense) : V 3 :=
  match s with
  | .pos => v.h
  | .neg => -v.h

/-- Canonical covectors. -/
def key (s : Sense) := rootCov v.g s (v.brow s)

def n := rootRay v.g .pos v.h

lemma key_flip (s : Sense) : v.key (-s) = -v.key s := by
  have : v.brow (-s) = -v.brow s := by cases s <;> simp [brow]
  rw [key, this, rootCov_neg]
  rfl

lemma key_neg : v.key .neg = -v.key .pos := v.key_flip .pos

lemma ray (s : Sense) : rootRay v.g s (v.brow s) = v.n := by
  cases s
  · rfl
  · exact rootRay_neg v.g .pos _

variable {v}

lemma brow_ne (h : v.h ≠ 0) (s : Sense) : v.brow s ≠ 0 := by
  cases s <;> simp [brow,h]

lemma key_ne (h : v.h ≠ 0) (s : Sense) : v.key s ≠ 0 := by
  intro e
  apply brow_ne h s
  rw [← space_rootCov v.g s (v.brow s), show rootCov _ _ _ = 0 from e]
  rfl

variable (v)

def frame {I J : Type} (a : ASym I J) (s : Sense) := a v.q v.e (v.key s)
def main := Pencil.main v.q

variable [KitSym]

def proj (s : Sense) := v.frame symU s * (v.frame symV s)ᴴ

def faceMat (s : Sense) := v.main * v.proj s

/-- Phase defect. -/
def flaw (s : Sense) (f : Grain) (y : Petal) := y - v.faceMat s *ᵥ f

def tooth (b : Bool) (j : Fin 4) : Rind :=
  let m : V 4 := Pi.single j 1
  if b then probe v.e v.n m else probe v.e m v.n

def ribs (i : Fin 4) (f : Grain) : Rind := fun a => f (.inr (i,a))

/-- Transversality defect. -/
def dent (b : Bool) (i j : Fin 4) (f : Grain) := v.tooth b j ⬝ᵥ ribs i f

variable [TieSym]

def eye : Rind := jLow v.e v.n

def glint (b : Rind) := v.eye ⬝ᵥ b

structure Shines (f : Grain) (y : Petal) (b : Rind) : Prop where
  flaw (s : Sense) : v.flaw s f y = 0
  dent (d : Bool) (i j : Fin 4) : v.dent d i j f = 0
  glint : v.glint b = 0

/-- Canonical state obtained from an arbitrary amplitude. -/
def sprout (s : Sense) (m : Seed) := v.frame symU s *ᵥ m

def bud (s : Sense) (f : Grain) := v.frame symConn s *ᵥ f

/-- Light sees no defects (including transversality, and even if testing
at the opposite sense). -/
def Golden : Prop :=
  ∀ (s : Sense) (m : Seed) (a : ℝ),
    let f := v.sprout s m
    v.Shines f (v.main *ᵥ f) (a • v.bud s f)

end View

lemma metric_one : solderMetric 1 = ESU.eta := by simp [solderMetric]

lemma metric_cd : ContDiff ℝ ∞ solderMetric :=
  (contDiff_id.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_id

lemma metric_reg : ∀ᶠ e in 𝓝 1, RootReg (solderMetric e) := by
  have h : RootReg (solderMetric 1) := metric_one.symm ▸ eta_reg
  filter_upwards [metric_cd.continuous.continuousAt.eventually h.eventually] with e g
  apply g
  simp [solderMetric, transpose_mul, eta_reg.symm, Matrix.mul_assoc]

/-! ## Exact cancellation -/

variable [KitSym] [TieSym]

/-- Interface to the pencil. -/
class Light : Prop where
  phase (q ζ) : symPhase0 q 1 ζ = Pencil.main q
  gold : ∀ᶠ e in 𝓝 1, ∀ v : View, v.e = e → v.h ≠ 0 → v.Golden

namespace View

variable [Primitive]

private structure SceneOK (v : View) : Prop where
  ne : v.h ≠ 0
  reg : RootReg v.g
  sound : Pencil.Sound v.e
  fiber (s : Sense) : SymbolFiber v.q v.e (v.key s)
  flux (s : Sense) : Flux v.q v.e (v.key s) s
  bar (s : Sense) : v.frame symK (-s) = barFiber (v.frame symK s)
  real (s : Sense) : star (primitiveSym v.q (v.key s)) = primitiveSym v.q (v.key s)

omit [TieSym] in
private lemma good_scene [KitSymOK] [KitFlux] [PencilCompact] [Pencil.KernelAPI] :
    ∀ᶠ e in 𝓝 1, ∀ v : View, v.e = e → v.h ≠ 0 → SceneOK v := by
  filter_upwards [metric_reg,Pencil.KernelAPI.sound,KitSymOK.fiber,KitFlux.flux,KitSymOK.k_equiv,
    PencilCompact.real_null] with e reg sound fiber flux equiv real
  rintro v rfl ne
  refine ⟨ne,reg,sound,fun s => fiber _ _ (key_ne ne s),fun s =>
    flux _ _ (key_ne ne s) s (by simp [key,space_rootCov,g]), fun s => ?_,
    fun s => real _ _ (key_ne ne s) (reg.null s _)⟩
  rw [frame,key_flip]
  exact (equiv _ _ (key_ne ne s)).1

variable [KitPencil] {v : View}

omit [TieSym] in
private lemma SceneOK.flip [Pencil.API] (e : SceneOK v) (s : Sense) :
    v.frame symK (-s) = v.frame symK s := by
  rw [e.bar, frame, KitPencil.k]
  refine (Pencil.API.K_conj ..).symm.trans ?_
  rw [e.real]
  simpa using Pencil.API.K_smul (t := -1) (by simp) v.q v.e
    (v.key s) (primitiveSym v.q (v.key s))

variable {f : Grain} {s : Sense}

omit [TieSym] [KitPencil] in
private lemma kill (e : SceneOK v) (s : Sense) (m : Seed) :
    v.frame symK s *ᵥ v.sprout s m = 0 := by
  simp only [sprout, frame, mulVec_mulVec, (e.flux s).polar, zero_mulVec]

omit [TieSym] in
private lemma fix [Pencil.API] (e : SceneOK v) (k : v.frame symK s *ᵥ f = 0)
    (t : Sense) : v.proj t *ᵥ f = f := by
  have z : v.frame symK t *ᵥ f = 0 := by
    rcases (show t = s ∨ t = -s by cases s <;> cases t <;> decide) with rfl | rfl
    · exact k
    · rwa [e.flip]
  have i : v.proj t + v.frame symE t * v.frame symK t = 1 := (e.fiber t).reconstruction
  simpa only [add_mulVec, ← mulVec_mulVec, z, mulVec_zero, add_zero, one_mulVec] using
    congrArg (· *ᵥ f) i

variable [PencilCompact]

omit [TieSym] in
private lemma polar (e : SceneOK v) (k : v.frame symK s *ᵥ f = 0) :
    Pencil.Polar v.q v.e (v.key s) (primitiveSym v.q (v.key s)) f := by
  rw [frame, KitPencil.k] at k
  exact ⟨key_ne e.ne s, e.reg.null s _, PencilCompact.dot (key_ne e.ne s),e.real s,k⟩

omit [TieSym] in
private lemma grad [Pencil.GraphAPI] (e : SceneOK v) (k : v.frame symK s *ᵥ f = 0) (i) :
    ribs i f = (Complex.I * v.key s i) • v.bud s f := by
  rw [bud,frame,KitPencil.conn]
  exact Pencil.GraphAPI.grad (polar e k).unit (polar e k).killed i

variable [Pencil.API]

omit [TieSym] in
private lemma transverse (e : SceneOK v) (k : v.frame symK s *ᵥ f = 0) (w) :
    probe v.e v.n w ⬝ᵥ v.bud s f = 0 ∧ probe v.e w v.n ⬝ᵥ v.bud s f = 0 := by
  obtain ⟨l,r⟩ := e.sound.transverse (polar e k) w
  have h := Pencil.API.probe_bil v.e
  rw [bud,frame,KitPencil.conn,← v.ray s, rootRay_eq, h.smul_left,h.smul_right,
    smul_dotProduct,smul_dotProduct,show rootVec v.g s (v.brow s) = raised v.e (v.key s) from rfl,l,r]
  simp

private lemma gold [TieSymOK] [Pencil.GraphAPI] (e : SceneOK v) : v.Golden := by
  intro s m a f
  have k := kill e s m
  refine ⟨fun t => ?_, fun d i j => ?_, ?_⟩
  · rw [flaw,faceMat,← mulVec_mulVec,fix e k t, sub_self]
  · have tr := transverse e k (Pi.single j 1)
    rw [dent, grad e k, dotProduct_smul]
    cases d <;> simp [tooth,tr]
  · rw [glint,dotProduct_smul,eye,TieSymOK.jLow_eq,smul_dotProduct,
      (transverse e k _).1,smul_zero,smul_zero]

end View

lemma light [Primitive] [KitPencil] [PencilCompact] [KitSymOK] [KitFlux] [TieSymOK]
    [Pencil.API] [Pencil.GraphAPI] [Pencil.KernelAPI] : Light :=
  ⟨fun q ζ => KitPencil.phase0 q 1 ζ, View.good_scene.mono fun _ h v e k => View.gold (h v e k)⟩

end
section

open _root_.Filter Topology Ultra RM Action Matrix WGeo.Ray
open scoped Matrix.Norms.Elementwise _root_.ContDiff

/-! ## Estimates for coefficients -/

abbrev Lens := V 4 × Mat 4 4 × V 3

def View.lens (v : View) : Lens := (v.q.1,v.e,v.h)

def wrap (x : Lens) : View := ⟨sph.toSph x.1,x.2.1,x.2.2⟩

structure Plain (v : View) : Prop where
  id : v.e = 1
  ne : v.h ≠ 0

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Glass (f : View → E) : Prop := ∀ ⦃v : View⦄, Plain v →
  ContDiffAt ℝ ∞ (fun x => f (wrap x)) v.lens

structure Lucid (v : Hy View) : Prop where
  near : Ultra.Near (𝓝 1) v.e
  unit : Ev (rad v.h = 1)

@[simp] lemma wrap_lens (v : View) : wrap v.lens = v := by
  exact congrArg (fun q => View.mk q v.e v.h) (sph.toSph_incl v.q)

variable {v w : Hy View}

lemma Lucid.ne (h : Lucid v) : Ev (v.h ≠ 0) :=
  h.unit.mono fun e => rad_pos_iff.mp (by rw [e]; norm_num)

lemma Lucid.shadow (h : Lucid v) :
    ∃ v₀ : View, Plain v₀ ∧ Ultra.Near (𝓝 v₀.lens) v.lens := by
  obtain ⟨q,y⟩ := exists_near_of_compactSpace v.q
  obtain ⟨d,z⟩ := exists_near_of_norm_le (h.unit.mono fun h => (norm_le_rad _).trans h.le)
  have e := (z.map_nhds continuous_rad.continuousAt).eq_of_const h.unit
  exact ⟨⟨q,1,d⟩, ⟨rfl, rad_pos_iff.mp (by rw [e]; norm_num)⟩,
    (y.map_nhds continuous_subtype_val.continuousAt).prodMk (h.near.prodMk z)⟩

variable {b : Budget} {f : View → E}

lemma Glass.price (k : Glass f) (h : Lucid v) : ‖f v‖ ≲[b] 1 := by
  obtain ⟨_,p,y⟩ := h.shadow
  simpa using near_price (b := b) (y.map_nhds (k p).continuousAt)

omit [NormedSpace ℝ E] in
lemma near_unit {x : Hy E} {a : E} (h : Ultra.Near (𝓝 a) x) (ne : a ≠ 0) :
    ‖x‖ ≐[b] 1 := by
  have l := (Ultra.Near.const _).ev_lt h.norm (half_lt_self (norm_pos_iff.mpr ne))
  exact ⟨near_price h,by ugrow [l,norm_pos_iff.mpr ne]⟩

lemma near_lip {x y : Hy E} {p q : E} (hx : Ultra.Near (𝓝 p) x) (hy : Ultra.Near (𝓝 q) y)
    {g : E → F} (kp : ContDiffAt ℝ ∞ g p) (kq : ContDiffAt ℝ ∞ g q) :
    ‖g x - g y‖ ≲[b] ‖x-y‖ := by
  by_cases e : p = q
  · subst q
    obtain ⟨K,s,ks,w⟩ := (kp.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    have h : Ev (‖g x - g y‖ ≤ K * ‖x - y‖) := by
      simp only [← dist_eq_norm]
      exact filter_all _ => w.dist_le_mul _ ¡(hx.mem ks) _ ¡(hy.mem ks)
    ugrow [h]
  exact (near_price ((hx.map_nhds kp.continuousAt).sub (hy.map_nhds kq.continuousAt))).trans
    (near_unit (hx.sub hy) (sub_ne_zero.mpr e)).2

lemma Glass.lip (k : Glass f) (h : Lucid v) (i : Lucid w) :
    ‖f v - f w‖ ≲[b] ‖v.lens - w.lens‖ := by
  obtain ⟨_,p,x⟩ := h.shadow
  obtain ⟨_,q,y⟩ := i.shadow
  simpa using near_lip x y (k p) (k q)

lemma Glass.post {g : E → F} (k : Glass f) (r : ContDiff ℝ ∞ g) :
    Glass (fun v => g (f v)) :=
  fun _ p => r.contDiffAt.comp _ (k p)

lemma glass_e : Glass View.e := fun _ _ => contDiffAt_snd.fst
lemma glass_h : Glass View.h := fun _ _ => contDiffAt_snd.snd
lemma glass_g : Glass View.g := glass_e.post metric_cd

lemma Plain.reg {v : View} (h : Plain v) : RootOpen v.g := by
  rw [View.g,h.id,metric_one]
  exact eta_reg.base

lemma glass_brow (s : Sense) : Glass (·.brow s) := by
  cases s
  · exact glass_h
  · exact glass_h.post contDiff_id.neg

lemma glass_key (s : Sense) : Glass (·.key s) := by
  intro v p
  exact RootOpen.cd_rootCov (by simpa using p.reg) s (glass_g p) (glass_brow s p)
    (by simpa using View.brow_ne p.ne s)

lemma glass_n : Glass View.n := by
  intro v p
  exact RootOpen.cd_rootRay (by simpa using p.reg) _ (glass_g p) (glass_h p)
    (by simpa using p.ne)

lemma Plain.transverse {v : View} (p : Plain v) : space (v.g *ᵥ v.n) ≠ 0 := by
  rw [View.n,rootRay_eq,mulVec_smul,p.reg.lower_rootVec]
  exact smul_ne_zero (inv_ne_zero (p.reg.time_ne .pos p.ne))
    (show space (rootCov _ _ _) ≠ 0 from (space_rootCov ..).symm ▸ p.ne)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma glass_pi {f : View → I → E} :
    Glass f ↔ ∀ i, Glass (fun v => f v i) :=
  ⟨fun h i _ p => contDiffAt_pi.mp (h p) i, fun h _ p => contDiffAt_pi.mpr fun i => h i p⟩

lemma glass_mat {a : View → Matrix I J ℂ} :
    Glass a ↔ ∀ i j, Glass (fun v => a v i j) :=
  glass_pi.trans (forall_congr' fun _ => glass_pi)

lemma Glass.adj {a : View → Matrix I J ℂ} (k : Glass a) :
    Glass (fun v => (a v)ᴴ) :=
  glass_mat.mpr fun i j => (glass_mat.mp k j i).post Complex.conjCLE.contDiff

lemma Glass.matmul {a : View → Matrix I J ℂ} {c : View → Matrix J K ℂ} (k : Glass a) (l : Glass c) :
    Glass (fun v => a v * c v) := by
  apply glass_mat.mpr
  intro i r v p
  exact ContDiffAt.sum fun j _ =>
    (glass_mat.mp k i j p).mul (glass_mat.mp l j r p)

lemma glass_frame {a : ASym I J} {d : ℝ} (k : CompactSym d a) (s : Sense) :
    Glass (fun v => v.frame a s) := by
  intro v p
  have ke := (mem_of_mem_nhds k v.q _ (View.key_ne p.ne s)).1
  refine ContDiffAt.comp (g := fun x : V 4 × Mat 4 4 × V 4 => a (sph.toSph x.1) x.2.1 x.2.2)
    _ ?_ (contDiffAt_fst.prodMk ((glass_e p).prodMk (glass_key s p)))
  simpa [p.id] using! ke

lemma glass_lift {f : S3 → E} (h : Cm S3 ∞ f) : Glass (fun v => f v.q) := by
  intro v _
  have k := h.cmAt.comp _ (sph.cdAt_toSph (sph.incl_ne_zero v.q))
  exact (cmAt_flat_iff.mp k).comp (f := Prod.fst) v.lens contDiffAt_fst

lemma glass_I : Glass (fun v => ESU.I₀ (0,v.q)) := by
  intro v p
  exact (glass_lift S3.cm_z p).prodMk ((cd_vecT contDiffAt_const
    (glass_lift S3.cm_xyz p).neg).prodMk ((glass_lift S3.cm_z p).div_const 2))

def View.cell (v : View) := AtI.triCell (ESU.I₀ (0,v.q)) v.e

attribute [local irreducible] AtI.triCell

lemma glass_cell [Pencil.API] : Glass View.cell :=
  fun _ p => Pencil.API.triCell_smooth.contDiffAt.comp _ ((glass_I p).prodMk (glass_e p))

lemma glass_main [Pencil.API] : Glass View.main :=
  glass_I.post Pencil.API.main_smooth

attribute [local irreducible] probe

lemma glass_tooth [Pencil.API] (d j) : Glass (fun v => v.tooth d j) := by
  intro v p
  cases d
  · exact Pencil.API.probe_smooth.contDiffAt.comp _
      ((glass_e p).prodMk (contDiffAt_const.prodMk (glass_n p)))
  · exact Pencil.API.probe_smooth.contDiffAt.comp _
      ((glass_e p).prodMk ((glass_n p).prodMk contDiffAt_const))

lemma glass_proj [KitSym] [KitSymOK] (s) : Glass (fun v => v.proj s) :=
  (glass_frame KitSymOK.u s).matmul (glass_frame KitSymOK.v s).adj

lemma glass_face [KitSym] [KitSymOK] [Pencil.API] (s) : Glass (fun v => v.faceMat s) :=
  glass_main.matmul (glass_proj s)

lemma eye_cd [KitSym] [TieSym] [TieSymOK] [Pencil.API] {e : Mat 4 4} {n : V 4}
    (ne : space (solderMetric e *ᵥ n) ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => jLow x.1 x.2) (e,n) := by
  have d : ContDiffAt ℝ ∞ (fun x => space (solderMetric x.1 *ᵥ x.2)) (e,n) :=
    cd_space ((metric_cd.comp contDiff_fst).contDiffAt.matrix_mulVec contDiffAt_snd)
  simp only [TieSymOK.jLow_eq]
  exact (((contDiffAt_rad ne).comp (f := fun x : Mat 4 4 × V 4 => space (solderMetric x.1 *ᵥ x.2))
    (e,n) d).inv (rad_pos_iff.mpr ne).ne').smul
    (Pencil.API.probe_smooth.contDiffAt.comp _
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_snd)))

lemma glass_eye [KitSym] [TieSym] [TieSymOK] [Pencil.API] : Glass (·.eye) := by
  intro v p
  exact (eye_cd (by simpa using! p.transverse)).comp
    (f := fun x => ((wrap x).e,(wrap x).n)) v.lens ((glass_e p).prodMk (glass_n p))

end

section

open _root_.Filter Topology Ultra RM Action Matrix WGeo.Ray
open scoped Matrix.Norms.Elementwise _root_.ContDiff

/-! ## Null bound -/

section
variable {B : Budget} {a b : Hy ℝ} {E : Type} [SeminormedAddCommGroup E]
  {I J : Type} [Fintype I] [Fintype J]

lemma peek {x : Hy (I → E)} (h : ‖x‖ ≲[B] a) (i : Hy I) : ‖x i‖ ≲[B] a :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm x i))) h

lemma total {x : Hy (I → E)} (h : ∀ i, ‖x i‖ ≲[B] a) : ‖∑ i, x i‖ ≲[B] a :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sum_le ..))) (softer h)

lemma toll_dot {x y : Hy (I → ℂ)} (p : ‖x‖ ≲[B] a) (q : ‖y‖ ≲[B] b) :
    ‖x ⬝ᵥ y‖ ≲[B] a*b :=
  total fun i => by simpa using (peek p i).mul (peek q i)

lemma toll {m : Hy (Matrix I J ℂ)} {x : Hy (J → ℂ)} (p : ‖m‖ ≲[B] a) (q : ‖x‖ ≲[B] b) :
    ‖m *ᵥ x‖ ≲[B] a*b :=
  price_pi fun i => toll_dot (peek p i) q

lemma free {m : Hy (Matrix I J ℂ)} {x : Hy (J → ℂ)} (p : ‖m‖ ≲[B] 1) (q : ‖x‖ ≲[B] b) :
    ‖m *ᵥ x‖ ≲[B] b := by simpa using toll p q

end

/-- Cell matrix, contracted with its first input. -/
def plaque (c : Ix.a → Ix.Phase → Ix.Phase → ℂ) (x : Rind) : Matrix Ix.Phase Ix.Phase ℂ :=
  .of fun i j => ∑ a, x a * c a i j

abbrev Tablet := Ix.a → Ix.Phase → Ix.Phase → ℂ

def punch (c : Tablet) (x : Rind) (y z : Petal) := y ⬝ᵥ (plaque c x *ᵥ z)

lemma punch_eq (c : Tablet) (x : Rind) (y z : Petal) :
    punch c x y z = ∑ a, x a * (y ⬝ᵥ (Matrix.of (c a) *ᵥ z)) := by
  simp only [punch,plaque,mulVec,dotProduct,of_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a i => ∑ j, x a * (y i * (c a i j * z j)))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  ring

lemma tri_eq [Period] [StagePt] [RawKit] [RawBasic]
    (z : ESU) (v w u : StateField) :
    triAt z (realizePhase v z) (realizePhase w z) (realizePhase u z) =
      sideSign z * punch (triCell z.2 (bothSolder pump z)) (toFn (projectConn v) z)
        (realizePhase w z) (realizePhase u z) := by
  rw [triAt,punch_eq]
  simp only [RawBasic.triCoeff_eq, cord_eq, mulVec,dotProduct,of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

variable {B : Budget} {v : Hy View}
  {x : Hy Rind} {y z : Hy Petal} {a b d : Hy ℝ}

lemma plaque_price {c : Hy Tablet} (h : ‖c‖ ≲[B] b) (k : ‖x‖ ≲[B] a) :
    ‖plaque c x‖ ≲[B] a*b :=
  price_pi fun i => price_pi fun j => total (x := fun r => x r * c r i j) fun r => by
    simpa using (peek k r).mul (peek (peek (peek h r) i) j)

lemma punch_price {c : Hy Tablet} (h : ‖c‖ ≲[B] 1)
    (hx : ‖x‖ ≲[B] a) (hy : ‖y‖ ≲[B] b) (hz : ‖z‖ ≲[B] d) :
    ‖punch c x y z‖ ≲[B] a*b*d :=
  (toll_dot hy (toll (plaque_price h hx) hz)).trans (by ugrow [])

variable [KitSym] [TieSym] [Pencil.API]

def projected (v : View) (s : Sense) (f : Grain) := v.faceMat s *ᵥ f

lemma factor_punch (v : View) (h : TieFiber v.e) (ne : v.h ≠ 0)
    (x : Rind) (f g : Grain) :
    punch v.cell x (projected v .neg f) (projected v .pos g) =
      v.glint x * ((v.proj .neg *ᵥ f) ⬝ᵥ
        (v.frame rayGram .pos *ᵥ (v.proj .pos *ᵥ g))) * 2 := by
  simp only [punch_eq,projected,View.faceMat,← mulVec_mulVec]
  refine (triSum_eq_legTest v.q v.e x _ _).trans ?_
  simp only [View.proj,View.frame,View.key_neg,← mulVec_mulVec,View.glint]
  rw [dotProduct_comm v.eye]
  exact h.opposition v.q .pos ne x _ _

variable [KitSymOK] [TieSymOK]
  {f g : Hy Grain}

lemma Lucid.null (k : Lucid v) (hf : ‖f‖ ≲[B] b) (hg : ‖g‖ ≲[B] d) (x : Hy Rind) :
    ‖punch v.cell x (projected v .neg f) (projected v .pos g)‖ ≲[B]
      ‖v.glint x‖ * b * d := by
  have h : ‖v.e - 1‖ ≺ 1 := by simpa [dist_eq_norm] using near_nhds_iff.mp k.near
  apply Budget.Bound.trans (.of_ev_eq (filter_all _ =>
    congrArg norm (factor_punch v ¡(TieSymOK.fiber h) ¡k.ne x f g)))
  have p := toll_dot (free ((glass_proj .neg).price k) hf)
    (free ((glass_frame TieSymOK.gram .pos).price k) (free ((glass_proj .pos).price k) hg))
  simp only [norm_mul]
  ugrow [p]

omit [TieSym] [Pencil.API] [KitSymOK] [TieSymOK] in
lemma split_punch (v : View) (f g : Grain) (x : Rind) (y z : Petal) :
    punch v.cell x y z = punch v.cell x (v.flaw .neg f y) z +
      punch v.cell x (projected v .neg f) (v.flaw .pos g z) +
      punch v.cell x (projected v .neg f) (projected v .pos g) := by
  simp [View.flaw,punch,projected,sub_dotProduct,mulVec_sub,dotProduct_sub]

/-- Reduction to defects. -/
lemma Lucid.null_cost (k : Lucid v) (hf : ‖f‖ ≲[B] b) (hg : ‖g‖ ≲[B] d)
    (hz : ‖z‖ ≲[B] d)
    (l : ‖x‖ * ‖v.flaw .neg f y‖ * d ≲[B] a)
    (r : ‖x‖ * b * ‖v.flaw .pos g z‖ ≲[B] a)
    (m : ‖v.glint x‖ * b * d ≲[B] a) :
    ‖punch v.cell x y z‖ ≲[B] a := by
  apply Budget.Bound.trans (.of_ev_eq (.of_forall (congrArg norm (split_punch v f g x y z))))
  have hp : ‖projected v .neg f‖ ≲[B] b := free ((glass_face .neg).price k) hf
  exact .norm_add (.norm_add
    ((punch_price (glass_cell.price k) .rfl .rfl hz).trans l)
    ((punch_price (glass_cell.price k) .rfl hp .rfl).trans r))
    ((k.null hf hg x).trans m)

end

section

open _root_.Filter Topology Ultra RM Action Matrix WGeo.Ray
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open Leak Leak.Rays Years

/-! ## Evaluation -/

abbrev cloth [StagePt] := bothSolder pump

def scope [StagePt] (y : ESU) (w : V 3) : View := ⟨y.2,cloth y,w⟩

def fieldCell [StagePt] (y : ESU) := triCell y.2 (cloth y)

variable [Request] [Design] [Scene] [Stage]

lemma cloth_per [StageOK] : Ev (Per cloth) := by
  filter_upwards [StageOK.background] with _ h
  intro y
  unfold cloth bothSolder otherSolder otherConn Reflection.pull
  rw [h.per]
  beta_reduce
  rw [show Reflection.wall.map (ESU.shift Period.len y) =
    ESU.shift Period.len (Reflection.wall.map y) from rfl,h.per]
  rfl

variable [StageDuo]

lemma cloth_near (y : Hy ESU) : Ultra.Near (𝓝 1) (cloth y) := by
  apply near_nhds_iff.mpr
  simp only [dist_eq_norm]
  have z : Ev (‖cloth y - 1‖ ≤ kitSize) := StageDuo.bound.mono fun k => by
    simpa using! k [] (by decide) y
  ugrow [z,kitSize_small]

variable {B : Budget} {c y : Hy ESU} {R δ Q : Hy ℝ}

lemma cloth_ink (y : Hy ESU) : Ink B 1 2 1 cloth y := by
  have k : Ink B 1 2 1 (fun y => cloth y - 1) y := by
    refine ⟨StageDuo.cm.mono (fun d => d.cmAt.sub cmAt_const), fun w l => ?_⟩
    exact .norm_of_le (StageDuo.bound.mono (fun d => d w (by exact_mod_cast l) y))
      (by simp; exact B.of_bound kitSize_small.bound)
  simpa using k.add (Ink.const (z := 1) (.const _))

lemma lucid (y : Hy ESU) {w : Hy (V 3)} (k : Ev (rad w = 1)) :
    Lucid (scope y w) :=
  ⟨cloth_near y,k⟩

lemma Glass.ink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : View → E}
    (k : Glass f) (p : Ev (0 < R)) (t : R ≲[B] 1)
    {w : Hy (ESU → V 3)} (d : Ink B R 2 1 w y) (u : Ev (rad (w y) = 1)) :
    Ink B R 2 1 (fun y => f (scope y (w y))) y := by
  have x : Ink B R 2 1 (fun y => (scope y (w y)).lens) y :=
    (((ink_spatial sph.cm_incl y).lesser two_inf).scale p t).prodMk
      (((cloth_ink y).scale p t).prodMk d)
  obtain ⟨_,g,e⟩ := (lucid y u).shadow
  simpa using x.post_two e ((k g).of_le two_inf)

def orientation : V 3 := Pi.single 0 1

omit [Request] [Design] [Scene] [Stage] [StageDuo] in
lemma orientation_unit : rad orientation = 1 := by
  simp [orientation,rad]

attribute [local irreducible] AtI.triCell

lemma fieldCell_ink [Pencil.API] (y : Hy ESU) : Ink B 1 2 1 fieldCell y :=
  glass_cell.ink (.of_forall zero_lt_one) .rfl (Ink.const (.const _)) (.of_forall orientation_unit)

lemma fieldCell_price [Pencil.API] (y : Hy ESU) : ‖fieldCell y‖ ≲[B] 1 :=
  (fieldCell_ink y).val

omit [StageDuo] in
lemma fieldCell_per [StageOK] : Ev (Per fieldCell) :=
  cloth_per.mono fun h y => congrArg (triCell y.2) (h y)

def arrow [StagePt] (a : Sense) (y : ESU) : View := scope y (nun a y)

variable [Stripe]

lemma Compass.lucid (k : Compass c R δ Q) (near : Near c R y) (a : Sense) :
    Lucid (arrow a y) :=
  Edge.lucid y (k.unit near a)

lemma Compass.slow [StageOK] (k : Compass c R δ Q) (a : Sense)
    {f : View → ℂ} (d : Glass f) :
    Slow c R (fun y => f (arrow a y)) :=
  ⟨cloth_per.mono (fun h y => congrArg (fun e => f ⟨y.2,e,nun a y⟩) (h y)),
   fun _ n => d.ink k.posR k.top ((k.nun_ink n a).lesser two_inf) (k.unit n a)⟩

end

section

open _root_.Filter Topology Ultra RM Action Matrix WGeo.Ray
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open Years Leak Leak.Rays Front

/-! ## Symbol of the post at a point -/

lemma scope_cell [StagePt] (y : ESU) (w) : (scope y w).cell = fieldCell y := rfl

section
variable [StagePt] [KitSym] (p : ℝ) (y : ESU) (ζ : V 4) (m : Seed)

/-- State, phase, cord posts. -/
def sea := route p (cutSym p) y ζ *ᵥ m
def foam := route p (phaseSym p) y ζ *ᵥ m
def knot := route p (connSym p) y ζ *ᵥ m

lemma sea_eq :
    sea p y ζ m = stageSym symU y ζ *ᵥ (((√p)⁻¹ * cutMask p ζ) • m) := by
  rw [sea,route,cutSym,smul_mul,Matrix.one_mul,mulVec_smul]
  rw [smul_mulVec,smul_mulVec,smul_smul]

lemma foam_eq [TieSym] [Light] :
    foam p y ζ m = Pencil.main y.2 *ᵥ sea p y ζ m := by
  rw [foam,route,phaseSym,emptySym,Light.phase,sea,route,
    smul_mulVec,smul_mulVec,mulVec_smul,mulVec_mulVec,Matrix.mul_assoc]

lemma knot_eq [KitSymOK] :
    knot p y ζ m = p • (stageSym symConn y ζ *ᵥ sea p y ζ m) := by
  have e : emptySym symConn y ζ = stageSym symConn y ζ := by
    unfold emptySym stageSym symConn
    exact Matrix.ext fun _ _ => congrFun (congrFun (congrFun
      (KitSymOK.symPhase_const _ _).symm _) _) _
  rw [knot,route,connSym,e,sea,route,smul_mul]
  simp only [smul_mulVec,mulVec_smul,mulVec_mulVec,Matrix.mul_assoc]
  rw [smul_comm]

end

variable [Stage] {p ρ : Hy ℝ} {y : Hy ESU} {w : Hy (V 3)} {ζ : Hy (V 4)}
  {B : Budget}

/-- Covector of either sign along this ray. -/
structure Along (ρ : Hy ℝ) (y : Hy ESU) (w : Hy (V 3)) (ζ : Hy (V 4)) : Prop where
  pos : Ev (0 < ρ)
  lucid : Lucid (scope y w)
  along : ∃ s, Ev (ζ = ρ • (scope y w).key s)

lemma Along.neg (h : Along ρ y w ζ) : Along ρ y w (-ζ) := by
  obtain ⟨s,k⟩ := h.along
  exact ⟨h.pos,h.lucid,-s,k.mono (by intro _ e; rw [e,View.key_flip,smul_neg])⟩

variable {I J : Type} [Fintype I] [Fintype J]

lemma Along.scale (h : Along ρ y w ζ) {a : ASym I J} {d : ℝ} (k : CompactSym d a)
    {s} (l : Ev (ζ = ρ • (scope y w).key s)) :
    Ev (stageSym a y ζ = (ρ ^ d) • (scope y w).frame a s) := by
  filter_upwards [l,h.lucid.near.mem k,h.lucid.ne,h.pos] with _ l k ne pos
  rw [l]
  exact (k _ _ (View.key_ne ne s)).2 _ pos

lemma Along.price (h : Along ρ y w ζ) {a : ASym I J} {d : ℝ} (k : CompactSym d a) :
    ‖stageSym a y ζ‖ ≲[B] ρ ^ d := by
  obtain ⟨s,l⟩ := h.along
  vgrow [h.scale k l,(glass_frame k s).price (b := B) h.lucid]

variable [KitSym] [KitSymOK]

lemma Along.shines [TieSym] [Light] (h : Along ρ y w ζ) (p : Hy ℝ) (m : Hy Seed) :
    Ev ((scope y w).Shines (sea p y ζ m) (foam p y ζ m) (knot p y ζ m)) := by
  obtain ⟨s,l⟩ := h.along
  filter_upwards [h.scale KitSymOK.u l,h.scale KitSymOK.conn l,
    h.lucid.near.mem Light.gold,h.lucid.ne] with _ u c g ne
  rw [foam_eq,knot_eq,c,smul_mulVec,smul_smul,sea_eq,u,smul_mulVec,← mulVec_smul]
  exact g _ rfl ne s _ _

omit [KitSym] [KitSymOK] [Stage] in
lemma cut_price (p : Hy ℝ) (ζ : Hy (V 4)) : cutMask p ζ ≲[B] 1 := by
  unfold cutMask bumpBand bumpLow
  exact .sub (.of_le (.of_forall (Real.smoothTransition.nonneg _))
      (.of_forall (Real.smoothTransition.le_one _)))
    (.of_le (.of_forall (Real.smoothTransition.nonneg _)) (.of_forall (Real.smoothTransition.le_one _)))

lemma Along.sea_price (h : Along ρ y w ζ) (k : Ev (0 < p)) (lo : ρ ≲[B] p) (m : Hy Seed) :
    ‖sea p y ζ m‖ ≲[B] ‖m‖ := by
  simp only [sea_eq]
  apply Budget.Bound.trans (toll (h.price KitSymOK.u) .rfl)
  simp only [norm_smul,Real.norm_eq_abs]
  ugrow [k,lo,h.pos,cut_price (B := B) p ζ]

lemma Along.foam_price [Pencil.API] [TieSym] [Light]
    (h : Along ρ y w ζ) (k : Ev (0 < p)) (lo : ρ ≲[B] p) (m : Hy Seed) :
    ‖foam p y ζ m‖ ≲[B] ‖m‖ := by
  simp only [foam_eq]
  have g (v : View) : v.main = Pencil.main v.q := rfl
  have hp : ‖Pencil.main y.2‖ ≲[B] 1 := by
    simpa only [g,scope] using glass_main.price (b := B) h.lucid
  exact free hp (h.sea_price k lo m)

lemma Along.knot_price (h : Along ρ y w ζ) (k : Ev (0 < p)) (lo : ρ ≐[B] p) (m : Hy Seed) :
    ‖knot p y ζ m‖ ≲[B] ‖m‖ := by
  simp only [knot_eq,norm_smul,Real.norm_eq_abs]
  apply Budget.Bound.trans (.mul .rfl (toll (h.price KitSymOK.conn) (h.sea_price k lo.1 m)))
  ugrow [h.pos,lo,k]

end

section

open _root_.Filter Topology Ultra RM Action Matrix WGeo.Ray
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open Gauge Years Leak Leak.Rays Front

/-! ## Reading on the ray labels -/

section
variable [RakePt] [StagePt] {p R u : ℝ}
variable (s : Sense) (j : Letter p R u) (t : ℝ)

def tipCov := (rake p R u).cov t s j

def hereView := scope (trail s j t) (face s j t)

lemma here_brow : (hereView s j t).brow s = dir (stalk s j t) := by
  cases s <;> simp [hereView,View.brow,scope,face,Sense.val]

lemma tip_eq : tipCov s j t = rad (stalk s j t) • (hereView s j t).key s := by
  rw [View.key,here_brow,← rootCov_smul _ _ (rad_nonneg _),rad_smul_dir]
  rfl

lemma tip_ray (ne : stalk s j t ≠ 0) : (hereView s j t).n = velocity s j t := by
  rw [← View.ray _ s,here_brow,← rootRay_smul _ _ (rad_pos_iff.mpr ne),rad_smul_dir]
  rfl

end

variable [Request] [Design] [Scene] [RakeData] [Stage] [StageDuo] [LabelAPI]
  {p R u : Hy ℝ}

lemma tip_along (sc : RakeScale p R) (s : Sense) (j : HLetter p R u) (t : Hy ℝ) :
    Along (rad (stalk s j t)) (trail s j t) (face s j t) (tipCov s j t) := by
  have ne := (LabelAPI.labels sc u).mono fun h => h.freq_ne t s j
  refine ⟨ne.mono rad_pos_iff.mpr,lucid _ (ne.mono ?_),s,.of_forall (tip_eq ..)⟩
  intro _ h
  rw [face,rad_smul,Sense.abs_val,one_mul]
  exact rad_dir h

end

section

open _root_.Filter Topology Ultra RM Action Matrix WGeo.Ray
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open Gauge Years Leak Leak.Rays Front

/-! ## Billing the defects -/

structure Packet where
  f : Grain
  y : Petal
  b : Rind

inductive Leaf
  | state (i : Ix.State)
  | phase (i : Ix.Phase)
  | conn (i : Ix.a)

def Leaf.hit (a : Packet) : Leaf → ℂ
  | .state i => a.f i
  | .phase i => a.y i
  | .conn i => a.b i

def Leaf.Paid : Leaf → Prop
  | .conn _ => True
  | _ => False

variable [Request] [Design] [RawKit]

def daily [Moment] [KitPt] (p : ℝ) (x : RunField) (z : ESU) : Packet :=
  ⟨shape p x z, coat p x z, cordUp p x z⟩

def news [Moment] [KitSym] [RakePt] [StagePt] (p R u : ℝ) (x : RunField)
    (t : ℝ) (s : Sense) (j : Letter p R u) : Packet :=
  let y := trail s j t
  let ζ := tipCov s j t
  let m := payload p R u x t s j
  ⟨sea p y ζ m,foam p y ζ m,knot p y ζ m⟩

variable [Scene] [RakeData] [KitSym] [Stage] [Kit]
  {p R Q u : Hy ℝ} {x : Hy RunField}

lemma Manifest.stay (h : Manifest p Q x) (l : Leaf) {pay : Bool} (k : pay → l.Paid) :
    Stay p Q pay (Fine Q x) (fun z => l.hit (daily p x z)) := by
  cases l with
  | state i =>
    cases pay
    · exact h.state.stay i
    · exact False.elim (k rfl)
  | phase i =>
    cases pay
    · exact h.phase.stay i
    · exact False.elim (k rfl)
  | conn i => exact (h.conn pay).stay i

lemma Manifest.track (h : Manifest p Q x) (k : Ev (p ≤ Q)) (sc : RakeScale p R) (l : Leaf) :
    Track p R u (thin p fun z => l.hit (daily p x z))
      (fun t s j => l.hit (news p R u x t s j)) := by
  cases l with
  | state i => exact h.state.track k sc i u
  | phase i => exact h.phase.track k sc i u
  | conn i => exact (h.conn true).track k sc i u

end

section

open _root_.Filter Topology Ultra RM Action Matrix WGeo.Ray
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open Gauge Years Leak Leak.Rays Front

variable [KitSym] [TieSym] {I : Type} [Fintype I]

def Packet.Bright (v : View) (a : Packet) := v.Shines a.f a.y a.b

/-- Reading a defect: scalar test vanishing on bright packets. -/
structure Read (pay : Bool) (f : View → Packet → ℂ) : Prop where
  via : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (l : I → Leaf) (m : View → I → ℂ),
    (∀ i, pay → (l i).Paid) ∧ Glass m ∧
      ∀ v a, m v ⬝ᵥ (fun i => (l i).hit a) = f v a
  zero {v a} : Packet.Bright v a → f v a = 0

variable [Pencil.API]

local instance : Nonempty Ix.a := ⟨⟨0,.inl ()⟩⟩

lemma dent_read (b i j) : Read false (fun v a => v.dent b i j a.f) :=
  ⟨⟨_,inferInstance,inferInstance,fun r => .state (.inr (i,r)),_,by simp,glass_tooth b j,
    fun _ _ => rfl⟩, fun h => h.dent ..⟩

lemma glint_read [TieSymOK] : Read true (fun v a => v.glint a.b) :=
  ⟨⟨_,inferInstance,inferInstance,.conn,_,fun _ _ => trivial,glass_eye,fun _ _ => rfl⟩,
    fun h => h.glint⟩

variable [KitSymOK]

lemma flaw_read (s i) : Read false (fun v a => v.flaw s a.f a.y i) := by
  refine ⟨⟨Option Ix.State,inferInstance,inferInstance,
      fun j => j.elim (.phase i) .state,
      fun v j => j.elim 1 (fun j => -v.faceMat s i j),
      by simp,glass_pi.mpr ?_,?_⟩,fun h => congrFun (h.flaw s) i⟩
  · rintro (_|j) v p
    · exact contDiffAt_const
    · exact (glass_mat.mp (glass_face s) i j p).neg
  · intro v a
    simp [View.flaw,mulVec,dotProduct,Fintype.sum_option,Leaf.hit,sub_eq_add_neg]

omit [Pencil.API] [KitSymOK] in
lemma Read.cost {pay : Bool} {f : View → Packet → ℂ} (h : Read pay f)
    {v w : Hy View} {a : Hy Packet} {b : Budget} {A : Hy ℝ}
    (k : Lucid v) (j : Lucid w) (l : Ev (Packet.Bright v a))
    (p : ∀ r : Leaf, ‖r.hit a‖ ≲[b] A) :
    ‖f w a‖ ≲[b] ‖v.lens - w.lens‖ * A := by
  obtain ⟨_,_,_,r,m,_,g,e⟩ := h.via
  apply Budget.Bound.trans _ (toll_dot (g.lip k j) (price_pi fun i => p (r i)))
  apply Budget.Bound.of_ev_eq
  filter_upwards [l] with _ l
  rw [sub_dotProduct,e,e,h.zero l,zero_sub,norm_neg]

variable [Request] [Design] [Scene] [Stage] [RakeData] [Light] [StageDuo] [RakeBasic] [LabelAPI]
  {p R u : Hy ℝ} {x : Hy RunField}

lemma Leaf.price (l : Leaf) (sc : RakeScale p R) (s) (j : HLetter p R u)
    {t : Hy ℝ} (ht : Ev (t ∈ dTime R u)) (x : Hy RunField) :
    ‖l.hit (news p R u x t s j)‖ ≲[faint] ‖payload p R u x t s j‖ := by
  have h := tip_along sc s j t
  have g := freq_rad (b := faint) sc ht s j
  cases l with
  | state i => exact peek (h.sea_price sc.p_pos g.1 _) i
  | phase i => exact peek (h.foam_price sc.p_pos g.1 _) i
  | conn i => exact peek (h.knot_price sc.p_pos g _) i

variable {pay : Bool} {f : View → Packet → ℂ} {c : Hy ESU} {δ Q : Hy ℝ}
  [Stripe] [Angular] [RayShape] [Trails]

lemma Read.gain (k : Read pay f) (h : Compass c R δ Q) (a : Sense) (sc : RakeScale p R)
    (s) (j : HLetter p R u) (x : Hy RunField) :
    Major (postvol R u) fun t z =>
      ‖mask c R δ a (trail s j t) * f (arrow a (trail s j t)) (news p R u x t s j)‖ ≲[faint]
        (√R * δ^4) * z * ‖payload p R u x t s j‖ := by
  majorize [h.vine a sc u s j, dTime_major R u] with t z w ht
  simp only [norm_mul]
  by_cases e : Ev (mask c R δ a (trail s j t) = 0)
  · exact .trans (.of_ev_eq (e.mono (by simp +contextual))) .zero
  have g := tip_along sc s j t
  apply (h.mask a).price _ |>.mul_left
  apply (k.cost (a := news p R u x t s j) g.lucid (h.lucid (h.mask_site (ev_not.mpr e)).1 a) (g.shines p _)
    (fun l => l.price sc s j ht x)).trans
  simp [arrow,scope,View.lens,Prod.norm_mk]
  exact (w (ev_not.mpr e)).mul .rfl

variable [StageOK] [RawKit] [Kit] [ZAPI] [BaseAPI] [TimeAPI]
  [AlphaAPI] [DemodAPI] [RakePositive]

lemma Read.sector (k : Read pay f) (h : Compass c R δ Q) (a : Sense)
    (hx : Manifest p Q x) (hi : pay → LitBand δ R p) :
    Receipt c R p Q pay (Fine Q x) δ (Inside c R δ a)
      (fun y => f (arrow a y) (daily p x y)) := by
  obtain ⟨I,_,_,l,m,paid,g,e⟩ := k.via
  refine bill_sector (m := fun i => mask c R δ a * fun y => m (arrow a y) i)
    (f := fun i y => (l i).hit (daily p x y)) hx.toPermit h.room
    (fun _ r => r.1) (fun i => h.decorate a (h.slow a (glass_pi.mp g i)))
    (fun i => hx.stay (l i) (paid i)) hi ?_
    (fun i t s j => (l i).hit (news p R c.1 x t s j)) (fun w sc i => hx.track w sc (l i)) ?_
  · intro y hy
    filter_upwards [h.mask_one hy] with _ t
    simp only [blend,Pi.mul_apply,t,one_mul]
    exact e _ _
  · intro sc s j
    majorize [k.gain h a sc s j x] with t z g
    simp only [blendPost, pickup, Pi.mul_apply, mul_assoc, ← Finset.mul_sum]
    simpa only [← e,dotProduct,mul_assoc] using! g

lemma Manifest.flaw (hx : Manifest p Q x) (h : Compass c R δ Q) (a : Sense) (s) :
    Fare c R Q x δ (Inside c R δ a)
      (fun y => ‖(arrow a y).flaw s (shape p x y) (coat p x y)‖) :=
  Receipt.vector_fare (p := p) fun i => (flaw_read s i).sector h a hx (by simp)

lemma Manifest.dent (hx : Manifest p Q x) (h : Compass c R δ Q) (a : Sense) (b i j) :
    Fare c R Q x δ (Inside c R δ a)
      (fun y => ‖(arrow a y).dent b i j (shape p x y)‖) :=
  ((dent_read b i j).sector h a hx (by simp)).fare

lemma Manifest.glint [TieSymOK] (hx : Manifest p Q x) (h : Compass c R δ Q) (a : Sense)
    (hi : LitBand δ R p) :
    Taxi c R Q x δ (Inside c R δ a)
      (fun y => ‖(arrow a y).glint (cord p x y)‖) := by
  apply (glint_read.sector h a hx (fun _ => hi)).taxi hx.pos
  intro y _
  simp only [View.glint,daily,cordUp, Pi.smul_apply,dotProduct_smul,norm_smul,Real.norm_eq_abs]
  ugrow []

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Edge.light

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge
