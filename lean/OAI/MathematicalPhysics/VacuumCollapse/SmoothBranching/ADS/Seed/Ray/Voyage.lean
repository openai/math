module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Optical chart estimates in perturbations

Pass to the metric of a perturbation actually used in `Optics`.
Each chart now has all-order control with losses. The orientation
of the axial gap matters: to estimate a derivative at an
intersection we will compare to *earlier* gaps. Interpolate
at a small power scale, charging a slightly larger exponent per
derivative. Importantly, the quantitative proxy estimate in
the early interval needs no strong high-jet bounds on the proxy
itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealLinear Ultra.Grow VRing

open _root_.Set _root_.Filter _root_.Matrix Hamilton
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open Ultra Ultra.March Billing

/-!
## Traveling in a perturbation of a beacon
-/

section

open CEFE
open Tube (transverse disc)

section
variable [Request] [Design] [Scene]

lemma h_small : h ≺ 1 := by
  have e : Ev (0 < h ∧ h ≤ d) := .of_forall ⟨h_pos,h_lt_d.le⟩
  ugrow [d_small,e]

lemma fee : (h ≺[loss] 1) ∧ Ev (0 < h∧ nick = h ^ (1e-15:ℝ)) := by
  have e : Ev (0 < h) := .of_forall h_pos
  have k : Huge 0 h⁻¹ := fun _ s => by obtain ⟨_,n⟩ := std_zero_iff.mp s; ugrow [n,h_small,e]
  exact ⟨by ugrow [k.one_strict,e], .of_forall ⟨h_pos,rfl⟩⟩

lemma nick_small : nick ≺ 1 := by ugrow [fee]

lemma nick_large : Ev (1 ≤ nick⁻¹) := by ugrow [fee]

end

lemma cd_metric : ContDiff ℝ ∞ Raw.metric :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_rawmetric contDiffAt_id

lemma sym (x : Raw) : x.metric.IsSymm := (show (eta 4).IsSymm by simp [eta, Matrix.IsSymm]).pull _

lemma det {x : Raw} (g : x.cof.det ≠ 0) : x.metric.det ≠ 0 := by
  rw [Raw.metric,pull,det_mul,det_mul,det_transpose]
  exact mul_ne_zero (mul_ne_zero g (by norm_num [eta,Fin.prod_univ_succ])) g

section Regular
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Hy E} {x : E} {f : Hy (E → F)} {f₀ : E → F}

lemma translate {k : Hy ℕ} {A : Hy ℝ} {v : Hy E} {b : Budget}
    (h : JetAt b k A f (p+v)) : JetAt b k A (fun z => f (z+v)) p :=
  ⟨h.cd.mono fun c => c.comp (f:=fun z => z+v) p (contDiffAt_id.add contDiffAt_const),
   by simpa only [jnorm_comp_add_right] using h.bound⟩

lemma periodic {k : ℕ} {T : Hy ℝ} {v : Hy E}
    (h : SteadyAt k T f (p+v)) (e : Ev (Function.Periodic f v)) :
    SteadyAt k T f p :=
  fun j => (translate (h j)).congr (e.mono fun d => Eventually.of_forall fun z => (d z).symm)

lemma Light.steady [Request] [Design] [Scene] (l : Light nick⁻¹ f f₀ x)
    (n : p ≈≫ x) : SteadyAt 20 (h^(-Tube.q₀)) f p := by
  intro j; cases j with
  | zero =>
    simp only [pow_zero]
    have k := (l.jet n).of_le (show 20+0 ≤ 60 by decide)
    exact ⟨k.cd,Budget.bound_base.mpr (scalar k.jnorm)⟩
  | succ j =>
    refine ((l.zoom n (20+j.succ)).jet (.of_forall le_rfl)).mono ?_
    have g : Ev (max 1 nick⁻¹ = nick⁻¹) := nick_large.mono fun e => max_eq_right e
    have e : max 1 nick⁻¹ ≲[Budget.base] h^(-Tube.q₀) := by unfold Tube.q₀; ugrow [fee,g]
    have d : (max 1 nick⁻¹)^20 ≲[Budget.base] h^(-Tube.q₀) := by unfold Tube.q₀; ugrow [fee,g]
    simp only [show 20+j.succ-1 = j+20 by omega]
    simp only [pow_add,pow_succ _ j]
    exact (e.pow j).mul d
end Regular

variable [Request] [Design] [Scene]

structure Line where
  D : Deck
  b : Pattern
  lens : Lens D b.U
  beacon : Beacon D b
  spans : lens.Spans (ship D b)
  ρ : ℝ
  k : Hy Chamber.KCore
  spin : Hy (Bool → ℝ)
  boost : Hy Form
  kGood : Chamber.KGood D.δ ρ k
  speed : Chamber.Speeds k.g spin
  wind : Windup b.U b.rect h peelPower boost

variable (c : Line)

/-- A voyage represents one member of the family under construction. -/
structure Voyage (c : Line) where
  W : Hy (V 4 → Raw)
  solves : Ev (∀ x ∈ slab, TrueAt 0 W x)
  load (x₀) (x : Hy (V 4)) : x₀ ∈ slab → x ≈≫ x₀ → Ev (x ∈ slab) →
    Load nick⁻¹ W c.b.W x x₀
  boosted (x : Hy (V 4)) : Ev (x ∈ c.D.sector (1.5 * c.b.U)) →
    JetAt loss 10 (h ^ (0.99999999 : ℝ)) (cloth W - c.D.fromEnd c.boost) x
  agrees : Ev (∀ x ∈ slab, c.D.phase x ≤ -0.00002 * nick → x 0 ≤ 0.05 →
    cloth W =ᶠ[𝓝 x] c.D.fromNative c.k.g)

namespace Line
open Ultra.Extensions

abbrev U := c.b.U
abbrev a := launch c.U
abbrev base := ship c.D c.b

lemma spin_limit (s : Bool) : c.spin s ≈≫ (c.base s).c := by
  change c.spin s ≈≫ Chamber.speed s
  have n : c.spin s - Chamber.speed s ≈≫ 0 := near_zero_iff.mpr (by ugrow [fee,c.speed.error s])
  simpa using n.add (Near.const (Chamber.speed s))

lemma good : c.D.Good := c.lens.good

lemma solves {x} (hx : x ∈ slab) : TrueAt 0 c.b.W x :=
  (c.beacon.basic.solves.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

lemma cd_cloth {x} (hx : x ∈ slab) : ContDiffAt ℝ ∞ (cloth c.b.W) x :=
  cd_metric.contDiffAt.comp x (c.solves hx).cd

lemma cd_rim {x} (hx : x ∈ slab) : ContDiffAt ℝ ∞ (rim c.b.W) x :=
  (c.solves hx).cd.fst.fst

section
variable {P : Type} [TopologicalSpace P] {f : Hy (P → V 4 → Raw)}

def voyage (r : Raft c.D c.b c.k c.boost f) (p : Hy P) : Voyage c where
  W := f p
  solves := r.solves.mono fun g x hx =>
    (g.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds p
  boosted := r.boosted p
  agrees := r.agrees.mono fun g x hx a b => (g x hx a b).mono fun _ m => m p
  load y x hy n hx := by
    have cd : Ev (ContDiffAt ℝ ∞ (f p) x) :=
      (r.solves.and hx).mono fun e =>
        ((e.1.filter_mono (nhds_le_nhdsSet e.2)).self_of_nhds p).cd
    exact ⟨nick_large,.of_jnorm_sub n (cd.mono fun m => m.of_le (by decide))
      ((c.solves hy).cd.of_le (by decide)) (near_zero_iff.mpr (r.close p x hx)),
        (r.steady p x hx).of_le (by decide),cd⟩

end

def sail [UIdx] (W : V 4 → Raw) (s : Bool) :=
  (c.base s).set (mast c.D (cloth W)) (c.spin s)

def chart [UIdx] (W : V 4 → Raw) (s : Bool) := c.lens.chart (c.sail W s)

lemma season : Ev (c.D.star-c.lens.r/3 ≤ c.D.star-2.5*nick) := by
  have v : Ev (2.5*nick < c.lens.r/3) := by ugrow [nick_small,c.lens.pos]
  exact v.mono fun e => by rlinear [e]

lemma mast_glass : Ev (c.D.mast c.lens.w ⊆ c.lens.glass) :=
  c.season.mono fun e _ x =>
    ⟨⟨e.trans x.2.1,x.2.2⟩,le_of_lt x.1⟩

lemma glass_wrap {z : Hy (V 4)} (hz : Ev (z ∈ c.lens.glass)) :
    ∃ k : Hy ℤ, ∃ z₀ ∈ c.lens.glass, z+loop k ≈≫ z₀ := by
  obtain ⟨_,_,n⟩ := isCompact_Icc.exists_near (hz.mono fun x => x.1)
  obtain ⟨k,x,b⟩ := shadow_cylinder (scalar n) (by ugrow [hz.mono fun x => x.2])
  exact ⟨k,x,b.closed c.lens.closed (hz.mono fun x => (c.lens.glass_loop ..).mpr x),b⟩

end Line

attribute [local irreducible] mast mainsail land Sail.aim Sail.nav Lens.back Lens.chart

namespace Voyage

variable {c} (Vg : Voyage c)

abbrev sail [UIdx] := c.sail Vg.W

abbrev chart [UIdx] (s : Bool) := c.lens.chart (Vg.sail s)

lemma load_cloth {a : V 4} (ha : a ∈ slab) {p : Hy (V 4)} (n : p ≈≫ a) (hp : Ev (p ∈ slab)) :
    Load nick⁻¹ (cloth Vg.W) (cloth c.b.W) p a :=
  (Vg.load a p ha n hp).post (warm cd_metric)

variable [SlabAPI] [Seeley.Theory]

lemma source (s : Bool) (a : V 4) (ha : Room c.D a) :
    Source nick⁻¹ (Vg.sail s).g (c.base s).g a := by
  change Source _ _ (mainsail c.D c.b) _
  rw [mainsail]
  exact source_mast c.good ha nick_large (fun _ h _ => Vg.load_cloth h)

lemma tint (s : Bool) : c.lens.Tint nick⁻¹ (Vg.sail s) (c.base s) :=
  (c.spans.fit s).quiver c.good c.beacon.launch_mem (c.spin_limit s)
    (.of_forall (repeats c.D _)) (Vg.source s)

lemma fit (s : Bool) : Ev (c.lens.Fit (Vg.sail s)) := (Vg.tint s).actual

lemma spans : Ev (c.lens.Spans Vg.sail) :=
  c.spans.transfer Vg.tint (Near.const _)

lemma periodic (s : Bool) (k : Hy ℤ) :
    Ev (Function.Periodic (Vg.chart s) (loop k)) :=
  (Vg.fit s).mono fun f => f.period k

variable {z : Hy (V 4)}

lemma steady (s : Bool) (hz : Ev (z ∈ c.lens.glass)) :
    SteadyAt 20 (h^(-Tube.q₀)) (Vg.chart s) z := by
  obtain ⟨k,_,_,n⟩ := c.glass_wrap hz
  exact Ray.periodic (((Vg.tint s).chart _).steady n) (Vg.periodic s k)

/-- Limit data at a chart point, without tracking longitude. -/
structure Plate (Vg : Voyage c) (s : Bool) (z : Hy (V 4)) (x : V 4) : Prop where
  glass : x ∈ c.lens.glass
  trans : transverse z ≈≫ transverse x
  near : Vg.chart s z ≈≫ c.lens.chart (c.base s) x
  jac : jacmat (Vg.chart s) z ≈≫ jacmat (c.lens.chart (c.base s)) x
  slab : Ev (Vg.chart s z ∈ slab)

lemma plate (s : Bool) (hz : Ev (z ∈ c.lens.glass)) : ∃ x, Vg.Plate s z x := by
  obtain ⟨k,x,b,n⟩ := c.glass_wrap hz
  have t := (Vg.tint s).chart x
  exact ⟨x,b,(near_transverse n).congr (.of_forall (trans_loop ..)),
    (t.near n).congr ((Vg.periodic s k).mono fun f => f _),
    (t.jac n).congr ((Vg.periodic s k).mono fun f => period_jac f _),
    (hz.and (Vg.fit s)).mono fun e => (e.2.dot e.1).in_slab⟩

end Voyage

namespace Voyage.Plate

variable {c} {Vg : Voyage c} {s : Bool} {z : Hy (V 4)} {x : V 4} (p : Vg.Plate s z x)
include p

lemma dot : c.lens.Dot (c.base s) x (c.lens.back (c.base s) x) :=
  (c.spans.fit s).dot p.glass

lemma speed :
    pd 0 (Vg.chart s) z ≈≫ pd 0 (c.lens.chart (c.base s)) x :=
  tendsto_pi_nhds.mpr fun i =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp p.jac i) 0)

variable [SlabAPI]

lemma det : 1 ≲ (jacmat (Vg.chart s) z).det :=
  (unit (p.jac.map_nhds continuous_id.matrix_det.continuousAt) p.dot.det).2

lemma cloth_near : cloth Vg.W (Vg.chart s z) ≈≫ cloth c.b.W (c.lens.chart (c.base s) x) :=
  (Vg.load_cloth p.dot.in_slab p.near p.slab).low.near

lemma margin {z' : Hy (V 4)} {s' : Bool} {y : V 4} (p' : Vg.Plate s' z' y) (d : s ≠ s')
    (e : Ev (Vg.chart s z = Vg.chart s' z')) :
    1 ≲ bil (cloth Vg.W (Vg.chart s z)) (pd 0 (Vg.chart s) z) (pd 0 (Vg.chart s') z') := by
  obtain ⟨k,_,_,w⟩ := c.spans.cross p.glass p'.glass d (near_eq p.near p'.near e)
  have f : pd 0 (c.lens.chart (c.base s')) (y+loop k) = pd 0 (c.lens.chart (c.base s')) y :=
    funext fun i => congrFun (congrFun (period_jac ((c.spans.fit s').period k) y) i) 0
  have g := w.margin (show mainsail _ _ = _ by rw [mainsail])
  rw [f] at g
  exact (unit (near_bil p.cloth_near p.speed p'.speed) g).2

lemma scrape (b : ‖transverse z‖ ≺ 1) (o : rim c.b.W (Vg.chart s z) ≺ 1) :
    1 ≲ ‖transverse ((jacmat (Vg.chart s) z)⁻¹ *ᵥ
      Coord.gradUp (cloth c.b.W) (rim c.b.W) (Vg.chart s z))‖ := by
  have l := p.dot.in_slab
  have a := c.cd_rim l
  have d := Ray.det (c.solves l).thread.det
  have g : ContinuousAt (Coord.gradUp (cloth c.b.W) (rim c.b.W))
      (c.lens.chart (c.base s) x) :=
    ((c.cd_cloth l).continuousAt.matrix_inv d).matrix_mulVec
      (continuousAt_pi.mpr fun _ =>
        (a.fderiv_right (m:=∞) (by decide)).continuousAt.clm_apply continuousAt_const)
  have w := (p.jac.prodMk (p.near.map_nhds g)).map_nhds
    ((continuousAt_fst.matrix_inv p.dot.det).matrix_mulVec continuousAt_snd)
  have t : transverse x = 0 := norm_eq_zero.mp (p.trans.norm.unique (near_zero_iff.mpr b))
  have v := p.dot.scrape (g:=cloth c.b.W) (Ω:=rim c.b.W) (show mainsail _ _ = _ by rw [mainsail]) d
    ((p.near.map_nhds a.continuousAt).unique (near_zero_iff.mpr o))
    (c.beacon.lamp s ⟨p.dot.berth.1,by rw [p.dot.trans,t,norm_zero]⟩)
  exact (unit (near_transverse w).norm (norm_ne_zero_iff.mpr v)).2

end Voyage.Plate

/-! ### Parameter family -/

namespace Line

variable [SlabAPI] [Seeley.Theory] {P : Type} [TopologicalSpace P] [FirstCountableTopology P]

omit [SlabAPI] [Seeley.Theory] [Request] [Design] [Scene] in
lemma fixed_set (S : Sail) (d : ℝ) (g k : Form) :
    S.set g d = (S.set k d).set (S.set g d).g (S.set k d).c := rfl

omit [SlabAPI] [Seeley.Theory] [FirstCountableTopology P] [Request] [Design] [Scene] in
lemma aims_tend {s : P → Sail} {p : P} {x : V 4}
    (fixed : ∀ q, s q = (s p).set (s q).g (s p).c)
    (b : (s p).Flying x)
    (t : ∀ t ∈ uIcc (s p).a (x 0),
      TendsCAt ∞ (𝓝 p) (fun q => (s q).g) (s p).g ((s p).aim (shift t x))) :
    TendsCAt ∞ (𝓝 p) (fun q => (s q).aim) (s p).aim x := by
  have v := b.flight.tends (l:=𝓝 p) (w:=fun q => (s q).g) (k:=∞)
    (by decide) (by decide) (fun u hu => by rw [← aim_shift,show (∞:ℕ∞ω)+1 = ∞ by decide]; exact t u hu)
  have e : (fun q => (s q).aim) =
      (fun q => hit (s q).g (s p).a ∘ send (s p).a (face (s p).s) (s p).c) :=
    funext fun q => by rw [fixed q,Sail.aim]; rfl
  rw [e,Sail.aim]
  exact (send_cd _ _ _).contDiffAt.tendsCAt.andThen (v.1.post cd_site.contDiffAt)

lemma tends [UIdx] {f : P → V 4 → Raw} (r : Runs f slab) (s : Bool)
    (ok : ∀ p, c.lens.Fit (c.sail (f p) s)) (p : P) (z : V 4) :
    TendsCAt ∞ (𝓝 p) (fun q => c.chart (f q) s) (c.chart (f p) s) z := by
  refine (ok p).tends (.of_forall ok) ?_ z
  let A q := c.sail (f q) s
  intro x hx
  have b := (ok p).bright hx
  have a : TendsCAt ∞ (𝓝 p) (fun q => (A q).aim) (A p).aim x := by
    refine aims_tend (s:=A) (fun q => fixed_set (c.base s) (c.spin s) _ _) b.flying fun t ht => ?_
    have u : t ∈ span c.b.U := by
      change t ∈ uIcc (launch c.b.U) (x 0) at ht
      rlinear (expand := [span,uIcc]) [hx.1,ht]
    exact tends_mast (g:=fun q => cloth (f q)) c.good ((ok p).bright (shift_berth hx u)).room fun _ hy =>
      ((r.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds p).post cd_metric.contDiffAt
  simp only [Sail.nav]
  exact a.post (b.room.1.land_cd c.good)

lemma runs [Nonempty P] {f : Hy (P → V 4 → Raw)} (r : Raft c.D c.b c.k c.boost f) :
    Ev (∀ s, Runs (fun p => c.chart (f p) s) univ) :=
  eventually_all.mpr fun s => by
    have e : Ev (∀ p, c.lens.Fit (c.sail (f p) s)) :=
      ev_forall.mpr fun p => (c.voyage r p).fit s
    exact (r.runs.and e).mono fun t => .of_forall fun _ p => c.tends t.1 s t.2 p _

end Line

namespace Voyage

variable {c} {z z' : Hy (V 4)} {Vg : Voyage c} {s s' : Bool}

structure Mark (Vg : Voyage c) (s : Bool) (z : Hy (V 4)) where
  x : V 4
  glass : Ev (z ∈ c.lens.glass)
  n : z ≈≫ x

namespace Mark

variable (a : Vg.Mark s z)

-- Actual and limiting sleeve labels

def q (_a : Vg.Mark s z) [UIdx] := c.lens.back (Vg.sail s) z

def site := c.lens.back (c.base s) a.x

lemma dot : c.lens.Dot (c.base s) a.x a.site :=
  (c.spans.fit s).dot (a.n.closed c.lens.closed a.glass)

variable [SlabAPI]

lemma bay : c.lens.bay ∈ 𝓝 a.site := (c.spans.fit s).hood a.dot.gate

variable [Seeley.Theory]

lemma here : Ev (c.lens.Dot (Vg.sail s) z a.q) :=
  (a.glass.and (Vg.fit s)).mono fun x => x.2.dot x.1

lemma back : Light nick⁻¹ (c.lens.back (Vg.sail s)) (c.lens.back (c.base s)) a.x :=
  (Vg.tint s).back a.dot.gate

lemma near : a.q ≈≫ a.site := a.back.near a.n

lemma shine : Shimmer nick⁻¹ (Vg.sail s) (c.base s) a.site :=
  (Vg.tint s).shines a.dot.berth

lemma aimed : (Vg.sail s).aim a.q ≈≫ (c.base s).aim a.site :=
  a.shine.aim.near a.near

lemma trans : Ev (transverse a.q = transverse z) := a.here.mono fun d => d.trans

end Mark

structure Bind (a : Vg.Mark s z) (b : Vg.Mark s' z') : Prop where
  diff : s ≠ s'
  same : Ev ((Vg.sail s).aim a.q = (Vg.sail s').aim b.q)

structure Clasp (Vg : Voyage c) (s s' : Bool) (z z' : Hy (V 4)) : Prop where
  diff : s ≠ s'
  e : Ev (Vg.chart s z = Vg.chart s' z')
  glass : Ev (z ∈ c.lens.glass)
  glass' : Ev (z' ∈ c.lens.glass)

lemma clasp (d : s ≠ s')
    (e : Ev (z ∈ c.D.mast c.lens.w ∧ z' ∈ disc c.lens.w ∧ Vg.chart s z = Vg.chart s' z')) :
    Vg.Clasp s s' z z' where
  diff := d
  e := e.mono fun x => x.2.2
  glass := (c.mast_glass.and e).mono fun x => x.1 x.2.1
  glass' := by
    filter_upwards [c.mast_glass,e] with _ m x
    have t : z 0 = z' 0 := by simpa only [chart,Lens.time] using congrFun x.2.2 0
    exact m ⟨x.2.1,by rw [← t]; exact x.1.2⟩

variable [SlabAPI] [Seeley.Theory]

namespace Bind

variable {a : Vg.Mark s z} {b : Vg.Mark s' z'} (d : Bind a b)
include d

lemma cross : c.lens.Crossing c.base s s' a.x b.x a.site b.site :=
  ⟨c.spans,d.diff,a.dot,b.dot,near_eq a.aimed b.aimed d.same⟩

omit [SlabAPI] [Seeley.Theory] in
lemma u : Ev (a.q 0 = b.q 0) := d.same.mono fun x =>
  by simpa only [Sail.aim_time] using congrFun x 0

end Bind

lemma Clasp.bind (w : Vg.Clasp s s' z z') :
    ∃ k l : Hy ℤ, ∃ a : Vg.Mark s (z+loop k), ∃ b : Vg.Mark s' (z'+loop l), Bind a b := by
  obtain ⟨k,x,_,n⟩ := c.glass_wrap w.glass
  let a : Vg.Mark s (z+loop k) :=
    ⟨x,w.glass.mono (fun b => (c.lens.glass_loop ..).mpr b),n⟩
  have cr : Ev (∃ l p, c.lens.Crossing Vg.sail s s' (z+loop k) (z'+loop l) a.q p) := by
    filter_upwards [Vg.spans,a.here,w.glass',w.e] with _ v d g e
    obtain ⟨l,_,p,m⟩ := v.cross d.glass g w.diff ((d.fit.period k z).trans e)
    exact ⟨l,p,(m.one.back.symm.trans d.back) ▸ m⟩
  obtain ⟨l,cr⟩ := ev_exists.mp cr
  obtain ⟨p,cr⟩ := ev_exists.mp cr
  obtain ⟨y,g,n⟩ := (Vg.tint s').limited (Near.const _) (cr.mono fun d => d.two.berth)
    (whole (a.aimed.congr (cr.mono fun d => d.same)))
  let b : Vg.Mark s' (z'+loop l) :=
    ⟨_,cr.mono (fun d => d.two.glass),
      (((Vg.tint s').stamp g).near n).congr (cr.mono fun d => d.two.stamp)⟩
  refine ⟨k,l,a,b,w.diff,?_⟩
  exact cr.mono fun d => d.same.trans (congrArg _ d.two.back.symm)

end Voyage

end

/-!
## The actual gap
-/

section

open Tube (transverse)

attribute [local irreducible] mast mainsail land read listen Sail.aim Sail.nav Sail.run
attribute [local irreducible] vector path

section Compare

variable {g f : Hy Form} {a b A : Hy ℝ} {x : Hy State} {z : Hy (ℝ → State)} {B : Budget}

/-- A C² metric comparison in a halo about the first metric's trajectory. -/
def Parallel (B : Budget) (A : Hy ℝ) (g f : Hy Form) (t : Hy ℝ) (x : Hy State) :=
  ∃ g₀ s y, t ≈≫ s ∧ x ≈≫ y ∧ Halo g t g₀ s y ∧
    ∀ w : Hy State, w ≈≫ y →
      Ev (ContDiffAt ℝ ∞ f (site (t,w))) ∧ JetAt B 2 A (f-g) (site (t,w))

lemma parallel {t : Hy ℝ} (p : Parallel B A g f t x) (ha : A ≺[B] 1) :
    (∃ g₀ s y, x ≈≫ y ∧ Halo f t g₀ s y) ∧ ‖vector f (t,x)-vector g (t,x)‖ ≲[B] A := by
  obtain ⟨g₀,s,y,n,v,h,r⟩ := p
  have e {w : Hy State} (m : w ≈≫ y) : Test.error f g t w.1 ≲[B] A :=
    (charge (scan_in n m.fst) (r w m).2).bound
  have q : Halo f t g₀ s y :=
    fun {w} m => (h m).via (r w m).1 (by ugrow [ha,e m])
  exact ⟨⟨_,_,_,v,q⟩, (B.of_bound ((q v).compare (h v))).trans (e v)⟩

lemma follow (r : Run g a b z) (l : b-a ≲ 1) (hx : ‖x-z a‖ ≺ 1)
    (ha : A ≺[B] 1) (h : ∀ t : Hy ℝ, Stop a b t → Parallel B A g f t (z t)) :
    Trip f a x b ∧ ‖path f a x b - z b‖ ≲[B] ‖x-z a‖ + |A| := by
  obtain ⟨C,hC,cp,e⟩ := B.uniform (· ∈ uIcc a b)
    (fun t => ‖vector f (t,z t)-vector g (t,z t)‖) (fun _ => A)
    (fun t ht => (parallel (h t ht) ha).2)
  have hr : ‖x-z a‖ + |C*A| ≺ 1 := by ugrow [ha,hC,hx]
  unfold Run at r
  obtain ⟨w,v⟩ := r.follow_deriv (x:=x) (W:=vector f) hr (by ugrow [])
    (fun t ht => by ugrow [l,(e.and ht).mono fun g => g.1 _ g.2])
    (fun t y ht hy => by
      obtain ⟨_,_,_,n,q⟩ := (parallel (h t ht) ha).1
      have s := q (closer n hy)
      exact ⟨s.vector_cd,show |b-a| * ‖lin f t y‖ ≲ 1 by ugrow [l,whole s.mat]⟩)
  refine ⟨.of_walk w fun t ht => ?_,?_⟩
  · obtain ⟨_,_,_,n,q⟩ := (parallel (h t ht) ha).1
    exact (q (closer n (by unfold path dynamics; ugrow [hr,v t ht]))).sound
  · unfold path dynamics
    ugrow [hC,v b stop_right]

end Compare

/-! ### Early axial proxy -/

variable [Request] [Design] [Scene]

def smear [UIdx] := h^(0.99999999:ℝ)

lemma smear_pos : Ev (0 < smear) := by unfold smear; ugrow [fee]

lemma smear_tiny : smear ≺[loss] 1 := by unfold smear; ugrow [fee]

lemma h_le_smear : h ≲[loss] smear := by unfold smear; ugrow [fee]

def blow [UIdx] := 0.1*h^(0.2:ℝ)

variable (c : Line)

namespace Line

lemma pos : 0 < c.U := c.beacon.small.1

def sailTime := Icc c.a c.U

lemma sail_span : c.sailTime ⊆ span c.U := fun _ h =>
  ⟨h.1,h.2.trans (by rlinear (expand := [uEnd]) [c.beacon.small])⟩

lemma sail_zero : (0:ℝ) ∈ c.sailTime := ⟨c.beacon.negative.le,c.pos.le⟩

def probe [UIdx] (s : Bool) := course c.a (read c.boost) s

def depth [UIdx] (s : Bool) (u : ℝ) := (vp (spoke (read c.boost) c.a (face s) 0 u)).1

def gap [UIdx] := diffV (read c.boost) c.a

lemma gap_eq [UIdx] (u : ℝ) : c.gap u = c.depth false u - c.depth true u := rfl

lemma breeze : Ev (Breeze c.boost c.U nick blow c.U) := by
  have f : Ev (∀ z ∈ harbor (1.9*c.U), Quiet 2 (c.U/2) (c.boost-c.b.rect) z) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      quiet ((c.wind.diff hz).jet (q:=nick⁻¹) (fun _ => .refl _) (by ugrow [fee]) 2)
        (.of_forall (half_pos c.pos)) (by ugrow [c.pos,fee])
  have e : c.U < 1.9*c.U := by rlinear [c.pos]
  filter_upwards [f,c.wind.sails,c.wind.launch] with _ f g j
  refine ⟨_,_,g,j,e,e, fun z hz ht => ((f z hz).trans (c.beacon.band z
    ⟨by rlinear [hz.1,c.pos], hz.2⟩ ht)).mono (by rlinear)⟩

lemma luff : Ev (Luff (read c.boost) c.U nick blow) := by
  have f : Ev (c.a ≤ nick ∧ 0 ≤ blow) := by unfold blow; ugrow [fee,c.beacon.negative]
  filter_upwards [c.breeze,f] with _ e x
  exact c.beacon.rule _ _ _ x.1 x.2 e

variable {u t : Hy ℝ}

lemma probes (hu : Ev (u ∈ c.sailTime)) (s : Bool) (z : Hy ℝ) :
    Ev ((c.probe s).aim (post u z) 2 = c.depth s u ∧ (c.probe s).aim (post u z) 3 = 0) := by
  filter_upwards [hu,c.luff] with _ hu g
  obtain ⟨a,b⟩ := g.axis (face s) (face_sq s) (z+Chamber.speed s*c.a) u hu
  rw [away,sub_eq_zero] at a
  rw [Sail.aim_site,probe,course_spoke]
  exact ⟨congrArg Prod.fst b, congrArg (fun x => x.2.1) a⟩

lemma lee (hu : Ev (u ∈ c.sailTime)) : Ev (0 ≤ c.gap u) :=
  (hu.and c.luff).mono fun x => (x.2.mono _ _ x.1.1 le_rfl x.1.2).1

lemma earlier (hu : Ev (u ∈ c.sailTime)) (ht : Ev (t ∈ c.sailTime)) (e : Ev (t ≤ u)) :
    c.gap t ≲ c.gap u := by
  have r : Ev (c.gap t ≤ c.gap u) := by
    filter_upwards [hu,ht,e,c.luff] with _ x y d k
    exact (k.mono _ _ y.1 d x.2).2
  ugrow [r,c.lee ht]

lemma lower (hu : Ev (u ∈ c.sailTime)) (e : Ev (2*nick ≤ u)) :
    h^(0.6:ℝ) ≺[loss] c.gap u := by
  have v : Ev (0 < nick) := by ugrow [fee]
  have d : Ev (nick ≤ u ∧ nick ≤ u-nick) :=
    (e.and v).mono fun k => by rlinear [k.1,k.2]
  have g : Ev ((u-nick)^3 * blow ≤ c.gap u) := by
    filter_upwards [d,hu,c.luff] with _ x y k
    exact k.lower u x.1 y.2
  unfold blow at g
  ugrow [d.mono (fun k => k.2),fee,g]

lemma depth_diff {s s' : Bool} (w : s ≠ s') (u : Hy ℝ) :
    (c.depth s u - c.depth s' u) ≐ c.gap u := by
  simp only [gap_eq]
  cases s <;> cases s' <;> try contradiction
  · exact .refl _
  · have t : Ev (c.depth true u - c.depth false u = -(c.depth false u - c.depth true u)) :=
      .of_forall (by intro; rw [neg_sub])
    ugrow [t]

end Line

omit [Request] [Design] [Scene] in
lemma Sail.Flying.ok {S : Sail} {q} (h : S.Flying q) : Sound S.g (q 0,S.run q) := by
  rw [Sail.run,path]; exact h.flight.sound

section Bearing
omit [Request] [Design] [Scene]

lemma transverse_le (x y : V 4) : ‖transverse x - transverse y‖ ≤ ‖x-y‖ :=
  show ‖sp (sp (x-y))‖ ≤ _ from (norm_sp_le _).trans (norm_sp_le _)

lemma transverse_close (x y : Hy (V 4)) :
    ‖transverse x - transverse y‖ ≲ ‖x-y‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (transverse_le ..))

lemma transverse_eq {x y : V 4} (a : x 0 = y 0) (b : x 1 = y 1) :
    ‖x-y‖ = ‖transverse x - transverse y‖ := by
  nth_rw 1 [← pack_self x, ← pack_self y]
  simp [pack,a,b,←tx_sub,norm_tx]

lemma central (q : V 4) :
    ‖q-post (q 0) (q 1)‖ = ‖transverse q‖ := by
  rw [transverse_eq (x:=q) (y:=post _ _) rfl rfl,post_trans,sub_zero]

lemma inv_scalar {f : ℝ → ℝ} {x v : ℝ} (d : HasDerivAt f v x) (h : v ≠ 0) :
    (fderiv ℝ f x).IsInvertible := by
  rw [d.hasFDerivAt.fderiv]
  exact ⟨Units.mk0 v h • ContinuousLinearEquiv.refl ℝ ℝ, by ext; simp⟩

variable {F : Hy Sail} {S : Sail} {t w : ℝ} {D : Deck} {T u z : Hy ℝ}
variable (a : Light T F.aim S.aim (post t w)) (b : S.Bright D (post t w))
include a b

lemma bearing (hu : u ≈≫ t) (hz : z ≈≫ S.aim (post t w) 1) :
    ∃ y : Hy ℝ, y ≈≫ w ∧ Ev (F.aim (post u y) 1 = z) := by
  have c : Light T (post u) (post t) w :=
    ((Light.const hu).prodMk Light.id).post (g₀:=fun x => post x.1 x.2) (by
      simp only [←pack_zero]; exact contDiffAt_fst.tx (contDiffAt_snd.tx contDiffAt_const))
  have d := ((c.andThen a).post (contDiff_apply ℝ ℝ (1:Fin 4)).contDiffAt)
  have p : HasDerivAt (post t) (Pi.single 1 1) w := by simpa only [pack_zero] using! deriv_pack t w 0
  obtain ⟨g,_,r,-⟩ := d.inverse (inv_scalar (deriv_elem
    ((b.flying.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt w p) 1) b.points.ne')
  exact ⟨g z,r.near hz,r.right hz⟩

lemma transverse_distance {q : Hy (V 4)} (n : q ≈≫ post t w) :
    ∃ y : Hy ℝ, y ≈≫ w ∧
      ‖transverse q‖ ≲ ‖transverse (F.aim q)-transverse (F.aim (post (q 0) y))‖ := by
  have v := n.apply 0
  obtain ⟨y,m,e⟩ := bearing a b v ((a.near n).apply 1)
  obtain ⟨g,_,r,-⟩ := a.inverse (invert_deriv b.det)
  have j := near_post (show q 0 ≈≫ t from v) m
  have h : ‖q-post (q 0) y‖ ≲ ‖transverse (F.aim q)-transverse (F.aim (post (q 0) y))‖ := by
    refine (r.light.lip (a.near n) (a.near j)).congr ?_ ?_
    · filter_upwards [r.left n,r.left j] with _ x y using by rw [x,y]
    · exact e.mono fun x => transverse_eq (by rw [Sail.aim_time,Sail.aim_time]; rfl) x.symm
  exact ⟨y,m, by simpa only [post_trans,sub_zero] using (transverse_close _ _).trans h⟩

end Bearing

/-- A label near the center of the early sleeve. -/
def Early (c : Line) (q : Hy (V 4)) :=
  Ev (q 0 ∈ c.sailTime) ∧ ∃ t w, q ≈≫ post t w

namespace Voyage

variable {c} (Vg : Voyage c) (s : Bool)

section Center

variable {u z : Hy ℝ} {t w : ℝ}
variable (e : Ev (u ∈ c.sailTime)) (n : u ≈≫ t) (m : z ≈≫ w)

include e n

lemma center_bay (w : ℝ) : post t w ∈ c.lens.bay :=
  ⟨c.sail_span (n.closed isClosed_Icc e),by rw [post_trans,norm_zero]; exact c.lens.pos.le⟩

lemma center_cabin (w : ℝ) : Cabin c.D ((c.base s).aim (post t w)) :=
  (c.spans.fit s).cabin (center_bay e n w) (n.closed isClosed_Icc e).2

variable [SlabAPI]

lemma boost_here (w : ℝ) {p : Hy (V 4)}
    (g : p ≈≫ (c.base s).aim (post t w)) :
    Ev (ContDiffAt ℝ ∞ (c.probe s).g p) ∧
    JetAt loss 2 smear ((c.probe s).g-(Vg.sail s).g) p := by
  have b := center_cabin s e n w
  have v := g.open (isOpen_cabin c.good) b
  have d : Ev (p 0 < 1.5*c.U) :=
    (g.apply 0).ev_lt (Near.const _) (by
      rw [Sail.aim_time]
      change t < 1.5*c.U
      rlinear [(n.closed isClosed_Icc e).2,c.pos])
  constructor
  · filter_upwards [v,d,c.wind.sails] with _ b t f
    exact read_cd (f.cd (b.1.1.harbor (by rlinear [t,c.pos])))
  · have j := Vg.boosted (land c.D p) ((v.and d).mono fun x => Cabin.sector x.1 c.good x.2.le)
    refine (jet_listen b.1.1 c.good g (j.of_le (.of_forall (by intro; decide)))).neg.congr ?_
    filter_upwards [v] with _ b
    filter_upwards [(isOpen_cabin c.good).eventually_mem b] with y h
    change read _ y - mast _ _ y = -_
    rw [mast_eq (Cabin.top h),listen_sub,Pi.sub_apply,neg_sub,
      h.1.1.listen_read c.good (f:=c.boost) rfl]

include m
variable [Seeley.Theory]

lemma probe_parallel :
    Parallel loss smear (Vg.sail s).g (c.probe s).g u ((Vg.sail s).run (post u z)) := by
  have b := center_bay e n w
  have sh := (Vg.tint s).shines b
  have p {x : Hy State} (k : x ≈≫ (c.base s).run (post t w)) :
      site (u,x) ≈≫ (c.base s).aim (post t w) := by
    rw [Sail.aim_site]
    exact (n.prodMk k).map_nhds (cd_site (k:=0)).continuous.continuousAt
  refine ⟨(c.base s).g,t,_,n,sh.run.near (near_post n m),fun {x} k => ?_,
    fun _ k => Vg.boost_here s e n w (p k)⟩
  have l := sh.source _ (p k)
  refine test_full ((c.spans.fit s).bright b).flying.ok l.cd n k
    (by simpa only [Sail.aim_site] using! l.low.of_le (show 2 ≤ 100 by decide))

end Center
end Voyage

section
omit [Request] [Design] [Scene]

lemma start_lip {s : Bool} {a η : ℝ} {q p : Hy (V 4)} {x : V 4} {u v : Hy ℝ}
    (n : q ≈≫ x) (m : p ≈≫ x) (k : u ≈≫ η) (l : v ≈≫ η) :
    ‖(send a (face s) u q).2 - (send a (face s) v p).2‖ ≲ |u-v| + ‖q-p‖ := by
  have t := lip (((cd_send a (face s)).contDiffAt.of_le (by decide)).snd)
    (k.prodMk n) (l.prodMk m)
  exact t.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro
    change max |u-v| ‖q-p‖ ≤ _
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))))

lemma Sail.run_shift (S : Sail) (q : V 4) (u : ℝ) :
    S.run (shift u q) = path S.g S.a (S.start q) u := by
  rw [run,start_shift]; rfl

lemma post_shift (u t w : ℝ) : shift u (post t w) = post u w := by vring

lemma aim_diff (S F : Sail) (q : V 4) :
    ‖F.aim q - S.aim q‖ ≤ ‖F.run q-S.run q‖ := by
  rw [Sail.aim_site,Sail.aim_site,site,site,← tx_sub,norm_tx]
  simp only [sub_self,norm_zero,max_le_iff]
  exact ⟨norm_nonneg _, le_max_left _ ‖(F.run q-S.run q).2‖⟩

end

namespace Voyage

variable {c} (Vg : Voyage c) (s : Bool)

variable [SlabAPI] [Seeley.Theory]

section Center

variable {u z : Hy ℝ} {t w : ℝ}
variable (e : Ev (u ∈ c.sailTime)) (n : u ≈≫ t) (m : z ≈≫ w)
include e n m
local notation "Q" => post u z
local notation "P" => c.probe s
local notation "X" => Vg.sail s

lemma probe_track :
    Ev ((P).Flying Q) ∧ ‖(P).aim Q - (X).aim Q‖ ≲[loss] smear := by
  let Z : Hy (ℝ → State) := path (X).g c.a ((X).start Q)
  have nq := near_post n m
  have g : Trip (X).g c.a ((X).start Q) u :=
    ((Vg.tint s).shines (center_bay e n w)).flying nq
  have j : ‖(P).start Q-(X).start Q‖ ≲ |Chamber.speed s - c.spin s| + ‖Q-Q‖ :=
    start_lip nq nq (Near.const _) (c.spin_limit s)
  have i : ‖(P).start Q - Z c.a‖ ≲[loss] smear := by
    simp only [Z,path_self]
    simp only [sub_self,norm_zero,add_zero] at j
    ugrow [j,c.speed.error s,h_le_smear,
      show Ev (Chamber.speed s-c.spin s = -(c.spin s-Chamber.speed s)) from
        .of_forall (by intro; rw [neg_sub])]
  obtain ⟨d,b⟩ := follow (z:=Z) g.run (f:=(P).g) (x:=(P).start Q)
    (by ugrow [scalar n]) (by ugrow [i,smear_tiny]) smear_tiny (fun t ht => by
      have w : Ev (t ∈ c.sailTime) := by
        filter_upwards [e,ht]; intro; rlinear (expand := [Line.sailTime,uIcc])
      obtain ⟨_,_,v⟩ := shadowStop (Near.const _) n ht
      have l := Vg.probe_parallel s w v m
      have eq : @Eq (Hy State) (Z t) ((X).run (post t z)) := by
        funext; rw [← post_shift t u,Sail.run_shift]; rfl
      rwa [eq])
  have k : ‖(P).run Q-(X).run Q‖ ≲[loss] smear := by
    simp only [Sail.run]; exact b.trans (by ugrow [i])
  exact ⟨d, by ugrow [k, show Ev _ from Ev.of_forall (aim_diff (X) (P) Q)]⟩

/-- Axis position of the booster through the early interval. -/
def bank (c : Line) (s : Bool) [UIdx] (u : ℝ) : V 2 :=
  tx (c.depth s u) 0

lemma center_bank :
    ‖transverse ((X).aim Q) - bank c s u‖ ≲[loss] smear := by
  have g := (Vg.probe_track s e n m).2
  have v : Ev (transverse ((P).aim Q) = bank c s u) := by
    filter_upwards [c.probes e s z] with _ t
    ext i; fin_cases i; exact t.1; exact t.2
  have k : Ev (‖transverse ((P).aim Q)-transverse ((X).aim Q)‖ =
      ‖transverse ((X).aim Q) - bank c s u‖) := v.mono fun e => by rw [e,norm_sub_rev]
  ugrow [k,transverse_close ((P).aim Q) ((X).aim Q),g]

include Vg in
omit e n in
lemma probe_before (d : Ev (u ∈ Icc c.a 0)) :
    Ev ((P).aim Q = axis u (z+Chamber.speed s*u) (1/3)) := by
  filter_upwards [(Vg.probe_track s (.of_forall c.sail_zero) (Near.const _) m).1,
    c.wind.sails,d] with _ f g d
  rw [Sail.aim_site,Line.probe,course_spoke,same_circle (face_sq s) c.beacon.negative
    ((course_fly ..).mp f)
    (fun t ht => before_read (by rlinear [c.pos]) g
      (c.beacon.cabin t _ (Ico_subset_Icc_self ht)).1.1 ht.2) d]
  rw [circle,chamber_speed,add_assoc,← mul_add,add_sub_cancel]; rfl

omit e n in
lemma center_zero :
    ‖(X).aim (post 0 z) - axis 0 z (1/3)‖ ≲[loss] smear := by
  obtain ⟨f,g⟩ := Vg.probe_track s (.of_forall c.sail_zero) (Near.const _) m
  have e : Ev ((P).aim (post 0 z) = axis 0 z (1/3)) := by
    simpa only [mul_zero,add_zero] using Vg.probe_before s (u:=0) m
      (.of_forall ⟨c.beacon.negative.le,le_rfl⟩)
  have k : Ev (‖(P).aim (post 0 z)-(X).aim (post 0 z)‖ =
      ‖(X).aim (post 0 z)-axis 0 z (1/3)‖) := e.mono fun e => by rw [e,norm_sub_rev]
  ugrow [k,g]

omit e n in
lemma center_time :
    ((X).nav c.D (post 0 z) 0 - c.D.star) ≲[loss] smear := by
  have n := near_post (Near.const 0) m
  have y := ((Vg.tint s).shines (center_bay (.of_forall c.sail_zero) (Near.const _) w)).aim.near n
  rw [c.beacon.ring_zero] at y
  have j := Vg.center_zero s m
  have k := lip (((ring_cabin c.good w).1.1.land_cd c.good).of_le (by decide)) y
    (closer y (y:=axis 0 z (1/3)) (by
      conv => lhs; intro; rw [norm_sub_rev]
      ugrow [j,smear_tiny]))
  have v : Ev (land c.D (axis 0 z (1/3)) 0 = c.D.star) :=
    .of_forall (land_time_zero _ (ring_cabin c.good z).1.1 rfl rfl)
  simp only [Sail.nav, Function.comp_apply]
  have l : Ev (|land c.D ((X).aim (post 0 z)) 0 - c.D.star| ≤
      ‖land c.D ((X).aim (post 0 z))-land c.D (axis 0 z (1/3))‖) :=
    v.mono fun e => by rw [← e]; exact norm_le_pi_norm (land c.D ((X).aim (post 0 z))-land c.D (axis 0 z (1/3))) 0
  ugrow [k,j,l]

end Center

variable {q p : Hy (V 4)}

lemma near_bank (e : Early c q) :
    ‖transverse ((Vg.sail s).aim q) - bank c s (q 0)‖ ≲[loss] ‖transverse q‖ + smear := by
  obtain ⟨e,t,w,n⟩ := e
  have n0 : q 0 ≈≫ t := n.apply 0
  have n1 : q 1 ≈≫ w := n.apply 1
  have g := (((Vg.tint s).shines (center_bay e n0 w)).aim.post transverse_cd.contDiffAt).lip n
    (near_post n0 n1)
  simp only [central] at g
  ugrow [g,Vg.center_bank s e n0 n1,smear_pos,
    triangle (transverse ((Vg.sail s).aim q)) (transverse ((Vg.sail s).aim (post (q 0) (q 1))))
      (bank c s (q 0))]

lemma by_bank (e : Early c q) :
    ‖transverse q‖ ≲[loss] ‖transverse ((Vg.sail s).aim q) - bank c s (q 0)‖ + smear := by
  obtain ⟨e,t,w,n⟩ := e
  have n0 : q 0 ≈≫ t := n.apply 0
  have b := center_bay e n0 w
  obtain ⟨y,m,g⟩ := transverse_distance ((Vg.tint s).shines b).aim
    ((c.spans.fit s).bright b) n
  have k := triangle (transverse ((Vg.sail s).aim q)) (bank c s (q 0))
    (transverse ((Vg.sail s).aim (post (q 0) y)))
  conv at k => rhs; intro; rhs; rw [norm_sub_rev]
  ugrow [g,k,smear_pos,Vg.center_bank s e n0 m]

variable {s} {s' : Bool}

lemma gap_fits (d : s ≠ s') (e : Early c q) (f : Early c p)
    (g : Ev ((Vg.sail s).aim q = (Vg.sail s').aim p)) :
    c.gap (q 0) ≲[loss] ‖transverse q‖ + ‖transverse p‖ + smear ∧
      ‖transverse p‖ ≲[loss] ‖transverse q‖ + smear + c.gap (q 0) := by
  let x : Hy (V 2) := transverse ((Vg.sail s).aim q)
  let y : Hy (V 2) := transverse ((Vg.sail s').aim p)
  let a : Hy (V 2) := bank c s (q 0)
  let b : Hy (V 2) := bank c s' (p 0)
  have j : ‖a-b‖ ≐ c.gap (q 0) := by
    have r : Ev (‖a-b‖ = |c.depth s (q 0)-c.depth s' (q 0)|) := by
      filter_upwards [g] with _ h
      have v : q 0 = p 0 := by simpa only [Sail.aim_time] using congrFun h 0
      simp [a,b,bank,v,←tx_sub,norm_tx]
    ugrow [r,c.depth_diff d (q 0)]
  have xe : ‖x-a‖ ≲[loss] ‖transverse q‖ + smear := Vg.near_bank s e
  have yf : ‖y-b‖ ≲[loss] ‖transverse p‖ + smear := Vg.near_bank s' f
  have yr : ‖transverse p‖ ≲[loss] ‖y-b‖+smear := Vg.by_bank s' f
  have v : Ev (x = y) := g.mono fun e => congrArg transverse e
  constructor
  · have t : Ev (‖a-b‖ ≤ ‖x-a‖+‖y-b‖) := v.mono fun e => by
      rw [norm_sub_rev x a,e]; exact norm_sub_le_norm_sub_add_norm_sub ..
    ugrow [xe,yf,t,smear_pos,j]
  · have t : Ev (‖y-b‖ ≤ ‖x-a‖+‖a-b‖) := v.mono fun e => by
      rw [e]; exact norm_sub_le_norm_sub_add_norm_sub ..
    ugrow [yr,xe,t,j,c.lee e.1,smear_pos]

end Voyage

/-! ### Separation in slab time -/

omit [Request] [Design] [Scene] in
lemma Lens.Dot.earlier {U D S q z} {L : Lens D U} [SlabAPI] (h : L.Dot S z q)
    {u} (g : u ∈ span U) : S.nav D (shift u q) 0 < z 0 ↔ u < q 0 := by
  have f := (clock_strict L.good (fun _ ht => h.fit.bright (shift_berth h.berth ht))).2
  simpa only [tx_sp, ← h.eq,Lens.time] using! (f.lt_iff_lt g h.berth.1)

omit [Request] [Design] [Scene] in
lemma Lens.Dot.later {U D S q z} {L : Lens D U} [SlabAPI] (h : L.Dot S z q)
    {u} (g : u ∈ span U) : z 0 < S.nav D (shift u q) 0 ↔ q 0 < u := by
  have f := (clock_strict L.good (fun _ ht => h.fit.bright (shift_berth h.berth ht))).2
  simpa only [tx_sp, ← h.eq,Lens.time] using! (f.lt_iff_lt h.berth.1 g)

namespace Voyage

variable {c} [SlabAPI] [Seeley.Theory]
variable {Vg : Voyage c} {s s' : Bool} {z z' : Hy (V 4)}

lemma depth_before (Vg : Voyage c) {u : Hy ℝ} (d : Ev (u ∈ Icc c.a 0)) (s : Bool) :
    Ev (c.depth s u = 1/3) := by
  have e : Ev (u ∈ c.sailTime) := d.mono fun x => ⟨x.1,x.2.trans c.pos.le⟩
  filter_upwards [c.probes e s 0,Vg.probe_before s (Near.const _) d] with _ f g
  rw [← f.1,g]; rfl

namespace Mark

variable (a : Vg.Mark s z) (d : ‖transverse z‖ ≺ 1)
include d

omit [Seeley.Theory] in
lemma center : transverse a.site = 0 := by
  rw [a.dot.trans]
  exact norm_eq_zero.mp ((near_transverse a.n).norm.unique (near_zero_iff.mpr d))

omit [Seeley.Theory] in
lemma post_site : post (a.site 0) (a.site 1) = a.site := by
  rw [←pack_zero,← a.center d,pack_self]

lemma early (e : Ev (a.q 0 ≤ c.U)) : Early c a.q :=
  ⟨(e.and a.here).mono fun x => ⟨x.2.berth.1.1,x.1⟩,a.site 0,a.site 1,
    by rw [a.post_site d]; exact a.near⟩

lemma tick {u : Hy ℝ} (n : u ≈≫ 0) :
    ((Vg.sail s).nav c.D (shift u a.q) 0 - c.D.star) ≲[loss]
      |u| + ‖transverse z‖ + smear := by
  have w := Vg.center_time s (a.near.apply 1)
  have p := near_post (Near.const 0) (a.near.apply 1)
  have r := near_shift n a.near
  rw [show shift 0 a.site = post 0 (a.site 1) by
    nth_rw 1 [← a.post_site d]; rw [post_shift]] at r
  have l := (((Vg.tint s).nav (center_bay (.of_forall c.sail_zero) (Near.const _) _)).post
    (contDiff_apply ℝ ℝ 0).contDiffAt).lip r p
  have v : Ev (‖shift u a.q - post 0 (a.q 1)‖ ≤ |u| + ‖transverse z‖) := by
    filter_upwards [a.trans] with _ e
    nth_rw 1 [← pack_self a.q]
    rw [e,←pack_zero]
    simp only [pack,shift,sp_tx,←tx_sub,norm_tx,sub_zero,sub_self,norm_zero,Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (max_le (add_nonneg (abs_nonneg _) (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  ugrow [l,v,w,smear_pos,
    triangle ((Vg.sail s).nav c.D (shift u a.q) 0) ((Vg.sail s).nav c.D (post 0 (a.q 1)) 0) c.D.star]

omit d in
lemma after (l : Ev (c.D.star+h^(peelPower/3) ≤ z 0))
    (k : ‖transverse z‖ ≲ h^(0.6:ℝ)) :
    Ev (2*nick ≤ a.q 0) := by
  have n : 2*nick ≈≫ 0 := near_zero_iff.mpr (by ugrow [fee])
  have t := a.tick (by ugrow [k,fee]) n
  have b : Ev (h^(peelPower/3) ≤ z 0 - c.D.star) := l.mono fun x => by rlinear [x]
  have r : Ev (((Vg.sail s).nav c.D (shift (2*nick) a.q) 0 - c.D.star) < z 0 - c.D.star) := by
    unfold peelPower at b
    unfold smear at t; ugrow [t,k,fee,b]
  filter_upwards [a.here,r,n.eventually (Icc_mem_nhds c.beacon.negative c.pos)] with _ e x y
  exact ((e.earlier (c.sail_span y)).mp (by rlinear [x])).le

end Mark

namespace Bind

variable {a : Vg.Mark s z} {b : Vg.Mark s' z'} (d : Bind a b)
include d

omit [SlabAPI] [Seeley.Theory] in
lemma swap : Bind b a := ⟨d.diff.symm,d.same.mono fun g => g.symm⟩

lemma early (k : ‖transverse z‖ ≺ 1) : Early c a.q :=
  a.early k (((a.near.apply 0).ev_lt (Near.const c.U)
    (d.cross.early.trans (by rlinear [c.pos]))).mono fun g => g.le)

lemma gap (k : ‖transverse z‖ ≺ 1) (k' : ‖transverse z'‖ ≺ 1) :
    c.gap (a.q 0) ≲[loss] ‖transverse z‖ + ‖transverse z'‖ + smear := by
  refine (Vg.gap_fits d.diff (d.early k) (d.swap.early k') d.same).1.trans (.of_abs_le ?_)
  filter_upwards [a.trans,b.trans] with _ x y; rw [x,y]

lemma separate (l : Ev (c.D.star+h^(peelPower/3) ≤ z 0)) :
    Ev (h^(0.6:ℝ) ≤ ‖transverse z‖ + ‖transverse z'‖) := by
  by_contra k
  rw [← ev_not] at k
  have x : ‖transverse z‖ ≺ 1 := by ugrow [k,fee]
  have g := d.gap x (by ugrow [k,fee])
  unfold smear at g
  have v := c.lower (d.early x).1 (a.after l (by ugrow [k]))
  exact v (by ugrow [g,k,fee])

end Bind

lemma Clasp.separate (w : Vg.Clasp s s' z z')
    (l : Ev (c.D.star+h^(peelPower/3) ≤ z 0)) :
    Ev (h^(0.6:ℝ) ≤ ‖transverse z‖ + ‖transverse z'‖) := by
  obtain ⟨_,_,_,_,d⟩ := w.bind
  simpa only [trans_loop] using d.separate (by simpa only [time_loop])

end Voyage

end

/-!
## Derivative cost of the transverse transition
-/

section

open Tube (transverse disc lat)

attribute [local irreducible] mast mainsail land read listen Sail.run Sail.aim Sail.nav
attribute [local irreducible] Lens.back Lens.chart

section Real

variable {D : Deck} {U : ℝ} {L : Lens D U} {S : Sail} {q z : V 4}

lemma lat_zero : lat 0 = 0 := by
  funext i; cases i using Fin.cases <;> simp [lat]

lemma no_lat {x y : V 4} (hx : ‖sp x‖ ≤ 0.4) (hy : ‖sp y‖ ≤ 0.4)
    {k : Fin 3 → ℤ} (e : x = y + lat k) : x = y := by
  have hz : k = 0 := by
    funext i
    have g : sp x i = sp y i + k i := by simp only [e, sp,Pi.add_apply,lat,tx_succ]
    have u := (norm_le_pi_norm (sp x) i).trans hx
    have v := (norm_le_pi_norm (sp y) i).trans hy
    rw [Real.norm_eq_abs] at u v
    have r : |(k i : ℝ)| < 1 := by rlinear [u,v,g]
    have p : |k i| < 1 := by exact_mod_cast r
    change k i = 0
    rw [abs_lt] at p
    omega
  rw [e,hz,lat_zero,add_zero]

lemma op_disc {r} : IsOpen (disc r) := isOpen_lt transverse_cd.continuous.norm continuous_const

variable [SlabAPI]

lemma Lens.Fit.astern (h : L.Fit S) (hz : z ∈ disc L.w) :
    transverse (astern L.w (L.chart S) (L.chart S z)) = transverse z := by
  unfold Seed.astern
  split
  next g =>
    obtain ⟨p,k,e⟩ := g.choose_spec
    obtain ⟨k,e⟩ := h.chart_inj (Lens.narrow hz) (Lens.narrow p)
      (no_lat (h.bound _) (h.bound _) e)
    rw [e,trans_loop]
  next g => exact (g ⟨z,hz,0,by rw [lat_zero,add_zero]⟩).elim

lemma Lens.Dot.write_near (h : L.Dot S z q) :
    ∀ᶠ p in 𝓝 q, L.chart S (S.stamp D p) = land D (S.aim p) := by
  have t := (h.bright.cd_stamp L.good).continuousAt.tendsto
  rw [h.stamp] at t
  have b : L.bay ∈ 𝓝 q := h.back ▸ h.fit.hood h.gate
  filter_upwards [b,t.eventually (h.fit.frame_near h.glass)] with p hp e
  rw [e,Lens.frame,Function.comp_apply,h.fit.left hp,Sail.nav,Function.comp_apply]

def blend (L : Lens D U) (S S' : Sail) :=
  transverse ∘ astern L.w (L.chart S') ∘ L.chart S

lemma Lens.Dot.blends {z' p S'} (h : L.Dot S z q) (h' : L.Dot S' z' p)
    (hz : z' ∈ disc L.w) {J : V 4 → V 4} (j : Tendsto J (𝓝 z) (𝓝 p))
    (k : ∀ᶠ y in 𝓝 z, S.aim (L.back S y) = S'.aim (J y)) :
    blend L S S' =ᶠ[𝓝 z] transverse ∘ J := by
  have t := (h'.bright.cd_stamp L.good).continuousAt.tendsto
  rw [h'.stamp] at t
  filter_upwards [k,j.eventually h'.write_near,h.fit.frame_near h.glass,
    (t.comp j).eventually (op_disc.eventually_mem hz)] with y same e a b
  unfold Lens.frame Sail.nav at a
  simp only [Function.comp_apply,same] at a
  rw [Function.comp_apply] at b
  rw [blend,Function.comp_apply,Function.comp_apply,a,← e,h'.fit.astern b,Sail.stamp_trans]
  rfl

end Real

section Ret

/-- Tangential projection. -/
def plane : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => pack (v 0) (v 1) 0
      map_add' := by intros; vring
      map_smul' := by intros; vring }

/-- Freeze transverse coordinate. -/
def freeze (z y : V 4) := plane y + (z - plane z)

lemma freeze_cd : ContDiff ℝ ∞ (fun p : V 4 × V 4 => freeze p.1 p.2) := by
  unfold freeze; fun_prop

lemma frozen {z y : V 4} (e : transverse y = transverse z) : freeze z y = y := by
  vring_mod [e]

lemma frozen_here (z : V 4) : freeze z z = z := frozen rfl

lemma frozen_trans (z y : V 4) : transverse (freeze z y) = transverse z := by vring

lemma freeze_d (z y : V 4) : HasFDerivAt (freeze z) plane y :=
  plane.hasFDerivAt.add_const _

lemma plane_single {i : Fin 4} (hi : i < 2) : plane (Pi.single i 1) = Pi.single i 1 := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> change @Eq (V 4) _ _ <;> vring

lemma frozen_germ {f : V 4 → V 2} {z : V 4} {l : List (Fin 4)}
    (h : ContDiffAt ℝ l.length f z) (d : ∀ i ∈ l, i < 2) :
    pds l (f ∘ freeze z) =ᶠ[𝓝 z] pds l f ∘ freeze z := by
  induction l with
  | nil => exact .rfl
  | cons i l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at h
    have c := h.pds (m:=1) l (by rw [add_comm])
    rw [pds_cons,pds_cons]
    refine ((ih (h.of_le le_self_add) (fun j hj => d _ (List.mem_cons_of_mem _ hj))).pd i).trans ?_
    have t := (freeze_d z z).continuousAt.tendsto
    rw [frozen_here] at t
    filter_upwards [t.eventually (c.eventually (by decide))] with y g
    rw [pd_comp (g.differentiableAt (by decide)) (freeze_d z y).differentiableAt,
      (freeze_d z y).pd,plane_single (d _ List.mem_cons_self)]
    rfl

lemma frozen_limit {f g : V 4 → V 2} {z : V 4} {l : List (Fin 4)}
    (e : f =ᶠ[𝓝 z] g) (h : ContDiffAt ℝ l.length g z) (d : ∀ i ∈ l, i < 2) :
    ‖pds l f z‖ ≤ ‖iteratedFDeriv ℝ l.length (g ∘ freeze z) z‖ := by
  have a := (frozen_germ h d).self_of_nhds
  rw [Function.comp_apply,frozen_here] at a
  rw [(e.pds l).self_of_nhds,← a]
  refine norm_pds_le (.comp z (by rwa [frozen_here]) ?_)
  unfold freeze; fun_prop

lemma pds_periodic {f : V 4 → V 2} {v : V 4}
    (p : Function.Periodic f v) (l : List (Fin 4)) : Function.Periodic (pds l f) v := by
  induction l with
  | nil => exact p
  | cons i l ih =>
    rw [pds_cons]
    intro x
    rw [pd,pd,← fderiv_comp_add_right, funext ih]

end Ret

/-! ### Scales and backward interpolation -/

variable [Request] [Design] [Scene]

def rung [UIdx] := h ^ (0.000005 : ℝ)
def step [UIdx] := Real.log h⁻¹ * rung

lemma rung_pos : Ev (0 < rung) := by unfold rung; ugrow [fee]

lemma rung_small : rung ≺[loss] 1 := by unfold rung; ugrow [fee]

lemma h_huge : Huge 0 h⁻¹ := fun _ s => by
  obtain ⟨_,n⟩ := std_zero_iff.mp s
  ugrow [n,fee]

lemma step_length : step ≲[loss] rung := by unfold step; ugrow [h_huge.log_subpow]

lemma step_large : (rung ≺ step) ∧ Ev (0 < step) := by
  have e := h_huge.log
  unfold step; ugrow [e.one_strict,e.pos,rung_pos]

lemma step_small : step ≺ 1 := by ugrow [step_length,rung_small]

lemma rung_ball {x y : Hy (V 4)}
    (e : Ev (y ∈ Metric.ball x rung)) : ‖y-x‖ ≲ rung := by
  have d : Ev (‖y-x‖ ≤ rung) := e.mono fun h => by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp h).le
  ugrow [d]

lemma rung_slide {x y : Hy (V 4)} {p : V 4}
    (n : x ≈≫ p) (e : Ev (y ∈ Metric.ball x rung)) : y ≈≫ p := by
  rw [slides_iff] at *
  have t : Ev (‖y-p‖ ≤ ‖y-x‖+‖x-p‖) := .of_forall (by simp only [← dist_eq_norm]; exact dist_triangle ..)
  ugrow [t,n,rung_ball e,rung_small]

lemma rung_high {k : ℕ} (hk : 1000000 ≤ k) :
    Ev (|nick⁻¹ ^ (k - 1)| * rung ^ k ≤ h) := by
  have p : Ev (0 < h ∧ h ≤ 1) := by ugrow [fee]
  filter_upwards [p,nick_large,rung_pos] with _ g d r
  rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans d) _)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d (Nat.sub_le k 1))
    (pow_nonneg r.le _)).trans ?_
  rw [← mul_pow,nick,← Real.rpow_neg g.1.le,rung,← Real.rpow_add g.1,
    ← Real.rpow_mul_natCast g.1.le]
  have i : (1000000:ℝ) ≤ k := by exact_mod_cast hk
  exact (Real.rpow_le_rpow_of_exponent_ge g.1 g.2 (z:=1)
    (by rlinear (expand := [peelPower]) [i])).trans_eq (Real.rpow_one _)

lemma rung_low {j : ℕ} (hj : 1 ≤ j) :
    Ev (0 < rung ^ j ∧
      h ^ (-0.00000001:ℝ) ≤ rung ^ j * h ^ (-Tube.q₀ * j)) := by
  have p : Ev (0 < h ∧ h ≤ 1) := by ugrow [fee]
  filter_upwards [p,rung_pos] with _ g r
  refine ⟨pow_pos r _,?_⟩
  rw [rung,← Real.rpow_mul_natCast g.1.le,← Real.rpow_add g.1]
  have i : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact Real.rpow_le_rpow_of_exponent_ge g.1 g.2 (by rlinear (expand := [Tube.q₀]) [i])

lemma Light.interp {f : Hy (V 4 → V 2)} {f₀ : V 4 → V 2} {p : V 4}
    (l : Light nick⁻¹ f f₀ p) {x y : Hy (V 4)} {A B : Hy ℝ}
    (n : x ≈≫ p) (m : y ≈≫ p) (d : ‖y-x‖ ≲[loss] rung)
    (pos : Ev (0 ≤ A ∧ 0 ≤ B))
    (a : ∀ z : Hy (V 4), Ev (z ∈ Metric.ball x rung) → ‖f z‖ ≲[loss] smear+A+B)
    {j : ℕ} (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j f y‖ ≲[loss] h ^ (-Tube.q₀*j)*(h+A+B) := by
  obtain ⟨k,kj,hk⟩ : ∃ k : ℕ, j ≤ k ∧ 1000000 ≤ k := ⟨_,le_max_left ..,le_max_right ..⟩
  have high (z : Hy (V 4)) (hz : Ev (z ∈ Metric.ball x rung ∪ segment ℝ x y)) :
      Ev (ContDiffAt ℝ k f z) ∧ ‖iteratedFDeriv ℝ k f z‖ ≲[loss] nick⁻¹^(k-1) := by
    have w : z ≈≫ p := (ev_or.mp hz).elim (rung_slide n) (seg_slides n m)
    have t := (l.zoom w k).jet' nick_large (.of_forall le_rfl)
    have e : Ev (‖iteratedFDeriv ℝ k f z‖ ≤ jnorm k f z) :=
      .of_forall (iteratedFDeriv_le_jnorm le_rfl)
    exact ⟨t.cd,by ugrow [e,t.bound]⟩
  have b := iteratedFDeriv_interp_one_sided (j:=j) (.const k) rung_pos a high d (.of_forall kj)
  unfold smear at b
  have e : Ev (0 < rung ^ k) := rung_pos.mono fun p => pow_pos p _
  ugrow [e,b,pos,rung_high hk,rung_low hj,fee]

namespace Voyage

omit [Request] [Design] [Scene] in
lemma step_exact (q : V 4) (s : ℝ) : ‖shift (q 0 - s) q - q‖ = ‖s‖ := by
  rw [show shift (q 0 - s) q - q = Pi.single 0 (-s) from by vring]
  rw [Pi.norm_single,norm_neg]

variable [SlabAPI] [Seeley.Theory] {c : Line} {Vg : Voyage c} {s s' : Bool}
variable {z z' : Hy (V 4)}
local notation "B" => c.lens.back (Vg.sail s)
local notation "C" => Sail.stamp c.D (Vg.sail s)

namespace Mark

variable (a : Vg.Mark s z)

omit [SlabAPI] [Seeley.Theory] in
lemma frozen_light : Light nick⁻¹ (freeze z) (freeze a.x) a.x :=
  ((Light.const a.n).prodMk Light.id).post freeze_cd.contDiffAt

omit [SlabAPI] [Seeley.Theory] in
lemma frozen_slide {y : Hy (V 4)} (n : y ≈≫ a.x) : freeze z y ≈≫ a.x :=
  frozen_here a.x ▸ a.frozen_light.near n

lemma earlier_ball :
    ∃ x : Hy (V 4), x ≈≫ a.x ∧ (‖z-x‖ ≲[loss] rung) ∧
      ∀ y : Hy (V 4), Ev (y ∈ Metric.ball x rung) → Ev (B (freeze z y) 0 ≤ a.q 0) := by
  let p : Hy (V 4) := shift (a.q 0 - step) a.q
  have e : Ev (‖p - a.q‖ = ‖step‖) := .of_forall (step_exact ..)
  have np : p ≈≫ a.site := closer a.near (by ugrow [e,step_small])
  have l := (Vg.tint s).stamp a.dot.berth
  have nx : C p ≈≫ a.x := a.dot.stamp ▸ l.near np
  refine ⟨C p,nx,?_,?_⟩
  · have b : Ev (‖z-C p‖=‖C p-C a.q‖) := a.here.mono fun d => by rw [d.stamp,norm_sub_rev]
    ugrow [b,l.lip np a.near,e,step_length]
  · have time : Ev (B (freeze z (C p)) 0 = a.q 0 - step) := by
      filter_upwards [np.mem a.bay,Vg.fit s,a.trans] with _ m f t
      rw [frozen,f.left m]
      · rfl
      · rw [Sail.stamp_trans]; exact (shift_trans ..).trans t
    have l' := a.frozen_light.andThen
      (show Light nick⁻¹ B (c.lens.back (c.base s)) (freeze a.x a.x)
        from by rw [frozen_here]; exact a.back)
    intro y hy
    have d : Ev (‖B (freeze z y) 0 - (a.q 0 - step)‖ ≤
        ‖B (freeze z y) - B (freeze z (C p))‖) :=
      time.mono fun e => by rw [← e]; exact norm_le_pi_norm (B (freeze z y)-B (freeze z (C p))) 0
    have k : Ev (B (freeze z y) 0 - (a.q 0 - step) ≤ step) := by
      ugrow [d,l'.lip (rung_slide nx hy) nx,rung_ball hy,step_large]
    exact k.mono fun e => by rlinear [e]

end Mark

local notation "mix" => blend c.lens (Vg.sail s) (Vg.sail s')

namespace Bind

variable {a : Vg.Mark s z} {b : Vg.Mark s' z'} (d : Bind a b)
include d

lemma early_near (k : ‖transverse z‖ ≺ 1) {q : Hy (V 4)} (n : q ≈≫ a.site) :
    Early c q := by
  have m := (n.apply 0).ev_lt (Near.const c.U)
    (d.cross.early.trans (by rlinear [c.pos]))
  exact ⟨((n.mem a.bay).and m).mono (fun x => ⟨x.1.1.1,x.2.le⟩),a.site 0,a.site 1,
    by rwa [a.post_site k]⟩

/-- Small amplitude at nearby transitions, provided we go backwards in retarded time. -/
lemma amplitude {q p : Hy (V 4)} (n : q ≈≫ a.site) (m : p ≈≫ b.site)
    (g : Ev ((Vg.sail s).aim q = (Vg.sail s').aim p))
    (e : Ev (transverse q = transverse z)) (t : Ev (q 0 ≤ a.q 0)) :
    ‖transverse p‖ ≲[loss] smear+‖transverse z‖+‖transverse z'‖ := by
  by_cases k : (‖transverse z‖ ≺ 1) ∧ (‖transverse z'‖ ≺ 1)
  · have u := d.early_near k.1 n
    have l := Vg.gap_fits d.diff u (d.swap.early_near k.2 m) g
    have w : Ev (‖transverse q‖=‖transverse z‖) := e.mono fun e => by rw [e]
    ugrow [l.2,w,d.gap k.1 k.2,c.earlier (d.early k.1).1 u.1 t,smear_pos]
  · ugrow [whole (m.map_nhds transverse_cd.continuous.continuousAt),smear_pos,k]

lemma match_map :
    ∃ J : Hy (V 4 → V 4), ∃ J₀ : V 4 → V 4,
      Light nick⁻¹ J J₀ a.x ∧ Ev (J z = b.q) ∧ J₀ a.x = b.site ∧
      ∀ y : Hy (V 4), y ≈≫ a.x → Ev ((Vg.sail s).aim (B y) = (Vg.sail s').aim (J y)) := by
  obtain ⟨g,g₀,r,_⟩ := b.shine.aim.inverse (invert_deriv b.dot.bright.det)
  have l := a.back.andThen a.shine.aim
  have k : Light nick⁻¹ g g₀ ((c.base s).aim a.site) := by rw [d.cross.same]; exact r.light
  refine ⟨_,_,l.andThen k,?_,?_,?_⟩
  · change Ev (g ((Vg.sail s).aim a.q) = b.q)
    filter_upwards [d.same,r.left b.near] with _ e m
    rwa [e]
  · change g₀ ((c.base s).aim a.site) = b.site
    rw [d.cross.same,r.eq]
  · intro y n
    exact (r.right (by rw [← d.cross.same]; exact l.near n)).mono fun e => e.symm

lemma transition (w : Ev (z' ∈ disc c.lens.w)) (l : List (Fin 4)) (t : ∀ i ∈ l, i < 2) :
    ‖pds l mix z‖ ≲[loss] h ^ (-Tube.q₀ * l.length) *
      (h + ‖transverse z‖ + ‖transverse z'‖) := by
  obtain ⟨J,J₀,j,jz,jx,u⟩ := d.match_map
  have germ : Ev (mix =ᶠ[𝓝 z] transverse ∘ J) := by
    filter_upwards [a.here,b.here,w,(j.jet a.n).cd,jz,
      halo_up (fun y => (Vg.sail s).aim (B y) = (Vg.sail s').aim (J y)) u a.n]
      with _ ha hb w c e i
    exact ha.blends hb w (by rw [← e]; exact c.continuousAt) i
  by_cases r : l = []
  · have value : Ev (‖mix z‖ = ‖transverse z'‖) := by
      filter_upwards [germ,jz,b.trans] with _ g e m
      rw [g.self_of_nhds,Function.comp_apply,e,m]
    simp only [r,pds_nil,List.length_nil,Nat.cast_zero,mul_zero,Real.rpow_zero,one_mul]
    ugrow [value,fee]
  have P : Light nick⁻¹ (transverse ∘ J) (transverse ∘ J₀) a.x :=
    j.post transverse_cd.contDiffAt
  have Q : Light nick⁻¹ (transverse ∘ J) (transverse ∘ J₀) (freeze a.x a.x) :=
    by rw [frozen_here]; exact P
  obtain ⟨x,n,v,hx⟩ := a.earlier_ball
  refine (Budget.Bound.of_abs_le ?_).trans ((a.frozen_light.andThen Q).interp n a.n v
    (.of_forall ⟨norm_nonneg _,norm_nonneg _⟩) ?_ (List.length_pos_iff.mpr r))
  · filter_upwards [germ,((P.zoom a.n l.length).jet (.of_forall le_rfl)).cd] with _ e c
    simpa using! frozen_limit e c t
  · intro y hy
    have m := a.frozen_slide (rung_slide n hy)
    refine d.amplitude (a.back.near m) (jx ▸ j.near m) (u _ m) ?_ (hx y hy)
    filter_upwards [m.open c.lens.op a.dot.gate,Vg.fit s] with _ g f
    rw [f.trans g,frozen_trans]

end Bind

lemma Clasp.transition (e : Vg.Clasp s s' z z') (w : Ev (z' ∈ disc c.lens.w))
    (l : List (Fin 4)) (t : ∀ i ∈ l, i < 2) :
    ‖pds l mix z‖ ≲[loss] h ^ (-Tube.q₀ * l.length) *
      (h + ‖transverse z‖ + ‖transverse z'‖) := by
  obtain ⟨k,j,a,b,d⟩ := e.bind
  have zc : Ev (z' + loop j ∈ disc c.lens.w) := by simpa [disc,trans_loop] using w
  have r := d.transition zc l t
  simp only [trans_loop] at r
  refine (Budget.Bound.of_abs_le ?_).trans r
  filter_upwards [Vg.fit s] with _ f
  have p : Function.Periodic mix (loop k) := fun x => by simp [blend,f.period k x]
  rw [pds_periodic p l z]

end Voyage

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray
