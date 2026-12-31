module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Travel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac

/-!
# Endpoint charts

We secure a small peeled wing for a sash. This gives coordinates for
projective data at the cut (and for short variable cut times), and
the wing itself hits the optical graph exactly, by the peeling law.
We calibrate the charts on halos; these will join both ends of a
passage through the seam box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix

open Ultra hiding Face
open CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick
open Bichar

open CPU.Pass
open scoped Matrix

section
variable {c : Cut} {m : ℕ}

lemma Gap.map0 {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : Hy E} (L : E →L[ℝ] G) (h : Gap c x 0) : Gap c (L x) 0 :=
  (h.map L).via (.of_forall (map_zero _))

protected lemma Gap.sp {x y : Hy (V (m+1))} (h : Gap c x y) :
    Gap c (sp x) (sp y) :=
  h.map (spCLM m)

lemma Gap.head {x y : Hy (V (m+1))} (h : Gap c x y) :
    Gap c (x 0) (y 0) :=
  h.map (ContinuousLinearMap.proj 0)

protected lemma Gap.tx {x y : Hy ℝ} {z w : Hy (V m)} (h : Gap c x y) (g : Gap c z w) :
    Gap c (tx x z) (tx y w) :=
  (h.pair g).map (txCLE m).toContinuousLinearMap

lemma Gap.tx0 {x : Hy ℝ} {z : Hy (V m)} (h : Gap c x 0) (g : Gap c z 0) :
    Gap c (tx x z) 0 :=
  (h.pair g).map0 (txCLE m).toContinuousLinearMap

lemma Gap.split {x y : Hy (V (m+1))} (h : Gap c (x 0) (y 0)) (g : Gap c (sp x) (sp y)) :
    Gap c x y := by simpa only [tx_sp] using! h.tx g

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {j : ℕ} {x : Hy E}

protected lemma Plot.sp {g : Hy (E → V (m+1))} {z : Hy (V (m+1))} (p : Plot j x g z) :
    Plot j x (fun u => sp (g u)) (sp z) :=
  p.map (spCLM m)

lemma Plot.head {g : Hy (E → V (m+1))} {z : Hy (V (m+1))} (p : Plot j x g z) :
    Plot j x (fun u => g u 0) (z 0) :=
  p.map (ContinuousLinearMap.proj 0)

variable {g : Hy (E → ℝ)} {z : Hy ℝ}

protected lemma Plot.tx (p : Plot j x g z) {h : Hy (E → V m)} {w : Hy (V m)}
    (q : Plot j x h w) : Plot j x (fun u => tx (g u) (h u)) (tx z w) :=
  (p.pair q).map (txCLE m).toContinuousLinearMap

lemma Plot.tx0 (p : Plot j x g 0) {h : Hy (E → V m)} (q : Plot j x h 0) :
    Plot j x (fun u => tx (g u) (h u)) 0 :=
  (p.tx q).target (.eq (.of_forall tx_zero_zero))

lemma Plot.inv (p : Plot j x g z) (c : Clear z) :
    Plot j x (fun u => (g u)⁻¹) z⁻¹ :=
  p.andThen (c.plot j (fun _ e => contDiffAt_id.inv e.ne') p.order)

lemma Plot.smul (p : Plot j x g z) {h : Hy (E → G)} {w : Hy G} (q : Plot j x h w) :
    Plot j x (fun u => g u • h u) (z • w) where
  order := p.order
  base := p.base.smul q.base p.image.lim q.lim
  jet e := by simpa only [one_mul] using! (p.jet e).smul (q.jet e) (.const _)

/-- Translate the source halo. -/
lemma Plot.translate {y k : Hy E} {f : Hy (E → G)} {w : Hy G}
    (p : Plot j x f w) (e : k+y ≈₀ x) :
    Plot j y (fun u => f (k + u)) w where
  order := p.order
  base := p.halo e
  jet h := .comp_add_left k (p.jet ((Gap.refl.add h).trans e))

private theorem cd : ContDiff ℝ j (fun y : V 3 × Mat 3 3 => y.1 ᵥ* y.2) := by
  rw [contDiff_pi]
  intro i
  simp only [Matrix.vecMul, dotProduct]
  fun_prop

lemma Plot.vecMul {g : Hy (E → V 3)} {z : Hy (V 3)} (p : Plot j x g z)
    {h : Hy (E → Mat 3 3)} {w : Hy (Mat 3 3)} (q : Plot j x h w) :
    Plot j x (fun u => g u ᵥ* h u) (z ᵥ* w) :=
  (p.pair q).andThen ((p.pair q).lim.plot j cd p.order)

end

variable [Scale] [Rig] [Room]

structure Port (s : End) where
  x : Hy Sash
  a : Hy Address
  peel : Peeler r s x a
  small : In (1/8) a.x.2

variable {s : End} {c : Cut}

lemma port {x : Hy Sash} (p : Peels r s x) : ∃ b : Port s, @b.x = @x := by
  obtain ⟨a,h,g⟩ := p _ (Room.std.map (fun x => 1/8 * x)) (R_clear_mul (1/8)).pos
  exact ⟨⟨x,a,h,g⟩,rfl⟩

namespace Port
open scoped FilterAll RealArith Ultra.Grow Ultra.UPar
variable (p : Port s)

def i : Hy ℤ := p.a.i
def seam : Hy ℝ := r.seam p.i
def face : Hy Face := p.x.face
def time : Hy (ℝ → ℝ) := fun t => p.x.time + t
def W : Hy (V 3) := sp p.face.center
def w : Hy Wing := p.a.x.2
def u : Hy BP := s.embed p.w
def α : Hy ℝ := p.w.1
def φ : Hy (ℝ → ℝ) := fun x => r.tag s p.i x - p.x.val

def pos : Hy (ℝ × V 3 → V 3) := fun z => p.face.pos z.1 z.2
def uv : Hy (ℝ × V 3 → V 3) := fun z => p.face.uv (tx (p.time z.1) z.2)
def jac : Hy (ℝ × V 3 → Mat 3 3) := fun z => jacmat (p.face.pos z.1) z.2
def cov : Hy (ℝ × V 3 → V 3) := fun z => covGrad p.face (p.time z.1) z.2
def blk : Hy (ℝ × V 3 → Mat 3 3) := fun z =>
  FaceJac.blk (jacmat p.face.chart (tx (p.time z.1) z.2))

lemma sharp : SharpFace p.face := p.peel.sharp

lemma Wlim : Lim p.W := p.sharp.center

variable {z : Hy (ℝ × V 3)}

lemma phys (h : z ≈₀ (0,p.W)) : tx (p.time z.1) z.2 ≈₀ p.face.center :=
  ((Gap.refl.add h.fst).tx h.snd).via (.of_forall (by intro; rw [add_zero]; exact tx_sp _))

private lemma phys_plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Hy (V 4 → E)} {e : Hy E} (q : Plot 6 p.face.center g e) :
    Plot 6 (0,p.W) (fun z => g (tx (p.time z.1) z.2)) e := by
  let b : Hy (ℝ × V 3) := (0,p.W)
  have h : tx p.x.time 0 + tx b.1 b.2 ≈₀ p.face.center := by
    simpa only [← tx_add, zero_add] using! p.phys (Gap.self b)
  have j := Plot.id ((Lim.zero (E := ℝ)).pair p.Wlim) 6
  refine ((j.fst.tx j.snd).andThen (q.translate h)).congr ?_
  exact fun _ _ => .of_forall (by intro; rw [← tx_add, zero_add]; rfl)

omit [Scale] [Rig] [Room] in
private lemma J : Ev (6 < Param.J) := by upar

lemma uv_plot : Plot 6 (0,p.W) p.uv 0 := by
  apply p.phys_plot (g := p.face.uv)
  refine ⟨by decide, ?_, fun h => (p.sharp.uv.halo h.tiny).of_le (J.mono le_of_lt)⟩
  simpa only [Face.sp_chart] using! (Gap.of_tiny p.sharp.chart_center).sp

lemma pos_plot : Plot 6 0 p.pos p.W := by
  have h : Plot 6 0 (fun y : V 4 => p.face.pos (y 0) (sp y)) p.W :=
    ⟨by decide, p.sharp.pos_small (s := 0) (by ugrow []) (by change ‖(0:V 3)‖ ≺[Y] _; rw [norm_zero]; ugrow []),
      fun e => (p.sharp.pos.halo e.tiny).of_le (J.mono le_of_lt)⟩
  have j := Plot.id (Lim.zero (E := ℝ × V 3)) 6
  unfold pos
  simpa only [tx_zero, sp_tx] using! (j.fst.tx0 j.snd).andThen h

lemma left (h : z ≈₀ (0,p.W)) : Ev (p.pos (z.1, p.uv z) = z.2) := by
  simpa only [time, Sash.time, face, tx_zero, add_sub_cancel_left, sp_tx] using!
    p.sharp.left_sp.halo (p.phys h).tiny

lemma right (h : z ≈₀ 0) : Ev (p.uv (z.1, p.pos z) = z.2) := by
  simpa only [tx_zero, sp_tx] using! p.sharp.right_sp.halo (h.fst.tx0 h.snd).tiny

private def block : Mat 4 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := FaceJac.blk
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma jac_plot : Plot 6 0 p.jac (p.jac 0) := by
  have h : Plot 6 0 (jacmat p.face.loc) _ :=
    ⟨by decide, .refl, fun e => (p.sharp.jac_loc J).halo e.tiny⟩
  have j := Plot.id (Lim.zero (E := ℝ × V 3)) 6
  apply Plot.image
  refine ((j.fst.tx0 j.snd).andThen (h.map block)).congr ?_
  intro z hz
  exact (p.sharp.loc_diff.halo (hz.fst.tx0 hz.snd).tiny).mono fun d => by
    simpa only [tx_zero, sp_tx] using! (p.face.loc_blk d).symm

private lemma jacChart_plot :
    Plot 6 p.face.center (jacmat p.face.chart) (jacmat p.face.chart p.face.center) :=
  ⟨by decide, .refl, fun e => (p.sharp.jac_chart J).halo e.tiny⟩

lemma blk_plot : Plot 6 (0,p.W) p.blk (p.blk (0,p.W)) :=
  (p.phys_plot (p.jacChart_plot.map block)).image

lemma blk_jac (h : z ≈₀ 0) : Ev (p.blk (z.1,p.pos z) * p.jac z = 1) := by
  have j := (h.fst.tx0 h.snd).tiny
  filter_upwards [p.sharp.jac_right.halo j, p.sharp.loc_diff.halo j] with _ g d
  have m := (p.face.loc_tria d).mul (jacmat p.face.chart (p.face.loc (tx z.1 z.2)))
  rw [g, FaceJac.blk_one, p.face.loc_blk d, Face.loc_tx, tx_zero, sp_tx] at m
  exact m.symm

lemma cov_plot : Plot 6 (0,p.W) p.cov (p.cov (0,p.W)) := by
  apply Plot.image
  refine (p.phys_plot (p.jacChart_plot.map FaceJac.labelRow)).congr ?_
  exact fun _ h => (p.sharp.chart_diff.halo (p.phys h).tiny).mono fun d => by
    simpa only [tx_zero, sp_tx] using! p.face.covGrad_blk d

lemma cov_grad (h : z ≈₀ (0,p.W)) :
    Ev (p.cov z = sp (grad p.face.phase (tx (p.time z.1) z.2))) :=
  ((p.sharp.phase.halo (p.phys h).tiny).of_le FacePatch.one_le_J).cd.mono fun d => by
    simpa only [tx_zero, sp_tx] using! p.face.covGrad_eq (d.differentiableAt (by simp))

lemma cov_unit (h : z ≈₀ (0,p.W)) : ‖p.cov z‖ ≐[Y] 1 := by
  simpa only [tx_zero, sp_tx] using! p.sharp.covGrad.halo (p.phys h).tiny

lemma cov_mul (h : z ≈₀ 0) :
    Ev (p.cov (z.1, p.pos z) ᵥ* p.jac z = Pi.single 0 1) := by
  simpa only [tx_zero, sp_tx] using! p.sharp.covGrad_jac.halo (h.fst.tx0 h.snd).tiny

/-! ## Around the peeled point -/

lemma w_in : In (1/8) p.w := p.small
lemma α_in : In (1/8) p.α := p.w_in.fst
lemma u_in : In (1/8) p.u := p.w_in.wing _

lemma far : Far s p.α := by
  refine ⟨p.peel.visible.mono (fun h => h.valid.sign), ?_⟩
  have h : p.α ≐[Y] 1 := p.peel.far
  cases s
  · exact h
  · change -_ ≐[Y] _
    ugrow [h]

lemma time_coord : Ev (p.x.time = p.a.x.1) :=
  p.peel.center.mono fun h => by
    rw [Sash.time, ← h]
    rw [Reel.event, Address.event, tx_zero]

variable {t : Hy ℝ}

lemma time_halo (ht : t ≈₀ 0) : p.time t ≈₀ p.a.x.1 :=
  (Gap.refl.add ht).via (filter_all _ => by rw [add_zero]; exact ¡p.time_coord)

lemma distance (ht : t ≈₀ 0) : Far s (p.seam - p.time t) := by
  have h : Far s (p.seam - p.a.x.1) := by
    refine ⟨p.peel.beyond, ?_⟩
    have g : p.seam - p.a.x.1 ≐[Y] 1 := p.peel.gap
    cases s <;> simp only [signed] <;> ugrow [g]
  exact h.halo (.sub .refl (p.time_halo ht))

lemma short (ht : t ≈₀ 0) : Short p.seam (p.time t) := Short.symm (p.distance ht).unit.1

lemma earlier (p : Port .stable) (ht : t ≈₀ 0) : Ev (p.time t ≤ p.seam) :=
  (p.distance ht).clear.pos.mono fun e => (sub_pos.mp e).le

lemma later (p : Port .unstable) (ht : t ≈₀ 0) : Ev (p.seam ≤ p.time t) :=
  (p.distance ht).clear.pos.mono fun e => (sub_neg.mp (neg_pos.mp e)).le

lemma mark : Ev (p.φ p.α = p.face.phase p.face.center) := by
  obtain ⟨_,_,h,r⟩ := p.peel.reads
  filter_upwards [h,r,p.peel.center] with _ h g k
  have e := (g p.a.x (by rw [sub_self,norm_zero]; exact h.le)).1
  change _ = p.x.face.phase p.x.face.center
  rw [← k, φ]
  exact sub_eq_of_eq_add' e

lemma tiny : p.φ p.α ≈₀ 0 :=
  (Gap.eq p.mark).trans (.of_tiny (by ugrow [p.sharp.phase_center]))

lemma φ_sub (x y : Hy ℝ) :
    Ev (p.φ x - p.φ y = (r.μ * r.P) * (θ s x - θ s y)) :=
  .of_forall (by intro; unfold φ Reel.tag θ; rarith)

lemma φ_reflect {x y : Hy ℝ} (hx : In 2 x) (hy : In 2 y)
    (g : Gap c (p.φ x) (p.φ y)) : Gap c x y :=
  θ_reflect s hx hy (g.smaller (by vgrow [p.φ_sub x y,period.unit,speed.unit]))

lemma φ_chart : Chart 6 p.α p.φ 0 where
  limSource := p.α_in.lim
  enough := by decide
  dim := rfl
  reflect hx hy := p.φ_reflect (p.α_in.halo _ hx) (p.α_in.halo _ hy)
  toPlot := by
    have h := (plot_θ p.α_in p.far).lower 6
    have q := ((Plot.const (speed.mul period).lim).smul (h.sub (.const h.lim))).add
      (Plot.const (p.tiny.lim .zero))
    apply Plot.target _ p.tiny
    apply Plot.image
    refine q.congr (fun x _ => (p.φ_sub x p.α).mono (fun e => sub_eq_iff_eq_add.mp e))

def charge (_ : Port s) : Hy (BP → ℝ) := fun v => r.μ * r.cell.load r.P s r.D v

/-! ## Flight to the cut -/

def rel : Hy (ℝ → ℝ) := fun t => p.time t - p.seam
def origin : Hy (ℝ × BP) := (0,p.u)
def D : Hy (ℝ × BP → Phase) := fun y => ray r.g p.seam (Dn y.2) (p.time y.1)
def Z : Hy (ℝ × BP → V 3) := fun y => p.uv (y.1,(p.D y).1)
def row : Hy (ℝ × BP → V 3) := fun y => (p.D y).2 ᵥ* p.jac (y.1,p.Z y)
def K : Hy (ℝ × BP → Phase) := fun y => rescale (p.row y 0)⁻¹ (p.D y)
def d : Hy (ℝ × BP → V 2) := fun y => (p.row y 0)⁻¹ • sp (p.row y)

lemma perch : Perch (p.rel 0) p.u := by
  obtain ⟨x,h,g,-,hx,-⟩ := p.peel.limit
  change (p.a.x.1 - p.seam,p.w) ≈₀ x at g
  refine ⟨x.1, s.embed x.2, h.map Prod.fst, h.map (fun x => s.embed x.2), (p.w_in.halo _ g.snd.symm).wing s,
    ?_, ((p.time_halo .refl).sub .refl).trans g.fst, g.snd.map s.embed⟩
  filter_upwards [hx] with _ hx
  unfold Address.within Address.start at hx
  simp only [Int.cast_zero, zero_mul] at hx
  rw [End.embed_apply]
  exact hx.mono (fun z hz => lt_trans (show rad (sp z) < 0.1282 from hz) (by norm_num))

lemma rel_plot : Plot 8 0 p.rel (p.rel 0) := by
  apply Plot.image
  refine ((Plot.const (Lim.of_real (p.short .refl))).add (Plot.id .zero 8)).congr ?_
  exact fun _ _ => .of_forall (by intro; unfold rel time; rarith)

lemma time_rel : Ev (p.rel t + r.seam p.i = p.time t) := .of_forall (sub_add_cancel ..)

lemma fly_D (y : Hy (ℝ × BP)) : Ev (p.D y = fly (p.rel y.1,y.2)) :=
  seam_ray _ p.time_rel

lemma lim : Lim p.origin := Lim.zero.pair p.u_in.lim

lemma foot : Ev ((p.D p.origin).1 = p.W) := by
  filter_upwards [p.peel.center,p.time_coord] with _ h g
  unfold W face D origin time u w
  rw [g,add_zero,← h,End.embed_apply,Reel.event,Address.event,sp_tx]
  rfl

variable {y : Hy (ℝ × BP)}

lemma inside (h : y ≈₀ p.origin) : In 2 y.2 := p.u_in.halo 2 h.snd

variable [CellAPI]

lemma pass (h : y ≈₀ p.origin) : Leg p.seam (Dn y.2) (p.time y.1) :=
  (p.perch.halo (p.rel_plot.halo h.fst) h.snd).pass p.time_rel

lemma clamp (h : y ≈₀ p.origin) : Ev (ray r.clamp p.seam (Dn y.2) (p.time y.1) = p.D y) :=
  (p.pass h).same

lemma bright (h : y ≈₀ p.origin) : Bright (p.D y) :=
  ((bright_dir _).ray (p.short h.fst)).halo (Gap.eq (p.clamp h)).symm

lemma D_plot : Plot 6 p.origin p.D (p.D p.origin) := by
  have q := Plot.id p.lim 8
  refine Plot.lower (k := 8) ?_ 6
  apply Plot.image
  exact (((q.fst.andThen p.rel_plot).pair q.snd).andThen p.perch.plot).congr fun y _ => p.fly_D y

lemma foot_plot : Plot 6 p.origin (fun y => (p.D y).1) p.W :=
  p.D_plot.fst.target (.eq p.foot)

lemma loc (h : y ≈₀ p.origin) : (y.1,(p.D y).1) ≈₀ (0,p.W) :=
  h.fst.pair (p.foot_plot.halo h)

lemma Z_plot : Plot 6 p.origin p.Z 0 :=
  (((Plot.id p.lim 6).fst).pair p.foot_plot).andThen p.uv_plot

lemma Zpos (h : y ≈₀ p.origin) : Ev (p.pos (y.1,p.Z y) = (p.D y).1) :=
  p.left (p.loc h)

lemma row_plot : Plot 6 p.origin p.row (p.row p.origin) :=
  (p.D_plot.snd.vecMul ((((Plot.id p.lim 6).fst).pair p.Z_plot).andThen p.jac_plot)).image

lemma clear_charge : Clear (p.charge p.u) := by
  have hu : p.u.1.1 ≈₀ p.α := by cases s <;> exact .refl
  have d : Clear (deriv (θ s) p.u.1.1) :=
    let l := θ_lo s p.u_in.fst.fst
    let b := (((plot_θ p.α_in p.far).deriv).source hu).image.lim
    ⟨l.mono (zero_lt_one.trans_le ·), by ugrow [l, b.real]⟩
  exact speed.mul ((period.mul d).div (pitch (p.u_in.widen _)).2)

/-! ## Wing correspondence -/

variable {v : Hy Wing}

omit [CellAPI] in
lemma wing (ht : t ≈₀ 0) (hv : v ≈₀ p.w) :
    (t,s.embed v) ≈₀ p.origin :=
  ht.pair (hv.map s.embed)

lemma reads (ht : t ≈₀ 0) (hv : v ≈₀ p.w) :
    Ev (let y := (t,s.embed v)
        p.Z y 0 = p.φ v.1 ∧
        p.cov (t,(p.D y).1) = p.charge y.2 • (p.D y).2) := by
  obtain ⟨_,ρ,ρp,b⟩ := p.peel.reads
  filter_upwards [b, ((p.time_halo ht).pair hv).lt ρ ρp,
    p.cov_grad (p.loc (p.wing ht hv))] with _ b e g
  obtain ⟨e₁,e₂⟩ := b _ e.le
  constructor
  · rw [Z, uv, Face.fst_uv, φ, End.embed_apply]
    exact (sub_eq_of_eq_add' e₁).symm
  · rw [g, charge, End.embed_apply, mul_smul]
    exact e₂

lemma wing_label (ht : t ≈₀ 0) (hv : v ≈₀ p.w) :
    Ev (p.Z (t,s.embed v) 0 = p.φ v.1) :=
  (p.reads ht hv).mono fun e => e.1

lemma wing_row (ht : t ≈₀ 0) (hv : v ≈₀ p.w) :
    Ev (p.charge (s.embed v) • p.row (t,s.embed v) = Pi.single 0 1) := by
  have h := p.wing ht hv
  filter_upwards [p.reads ht hv, p.Zpos h, p.cov_mul (ht.pair (p.Z_plot.halo h))]
    with _ g e f
  rwa [e,g.2,Matrix.smul_vecMul] at f

lemma wing_long (ht : t ≈₀ 0) (hv : v ≈₀ p.w) :
    Ev ((p.row (t,s.embed v) 0)⁻¹ = p.charge (s.embed v)) := by
  filter_upwards [p.wing_row ht hv] with _ g
  have m := congrFun g 0
  rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at m
  exact inv_eq_of_mul_eq_one_left m

lemma wing_cov (ht : t ≈₀ 0) (hv : v ≈₀ p.w) :
    Ev ((p.K (t,s.embed v)).2 = p.cov (t,(p.D (t,s.embed v)).1)) := by
  filter_upwards [p.wing_long ht hv, p.reads ht hv] with _ g h
  rw [K,g]
  exact h.2.symm

lemma wing_d (ht : t ≈₀ 0) (hv : v ≈₀ p.w) : Ev (p.d (t,s.embed v) = 0) := by
  filter_upwards [p.wing_long ht hv, p.wing_row ht hv] with _ g e
  rw [d,g,← sp_smul,e]
  funext i
  exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) _

lemma longitudinal_base : Clear (p.row p.origin 0) :=
  p.clear_charge.inv.of_halo (.eq ((p.wing_long .refl .refl).mono inv_eq_iff_eq_inv.mp))

lemma longitudinal (h : y ≈₀ p.origin) : Clear (p.row y 0) :=
  p.longitudinal_base.of_halo (p.row_plot.halo h).head

lemma K_plot : Plot 6 p.origin p.K (p.K p.origin) :=
  p.D_plot.fst.pair ((p.row_plot.head.inv p.longitudinal_base).smul p.D_plot.snd)

lemma d_plot : Plot 6 p.origin p.d 0 :=
  ((p.row_plot.head.inv p.longitudinal_base).smul p.row_plot.sp).target
    (.eq (p.wing_d .refl .refl))

lemma K_bright (h : y ≈₀ p.origin) : Bright (p.K y) := by
  apply Bright.of_norm
  simp only [K, rescale_snd, norm_smul]
  vgrow [(p.longitudinal h).unit,(p.bright h).norm]

lemma K_dir (h : y ≈₀ p.origin) : Ev (normed (p.K y) = normed (p.D y)) :=
  (p.longitudinal h).inv.pos.mono fun g => normed_rescale g _

lemma cot (h : y ≈₀ p.origin) :
    Ev ((p.K y).2 ᵥ* p.jac (y.1,p.Z y) = tx 1 (p.d y)) := by
  filter_upwards [(p.longitudinal h).ne] with _ e
  rw [K,rescale_snd,Matrix.smul_vecMul]
  change (_:ℝ) • p.row y = _
  nth_rw 1 [← inv_mul_cancel₀ e]
  rw [d, ← sp_smul]
  exact (tx_sp _).symm

lemma hop (h : y ≈₀ p.origin) : Ev (Hop p.seam (Dn y.2) (p.time y.1) (p.K y)) :=
  filter_all _ => ⟨¡((p.pass h).through),(¡(p.K_dir h)).symm⟩

/-! ## Chart reversal -/

lemma ret (h : y ≈₀ p.origin) : Ev (pRay r.clamp (p.time y.1) (p.K y) p.seam = Dn y.2) :=
  filter_all _ => (¡(end_hop ((p.hop h).mono Hop.rev))).trans (normed_eq ¡(Dn_unit _))

/-- Recover phase from the cut coordinates. -/
def readout : Hy ((ℝ × V 3) × V 2 → Phase) :=
  fun z => (p.pos z.1, tx 1 z.2 ᵥ* p.blk (z.1.1,p.pos z.1))

omit [CellAPI] in
lemma readout_plot : Plot 6 0 p.readout (p.readout 0) := by
  have j := Plot.id (Lim.zero (E := (ℝ × V 3) × V 2)) 6
  have a := j.fst.andThen p.pos_plot
  exact (a.pair (((Plot.const (.const _)).tx j.snd).vecMul
    ((j.fst.fst.pair a).andThen p.blk_plot))).image

lemma read_K (h : y ≈₀ p.origin) : Ev (p.readout ((y.1,p.Z y),p.d y) = p.K y) := by
  filter_upwards [p.cot h,p.blk_jac (h.fst.pair (p.Z_plot.halo h)),p.Zpos h] with _ c g e
  unfold readout
  rw [← c,Matrix.vecMul_vecMul,mul_eq_one_comm.mp g,Matrix.vecMul_one,e]
  rfl

variable {y' : Hy (ℝ × BP)}

lemma reflect (h : y ≈₀ p.origin) (h' : y' ≈₀ p.origin)
    (t : Gap c y.1 y'.1) (z : Gap c (p.Z y) (p.Z y')) (d : Gap c (p.d y) (p.d y')) :
    Gap c y y' := by
  have g := p.readout_plot.gap
    ((h.fst.pair (p.Z_plot.halo h)).pair (p.d_plot.halo h))
    ((h'.fst.pair (p.Z_plot.halo h')).pair (p.d_plot.halo h')) ((t.pair z).pair d)
  have j := ((Gap.eq (p.read_K h)).symm.trans g).via (p.read_K h')
  have s := (p.short h.fst).symm
  have s' := (p.short h'.fst).symm
  have b := p.K_bright h
  have b' := p.K_bright h'
  have k := j.ray b b' s (s.trans s'.symm) s' (Gap.refl.add t) .refl
  have m := k.normed (b.ray s) (b'.ray s')
  have q := ((Gap.eq (p.ret h)).symm.trans m).via (p.ret h')
  have i := p.inside h
  have i' := p.inside h'
  exact t.pair ((Gap.eq (coord_dir i)).symm.trans
    (coord_gap i' (dir_gap i i' (h.snd.trans h'.snd.symm)) q))

lemma wing_reflect {t' : Hy ℝ} {v' : Hy Wing}
    (ht : t ≈₀ 0) (hv : v ≈₀ p.w) (ht' : t' ≈₀ 0) (hv' : v' ≈₀ p.w) (g : Gap c t t')
    (z : Gap c (p.Z (t,s.embed v)) (p.Z (t',s.embed v'))) : Gap c v v' := by
  have h := p.reflect (p.wing ht hv) (p.wing ht' hv') g z
    ((Gap.eq (p.wing_d ht hv)).trans (Gap.eq (p.wing_d ht' hv')).symm)
  simpa only [End.project_embed] using h.snd.map s.project

lemma wing_chart (ht : t ≈₀ 0) : Chart 6 p.w (fun v => p.Z (t,s.embed v)) 0 where
  toPlot := (((Plot.const (ht.lim .zero)).target ht).pair
    ((Plot.id p.w_in.lim 6).map s.embed)).andThen p.Z_plot
  limSource := p.w_in.lim
  enough := by decide
  dim := by simp [Wing,Side,V]
  reflect h h' := p.wing_reflect ht h ht h' .refl

/-- Since we land exactly on an optical graph along the wing, and the
full chart also reads slopes, the slope controls distance to the wing. -/
lemma slope_lo (p : Port .stable) (h : y ≈₀ p.origin) :
    ‖y.2.2‖ ≲[Y] ‖p.d y‖ := by
  obtain ⟨v,hv,e⟩ := (p.wing_chart h.fst).surj (p.Z_plot.halo h)
  have g := p.reflect h (p.wing h.fst hv) .refl (Gap.eq e).symm
    ((Gap.toll_self (y := 0)).trans (Gap.eq (p.wing_d h.fst hv)).symm)
  have k : ‖y.2.2 - 0‖ ≲[Y] _ := g.snd.snd.bound
  simpa only [sub_zero] using k

/-! ## Reading approximate rays -/

variable {e : Hy Phase} {a : Hy ℝ}

/-- An approximate reading: after scaling, endpoint data compare well
to the exact data. The inputs are time and seam BP coordinate. -/
structure Reading (c : Cut) (y : Hy (ℝ × BP)) (a : Hy ℝ) (e : Hy Phase) : Prop where
  near : y ≈₀ p.origin
  pos : Ev (a ≠ 0)
  halo : rescale a e ≈₀ p.D y
  gap : Gap c (rescale a e) (p.D y)

lemma reading {f : Hy Track} {t : Hy ℝ} (h : y ≈₀ p.origin)
    (b : Beat c p.seam t f) (ht : Ev (t = p.time y.1))
    (d : Ev (f.dir p.seam = Dn y.2)) :
    Reading p c y (rad (f p.seam).2)⁻¹ (f t) := by
  have g : Ev (ray r.clamp p.seam (f.dir p.seam) t = p.D y) := by
    filter_upwards [ht,d,p.clamp h] with _ g d k
    rwa [d,g]
  exact ⟨h,b.radius.mono (fun x => inv_ne_zero x.ne'),
    b.dust.budget.via g,b.budget.via g⟩

namespace Reading

variable {p} (h : Reading p c y a e) {z : Hy (V 3)}
include h

omit [CellAPI] in
lemma dust : Reading p BVP.dust y a e := ⟨h.near,h.pos,h.halo,h.halo⟩

lemma loc : (y.1,e.1) ≈₀ (0,p.W) :=
  (Gap.refl.pair h.halo.fst).trans (p.loc h.near)

lemma coords : Gap c (p.uv (y.1,e.1)) (p.Z y) :=
  p.uv_plot.gap h.loc (p.loc h.near) (.pair .refl h.gap.fst)

lemma matchZ (hz : z ≈₀ 0) (g : Gap c e.1 (p.pos (y.1,z))) :
    Gap c (p.Z y) z :=
  let i := h.near.fst
  let j := i.pair hz
  h.coords.symm.trans ((p.uv_plot.gap h.loc (i.pair (p.pos_plot.halo j))
    (.pair .refl g)).via (p.right j))

lemma row (hz : z ≈₀ 0) (g : Gap c (p.Z y) z) :
    Gap c (a • (e.2 ᵥ* p.jac (y.1,z))) (p.row y) := by
  have q := Plot.id ((p.bright h.near).lim.pair (Lim.zero (E := ℝ × V 3))) 6
  simp only [← Matrix.smul_vecMul]
  have m := (q.fst.vecMul (q.snd.andThen p.jac_plot)).gap
    (h.halo.snd.pair (h.near.fst.pair hz))
    ((Gap.self (p.D y).2).pair (h.near.fst.pair (p.Z_plot.halo h.near)))
    (h.gap.snd.pair (.pair .refl g.symm))
  exact m

lemma longitudinal (hz : z ≈₀ 0) :
    Clear (a * ((e.2 ᵥ* p.jac (y.1,z)) 0)) :=
  (p.longitudinal h.near).of_halo
    (h.dust.row hz ((p.Z_plot.halo h.near).trans hz.symm)).head

lemma slope (hz : z ≈₀ 0) (g : Gap c (p.Z y) z) :
    Gap c (let m := e.2 ᵥ* p.jac (y.1,z)
           (m 0)⁻¹ • sp m) (p.d y) := by
  have j := h.row hz g
  have k := h.longitudinal hz
  have q := (p.row_plot.source h.near).image.sp
  have t := (j.head.inv k (p.longitudinal h.near)).smul j.sp k.inv.lim q.lim
  refine Gap.trans (.eq ?_) t
  filter_upwards [h.pos] with _ i
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, mul_inv_rev, sp_smul, smul_smul, inv_mul_cancel_right₀ i]

lemma phase (hz : z ≈₀ 0) (g : Gap c e.1 (p.pos (y.1,z)))
    (unit : Gap c ((e.2 ᵥ* p.jac (y.1,z)) 0) 1) :
    Gap c e (p.K y) := by
  refine Gap.pair h.gap.fst ?_
  have j := (h.row hz (h.matchZ hz g)).head
  have k := h.longitudinal hz
  have n := p.longitudinal h.near
  have m := (j.inv k n)
  have e₀ := (m.mul unit k.inv.lim (.const _)).via (.of_forall (mul_one _))
  -- multiply across using the bounded vector on the left and scalar on right.
  have w := h.halo.snd.lim (p.bright h.near).lim
  have t := (e₀.symm.smul h.gap.snd.symm n.inv.lim w).symm
  refine Gap.trans (.eq ?_) t
  filter_upwards [k.ne] with _ h
  rw [Pi.smul_apply, smul_eq_mul, rescale_snd, smul_smul, mul_assoc, mul_comm _ a,
    inv_mul_cancel₀ h, one_smul]

end Reading

lemma glimpse {v : Hy BP} {f : Hy Track} (h : v ≈₀ p.u)
    (b : Beat c p.seam p.x.time f) (d : Ev (f.dir p.seam = Dn v)) :
    Gap c (p.x.window f) (p.Z (0,v)) ∧ Gap c (p.x.angle f) (p.d (0,v)) := by
  have j := p.reading (Gap.refl.pair h) b (.of_forall (add_zero _).symm) d
  have e : Ev (p.x.window f = p.uv (0,(f p.x.time).1)) :=
    .of_forall (by intro; rw [uv,time,add_zero]; rfl)
  have q := (Gap.eq e).trans j.coords
  have w := (Gap.eq e).trans (p.uv_plot.halo j.loc)
  exact ⟨q,j.slope w q.symm⟩

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
