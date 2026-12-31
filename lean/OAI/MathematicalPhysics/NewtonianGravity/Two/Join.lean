module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Path
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wind

import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.ChainTo

@[expose] public section
noncomputable section

/-!
## Join calculus
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Cross

open Wind Filter
open scoped ContDiff Topology FastNormed Pair PortCache FrameCache

variable {d : ℕ}

section
variable (F G : Cross d) (p η : Pair)

/-- Compose with the given internal binding. -/
def via (B : Port d → ℝ) : Cross d := fun z => F.product G z (B z)

/-- Compose at a constant binding. -/
def dial (b : ℝ) : Cross d := F.via G (fun _ => b)

abbrev jac (z : Port d) (b : ℝ) : ℝ := Wind.jac p η (F.gap G z) b

abbrev atten (z : Port d) (b : ℝ) : ℝ := Wind.atten p η (F.gap G z) b

/-- A local binding solution for a wind link. -/
structure LinkedAt (B : Port d → ℝ) (z : Port d) : Prop where
  diff : DifferentiableAt ℝ B z
  joins : ∀ᶠ w in 𝓝 z, Matches p η (B w) (F.gap G w (B w))

theorem src_via (B : Port d → ℝ) (z : Port d) :
    (F.via G B).src z = F.src (left z (B z)) := rfl

theorem dst_via (B : Port d → ℝ) (z : Port d) :
    (F.via G B).dst z = G.dst (F.right z (B z)) := rfl

end

variable {F G : Cross d} {p η : Pair} {B : Port d → ℝ} {z : Port d} {b α : ℝ}

/-! ### Differentiation at a free internal binding -/

theorem Dx_left (z u : Port d) (b s : ℝ) :
    Dx (z, b) (u, s) (fun w => left w.1 w.2) (left u s) :=
  have h := Dx.id (z, b) (u, s)
  h.fst.fst.prodMk (h.fst.snd.fst.prodMk h.snd)

theorem Dx_right (hf : DifferentiableAt ℝ F (left z b)) (u : Port d) (s : ℝ) :
    Dx (z, b) (u, s) (fun w => F.right w.1 w.2) ((F.tangent (left z b)).right u s) :=
  have h := Dx.id (z, b) (u, s)
  ((Dx_left z u b s).chainToF hf).fst.prodMk (h.snd.prodMk h.fst.snd.snd)

theorem Dx_product (hf : DifferentiableAt ℝ F (left z b))
    (hg : DifferentiableAt ℝ G (F.right z b)) (u : Port d) (s : ℝ) :
    Dx (z, b) (u, s) (fun w => F.product G w.1 w.2)
      ((F.tangent (left z b)).product (G.tangent (F.right z b)) u s) :=
  have l := (Dx_left z u b s).chainToF hf
  have r := (Dx_right hf u s).chainToF hg
  r.fst.prodMk (l.snd.fst.prodMk r.snd.snd)

theorem Dx_gap (hf : DifferentiableAt ℝ F (left z b))
    (hg : DifferentiableAt ℝ G (F.right z b)) (u : Port d) (s : ℝ) :
    Dx (z, b) (u, s) (fun w => F.gap G w.1 w.2)
      ((F.tangent (left z b)).gap (G.tangent (F.right z b)) u s) :=
  have l := (Dx_left z u b s).chainToF hf
  have r := (Dx_right hf u s).chainToF hg
  r.snd.fst.sub l.snd.snd

theorem Dx_via (hf : DifferentiableAt ℝ F (left z (B z)))
    (hg : DifferentiableAt ℝ G (F.right z (B z))) (hb : DifferentiableAt ℝ B z)
    (u : Port d) :
    Dx z u (F.via G B)
      ((F.tangent (left z (B z))).product (G.tangent (F.right z (B z))) u (fderiv ℝ B z u)) :=
  ((Dx.id z u).prodMk (Dx.fderiv hb u)).chainTo (Dx_product hf hg u _)

/-- With the internal binding free, symplecticity leaves a defect
"d(binding) ∧ d(gap)". We write both endpoint variations via components
of the join. -/
theorem SympAt.defect (hf : F.SympAt α (left z b)) (hg : G.SympAt α (F.right z b))
    (u v : Port d) (s t : ℝ) :
    let A := F.tangent (left z b)
    let C := G.tangent (F.right z b)
    scaledPortForm d α (C.dst (A.right u s)) (C.dst (A.right v t)) =
      scaledPortForm d α (A.src (left u s)) (A.src (left v t)) +
      (s * A.gap C v t - t * A.gap C u s) := by
  have rule (x s t i j k l : ℝ) :
      x + (s * i - t * j) = x + (s * k - t * l) + (s * (i - k) - t * (j - l)) := by
    rw [mul_sub, mul_sub]
    abel
  dsimp only
  rw [hg.tangent, ← hf.tangent, scaledPortForm_apply, scaledPortForm_apply]
  exact rule _ s t ..

theorem SympAt.gap (hf : F.SympAt α (left z b)) (hg : G.SympAt α (F.right z b))
    (v : Center d) :
    fderiv ℝ (fun x => F.gap G (x, z.2) b) z.1 v =
      α ^ 2 * centerForm d (deriv (fun b => (F.product G z b).1) b)
        (fderiv ℝ (fun x => (F.product G (x, z.2) b).1) z.1 v) := by
  have dc := ((Dx.id z.1 v).prodMk (Dx.const _ _ z.2)).prodMk (Dx.const _ _ b)
  have db := (Dx.const _ _ z).prodMk (Dx.id b 1)
  have dx := dc.chainTo (Dx_gap hf.diff hg.diff _ _)
  have dv := (dc.chainTo (Dx_product hf.diff hg.diff _ _)).fst
  have du := (db.chainTo (Dx_product hf.diff hg.diff _ _)).fst
  dsimp only at dx dv du
  rw [dx.eq, dv.eq, du.hasDerivAt.deriv]
  have e := hf.defect hg (0, 0, 0) (v, 0, 0) 1 0
  dsimp only at e
  simp only [scaledPortForm_apply, dst, src, right, left, zero_mul, one_mul,
    sub_zero, add_zero, map_zero, zero_apply, mul_zero, zero_add] at e
  exact e.symm

theorem fderiv_gap (hf : DifferentiableAt ℝ F (left z b))
    (hg : DifferentiableAt ℝ G (F.right z b)) :
    fderiv ℝ (fun w => F.gap G w b) z (0, 0, 1) = G.transit (F.right z b) := by
  have h := ((Dx.id z _).prodMk (Dx.const _ _ b)).chainTo (Dx_gap hf hg (0, 0, 1) 0)
  refine h.eq.trans ?_
  unfold gap right tangent
  rw [show left (0, 0, 1) 0 = (0 : Port d) from rfl, map_zero]
  exact sub_zero _

theorem transit_via (hf : DifferentiableAt ℝ F (left z (B z)))
    (hg : DifferentiableAt ℝ G (F.right z (B z))) (hb : DifferentiableAt ℝ B z) :
    (F.via G B).transit z =
      F.transit (left z (B z)) * fderiv ℝ B z (0, 0, 1) := by
  rw [transit_mul, transit, (Dx_via hf hg hb _).eq]
  rfl

theorem block_dial (hf : DifferentiableAt ℝ F (left z b))
    (hg : DifferentiableAt ℝ G (F.right z b)) :
    (F.dial G b).block z = G.block (F.right z b) ∘L F.block (left z b) := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h := ((Dx.id z (u, 0)).prodMk (Dx.const _ _ b)).chainTo (Dx_product hf hg _ _)
  have e := congrArg Prod.fst h.eq
  exact e

theorem SympAt.via (hf : F.SympAt α (left z (B z))) (hg : G.SympAt α (F.right z (B z)))
    (hb : DifferentiableAt ℝ B z)
    (r : ℝ) (hr : ∀ u, fderiv ℝ B z u = r * fderiv ℝ (fun w => F.gap G w (B w)) z u) :
    (F.via G B).SympAt α z := by
  let A := F.tangent (left z (B z))
  let C := G.tangent (F.right z (B z))
  let T : Port d → ℝ := fderiv ℝ B z
  have ht : (F.via G B).tangent z = A.via C T :=
    funext fun u => (Dx_via hf.diff hg.diff hb u).eq
  refine sympAt_of_tangent (Dx_via hf.diff hg.diff hb 0).diff fun u v => ?_
  rw [ht]
  have he (w) : T w = r * A.gap C w (T w) := by
    have e := ((Dx.id z w).prodMk (Dx.fderiv hb w)).chainTo (Dx_gap hf.diff hg.diff _ _)
    exact (hr w).trans (congrArg (r * ·) e.eq)
  have vanish {a b m n : ℝ} (ha : a = r * m) (hb : b = r * n) : a * n - b * m = 0 := by
    rw [ha, hb, mul_right_comm, sub_self]
  exact (hf.defect hg u v (T u) (T v)).trans (add_eq_left.mpr (vanish (he u) (he v)))

theorem SympAt.dial (hf : F.SympAt α (left z b)) (hg : G.SympAt α (F.right z b)) :
    (F.dial G b).SympAt α z := by
  refine SympAt.via (B := fun _ => b) hf hg (differentiableAt_const b) 0 (fun u => ?_)
  rw [zero_mul]
  exact (Dx.const z u b).eq

/-! ### Link formulas -/

namespace LinkedAt

variable (h : F.LinkedAt G p η B z)
include h

theorem self : Matches p η (B z) (F.gap G z (B z)) :=
  h.joins.self_of_nhds

theorem atten_pos (hj : 0 < F.jac G p η z (B z)) : 0 < F.atten G p η z (B z) :=
  Root.atten_pos (g := F.gap G z) ⟨h.self, hj⟩

theorem sympAt (hf : F.SympAt α (left z (B z))) (hg : G.SympAt α (F.right z (B z))) :
    (F.via G B).SympAt α z := by
  refine hf.via hg h.diff _ (Wind.fderiv_match ?_ h.joins)
  exact (((Dx.id z 0).prodMk (Dx.fderiv h.diff 0)).chainTo (Dx_gap hf.diff hg.diff _ _)).diff

variable (hf : DifferentiableAt ℝ F (left z (B z)))
    (hg : DifferentiableAt ℝ G (F.right z (B z)))
include hf hg

theorem jac_mul_transit :
    F.jac G p η z (B z) * (F.via G B).transit z =
      deriv (wb p η) (F.gap G z (B z)) *
        (F.transit (left z (B z)) * G.transit (F.right z (B z))) := by
  rw [transit_via hf hg h.diff, mul_left_comm, Wind.fderiv_link h.diff
    (Dx_gap hf hg 0 0).diff h.joins, fderiv_gap hf hg, mul_left_comm]

theorem transit (hj : 0 < F.jac G p η z (B z)) :
    (F.via G B).transit z =
      (η.1 * η.2 * F.atten G p η z (B z)) *
        (F.transit (left z (B z)) * G.transit (F.right z (B z))) :=
  Root.cancel (g := F.gap G z) ⟨h.self, hj⟩ (h.jac_mul_transit hf hg)

end LinkedAt

/-! ### Planar and normal blocks -/

theorem continuousAt_left {E : Type*} [TopologicalSpace E] {x : E}
    {Z : E → Port d} {B : E → ℝ} (hz : ContinuousAt Z x) (hb : ContinuousAt B x) :
    ContinuousAt (fun y => left (Z y) (B y)) x :=
  hz.fst.prodMk (hz.snd.fst.prodMk hb)

section
open FrmLin
variable {F G : Cross 3} {z : Port 3} {B : Port 3 → ℝ}

theorem PlanarAt.via (hf : F.PlanarAt (left z (B z))) (hg : G.PlanarAt (F.right z (B z)))
    (cf : ContinuousAt F (left z (B z))) (cb : ContinuousAt B z) :
    (F.via G B).PlanarAt z := by
  have cl : ContinuousAt (fun w => left w (B w)) z := continuousAt_left continuousAt_id cb
  have cr : ContinuousAt (fun w => F.right w (B w)) z :=
    (ContinuousAt.chainTo cl cf).fst.prodMk (cb.prodMk continuousAt_id.snd.snd)
  unfold PlanarAt
  filter_upwards [cl.eventually hf, cr.eventually hg] with _ hl hr h
  exact hr (hl h)

theorem PlanarAt.north (hf : F.PlanarAt z) (df : DifferentiableAt ℝ F z) (hz : z.1.2 = 0)
    (v : Port 3) :
    (fderiv ℝ F z v).1.2 = (restrict (F.block z)).2 v.1.2 := by
  rw [← Port.incl_plane hz] at hf df ⊢
  have e := congrArg (·.1.2) (hf.incl_tangent_plane df (Port.plane v)).symm
  have split : v = Port.incl (Port.plane v) + ((0, v.1.2), 0) :=
    Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm) (add_zero _).symm
  conv_lhs => rw [split, map_add, Prod.fst_add, Prod.snd_add]
  change (fderiv ℝ F _ _).1.2 = 0 at e
  rw [e, zero_add, FrmLin.north, block_apply]

/-- The normal block composes exactly, even for varying internal binding. -/
theorem normal_via (hf : F.PlanarAt (left z (B z))) (hg : G.PlanarAt (F.right z (B z)))
    (df : DifferentiableAt ℝ F (left z (B z))) (dg : DifferentiableAt ℝ G (F.right z (B z)))
    (hb : DifferentiableAt ℝ B z) (hz : z.1.2 = 0) :
    (restrict ((F.via G B).block z)).2 =
      (restrict (G.block (F.right z (B z)))).2 * (restrict (F.block (left z (B z)))).2 := by
  refine ContinuousLinearMap.ext fun y => ?_
  rw [FrmLin.north, block_apply, (Dx_via df dg hb _).eq]
  let vl : Port 3 := left ((0, y), 0) (fderiv ℝ B z ((0, y), 0))
  let vr := (F.tangent (left z (B z))).right ((0, y), 0) (fderiv ℝ B z ((0, y), 0))
  change (fderiv ℝ G _ vr).1.2 = _
  rw [hg.north dg (hf.self hz)]
  have hv : vr.1.2 = (restrict (F.block _)).2 y := hf.north df hz vl
  rw [hv]
  rfl

theorem restrict_dial (hf : F.PlanarAt (left z b)) (hg : G.PlanarAt (F.right z b))
    (df : DifferentiableAt ℝ F (left z b)) (dg : DifferentiableAt ℝ G (F.right z b))
    (hz : z.1.2 = 0) :
    restrict ((F.dial G b).block z) =
      restrict (G.block (F.right z b)) * restrict (F.block (left z b)) := by
  refine Prod.ext ?_ (normal_via (B := fun _ => b) hf hg df dg (differentiableAt_const b) hz)
  rw [block_dial df dg]
  refine ContinuousLinearMap.ext fun x => ?_
  rw [east, ContinuousLinearMap.comp_apply]
  have h : F.block (left z b) (x, 0) = ((restrict (F.block (left z b))).1 x, 0) := by
    refine Prod.ext rfl ?_
    rw [block_apply, hf.north df hz]
    exact map_zero _
  rw [h]; rfl

theorem push_dial {r : Frm} {w : Pair} (hf : F.PlanarAt (left (r.pt w) b))
    (hg : G.PlanarAt (F.right (r.pt w) b))
    (df : DifferentiableAt ℝ F (left (r.pt w) b))
    (dg : DifferentiableAt ℝ G (F.right (r.pt w) b)) :
    (F.dial G b).push r w = G.push (F.push r (w.1, b)) (b, w.2) := by
  have eq : (F.push r (w.1, b)).pt (b, w.2) = F.right (r.pt w) b :=
    Prod.ext (Prod.ext rfl (hf.self rfl).symm) rfl
  rw [push, push, eq, restrict_dial hf hg df dg rfl, mul_assoc]
  rfl

end

/-! ### Smoothness of formulas with a binding function supplied -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P × Port d}
  {F G : P → Cross d} {B : P → Port d → ℝ} {k : ℕ∞ω}

open Function (uncurry)

section
variable {Q : Type*}

/-- Input to the first passage, including family parameters. -/
def toLeft (x : Q × Port d) (b : ℝ) : Q × Port d := (x.1, left x.2 b)

/-- Input to the second passage, including family parameters. -/
def toRight (F : Q → Cross d) (x : Q × Port d) (b : ℝ) : Q × Port d :=
  (x.1, (F x.1).right x.2 b)

end

section
variable (hb : ContDiffAt ℝ k (uncurry B) x)
include hb

theorem contDiffAt_toLeft :
    ContDiffAt ℝ k (fun y => toLeft y (B y.1 y.2)) x := by
  have h := contDiffAt_id (𝕜 := ℝ) (n := k) (x := x)
  have l := h.snd
  exact h.fst.prodMk (l.fst.prodMk (l.snd.fst.prodMk hb))

variable (hf : ContDiffAt ℝ k (uncurry F) (toLeft x (B x.1 x.2)))
include hf

theorem contDiffAt_toRight :
    ContDiffAt ℝ k (fun y => toRight F y (B y.1 y.2)) x := by
  have h := ContDiffAt.chainTo (contDiffAt_toLeft hb) hf
  have i := contDiffAt_id (𝕜 := ℝ) (n := k) (x := x)
  exact i.fst.prodMk (h.fst.prodMk (hb.prodMk i.snd.snd.snd))

variable (hg : ContDiffAt ℝ k (uncurry G) (toRight F x (B x.1 x.2)))
include hg

theorem contDiffAt_gap_joint :
    ContDiffAt ℝ k (fun y => (F y.1).gap (G y.1) y.2 (B y.1 y.2)) x :=
  have l := ContDiffAt.chainTo (contDiffAt_toLeft hb) hf
  have r := ContDiffAt.chainTo (contDiffAt_toRight hb hf) hg
  r.snd.fst.sub l.snd.snd

theorem contDiffAt_via_joint :
    ContDiffAt ℝ k (fun y => (F y.1).via (G y.1) (B y.1) y.2) x :=
  have l := ContDiffAt.chainTo (contDiffAt_toLeft hb) hf
  have r := ContDiffAt.chainTo (contDiffAt_toRight hb hf) hg
  r.fst.prodMk (l.snd.fst.prodMk r.snd.snd)

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Cross

/-!
## Physical winds and concatenation of port paths

A seam provides a passage from outgoing to incoming shore with exact phase
advance depending only on the binding. We accept connections up to full periods.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Wind Filter Triple
open scoped FastNormed Pair PortCache Topology Real

variable {d : ℕ}

namespace Wind

/-- A wind carries the outgoing port point `x` to the incoming port point `y`. -/
structure Connects (p : Pair) (x y : Port d) : Prop where
  center : y.1 = x.1
  binding : y.2.1 = x.2.1
  pos : 0 < x.2.1
  phase : ∃ i : ℤ, Wind.phase p x.2.1 + (y.2.2 - x.2.2) = 2 * π * i

variable {p η : Pair} {x y : Port d}

theorem Matches.connects {b φ ψ : ℝ} (h : Matches p η b (φ - ψ)) (hm : IsMesh η)
    (z : Center d) : Connects p (z, b, ψ) (z, b, φ) :=
  ⟨rfl, rfl, h.pos hm, h.phase hm⟩

theorem Connects.scale (h : Connects p x y) (α : ℝ) :
    Connects p (portScale α x) (portScale α y) :=
  ⟨congrArg (α • ·) h.center, h.binding, h.pos, h.phase⟩

end Wind

namespace Harbor.IsSeam
variable {H : Harbor} (hs : H.IsSeam)
include hs

section
variable {m : M} {h j : ℝ} {x y : Port d}

theorem safe_connects (hc : Connects (H.par m h) x y) :
    H.safe d m h (j, y) ↔ H.safe d m h (j, x) := by
  rcases x with ⟨z, b, ψ⟩
  rcases y with ⟨z', b', φ⟩
  obtain rfl : z' = z := hc.center
  obtain rfl : b' = b := hc.binding
  exact ⟨fun h => hs.safe_phase h _, fun h => hs.safe_phase h _⟩

/-- The wind passage up to a full-period shift. -/
theorem wind_connects (hx : H.safe d m h (j, x)) (hc : Connects (H.par m h) x y) :
    Pass m h (H.shore d .future m h (j, x)) (H.shore d .past m h (j, y))
      (H.duration d (m, h, j, x)) := by
  rcases x with ⟨z, b, ψ⟩
  rcases y with ⟨z', b', φ⟩
  obtain rfl : z = z' := hc.center.symm
  obtain rfl : b = b' := hc.binding.symm
  obtain ⟨i, hi⟩ := hc.phase
  change phase _ b + (φ - ψ) = _ at hi
  have eφ : φ = ψ - phase (H.par m h) b + 2 * π * i := by
    rw [← hi, ← add_assoc, sub_add_cancel, add_sub_cancel]
  rw [eφ, hs.periodic (hs.safe_phase hx _)]
  exact hs.wind hx hc.pos

end

/-- Wind families. -/
theorem flow_connects {P : Type*} [TopologicalSpace P] {m : P → M} {h j : P → ℝ}
    {x y : P → Port d} {l : Filter P}
    (hx : ∀ᶠ p in l,
      ContinuousAt m p ∧ ContinuousAt h p ∧ ContinuousAt j p ∧ ContinuousAt x p ∧
        H.safe d (m p) (h p) (j p, x p))
    (hc : ∀ᶠ p in l, Connects (H.par (m p) (h p)) (x p) (y p)) :
    FlowsAlong l m h
      (fun p => H.shore d .future (m p) (h p) (j p, x p))
      (fun p => H.shore d .past (m p) (h p) (j p, y p)) := by
  refine FlowsAlong.of_pass (fun p => H.duration d (m p, h p, j p, x p)) ?_
  filter_upwards [hx, hc] with p hx hc
  obtain ⟨cm, ch, cj, cx, hx⟩ := hx
  have hd := (hs.continuousAt hx hc.pos).tendsto.comp
    (cm.prodMk (ch.prodMk (cj.prodMk cx))).tendsto
  exact ⟨hd, hs.wind_connects hx hc, hs.duration_pos hx hc.pos⟩

end Harbor.IsSeam

/-- Concatenate two paths, with a wind in between. -/
theorem PortPath.join {P : Type*} [TopologicalSpace P] {H K L : Harbor} {m : P → M}
    {h j : P → ℝ} {x y v w : P → Port d} {l : Filter P}
    (ha : PortPath H K m h j x y l) (hb : PortPath K L m h j v w l)
    (hs : K.IsSeam) (hc : ∀ᶠ p in l, Connects (K.par (m p) (h p)) (y p) (v p)) :
    PortPath H L m h j x w l := by
  refine ⟨?_, (ha.safe.and hb.safe).mono fun _ h => ⟨h.1.1, h.2.2⟩, ?_⟩
  · filter_upwards [ha.cont, hb.cont] with _ ha hb
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.2.2.2⟩
  · rcases l.eq_or_neBot with rfl | hn
    · exact ⟨fun _ => 0, eventually_bot⟩
    have hm : ∀ᶠ p in l, (m p).Pos :=
      ha.safe.mono fun _ h => (H.slice h.1 .past).pos
    have hd : d = 2 ∨ d = 3 := by
      obtain ⟨p, hp⟩ := ha.safe.exists
      exact (H.slice hp.1 .past).hd
    refine (ha.flow.trans (hs.flow_connects ?_ hc) hm hd).trans hb.flow hm hd
    filter_upwards [ha.cont, ha.safe] with _ ha hs
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.2, hs.2⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two

/-!
## Physical joins

To realize the join (at a seam, with a smooth binding function) it suffices that
the components be realized at the required inputs and a wind fill the gap at
the shared binding; see `via_nhds` for the neighborhood version, or use `via`
with explicit `Tendsto` statements for patches.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Wind Filter Triple
open Function (uncurry)
open scoped ContDiff FastNormed Pair PortCache Real Topology

variable {d : ℕ} {H K L : Harbor} {α : ℝ}

namespace Wind

/-- Scalar phase condition for a genuine wind. -/
def Filled (p : Pair) (b Δ : ℝ) : Prop :=
  0 < b ∧ ∃ i : ℤ, phase p b + Δ = 2 * π * i

theorem Matches.filled {p η : Pair} {b Δ : ℝ}
    (h : Matches p η b Δ) (hm : IsMesh η) : Filled p b Δ :=
  ⟨h.pos hm, h.phase hm⟩

theorem Filled.product {p : Pair} {b : ℝ} {F G : Cross d} {z : Port d}
    (h : Filled p b (F.gap G z b)) :
    Connects p (F.dst (Cross.left z b)) (G.src (F.right z b)) :=
  ⟨rfl, rfl, h.1, h.2⟩

end Wind

namespace Cross
namespace Realizes

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : P → M} {h j : P → ℝ} {F G : P → Cross d} {B : P → Port d → ℝ}

variable {l l₁ l₂ : Filter (P × Port d)}

theorem via_path
    (hf : Realizes H K m h j α F l₁) (hg : Realizes K L m h j α G l₂)
    (hs : K.IsSeam)
    (hb : ∀ᶠ x in l, ContinuousAt (uncurry B) x)
    (hc : ∀ᶠ x in l, Filled (K.par (m x.1) (h x.1)) (B x.1 x.2)
      ((F x.1).gap (G x.1) x.2 (B x.1 x.2)))
    (ht : Tendsto (fun x => toLeft x (B x.1 x.2)) l l₁)
    (hu : Tendsto (fun x => toRight F x (B x.1 x.2)) l l₂) :
    PortPath H L (fun x => m x.1) (fun x => h x.1) (fun x => j x.1)
      (fun x => portScale α (((F x.1).via (G x.1) (B x.1)).src x.2))
      (fun x => portScale α (((F x.1).via (G x.1) (B x.1)).dst x.2)) l := by
  have cl : ∀ᶠ x in l, ContinuousAt (fun x => toLeft x (B x.1 x.2)) x :=
    hb.mono fun _ h => continuousAt_fst.prodMk (continuousAt_left continuousAt_snd h)
  have cr : ∀ᶠ x in l, ContinuousAt (fun x => toRight F x (B x.1 x.2)) x := by
    filter_upwards [cl, hb, ht.eventually hf.smooth] with x hx hb hf
    exact continuousAt_fst.prodMk
      ((ContinuousAt.chainTo hx hf.continuousAt).fst.prodMk (hb.prodMk continuousAt_snd.snd.snd))
  exact (hf.path.comp ht cl).join (hg.path.comp hu cr) hs
    (hc.mono fun _ h => h.product.scale α)

theorem via
    (hf : Realizes H K m h j α F l₁) (hg : Realizes K L m h j α G l₂)
    (hs : K.IsSeam)
    (hb : ∀ᶠ x in l, ContDiffAt ℝ ∞ (uncurry B) x)
    (hc : ∀ᶠ x in l, Filled (K.par (m x.1) (h x.1)) (B x.1 x.2)
      ((F x.1).gap (G x.1) x.2 (B x.1 x.2)))
    (ht : Tendsto (fun x => toLeft x (B x.1 x.2)) l l₁)
    (hu : Tendsto (fun x => toRight F x (B x.1 x.2)) l l₂) :
    Realizes H L m h j α (fun p => (F p).via (G p) (B p)) l := by
  refine ⟨hf.ne, ht.eventually hf.params, ?_, hf.via_path hg hs
    (hb.mono fun _ h => h.continuousAt) hc ht hu⟩
  filter_upwards [hb, ht.eventually hf.smooth, hu.eventually hg.smooth] with x hb hf hg
  exact contDiffAt_via_joint hb hf hg

theorem via_nhds {z : P × Port d}
    (hf : Realizes H K m h j α F (𝓝 (toLeft z (B z.1 z.2))))
    (hg : Realizes K L m h j α G (𝓝 (toRight F z (B z.1 z.2))))
    (hs : K.IsSeam)
    (hb : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ (uncurry B) x)
    (hc : ∀ᶠ x in 𝓝 z, Filled (K.par (m x.1) (h x.1)) (B x.1 x.2)
      ((F x.1).gap (G x.1) x.2 (B x.1 x.2))) :
    Realizes H L m h j α (fun p => (F p).via (G p) (B p)) (𝓝 z) :=
  have cb := hb.self_of_nhds
  hf.via hg hs hb hc (contDiffAt_toLeft cb).continuousAt
    (contDiffAt_toRight cb hf.contDiffAt).continuousAt

end Realizes

namespace Passes

variable {m : M} {h j : ℝ} {F G : Cross d} {B : Port d → ℝ}

theorem via {l l₁ l₂ : Filter (Port d)}
    (hf : F.Passes H K m h j α l₁) (hg : G.Passes K L m h j α l₂)
    (hs : K.IsSeam)
    (hb : ∀ᶠ z in l, ContDiffAt ℝ ∞ B z)
    (hc : ∀ᶠ z in l, Filled (K.par m h) (B z) (F.gap G z (B z)))
    (ht : Tendsto (fun z => left z (B z)) l l₁)
    (hu : Tendsto (fun z => F.right z (B z)) l l₂) :
    (F.via G B).Passes H L m h j α l := by
  let lift (r : Filter (Port d)) := (⊤ : Filter ℝ) ×ˢ r
  have f := hf.const (r := lift l₁) tendsto_snd
  have g := hg.const (r := lift l₂) tendsto_snd
  have cb : ∀ᶠ x in lift l, ContDiffAt ℝ ∞ (uncurry (fun _ => B)) x := by
    filter_upwards [tendsto_snd.eventually hb] with x hx
    exact hx.comp x contDiffAt_snd
  have joined := f.via g hs cb (tendsto_snd.eventually hc)
    (tendsto_id.prodMap ht) (tendsto_id.prodMap hu)
  exact joined.restrict (p := 0) (tendsto_top.prodMk tendsto_id)

theorem via_nhds {z : Port d}
    (hf : F.Passes H K m h j α (𝓝 (left z (B z))))
    (hg : G.Passes K L m h j α (𝓝 (F.right z (B z))))
    (hs : K.IsSeam)
    (hb : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ B w)
    (hc : ∀ᶠ w in 𝓝 z, Filled (K.par m h) (B w) (F.gap G w (B w))) :
    (F.via G B).Passes H L m h j α (𝓝 z) := by
  have cb := hb.self_of_nhds.continuousAt
  have cl := continuousAt_left continuousAt_id cb
  exact hf.via hg hs hb hc cl ((ContinuousAt.chainTo cl hf.contDiffAt.continuousAt).fst.prodMk
    (cb.prodMk continuousAt_id.snd.snd))

end Passes

end Cross
end OAI.MathematicalPhysics.NewtonianGravity.Two
