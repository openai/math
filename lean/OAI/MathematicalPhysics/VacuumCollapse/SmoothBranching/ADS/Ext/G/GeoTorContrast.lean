module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorShellSky
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Contrasting the two optical normalizations

Taylor estimate for the change to KL on passing from the stationary
round sky to the sky with tide, and changing both the generator
and target. The linearization simplifies using that KL is solved
at the station. This estimate is used both during normalization
and to reason about the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealArith

open ZoomCalc Set
open scoped FastAdd
open scoped Matrix Orb.Rapid

section
variable [Zoom] [ArcTheory]

namespace Fringe

variable {A A₀ : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Cart A] [Reps A A₀]
  {B B₀ : Type} [AddCommGroup B] [Prices B] [Arcs B] [Module K B] [Cart B] [Reps B B₀]
  {M : Mesh A} {p q : ℝ} {f : A → B} {x y : A}

theorem taylor (h : Fringe M.pad p f) (c : M.Cozy) (hx : x ∈ M.s) (l : M.cost < q)
    (d : Price q (y-x)) :
    Price (p+2*(q-M.cost)) (f y - f x - difZ f x (y-x)) :=
  (h.hol_disc c hx).price_sub_difZ_disc (fun _ hy => h.price (c.sub hx (c.disc hx hy)))
    (d.high l) d

theorem near (h : Fringe M.pad p f) (c : M.Cozy) (hx : x ∈ M.s) (l : M.cost < q)
    (d : Price q (y-x)) :
    Price (q+(p-M.cost)) (f y - f x) :=
  ((h.hol_disc c hx).priceLip_disc (fun _ hy => h.price (c.sub hx (c.disc hx hy)))).price
    (d.high l) mem_disc_self d

end Fringe

theorem Fringe.advect {M : Mesh (TS K)} {p} {A H : TS K → K} (h : Fringe M.pad p A)
    (k : Fringe M.pad 0 H) (c : M.Cozy) (l : 0 ≤ M.cost) :
    Fringe M.pad (p-2*M.cost) (TS.advect H A) :=
  (h.diff_var c ((Fringe.const (TS.price_tick.mono (by rarith [l]))).add (k.ham c))).mono
    (by rarith)

variable {F G : TS K → K}

omit [ArcTheory] in
theorem rehom_sub (F G : TS K → K) : rehom (F-G) = rehom F - rehom G :=
  funext fun _ => mul_sub ..

theorem clean_sub {z} (h : HolAt (rehom F) z.foot) (k : HolAt (rehom G) z.foot) :
    clean (F-G) z = clean F z - clean G z := by
  unfold clean
  rw [rehom_sub]
  simp only [Pi.sub_apply, Pi.sub_def, h.difZ_sub k]
  karith

namespace Tor

/-- Linear change in the null root under a metric perturbation. -/
def response (δ : KMat 4 4) (v : KV 4) : K :=
  -(v ⬝ᵥ δ *ᵥ v) / (2 * v 0)

open OpticK Orb

variable [ElemTheory] [Silo.Warden.LowTheory]
  {g g' : KMat 4 4} {p p' : KV 3} {q : ℝ}

private theorem pure_metric (h : Healthy g) (k : Healthy g') (e : ExactPrice 0 p)
    (l : 0 < q) (d : Price q (g'-g)) :
    Price (2*q) (root g' p - root g p - response (g'-g) (ray g p)) := by
  let v := ray g p
  let u := ray g' p
  let s := root g' p - root g p
  let a := response (g'-g) v
  have t : (g,p) ∈ Gate.domain := Gate.healthy h e
  have b : Price q ((g',p)-(g,p)) :=
    d.pair (show Price q (p-p) by rw [sub_self]; exact .zero)
  have vs : ExactPrice 0 (v 0) := h.root_transverse_exact e
  have dp : Price q s :=
    (Gate.fringe.near Gate.cozy t l b).mono (show q ≤ q + (0-0) by rarith)
  have dv : Price q (u-v) :=
    (Gate.ray.near Gate.cozy t l b).mono (show q ≤ q + (0-0) by rarith)
  have x : a * (2*v 0) = -(v ⬝ᵥ (g'-g) *ᵥ v) :=
    div_mul_cancel₀ _ (by zprice [vs])
  have y : s * (u 0 + v 0) = -(u ⬝ᵥ (g'-g) *ᵥ v) := change_root k h p
  have w : Price (2*q) ((s-a)*(2*v 0)) := by
    rw [show (s-a)*(2*v 0) = -( (u-v) ⬝ᵥ (g'-g) *ᵥ v ) - s*(u-v) 0 by
      rw [sub_dotProduct, Pi.sub_apply]; karith [x,y]]
    zprice [dv,d,dp,show Price 0 v from ray_price h e]
  change Price (2*q) (s-a)
  zprice [w,vs]

theorem root_contrast (h : Healthy g) (k : Healthy g') (e : ExactPrice 0 p)
    (l : 0 < q) (d : Price q (g'-g)) (m : Price q (p'-p)) :
    Price (2*q) (root g' p' - root g p - response (g'-g) (ray g p) -
      difZ (root g) p (p'-p)) := by
  let x := (g,p)
  let y := (g',p')
  let z := (g',p)
  let f := fun w : KMat 4 4 × KV 3 => root w.1 w.2
  have hx : x ∈ Gate.domain := Gate.healthy h e
  have a (w) (r : Price q (w-x)) : Price (2*q) (f w - f x - difZ f x (w-x)) :=
    (Gate.fringe.taylor Gate.cozy hx l r).mono (show _ ≤ 0 + 2*(q-0) by rarith)
  have t := (a y (d.pair m)).sub (a z (d.pair (show Price q (p-p) by
    rw [sub_self]; exact .zero)))
  have u : HolAt f x := Gate.fringe.holAt Gate.cozy hx
  have c : difZ (root g) p (p'-p) = difZ f x (0,p'-p) :=
    (((HasDifZ.const g).pair (HasDifZ.id (x := p))).comp u).difZ
  rw [sub_sub_sub_comm, ← u.difZ_dir_sub, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right, show y-z = (0,p'-p) from Prod.ext (sub_self _) rfl,
    ← c] at t
  rw [sub_right_comm, sub_right_comm (root g' p')]
  have v := pure_metric h k e l d
  rw [sub_right_comm] at t
  rw [sub_sub] at v
  rw [sub_sub _ (root g p)]
  exact t.sub_trans v

end Tor
end

namespace Tor

open TS

variable [Request] [Design] [Block]

/-- Optical residual for general (not yet parametrized) target. -/
def residual (g : KV 4 → KMat 4 4) (A H : TS K → K) (z : TS K) : K :=
  energy g A z + (gradTS A z).1 - H (z.castTo A)

abbrev double : ℝ := 2 * (s 800 : ℝ)
abbrev tiltPrice : ℝ := 1.9 * (s 800 : ℝ)
private abbrev slopePrice : ℝ := 1.8 * (s 800 : ℝ)
abbrev triple : ℝ := 3 * (s 800 : ℝ)

variable [Aurora] [Aria]

/-- Root source, scaled by size squared as for the metric tide.
Uses the station. -/
def source (A : TS K → K) (z : TS K) : K :=
  response (Aria.tide z.loc) (vector Aurora.round A z)

variable [ArcTheory] [ElemTheory] [Aurora.Sound] [Aria.Sound]
  {a : Note} {g : KV 4 → KMat 4 4} {A H : TS K → K}

theorem Script.residual (h : Script a A) (c : Canvas a g)
    (k : Fringe a.desk.deep 0 H) :
    Fringe a.desk.hole 0 (residual g A H) :=
  ((c.energy h).add (((h.grad.restrict a.desk.short_flat).mono spin_cost.le).fst)).sub
    (k.comp h.cast)

abbrev massSq := Weave.size ^ 2

variable [Silo.Warden.LowTheory]

omit [Silo.Warden.LowTheory] in
theorem Note.tide (a : Note) : Fringe a.desk.hole 0 (fun z => Aria.tide z.loc) :=
  ((Fringe.const (show Price (-double) massSq⁻¹ by zprice [])).smul
    ((a.sky.sub a.round).reprice (fun _ => a.sky_close))).mono (by price [])

theorem Script.source (h : Script a A) : Fringe a.desk.hole 0 (source A) :=
  let v := a.old_canvas.vector h
  ((v.dot (a.tide.mulVec v)).neg.div ((v.apply 0).scaleK (by zprice [])) (fun z hz =>
    have t : ExactPrice 0 (vector Aurora.round A z 0) :=
      (a.round_healthy hz).root_transverse_exact (h.momentum_exact hz)
    by zprice [t])).mono (by rarith)

/-! ## Exact variation at a form -/

namespace View
variable {e l : K} {b : Testament K} {π : TS K → TS K}
  (v : View a g e l b π) (c : Canvas a g)
include v c
omit [Silo.Warden.LowTheory]

theorem edge {z} (hz : a.desk.Hole z) :
    b.Edge g b.A b.Q z :=
  ⟨v.script.hol (hz.flat a.desk.look),(c.gate v.script hz).root,
    v.target.holAt a.desk.cozy (v.script.cast.maps hz)⟩

open Filter

theorem push {z} (hz : a.desk.Hole z) {B} (k : HolAt B (z.castTo b.A)) :
    difZ (fun x => B (x.castTo b.A)) z (b.pArrow g b.A b.Q z) =
      advect (b.target b.Q) B (z.castTo b.A) := by
  have t : b.pkl g b.A b.Q =ᶠ[nhdsZ z] fun _ => 0 :=
    (a.desk.cozy.around hz).mono (fun _ => v.kl)
  have p : (gradTS (b.pkl g b.A b.Q) z).2.2 = 0 :=
    funext fun _ => (difZ_congr t _).trans (difZ_const ..)
  rw [(v.edge c hz).push_grad k,p,show dx 0 = 0 by rfl,add_zero]
  rfl

/-- Expanded push formula; `E` is the change of generator. -/
theorem vary {z} (hz : a.desk.Hole z) {B} (k : HolAt B (z.castTo b.A))
    {E} (t : E =ᶠ[nhdsZ z] fun x => B (x.castTo b.A)) :
    advect (b.target b.Q) B (z.castTo b.A) =
      difZ (OpticK.root (g z.loc)) (physical b.A z) (gradTS E z).2.1 + (gradTS E z).1 -
        difZ (b.target b.Q) (z.castTo b.A) (dx (gradTS E z).2.2) := by
  have d := v.edge c hz
  have u := (alongZ (holAt_cast d.generator) k).congr t.symm
  rw [← v.push c hz k, ← difZ_congr t]
  unfold Booth.pArrow
  rw [exchange_grad u d.alg, d.slope]
  rfl

end View

/-! ## Nonlinear variation about station -/

section

private theorem energy_eq {z} (hz : a.desk.Hole z) {A' : TS K → K} (h : Script a A)
    (p : Price slopePrice (physical A' z - physical A z)) :
    Price triple (energy Aria.sky A' z - energy Aurora.round A z -
      massSq * source A z -
      difZ (OpticK.root (Aurora.round z.loc)) (physical A z) (physical A' z - physical A z)) := by
  have m : Aria.sky z.loc - Aurora.round z.loc = massSq • Aria.tide z.loc :=
    (smul_inv_smul₀ (show massSq ≠ 0 by zprice []) _).symm
  have e : response (Aria.sky z.loc - Aurora.round z.loc) (vector Aurora.round A z) =
      massSq * source A z := by
    unfold source response
    rw [m, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_neg, mul_div_assoc]
  rw [← e]
  exact (root_contrast (a.round_healthy hz) (a.sky_healthy hz) (h.momentum_exact hz)
    (by price []) ((a.sky_close hz).mono (by price [])) p).mono (by price [])

omit [Silo.Warden.LowTheory] in
private theorem target_eq {x y} (hx : a.desk.Deep x) (k : Fringe a.desk.deep 0 H)
    {H'} (l : Fringe a.desk.deep tiltPrice (H'-H)) (p : Price slopePrice (y-x)) :
    Price triple (H' y - H x - (H'-H) x - difZ H x (y-x)) := by
  have r : (a.desk.grid false .short).cost = Aurora.width := rfl
  have s : (a.desk.grid false .short).cost < slopePrice := by rw [r]; price []
  rw [show H' y - H x - (H'-H) x - difZ H x (y-x) =
    ((H'-H) y - (H'-H) x) + (H y - H x - difZ H x (y-x)) by
      simp only [Pi.sub_apply]; karith]
  exact ((l.near a.desk.cozy hx s p).mono (by rw [r]; price [])).add
    ((k.taylor a.desk.cozy hx s p).mono (by rw [r]; price []))

end

namespace View
variable {e l : K} {b : Testament K} {π : TS K → TS K}
  (v : View a Aurora.round e l b π)
include v

/-- First variation, to high accuracy, of KL. -/
theorem contrast
    (d : Fringe a.desk.hole tiltPrice (A-b.A))
    (k : Fringe a.desk.deep tiltPrice (H - b.target b.Q))
    {z} (hz : a.desk.Hole z) {B} (u : HolAt B (z.castTo b.A))
    (i : ∀ y, a.desk.Hole y → (A-b.A) y = B (y.castTo b.A)) :
    Price triple (residual Aria.sky A H z -
      (massSq * source b.A z + (advect (b.target b.Q) B - (H - b.target b.Q))
        (z.castTo b.A))) := by
  let E := A-b.A
  have g : gradTS A z = gradTS E z + gradTS b.A z := by
    simpa only [E,sub_add_cancel] using gradTS_add (d.holAt a.desk.cozy hz)
      (v.script.hol (hz.flat a.desk.look))
  have p : Price slopePrice (gradTS E z) :=
    ((d.grad a.desk.cozy).price hz).mono (show _ ≤ tiltPrice-Aurora.width by price [])
  have x : z.castTo A - z.castTo b.A = dx (gradTS E z).2.2 :=
    Prod.ext (sub_self _) (Prod.ext (by
      change z.2.1 + _ - (z.2.1 + _) = (gradTS E z).2.2
      rw [add_sub_add_left_eq_sub, g, Prod.snd_add, Prod.snd_add, add_sub_cancel_right]) (sub_self _))
  have y : physical A z - physical b.A z = (gradTS E z).2.1 := by
    rw [physical, physical, add_sub_add_left_eq_sub, g, Prod.snd_add, Prod.fst_add,
      add_sub_cancel_right]
  have r := energy_eq hz (A' := A) v.script (by rw [y]; exact p.snd.fst)
  have t := target_eq (v.script.cast.maps hz) v.target k (y := z.castTo A)
    (by rw [x]; exact Price.zero.pair (p.snd.snd.pair .zero))
  rw [x] at t
  rw [y] at r
  rw [Pi.sub_apply,v.vary a.old_canvas hz u (E := E)
    ((a.desk.cozy.around hz).mono (fun _ => i _)), residual,g,Prod.fst_add]
  have n : energy Aurora.round b.A z + (gradTS b.A z).1 - b.target b.Q (z.castTo b.A) = 0 :=
    v.kl hz
  convert r.sub t using 1
  karith [n]

end View

/-! ## Actual versus chart -/

namespace Contrast

variable [Orb.Chart] [Actual]

open Orb.Chart (pact)

def anchor := project pact.A

/-- Normalized quantities (divide by size squared). -/
def deltaA := massSq⁻¹ • (Actual.pact.A - pact.A)
def B (z : TS K) := deltaA (anchor z)
def deltaH := massSq⁻¹ • (Actual.pact.target Actual.pact.Q - pact.target pact.Q)
def M (z : TS K) := source pact.A (anchor z)
def error := M + advect (pact.target pact.Q) B - deltaH

abbrev dull := -(s 491 : ℝ)

variable [Orb.Chart.OK] [Actual.OK]

structure Space (a : Note) : Prop where
  room : Room (-3) a.e

namespace Space
variable (r : Space a)
include r

section
omit [Silo.Warden.LowTheory]

section
omit [ArcTheory] [ElemTheory] [Aurora.Sound] [Aria.Sound]

omit [Aurora] [Orb.Chart.OK] in
theorem now : View a Aria.sky (-3) 0.001 Actual.pact Actual.proj :=
  Tor.now r.room

omit [Actual] [Actual.OK] in
theorem old : View a Aurora.round (-4) 0.002 pact Orb.Chart.proj :=
  Tor.old ((Tor.room (y := -3) (by karith)).step r.room.lt.le)

end

omit [ElemTheory] in
theorem a_close : Fringe a.desk.flat shiftPrice (Actual.pact.A - pact.A) := by
  unfold Testament.A
  rw [← rehom_sub]
  apply a.desk.rehom
  exact ((r.now.cargo.face_slow.sub r.old.cargo.face_slow).reprice
    (fun _ _ => Actual.OK.face _)).restrict (slow_mono a.slow (subset_univ _))

theorem q_close : Fringe a.desk.deep (double+dull) (Actual.pact.Q - pact.Q) := by
  have u := slow_mono a.slow (subset_univ a.desk.deep.s)
  have f := r.now.cargo.loft_slow.restrict u
  have g := r.old.cargo.loft_slow.restrict u
  refine ((a.desk.clean ((f.sub g).reprice (fun _ _ => Actual.OK.loft _))).mono
    (show _ ≤ shiftPrice+T.sVal-Aurora.width by price [])).congr fun z hz => ?_
  exact clean_sub ((a.desk.rehom f).holAt a.desk.cozy (a.desk.foot.maps hz))
    ((a.desk.rehom g).holAt a.desk.cozy (a.desk.foot.maps hz))

theorem target_close : Fringe a.desk.deep (double+dull)
    (Actual.pact.target Actual.pact.Q - pact.target pact.Q) := by
  have h := (r.now.cargo.phase.restrict r.now.deep).sub (r.old.cargo.phase.restrict r.old.deep)
  refine ((a.desk.I.fringe.mul0K
    (h.reprice (fun _ _ => (Actual.OK.freq _).mono (by price [])))).add r.q_close).congr
    fun z _ => ?_
  simp only [Pi.sub_apply,Booth.target,mul_sub]
  karith

omit [ElemTheory] in
theorem a_ok : Fringe a.desk.flat dull deltaA :=
  ((Fringe.const (show Price (-double) massSq⁻¹ by zprice [])).smul r.a_close).mono
    (by price [])

theorem b_ok : Fringe a.desk.deep dull B :=
  (r.a_ok.restrict a.desk.short_flat).comp r.old.script.proj

theorem h_ok : Fringe a.desk.deep dull deltaH :=
  ((Fringe.const (show Price (-double) massSq⁻¹ by zprice [])).smul r.target_close).mono
    (by price [])

omit [Actual.OK] in
theorem cast {z} (hz : a.desk.Hole z) : B (z.castTo pact.A) = deltaA z := by
  rw [B,anchor,r.old.script.left hz]

theorem gradient {z} (hz : a.desk.Flat z) :
    Price (double+dull) (gradTS Actual.pact.A z - gradTS pact.A z) := by
  rw [← gradTS_sub (r.now.script.hol hz) (r.old.script.hol hz)]
  exact ((r.a_close.grad a.desk.cozy).price hz).mono (show _ ≤ shiftPrice-Aurora.width by price [])

theorem proj_close : Fringe a.desk.deep (double+dull)
    (project Actual.pact.A - anchor) := by
  have t := r.now.script.proj_diff.sub r.old.script.proj_diff
  simp only [sub_sub_sub_cancel_right] at t
  exact t.reprice fun _ => r.now.script.compare r.old.script (by price [])
    (fun _ hz => r.gradient (hz.flat a.desk.look))
end

omit [Actual] [Actual.OK] in
theorem m_ok : Fringe a.desk.deep 0 M :=
  r.old.script.source.comp r.old.script.proj

/-- In particular through one normal derivative. -/
theorem error_ok : Fringe a.desk.deep (s 800) error := by
  have t : 0 ≤ (a.desk.grid false .short).cost := width_pos.le
  refine (((r.m_ok.mono ?_).add (r.b_ok.advect r.old.target a.desk.cozy t)).sub
    (r.h_ok.mono (by rarith [t]))).reprice fun z hz => ?_
  · change dull-2*Aurora.width ≤ _; price []
  have n : massSq ≠ 0 := by zprice []
  have u := r.old.script.land hz
  have v := r.old.script.right hz
  have q := r.old.contrast ((r.a_close.restrict a.desk.short_flat).mono (by price []))
    (r.target_close.mono (by price [])) u (B := massSq • B)
    (by rw [v]; exact (HolAt.const _).smul (r.b_ok.holAt a.desk.cozy hz))
    (fun _ hy => by rw [Pi.smul_apply,r.cast hy,deltaA,Pi.smul_apply,smul_inv_smul₀ n])
  rw [v, show residual _ _ _ _ = 0 from r.now.kl u, zero_sub, Pi.sub_apply] at q
  have a : advect (pact.target pact.Q) (massSq • B) z =
      massSq * advect (pact.target pact.Q) B z := difZ_times ..
  have b : massSq * deltaH z = _ := smul_inv_smul₀ n
    ((Actual.pact.target Actual.pact.Q - pact.target pact.Q) z)
  rw [a,← b,← mul_sub,← mul_add,← add_sub_assoc] at q
  change Price triple (-(massSq * error z)) at q
  change Price _ (error z)
  zprice [q]

end Space
end Contrast
end Tor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
