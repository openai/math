module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav.Logbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender

/-!
# Equations as read by the rider

For every compatible symbol field on the output window, the real
algorithm's equations hold exactly in the symbol calculus. We do
not ask for the symbol field to be holomorphic at some width or to
be the canonical shadow everywhere.

This finishes the Sailor construction.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Set Filter Function Sailor
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 2
local notation "M" => Mat 4 4

open Ultra ZoomCalc

section Transfer

variable [Zoom]

lemma rBow {x : KV 4} {u : Hy X} (h : Reads x u) : Reads (top2 x) (bow u) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1

lemma rStern {x : KV 4} {u : Hy X} (h : Reads x u) : Reads (bot2 x) (stern u) := by
  intro i
  fin_cases i
  · exact h 2
  · exact h 3

lemma rRaft {x y : KV 2} {u v : Hy Z} (h : Reads x u) (k : Reads y v) :
    Reads (stack2 x y) (raft (u, v)) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact k 0
  · exact k 1

lemma rDot {x y : KV 4} {u v : Hy X} (h : Reads x u) (k : Reads y v) :
    Reads (x ⬝ᵥ y) (u ⬝ᵥ v) :=
  Reads.sum fun i _ => (h i).mul (k i)

lemma rPair {x y : KV 4} {u v : Hy X} {A : KMat 4 4} {B : Hy M} (h : Reads A B)
    (hx : Reads x u) (hy : Reads y v) : Reads (Glide.pair A x y) (pair B u v) :=
  rDot hx (h.mulVec hy)

lemma rUnit (i : Fin 4) : Reads (Pi.single i 1 : KV 4) (Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  split
  · exact Reads.one
  · exact Reads.zero

lemma d3 {p n s : K → K} {u v w : Hy (ℝ → ℝ)} {a : K}
    (h : DrawsAt p u a) (k : DrawsAt n v a) (l : DrawsAt s w a) :
    DrawsAt (fun x => vec3 (p x) (n x) (s x)) (fun x => vec3 (u x) (v x) (w x)) a := by
  apply DrawsAt.pi
  intro i
  fin_cases i
  · exact h
  · exact k
  · exact l

lemma read_average [RenderIntegrationTheory] {f : K → K} {g : Hy (ℝ → ℝ)}
    (h : ∀ a, DrawsAt f g a) :
    Reads (integralZ (boxZ 0 (2*K.pi)) f / (2*K.pi))
      ((∫ s in (0:ℝ)..2*Real.pi, g s) / (2*Real.pi)) := by
  have ht := (Reads.ofNat 2).mul Reads.pi_const
  refine (reads_boxZ_k Reads.zero ht (modelsOn_of_drawsAt (fun a _ => h a)) ?_).div ht
    (mul_ne_zero two_ne_zero (Shadows.pi_const.ne_zero Real.pi_pos.ne'))
  have hc : Ev (∀ x ∈ Icc 0 (2*Real.pi), ContinuousAt g x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨a, ha⟩ := bounded_reads (A := K) (x := x) (b := 2*Real.pi)
      (hx.mono fun ⟨hx, h⟩ => by simpa [Real.norm_of_nonneg hx])
    exact ((h a).jet ha 0).cd.mono (·.continuousAt)
  refine hc.mono fun hc => ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by positivity)]
  exact fun x hx => (hc x hx).continuousWithinAt

variable [TransferTheory]

lemma rDeriv {f : K → KV 4} {g : Hy (ℝ → X)} {a : K} {x : Hy ℝ}
    (h : DrawsAt f g a) (hx : Reads a x) :
    Reads (difZ f a 1) (deriv g x) :=
  h.reads_difZ hx .one

lemma rSecond {f : K → K} {g : Hy (ℝ → ℝ)} {a : K} {x : Hy ℝ}
    (h : DrawsAt f g a) (hx : Reads a x) :
    Reads (difZ (fun y => difZ f y 1) a 1) (deriv (deriv g) x) :=
  (h.difZ .one).reads_difZ hx .one

namespace Cruise.Rider.Point

variable {c : Cruise} {d : Rider c} (q : d.Point)

local notation "ε" => K.real c.h.ε

lemma clock (f) :
    DrawsAt (fun s => d.r.val f (vec3 q.p q.n s)) (c.table f q.loc q.v) q.s := by
  have h := d.draw_field f (z := vec3 q.p q.n q.s) q.ok
  have i := d3 (.const q.hu) (.const q.hv) (DrawsAt.id (a := q.s))
  have h' := DrawsAt.comp (f := (fun s => vec3 q.p q.n s)) h i
  exact h'

lemma down (f) :
    DrawsAt (fun n => d.r.val f (vec3 q.p n q.s)) (fun n => c.table f q.loc n q.b) q.n := by
  have h := d.draw_field f (z := vec3 q.p q.n q.s) q.ok
  have i := d3 (.const q.hu) (DrawsAt.id (a := q.n)) (.const q.hb)
  have h' := DrawsAt.comp (f := (fun n => vec3 q.p n q.s)) h i
  exact h'

lemma across (f) :
    DrawsAt (fun p => d.r.val f (vec3 p q.n q.s)) (fun p => c.table f (d.here p) q.v q.b) q.p := by
  have h := d.draw_field f (z := vec3 q.p q.n q.s) q.ok
  have i := d3 (DrawsAt.id (a := q.p)) (.const q.hv) (.const q.hb)
  have h' := DrawsAt.comp (f := (fun p => vec3 p q.n q.s)) h i
  exact h'

lemma Cpos : DrawsAt (d.r.pos q.p q.n) (c.pos q.loc q.v) q.s :=
  .pi fun i => q.clock (.pos i)
lemma Dpos : DrawsAt (d.r.pos q.p · q.s) (fun v => c.pos q.loc v q.b) q.n :=
  .pi fun i => q.down (.pos i)
lemma Xpos : DrawsAt (d.r.pos · q.n q.s) (fun u => c.pos (d.here u) q.v q.b) q.p :=
  .pi fun i => q.across (.pos i)
lemma Dcon : DrawsAt (d.r.con q.p · q.s) (fun v => c.con q.loc v q.b) q.n :=
  .pi fun i => q.down (.con i)

lemma CA : DrawsAt (d.r.A q.p) (c.A q.loc) q.s :=
  q.mid.clock .A

lemma A : Reads (d.r.A q.p q.s) (c.A q.loc q.b) :=
  q.CA.reads q.hb

lemma CB : DrawsAt (d.r.B q.p) (c.B q.loc) q.s :=
  q.mid.clock .B

lemma B : Reads (d.r.B q.p q.s) (c.B q.loc q.b) :=
  q.CB.reads q.hb

lemma CC : DrawsAt (d.r.C q.p) (c.C q.loc) q.s :=
  q.mid.clock .C

lemma C : Reads (d.r.C q.p q.s) (c.C q.loc q.b) :=
  q.CC.reads q.hb

lemma Cξ : DrawsAt (d.r.ξ q.p) (c.ξ q.loc) q.s :=
  q.mid.clock .ξ

lemma ξ : Reads (d.r.ξ q.p q.s) (c.ξ q.loc q.b) :=
  q.Cξ.reads q.hb

lemma Cρ : DrawsAt (d.r.ρ q.p) (c.ρ q.loc) q.s :=
  q.mid.clock .ρ

lemma ρ : Reads (d.r.ρ q.p q.s) (c.ρ q.loc q.b) :=
  q.Cρ.reads q.hb

lemma Cvel : DrawsAt (d.r.vel q.p) (c.vel q.loc) q.s :=
  .pi fun i => q.mid.clock (.vel i)

lemma vel : Reads (d.r.vel q.p q.s) (c.vel q.loc q.b) :=
  q.Cvel.reads q.hb

lemma Cmom : DrawsAt (d.r.mom q.p) (c.mom q.loc) q.s :=
  .pi fun i => q.mid.clock (.mom i)

lemma mom : Reads (d.r.mom q.p q.s) (c.mom q.loc q.b) :=
  q.Cmom.reads q.hb

lemma ℓ : Reads (d.r.ℓ q.p) (c.ℓ q.loc) :=
  (q.mid.start.clock .ℓ).reads .zero

lemma Φ : Reads (d.r.Φ q.p) (c.Φ q.loc) :=
  (q.mid.start.clock .Φ).reads .zero

lemma Ω : Reads (d.r.Ω q.p) (c.Ω q.loc) :=
  (q.mid.start.clock .Ω).reads .zero

lemma mean : Reads (d.r.mean q.p) (c.mean q.loc) :=
  fun i => (q.mid.start.clock (.mean i)).reads .zero

lemma con : Reads (d.r.con q.p q.n q.s) (c.con q.loc q.v q.b) :=
  q.Dcon.reads q.hv

lemma z : Reads (d.r.z q.p q.n q.s) (c.mer q.loc q.v q.b) :=
  rStern (q.Cpos.reads q.hb)

lemma N : Reads (d.r.N q.p q.n q.s) (c.N q.loc q.v q.b) :=
  fun i => (q.clock (.N i)).reads q.hb

lemma covec : Reads (d.r.con q.p 0 q.s) (c.covec q.loc q.b) :=
  q.mid.con.congr (.of_forall (c.con_zero ..))

lemma normal : Reads (d.r.N q.p 0 q.s) (c.normal q.loc q.b) :=
  q.mid.N.congr (.of_forall (c.N_zero ..))

lemma keel : Reads (d.r.z q.p 0 q.s) (c.z q.loc q.b) :=
  q.mid.z.congr (.of_forall (c.mer_zero ..))

/-! ## The ambient sheet -/

lemma inside : d.r.z q.p q.n q.s ∈ c.h.inner := by
  have hp := d.t.H.τ_pos
  obtain ⟨x, -, hx⟩ := q.z.exists_shadow_mem c.hh.compact
    (q.free.mono fun h => h.inside (Metric.mem_closedBall_self hp.le))
  refine ⟨x, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨_, hp, ?_⟩), hx⟩
  intro y hy
  have hd := (continuous_const.dist continuous_id).continuousAt.tendsto.comp (hx.tendsto q.z)
    |>.eventually (ge_mem_nhds (Metric.mem_ball.mp hy))
  obtain ⟨i, h, h'⟩ := (hd.and q.free).exists
  exact h'.inside h

lemma positive {a : K} {x : Hy ℝ} (hx : Reads a x)
    (h : ∀ [UIdx], c.Freeboard d.t.H.τ q.loc q.v q.b → d.t.H.τ ≤ x) : 0 < a :=
  (Shadows.real _ |>.pos d.t.H.τ_pos).trans_le ((Reads.real _).le hx (q.free.mono h))

lemma area_ne : d.r.A q.p q.s ≠ 0 := (q.positive q.A (·.area)).ne'
lemma rho_ne : d.r.ρ q.p q.s ≠ 0 := (q.positive q.ρ (·.width)).ne'
lemma length_ne : d.r.ℓ q.p ≠ 0 := (q.positive q.ℓ (·.length)).ne'

local notation "zz" => d.r.z q.p q.n q.s
local notation "gg" => d.sea

lemma det : (d.g zz).det ≠ 0 :=
  abs_pos.mp (q.positive ((d.draw_met q.inside).reads q.z).det.abs (·.det))

lemma met {x : Hy Z} (hx : Reads zz x) : Reads (d.g zz) (gg x) := (d.draw_met q.inside).reads hx

lemma raised {x : Hy Z} (hx : Reads zz x) {v : KV 4} {w : Hy X} (hv : Reads v w) :
    Reads ((d.g zz)⁻¹ *ᵥ v) (liftVel gg x w) :=
  ((q.met hx).inv_mat q.det).mulVec hv

lemma diff {x : Hy Z} (hx : Reads zz x) {v : KV 4} {w : Hy X} (hv : Reads v w) :
    Reads (difZ d.g zz (bot2 v)) (fderiv ℝ gg x (stern w)) :=
  (d.draw_met q.inside).reads_difZ hx (rStern hv)

lemma gravity {x : Hy Z} (hx : Reads zz x) {v : KV 4} {w : Hy X} (hv : Reads v w) :
    Reads (Roll.force d.g zz v) (raft (0, force gg x w)) :=
  fun i => ((rPair (q.diff hx (rUnit i)) hv hv).div (.ofNat 2) two_ne_zero).congr
    (.of_forall (force_raft ..))

/-! ## Equations on the Gaussian chart -/

local notation "nn" => d.r.N q.p q.n q.s

lemma nVel : nn = (d.g zz)⁻¹ *ᵥ d.r.con q.p q.n q.s :=
  q.N.eq (q.raised q.z q.con) (.of_forall (c.N_eq ..))

lemma nPath : difZ (d.r.pos q.p · q.s) q.n 1 = nn :=
  (rDeriv q.Dpos q.hv).eq q.N (q.free.mono fun h => (c.plunge h.life).1.deriv)

lemma nGeo : difZ (d.r.con q.p · q.s) q.n 1 = Roll.force d.g zz nn :=
  (rDeriv q.Dcon q.hv).eq (q.gravity q.z q.N)
    (q.free.mono fun h => (c.plunge h.life).2.deriv)

local notation "n₀" => d.r.N q.p 0 q.s
local notation "c₀" => d.r.con q.p 0 q.s
local notation "vv" => d.r.vel q.p q.s

lemma foot : top2 c₀ = 0 ∧ c₀ ⬝ᵥ vv = 0 :=
  ⟨(rBow q.covec).eq Reads.zero (.of_forall (c.foot ..).1),
   (rDot q.covec q.vel).eq Reads.zero (.of_forall (c.foot ..).2)⟩

lemma norm : c₀ ⬝ᵥ n₀ = 1 :=
  (rDot q.covec q.normal).eq Reads.one (q.profile.mono fun h => h.unit _)

/-! ## Orbit equations -/

local notation "mm" => d.r.mom q.p q.s
local notation "z₀" => d.r.z q.p 0 q.s

lemma oVel : vv = (d.g z₀)⁻¹ *ᵥ mm :=
  q.vel.eq (q.mid.raised q.keel q.mom) (.of_forall (c.speed ..))

lemma drift : difZ (d.r.pos q.p 0) q.s 1 = vv - stack2 (d.r.mean q.p) 0 := by
  have h : Reads (difZ (d.r.pos q.p 0) q.s 1) (deriv (c.keel q.loc) q.b) := by
    have e : ∀ a, c.keel a = c.pos a 0 := fun _ => funext fun _ => (c.pos_zero ..).symm
    simp only [e]
    exact rDeriv q.mid.Cpos q.hb
  exact h.eq (q.vel.sub (rRaft q.mean Reads.zero)) (q.profile.mono fun h => (h.path _).deriv)

lemma geo : difZ (d.r.mom q.p) q.s 1 = Roll.force d.g z₀ vv :=
  (rDeriv q.Cmom q.hb).eq (q.mid.gravity q.keel q.vel)
    (q.profile.mono fun h => (h.geo _).deriv)

lemma null : d.r.mom q.p 0 ⬝ᵥ d.r.vel q.p 0 = 0 :=
  (rDot q.start.mom q.start.vel).eq Reads.zero (q.profile.mono fun h => h.null)

lemma momenta : top2 mm = d.r.ℓ q.p • vec2 (ε * q.p) 1 := by
  have h : Reads (vec2 (ε * q.p) 1) (vec2 (c.h.ε * q.u) 1) := by
    intro i
    fin_cases i
    · exact (Reads.real _).mul q.hu
    · exact Reads.one
  exact (rBow q.mom).eq (q.ℓ.smul h) (.of_forall (c.bow_mom ..))

/-! ## Plane equations -/

local notation "yy" => d.r.Y ε q.p
local notation "ak" => d.r.A q.p q.s
local notation "bk" => d.r.B q.p q.s

lemma Y : Reads yy (c.Y q.loc) := by
  have he := (Reads.real c.h.ε).neg
  refine (he.div q.ℓ q.length_ne).smul (b := vec4 1 (-ε*q.p) 0 0)
    (y := raft (vec2 1 (c.mark q.loc), 0)) ?_
  intro i
  fin_cases i
  · exact Reads.one
  · exact he.mul q.hu
  · exact Reads.zero
  · exact Reads.zero

lemma area : Glide.pair (d.g z₀) yy yy = ak ^ 2 :=
  (rPair (q.mid.met q.keel) q.Y q.Y).eq (q.A.pow 2) (q.profile.mono fun h => h.area _)

lemma bend : bk =
    Glide.pair (difZ d.g z₀ (bot2 n₀)) vv yy - Glide.pair (difZ d.g z₀ (bot2 vv)) n₀ yy :=
  q.B.uniq ((rPair (q.mid.diff q.keel q.normal) q.vel q.Y).sub
    (rPair (q.mid.diff q.keel q.vel) q.normal q.Y))

lemma pitch : Reads (difZ (d.r.pos · 0 q.s) q.p 1) (c.pitchD q.loc q.b) := by
  have h := rDeriv q.mid.Xpos q.mid.hu
  change Reads _ (deriv (fun u => c.pos (d.here u) 0 q.b) q.u) at h
  simp only [pos_zero] at h
  exact h

lemma xi : c₀ ⬝ᵥ difZ (d.r.pos · 0 q.s) q.p 1 = -d.r.ξ q.p q.s :=
  (rDot q.covec q.pitch).eq q.ξ.neg (.of_forall (neg_neg _).symm)

local notation "pl" => d.r.plane q.p

lemma center : difZ (fun t => difZ (d.r.ξ q.p) t 1) q.s 1 + (pl).k q.s * d.r.ξ q.p q.s =
    (pl).f q.s := by
  have ha := q.A.pow 2
  have hn := pow_ne_zero 2 q.area_ne
  have hk := ((q.B.pow 2).div ha hn).sub q.C
  exact ((rSecond q.Cξ q.hb).add (hk.mul q.ξ)).eq (q.B.div ha hn)
    (q.profile.mono fun h => h.center _)

lemma oscillator : Reads (d.r.oscillator q.p q.s) (c.osc q.loc q.b) :=
  ((rSecond q.CA q.hb).div q.A q.area_ne).add
    ((q.B.pow 2).div ((Reads.ofNat 2).mul (q.A.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ q.area_ne)))

lemma width : difZ (fun t => difZ (d.r.ρ q.p) t 1) q.s 1 +
      d.r.oscillator q.p q.s * d.r.ρ q.p q.s = 1 / d.r.ρ q.p q.s ^ 3 :=
  ((rSecond q.Cρ q.hb).add (q.oscillator.mul q.ρ)).eq
    (Reads.one.div (q.ρ.pow 3) (pow_ne_zero _ q.rho_ne))
    (q.profile.mono fun h => h.width _)

variable [RenderIntegrationTheory]

lemma phi : (pl).Φ = d.r.Φ q.p := by
  have h (s) : DrawsAt (fun y => 1 / d.r.ρ q.p y ^ 2)
      (fun x => 1 / c.ρ q.loc x ^ 2) s := by
    let v := q.atClock (Reads.rep s)
    have h := DrawsAt.one.div (v.Cρ.pow 2) (pow_ne_zero _ v.rho_ne)
    exact h
  have h := read_average h
  exact h.uniq q.Φ

lemma omega : (pl).Ω = d.r.Ω q.p := by
  have h (s) : DrawsAt (fun y => d.r.B q.p y / d.r.A q.p y)
      (fun x => c.B q.loc x / c.A q.loc x) s := by
    let v := q.atClock (Reads.rep s)
    have h := v.CB.div v.CA v.area_ne
    exact h
  have h := (read_average h).neg
  exact h.uniq q.Ω

end Cruise.Rider.Point

namespace Cruise

variable [RenderIntegrationTheory]
variable {c : Cruise}

lemma Rider.works (d : Rider c) {p n} (hp : d.In p n) :
    (∀ s, d.r.z p n s ∈ c.h.inner) ∧
    d.r.Orbit (K.real c.h.ε) d.g p ∧
    d.r.Normal d.g p n ∧
    d.r.Profile (K.real c.h.ε) d.g p :=
  let q := d.point hp
  ⟨fun s => (q s).inside,
   ⟨fun s => (q s).oVel, fun s => (q s).drift, fun s => (q s).geo, (q 0).null,
    fun s => (q s).momenta⟩,
   ⟨fun s => (q s).nVel, fun s => (q s).nPath, fun s => (q s).nGeo,
    fun s => (q s).foot, fun s => (q s).norm⟩,
   ⟨fun s => (q s).area, fun s => (q s).bend, fun s => (q s).xi,
    fun s => (q s).center, fun s => (q s).width, (q 0).phi, (q 0).omega⟩⟩

lemma Trip.floats (t : Trip c) : Floats t.liner c.h c.m t.w t.μ where
  rate := t.rate
  low := t.low
  periodic := t.periodic
  works {a x} ha hx r g hr hg _ _ hp := Rider.works (c := c) ⟨t, a, x, ha, hx, r, g, hr, hg⟩ hp

end Cruise

end Transfer

variable [TransferTheory] [RenderIntegrationTheory]

lemma Cruise.serviceable (c : Cruise) : ∃ k, Serviceable k c.h c.m := by
  obtain ⟨H⟩ := c.horizon
  refine ⟨H.liner, half_pos H.δ_pos, H.r_pos, H.small, c.recall, ?_⟩
  intro _ w μ ticket
  exact Cruise.Trip.floats (c := c) ⟨H, w, μ, ticket⟩

theorem sailors : Sailor.Theory where
  sail h m hh := Cruise.serviceable ⟨h, hh, m⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Nav.sailors

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav
