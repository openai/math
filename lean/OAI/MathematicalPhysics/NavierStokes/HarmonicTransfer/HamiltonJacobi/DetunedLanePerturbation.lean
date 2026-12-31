module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalBoundsForHorizontalLanes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.Potential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.HamiltonJacobi

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

structure PacketPerturbation where
  Y : Qpkt
  k : V
  δ : V

/-- Retarded scalar transport, componentwise. -/
def retV (v f : V) : V := (ret v f.1, ret v f.2)

namespace PacketPerturbation

variable (o : PacketPerturbation) (w : Width)

def v := vel o.Y o.k
def res := resid o.Y o.k

/-- Regular motion at a near-flat surface, supporting transport solutions. -/
structure Nice (C : ℝ) : Prop where
  big : Real.exp 2 ≤ C
  size : ‖o.k‖ ≤ C
  near : Near o.Y
  Ym : RMacro w o.Y
  km : VMacro w o.k
  δm : VMacro w o.δ
  material : Material o.v o.δ
  jac : ‖Jac o.δ - idMat‖ < 1
  onto : Onto w o.v

/-- Try a perturbation to graph Y and force G. -/
structure Trial (Y : Qpkt) (G : V) (C ε : ℝ) : Prop extends o.Nice w C where
  closed : Closed o.k
  goodY : Good w (Y - o.Y)
  goodG : VGood w (G - o.res)
  diffY : ‖Y - o.Y‖ ≤ ε
  diffG : ‖G - o.res‖ ≤ ε
  tiny : ε ≤ (C^20)⁻¹

def retLie (F : V) : V :=
  let J := transp (Jac o.δ)
  mv J (retV o.v (mv (mi J) F))

def remainder (Y : Qpkt) (G r : V) : V :=
  G - resid Y (o.k + r) + lie o.v r

def step (Y : Qpkt) (G r : V) : V :=
  o.retLie (o.remainder Y G r)

/-- Correction to momentum. -/
def solve (Y : Qpkt) (G : V) : V :=
  Filter.limUnder Filter.atTop fun n => (o.step Y G)^[n] 0

/-- Transport the shift also, at a changed velocity u. -/
def relocate (u : V) : V :=
  o.δ + retV u (mv (Jac o.δ) (o.v - u))

def bump (Y : Qpkt) (G : V) : PacketPerturbation :=
  let k := o.k + o.solve Y G
  ⟨Y, k, o.relocate (vel Y k)⟩

structure Bumped (G : V) (C ε : ℝ) (p : PacketPerturbation) : Prop extends p.Nice w C where
  force : p.res = G
  goodK : VGood w (p.k - o.k)
  goodV : VGood w (p.v - o.v)
  goodδ : VGood w (p.δ - o.δ)
  diffK : ‖p.k - o.k‖ ≤ C^10 * ε
  diffV : ‖p.v - o.v‖ ≤ C^10 * ε
  curl_small : ‖curl p.k‖ ≤ Real.exp (-2)

/-- Given initial density field m, solve continuity with residual g instead. -/
def fill (m g : Qpkt) : Qpkt :=
  let d := det (Jac o.δ)
  m + d * ret o.v (Ring.inverse d * (g - cont o.v m))

structure Filled (m g f : Qpkt) : Prop where
  eqn : cont o.v f = g
  good : Good w (f - m)

/-- The graph, momentum, shift and velocity are analytic discs,
and scalar retarded transport also preserves discs along this arc. -/
structure Arc (o : 𝓡 → PacketPerturbation) : Prop where
  Y : Disc (fun x => (o x).Y)
  k : Disc (fun x => (o x).k)
  δ : Disc (fun x => (o x).δ)
  v : Disc (fun x => (o x).v)
  stable : Stable w (fun x => (o x).v)

end PacketPerturbation

/-! ## Along a fixed orbit -/

section ret

variable {w : Width} {v f g : V}

theorem valong_of_eq (a : along v f.1 = g.1) (b : along v f.2 = g.2) :
    valong v f = g := by
  apply Prod.ext
  · rw [valong_fst, a]
  · rw [valong_snd, b]

theorem Charted.retV (h : Charted v) (o : Onto w v) (hf : VGood w f) :
    VGood w (retV v f) ∧ valong v (retV v f) = f :=
  have a := h.ret_spec o hf.1
  have b := h.ret_spec o hf.2
  ⟨⟨a.1, b.1⟩, valong_of_eq a.2 b.2⟩

theorem Charted.costV (h : Charted v) (hf : VSilent f) :
    ‖f‖ ≤ ‖emissionTimescale‖ * ‖valong v f‖ := by
  change max ‖f.1‖ ‖f.2‖ ≤ ‖emissionTimescale‖ * max ‖along v f.1‖ ‖along v f.2‖
  rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
  exact max_le_max (h.bound hf.1) (h.bound hf.2)

theorem Stable.retV {v f : 𝓡 → V} (h : Stable w v)
    (c : ∀ z, ‖z‖ < 1 → Charted (v z))
    (o : ∀ z, ‖z‖ < 1 → Onto w (v z))
    (hf : ∀ z, ‖z‖ < 1 → VGood w (f z)) (d : Disc f) :
    Disc (fun z => retV (v z) (f z)) :=
  Disc.prodMk (h.ret c o (fun z hz => (hf z hz).1) (Disc.fst d))
    (h.ret c o (fun z hz => (hf z hz).2) (Disc.snd d))

end ret

namespace PacketPerturbation

variable {o : PacketPerturbation} {w : Width} {C : ℝ}

namespace Nice
variable (h : o.Nice w C)
include h

theorem one_le : 1 ≤ C := (show 1 ≤ Real.exp 2 by tfast).trans h.big

theorem close : NearId (Jac o.δ) := h.jac

theorem vm : VMacro w o.v := h.near.macro_vel h.Ym h.km

theorem norm_v : ‖o.v‖ ≤ C := h.near.norm_vel h.one_le h.size

theorem charted : Charted o.v := h.material.charted h.vm h.δm h.jac

variable {k : V}

theorem retLie (hk : VGood w k) :
    VGood w (o.retLie k) ∧ lie o.v (o.retLie k) = k := by
  have j := h.δm.jac.transpose
  have n := h.close.transpose
  have r := h.charted.retV h.onto ((j.inv_matrix n).mv_good hk)
  unfold PacketPerturbation.retLie
  exact ⟨j.mv_good r.1, by rw [h.material.lie_mv, r.2, mv_mi n.unit]⟩

end Nice

theorem Arc.retLie {o : 𝓡 → PacketPerturbation} (a : Arc w o)
    (n : ∀ z, ‖z‖ < 1 → (o z).Nice w C) {f : 𝓡 → V}
    (g : ∀ z, ‖z‖ < 1 → VGood w (f z)) (d : Disc f) :
    Disc (fun z => (o z).retLie (f z)) :=
  have j := Asymptotic.Disc.transp (Asymptotic.Disc.Jac a.δ)
  have nd := fun z hz => (n z hz).close.transpose
  Asymptotic.Disc.mv j (a.stable.retV (fun z hz => (n z hz).charted) (fun z hz => (n z hz).onto)
    (fun z hz => ((n z hz).δm.jac.transpose.inv_matrix (nd z hz)).mv_good (g z hz))
    (Asymptotic.Disc.mv (Asymptotic.Disc.mi j nd) d))

theorem Nice.fill (n : o.Nice w C) {m g}
    (h : Good w (g - cont o.v m)) :
    o.Filled w m g (o.fill m g) := by
  unfold PacketPerturbation.fill
  have j := n.δm.jac.det
  have f := (j.inverse n.close.det_near).mul_good h
  have r := n.charted.ret_spec n.onto f
  refine ⟨?_, ?_⟩
  · rw [cont_add, n.material.cont_det_mul, r.2,
      Ring.mul_inverse_cancel_left _ _ n.close.unit, add_sub_cancel]
  · rw [add_sub_cancel_left]
    exact j.mul_good r.1

theorem Arc.fill {o : 𝓡 → PacketPerturbation} {m g : 𝓡 → Qpkt} (a : Arc w o)
    (dm : Disc m) (dg : Disc g) (n : ∀ z, ‖z‖ < 1 → (o z).Nice w C)
    (h : ∀ z, ‖z‖ < 1 → Good w (g z - cont (o z).v (m z))) :
    Disc (fun z => (o z).fill (m z) (g z)) :=
  have j := Asymptotic.Disc.det_pair (Asymptotic.Disc.Jac a.δ)
  have i := Disc.inverse j fun z hz => (n z hz).close.det_near
  have f := Disc.mul i (Disc.sub dg (Asymptotic.Disc.cont a.v dm))
  have r := a.stable.ret (fun z hz => (n z hz).charted) (fun z hz => (n z hz).onto)
    (fun z hz => ((n z hz).δm.jac.det.inverse (n z hz).close.det_near).mul_good (h z hz))
    f
  Disc.add dm (Disc.mul j r)

theorem Nice.fill_same (h : o.Nice w C) {m g} (e : cont o.v m = g) :
    o.fill m g = m := by
  have z := h.charted.left (f := 0) .zero
  rw [map_zero] at z
  rw [PacketPerturbation.fill, e, sub_self, mul_zero, z, mul_zero, add_zero]

end PacketPerturbation

/-! ## Recovering shifts after a small perturbation -/

private theorem absorb {a b : ℝ} (ha : 0 ≤ a)
    (h : a ≤ ‖emissionTimescale‖ * max b (‖K‖ * a * Real.exp (-2))) (hb : 0 ≤ b) :
    a ≤ ‖emissionTimescale‖ * b := by cost_le [ha, hb, h]

/-- A priori bound at a velocity differing only very slightly from a
charted one. Here no coordinate map for the new velocity is assumed. -/
theorem Charted.cost_close {v u f : V} (hv : Charted v)
    (e : ‖v - u‖ ≤ Real.exp (-2)) (hf : VSilent f) :
    ‖f‖ ≤ ‖emissionTimescale‖ * ‖valong u f‖ := by
  refine absorb (norm_nonneg _) ((hv.costV hf).trans (mul_le_mul_of_nonneg_left ?_
    (norm_nonneg _))) (norm_nonneg _)
  rw [sub_eq_iff_eq_add'.mp (valong_delta v u f)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max le_rfl (norm_mv_le (vgradCost le_rfl) e))

private theorem jac_adjust {δ f : V} (h : NearId (Jac δ))
    (hf : ‖f‖ ≤ ‖emissionTimescale‖ * Real.exp (-2)) : NearId (Jac (δ + f)) := by
  rw [NearId, Jac_sub] at h ⊢
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt h ((vgradCost hf).trans_lt (by tfast)))

namespace PacketPerturbation

structure ShiftTest (o : PacketPerturbation) (w : Width) (C : ℝ) (u : V) : Prop extends o.Nice w C where
  macro_u : VMacro w u
  gap : VGood w (o.v - u)
  small : ‖o.v - u‖ ≤ Real.exp (-2)

structure Relocation (o : PacketPerturbation) (w : Width) (u δ : V) : Prop where
  material : Material u δ
  jac : NearId (Jac δ)
  macro_δ : VMacro w δ
  good : VGood w (δ - o.δ)

variable {o : PacketPerturbation} {C : ℝ} {w : Width} {u : V}

namespace ShiftTest

variable (h : o.ShiftTest w C u)
include h

theorem source : VGood w (mv (Jac o.δ) (o.v - u)) :=
  h.δm.jac.mv_good h.gap

theorem change : SweepChange w o.v u :=
  ⟨h.toNice.vm, h.macro_u, .inl ((norm_sub_rev u o.v).trans_le h.small)⟩

private theorem location {f} (hf : VGood w f)
    (eqn : valong u f = mv (Jac o.δ) (o.v - u)) :
    o.Relocation w u (o.δ + f) := by
  have cost : ‖f‖ ≤ ‖emissionTimescale‖ * ‖o.v - u‖ := by
    have t := h.toNice.charted.cost_close h.small hf.silent
    rw [eqn] at t
    refine t.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    spend2? [h.toNice.close.norm, le_refl ‖o.v - u‖]
    exact (one_mul _).le
  exact
    { material := (h.material.change ..).mpr eqn
      jac := jac_adjust h.jac (cost.trans (mul_le_mul_of_nonneg_left h.small (norm_nonneg _)))
      macro_δ := h.δm.add hf.rm
      good := by rw [add_sub_cancel_left]; exact hf }

theorem onto_new : Onto w u :=
  h.onto.transfer h.toNice.charted h.change

theorem charted_new : Charted u := by
  obtain ⟨a, ha, ea⟩ := h.onto_new _ h.source.1
  obtain ⟨b, hb, eb⟩ := h.onto_new _ h.source.2
  have l := h.location (f := (a, b)) ⟨ha, hb⟩ (valong_of_eq ea eb)
  exact l.material.charted h.macro_u l.macro_δ l.jac

theorem relocates : o.Relocation w u (o.relocate u) :=
  have r := h.charted_new.retV h.onto_new h.source
  h.location r.1 r.2

end ShiftTest

theorem Arc.relocate {o : 𝓡 → PacketPerturbation} {u : 𝓡 → V}
    (a : Arc w o) (d : Disc u)
    (h : ∀ z, ‖z‖ < 1 → (o z).ShiftTest w C (u z)) :
    Disc (fun z => (o z).relocate (u z)) ∧ Stable w u := by
  have s := a.stable.transfer (fun z hz => (h z hz).onto)
    (fun z hz => (h z hz).toNice.charted) a.v d (fun z hz => (h z hz).change)
  refine ⟨Disc.add a.δ (s.retV ?_ ?_ ?_
    (Asymptotic.Disc.mv (Asymptotic.Disc.Jac a.δ) (Disc.sub a.v d))), s⟩
  · exact fun z hz => (h z hz).charted_new
  · exact fun z hz => (h z hz).onto_new
  · exact fun z hz => (h z hz).source

end PacketPerturbation

/-!
## Nonlinear bump for a detuned lane

Change an orbit by a small change of graph and force. Linearization in
momentum is Lie transport, invertible at a nice closed orbit. On suppressing
this linear term, the remainder is controlled by the change in the
inputs plus terms quadratic in the changes and momentum increment; thus
the iteration map lands well inside a suitable box. The needed joint
analyticity in parameters comes from stability of transport along each
analytic arc of references.
-/

open Set Filter
open scoped Topology Pointwise

private theorem sub_curlAct (u v k : V) :
    curlAct (u - v) k = curlAct u k - curlAct v k := by
  rw [eq_sub_iff_add_eq, ← add_curlAct, sub_add_cancel]

private theorem curl_cost (u : V) : ‖curl u‖ ≤ ‖K‖ * ‖u‖ := by
  unfold curl
  spend2?
  cost_le

@[local spend_rule] private theorem curlAct_cost {a b : ℝ} {u v : V}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖curlAct u v‖ ≤ (‖K‖ * b) * a := by
  have h : ‖curl v‖ ≤ ‖K‖ * b :=
    (curl_cost _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  change ‖curl v • (-u.2, u.1)‖ ≤ _
  spend2? [h, hu]
  rw [max_self]

namespace PacketPerturbation

variable {w : Width} {o : PacketPerturbation} {Y : Qpkt} {G : V} {C ε : ℝ}

namespace Trial
variable (h : o.Trial w Y G C ε)
include h

theorem nonneg : 0 ≤ ε := (norm_nonneg _).trans h.diffY

-- Discharge the scalar bookkeeping common to the bump estimates.
local macro "bump_bounds " h:term:max : tactic =>
  `(tactic| cost_le [($h).big, ($h).nonneg, ($h).tiny])

theorem nearY : Near Y :=
  h.near.of_change (h.diffY.trans (by bump_bounds h))

theorem macroY : RMacro w Y := by
  rw [← sub_add_cancel Y o.Y]
  exact h.goodY.rm.add h.Ym

theorem remainder_eq (r : V) :
    o.remainder Y G r = G - o.res -
      grad (ham Y (o.k + r) - ham o.Y o.k - dot o.v r) -
      curlAct (vel Y (o.k + r) - o.v) r := by
  unfold remainder res resid lie
  rw [sub_curlAct, curlAct_add, h.closed.curlAct, h.closed.curlAct,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
  abel

variable {r : V}

theorem vel_good (g : VGood w r) : VGood w (vel Y (o.k + r) - o.v) :=
  (h.nearY.response h.near h.Ym h.km h.goodY g).2

theorem remainder_good (g : VGood w r) : VGood w (o.remainder Y G r) := by
  have s := (h.nearY.response h.near h.Ym h.km h.goodY g).1
  rw [h.remainder_eq]
  exact (h.goodG.sub (s.sub (h.toNice.vm.dot_good g)).grad).sub
    ((h.vel_good g).rm.curlAct_good g)

theorem cost_vel_base : ‖vel Y o.k - o.v‖ ≤ C^2 * ε := by
  refine (h.nearY.vel_graph h.near h.toNice.one_le h.size).trans ?_
  cost_le [h.diffY, h.big, h.nonneg]

theorem cost_vel (b : ‖r‖ ≤ C^6 * ε) :
    ‖vel Y (o.k + r) - o.v‖ ≤ C^6 * ε := by
  rw [vel_add, add_sub_right_comm]
  spend2? [h.cost_vel_base, b, h.nearY.norm_mat]
  bump_bounds h

theorem cost_ham (b : ‖r‖ ≤ C^6 * ε) :
    ‖ham Y (o.k + r) - ham o.Y o.k - dot o.v r‖ ≤ C^3 * ε := by
  rw [ham_add, add_sub_right_comm, add_sub_right_comm _ _ (dot o.v r),
    add_sub_right_comm _ _ (ham o.Y o.k), add_sub_assoc, ← sub_dot]
  have e : ‖ham Y o.k - ham o.Y o.k‖ ≤ C^3 * ε :=
    (h.nearY.ham_graph h.near h.toNice.one_le h.size).trans
      (by cost_le [h.diffY, h.big, h.nonneg])
  spend2? [e, h.cost_vel_base, b, h.nearY.norm_mat]
  bump_bounds h

theorem cost_remainder (b : ‖r‖ ≤ C^6 * ε) :
    ‖o.remainder Y G r‖ ≤ C^4 * ε := by
  rw [h.remainder_eq]
  spend2? [h.diffG, h.cost_ham b, h.cost_vel b, b]
  bump_bounds h

end Trial

theorem Arc.const (h : o.Nice w C) : Arc w (fun _ => o) :=
  ⟨Disc.const _, Disc.const _, Disc.const _, Disc.const _, h.charted.stable w⟩

theorem Arc.step {o : 𝓡 → PacketPerturbation} {Y : 𝓡 → Qpkt} {G r : 𝓡 → V} (a : Arc w o)
    (dY : Disc Y) (dG : Disc G) (dr : Disc r)
    (h : ∀ z, ‖z‖ < 1 → (o z).Trial w (Y z) (G z) C ε)
    (g : ∀ z, ‖z‖ < 1 → VGood w (r z)) :
    Disc (fun z => (o z).step (Y z) (G z) (r z)) := by
  refine a.retLie (C := C) (fun z hz => (h z hz).toNice)
    (fun z hz => (h z hz).remainder_good (g z hz)) ?_
  exact Disc.add
    (Disc.sub dG (Asymptotic.Disc.resid (fun z hz => (h z hz).nearY) dY (Disc.add a.k dr)))
    (Asymptotic.Disc.lie a.v dr)

namespace Trial

variable (h : o.Trial w Y G C ε)
include h

theorem step_solution {r} (g : VGood w r) :
    VGood w (o.step Y G r) ∧ lie o.v (o.step Y G r) = o.remainder Y G r :=
  h.toNice.retLie (h.remainder_good g)

private theorem converges :
    Tendsto (fun n => (o.step Y G)^[n] 0) atTop (𝓝 (o.solve Y G)) ∧
    VGood w (o.solve Y G) ∧ ‖o.solve Y G‖ ≤ C^6 * ε ∧
    o.step Y G (o.solve Y G) = o.solve Y G := by
  refine vfixed ?_ .zero (by rw [norm_zero]; cost_le [h.big, h.nonneg])
    (fun r g b => ?_)
  · exact fun _ dr m => (Arc.const h.toNice).step
      (.const _) (.const _) dr (fun _ _ => h) m
  have s := h.step_solution g
  refine ⟨s.1, ?_⟩
  have cost := h.toNice.charted.cost_lie s.1.silent
  rw [s.2] at cost
  rw [sub_zero]
  cost_le [cost, h.cost_remainder b, h.nonneg, h.big]

theorem good : VGood w (o.solve Y G) := h.converges.2.1

theorem cost : ‖o.solve Y G‖ ≤ C^6 * ε := h.converges.2.2.1

theorem momentum : resid Y (o.k + o.solve Y G) = G := by
  have e := (h.step_solution h.good).2
  rw [h.converges.2.2.2, remainder] at e
  exact sub_eq_zero.mp (add_eq_right.mp e.symm) |>.symm

theorem shift_test : o.ShiftTest w C (o.bump Y G).v where
  toNice := h.toNice
  macro_u := h.nearY.macro_vel h.macroY (h.km.add h.good.rm)
  gap := by
    rw [← neg_sub]
    exact (h.vel_good h.good).neg
  small := by
    rw [norm_sub_rev]
    exact (h.cost_vel h.cost).trans (by cost_le [h.nonneg, h.big, h.tiny])

theorem curl_small : ‖curl (o.k + o.solve Y G)‖ ≤ Real.exp (-2) := by
  have e (r : V) : curl (o.k + r) = curl r := by
    unfold curl
    rw [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_add, h.closed, add_sub_add_left_eq_sub]
  rw [e]
  refine (curl_cost _).trans ?_
  cost_le [h.cost, h.nonneg, h.big, h.tiny]

theorem bump : o.Bumped w G C ε (o.bump Y G) :=
  have s := h.shift_test
  have r : o.Relocation w (o.bump Y G).v (o.bump Y G).δ := by
    have e : (o.bump Y G).δ = o.relocate (o.bump Y G).v :=
      congrArg o.relocate (show vel Y (o.k + o.solve Y G) = _ from rfl)
    rw [e]
    exact s.relocates
  have dv : ‖(o.bump Y G).v - o.v‖ ≤ C^6 * ε := h.cost_vel h.cost
  have c : C^6 * ε ≤ C^10 * ε := by cost_le [h.nonneg, h.big]
  {
    big := h.big
    size := by
      show ‖o.k + o.solve Y G‖ ≤ _
      spend2? [h.size, h.cost]
      cost_le [h.nonneg, h.big, h.tiny]
    near := h.nearY
    Ym := h.macroY
    km := h.km.add h.good.rm
    δm := r.macro_δ
    material := r.material
    jac := r.jac
    onto := s.onto_new
    force := h.momentum
    goodK := by
      show VGood w (o.k + o.solve Y G - o.k)
      rw [add_sub_cancel_left]
      exact h.good
    goodV := h.vel_good h.good
    goodδ := r.good
    diffK := by
      show ‖o.k + o.solve Y G - o.k‖ ≤ _
      rw [add_sub_cancel_left]
      exact h.cost.trans c
    diffV := dv.trans c
    curl_small := h.curl_small }

end Trial

namespace Arc
variable {o : 𝓡 → PacketPerturbation} {Y : 𝓡 → Qpkt} {G : 𝓡 → V}

theorem solve (a : Arc w o) (dY : Disc Y) (dG : Disc G)
    (h : ∀ z, ‖z‖ < 1 → (o z).Trial w (Y z) (G z) C ε) :
    Disc (fun z => (o z).solve (Y z) (G z)) := by
  exact disc_iter (fun z hz => (h z hz).converges.1) (VGood w) .zero fun _ d g =>
    ⟨a.step dY dG d h g, fun z hz => ((h z hz).step_solution (g z hz)).1⟩

theorem bump (a : Arc w o) (dY : Disc Y) (dG : Disc G)
    (h : ∀ z, ‖z‖ < 1 → (o z).Trial w (Y z) (G z) C ε) :
    Arc w (fun z => (o z).bump (Y z) (G z)) :=
  have dk := Disc.add a.k (a.solve dY dG h)
  have dv := disc_vel (fun z hz => (h z hz).nearY) dY dk
  have rel := a.relocate dv (C := C) (fun z hz => (h z hz).shift_test)
  ⟨dY, dk, rel.1, dv, rel.2⟩

end Arc

end PacketPerturbation
end HarmonicTransfer.HamiltonJacobi

end

end OAI.MathematicalPhysics.NavierStokes
