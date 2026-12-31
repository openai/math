module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.OrchardAssets
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Orchard listener as a chart observer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Global Via Measured Sites Filter Topology

variable {k : Type} [Field k] [Points k] {X : Desk k} [X.Geared]
  [Points.HeightAPI k]

namespace Orchard

variable [RatPSD.StepAction] {A : X.B.State} {O : X.Orchard A}

namespace Hall
variable (H : O.Hall)

def listen : X.P →L[ℂ] H.K := H.hear.comp O.up

lemma quiet (x) : ‖listen H x‖ ≤ ‖x‖ := (H.contract _).trans_eq (O.up_norm _)

/-- Grade witness to lower bounds on what the listener hears. -/
lemma lower {ι : Type} (s : Finset ι) (x : ι → X.P) (c : ℝ)
    (hb : ∀ g (r : O.grove.Reach O.root g), c ≤ ∑ i ∈ s, ‖down H r (x i)‖ ^ 2) :
    c ≤ ∑ i ∈ s, ‖listen H (x i)‖ ^ 2 := by
  simpa only [one_mul] using! H.reflect s (fun i => O.up (x i)) (fun _ => 1) c
    (fun g r => by simpa only [one_mul] using! hb g r)

abbrev glyph := fun p => H.hear ((O.q O.root).of p)

lemma raw {V : X.board.Open} (h : V.Raw) {read : V.dec.O →ₗ[ℂ] H.K}
    (hr : Reads (V.into ≫ X.stage A) H.act (glyph H) read) (x : V.D) :
    read (V.raw x) = listen H x := by
  obtain ⟨a,ha⟩ := h.exists_symbol x
  rw [h.sends _ _ ha]
  apply tendsto_nhds_unique (hr.symbol a)
  refine (((listen H).continuous.tendsto _).comp ha.lim).congr fun n => ?_
  change H.hear (O.up (X.q.of (Phi.map V.into (a n)))) = _
  rw [O.lift_up _,Phi.map_comp]

lemma limit {V : X.board.Open} (h : V.Raw) {read : V.dec.O →ₗ[ℂ] H.K}
    (hr : Reads (V.into ≫ X.stage A) H.act (glyph H) read)
    (x : V.D) {c} (hc : ‖c‖ ≤ 1) :
    ‖read (V.dec.act c (V.raw x))‖ ≤ ‖(x : X.P)‖ := by
  rw [hr.coeff, raw H h hr]
  let t := ContinuousMap.compStarAlgHom' ℂ ℂ (spaceMap (V.into ≫ X.stage A).op)
  have h1 : ‖H.act (t c)‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le (H.act.comp t) c).trans hc
  exact ((H.act (t c)).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (quiet H _))

def scan : X.d.O →ₗ[ℂ] H.K := H.read.comp (X.put_ok A).omap

omit [RatPSD.StepAction] in
lemma full {x} (h : X.board.Full x) : IsUnit ((X.see A).inc (X.put A x)) := by
  have he := (X.put_roll A).extn
  exact ((X.see A).unit_inc _).mpr (he ((X.probe.unit_inc _).mp h))

def scanL (x) (h : X.board.Full x) : (Patch X.d x).O →ₗ[ℂ] H.K :=
  (H.readL _ (full h)).comp ((X.put_ok A).away x).omap

variable [HaveOmega k]

lemma scans : Reads (X.inc ≫ X.stage A) H.act (glyph H) (scan H) := by
  erw [(X.put_roll A).extn.comm]
  exact H.reads.comp (X.put_ok A)

set_option backward.isDefEq.respectTransparency.types false in
lemma scansL (x) (h : X.board.Full x) :
    Reads ((X.board.patch x h).into ≫ X.stage A) H.act (glyph H) (scanL H x h) := by
  obtain ⟨f,hf⟩ := (principal_toAway _ (X.put A x)).exists_lift (X.see A).inc (full h)
  have : (X.board.patch x h).into ≫ X.stage A = awayMap (X.put A) x ≫ f := by
    rw [← cancel_epi (toAway X.R x)]
    simp only [Board.patch, IsPrincipal.comp_lift_assoc, toAway_awayMap_assoc,hf]
    exact (X.put_roll A).extn.comm
  rw [this]
  exact (H.readsL _ _ f hf).comp ((X.put_ok A).away x)

end Hall

variable [X.Working]

def pass := Steps.map (loc (X.inc ≫ X.stage A))

def play (O : X.Orchard A) (g : O.H) :
    Step X.R →⋆ₐ[ℂ] (O.q g).H →L[ℂ] (O.q g).H :=
  (O.lcq g).action.comp pass

lemma Lift.act {g L} (hL : O.Lift g L) (c x) :
    L (X.room.act c x) = O.play g c (L x) :=
  (show X.q.IsLCQ from X.raw.lcq).action_map (X.stage A) (O.lcq g) hL _ _

variable [HaveOmega k]

open Hall

@[implicit_reducible] def listener (H : O.Hall) : X.room.Observer where
  M := H.K
  μ := listen H
  read := scan H
  readL := scanL H
  act := H.act.comp ((Steps _).subtype.comp pass)
  contract := quiet H
  read_act c x := (scans H).coeff c.val x
  μ_act c x := by
    rw [listen, ContinuousLinearMap.comp_apply, O.lift_up.act]
    exact H.hear_act _ _ _
  res x h y := by
    erw [scanL, LinearMap.comp_apply, ← Deco.Hom.ores_omap]
    exact H.res _ _ _
  raw := Hall.raw H X.raw.base (scans H)
  rawL x h := Hall.raw H (X.raw.patch x h) (scansL H x h)
  bound x h y _ hc := limit H (X.raw.patch x h) (scansL H x h) y hc
  small := (scans H).small

lemma fresh (H : O.Hall) : Room.Fresh X.move (listener H) := by
  intro x hx
  refine le_antisymm (quiet H x) ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  have h (g) (r : O.grove.Reach _ g) : ‖x‖ = ‖down H r x‖ := by
    obtain ⟨p,hp⟩ := (lift_down H r).fresh
    exact (hp x).symm.trans (congrArg (fun y => ‖down H r y‖) (hx p))
  simpa using! lower H Finset.univ (fun _ : Unit => x) (‖x‖^2)
    (fun g r => by simp only [← h g r]; simp)

lemma Lift.fresh_col {g L} (hL : O.Lift g L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {u : X.B.Rows → Via.Gauge ι (Step X.R)} {x : Col ι X.P}
    (hx : ∀ p, twist X.move u p x = x) :
    ‖x‖ = ‖cols L.toLinearMap x‖ := by
  obtain ⟨p,hp⟩ := hL.fresh
  let y := cols (X.move p).travel.toLinearMap x
  have eq : mv₂ (alg X.room.act) (u p).val y = x := hx p
  have m : cols L.toLinearMap x = mv₂ (alg (O.play g)) (u p).val (cols L.toLinearMap y) :=
    eq ▸ cols_mv₂ _ _ _ id hL.act (u p).val y
  rw [m,norm_mv₂, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (hp (x i)).symm

lemma freshTwist (H : O.Hall) : X.FreshTwist (listener H) := by
  intro ι _ _ u x hx
  refine le_antisymm (cols_bound _ (quiet H) _) ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
  exact lower H Finset.univ (fun i => x i) _ fun g r => by
    rw [(lift_down H r).fresh_col hx, PiLp.norm_sq_eq_of_L2]
    exact le_rfl
end Orchard
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk
