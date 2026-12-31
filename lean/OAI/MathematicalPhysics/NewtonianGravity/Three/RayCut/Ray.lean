module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.NC.PairsNC

/-!
# Cut chart for the terminal

Small lemmas for using the wave readings in T. See also `epochCrossing`, `EpochOK`
and `CrossingAPI.read` for the actual apocenter.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.RayCut

open Two NC
open scoped FastCore Topology

variable {D : Dim} (I : D.Idx) (C : HyperChart D.d)

/-- Inverse coordinate change: wave readings given the epoch crossing arguments. -/
def read (z : D.Args) : D.Inputs × Pt D :=
  (z.1, D.yaw (C.yaw (z.loc I)) z.2.1, C.label (z.loc I))

variable {I C} {x : D.Inputs × Pt D} {z : D.Args}

lemma source (hx : x ∈ dom I C) : loc I C x ∈ C.source :=
  C.to_source hx.2.1

lemma label (hx : x ∈ dom I C) : C.label (loc I C x) = x.2.2 :=
  C.right hx.2.1

lemma epochOK (hx : x ∈ dom I C) : EpochOK I C.cut (args I C x) :=
  epochOK_of_mem hx.2.2

lemma loc_args : (args I C x).loc I = loc I C x :=
  Prod.ext (Dim.Inputs.α_yaw ..) rfl

lemma mem_zero (h : CrossingAPI) (hg : x.1.Good I x.2.1)
    (hx : target I x ∈ C.target) (he : x.1.1 = 0) : x ∈ dom I C := by
  refine ⟨hg, hx, h.mem (hg.yaw _) (C.at_cut ?_) he⟩
  rw [loc_args]; exact C.to_source hx

private lemma target_read :
    target I (read I C z) = ((z.loc I).1, C.label (z.loc I)) :=
  Prod.ext (Dim.Inputs.α_yaw ..) rfl

lemma args_read (hz : z.loc I ∈ C.source) : args I C (read I C z) = z := by
  have e : loc I C (read I C z) = z.loc I := by rw [loc, target_read, C.left hz]
  rw [args, e]
  exact Prod.ext rfl (Prod.ext (D.yaw_neg_yaw ..) ((pairsPC _).symm_apply_apply _))

lemma mem_read (hz : z ∈ (epochCrossing I C.cut).dom)
    (hs : z.loc I ∈ C.source) : read I C z ∈ dom I C := by
  refine ⟨(epochOK_of_mem hz).good.yaw _, ?_, ?_⟩
  · rw [target_read]; exact C.to_target hs
  · rw [args_read hs]; exact hz

lemma read_args (hx : x ∈ dom I C) : read I C (args I C x) = x := by
  rw [read, loc_args, label hx]
  exact Prod.ext rfl (Prod.ext (D.yaw_yaw_neg ..) rfl)

lemma ncAt_read (hg : z.1.Good I z.2.1) (hs : z.loc I ∈ C.source) :
    NCAt (read I C) z := by
  have h := NCAt.id (x := z)
  have hl := nc_loc (a := z) hg
  have hy := (D.ncAt_yaw _).fun_comp ((C.nc_yaw hs).fun_comp (x := z) hl)
  exact (h.fst.pair ((hy.clm_apply h.snd.fst).pair ((C.nc_label hs).fun_comp (x := z) hl)) :)

lemma ncAt_target (hg : x.1.Good I x.2.1) : NCAt (target I) x := by
  have h := NCAt.id (x := x)
  have hα := NCAt.fun_comp (x := x) hg.ncAt_α (h.fst.pair h.snd.fst)
  exact hα.pair h.snd.snd

lemma ncAt_loc (hx : x ∈ dom I C) : NCAt (loc I C) x := by
  have ht := ncAt_target hx.1
  exact ht.fst.pair ((C.nc_coord hx.2.1).fun_comp ht)

lemma ncAt_args (hx : x ∈ dom I C) : NCAt (args I C) x := by
  have h := NCAt.id (x := x)
  have hl := ncAt_loc hx
  have hp := (NCConst.pairsPC_symm _).ncAt.fun_comp hl.snd
  have hy := (D.ncAt_yaw _).fun_comp ((C.nc_yaw (source hx)).fun_comp hl).neg
  exact (h.fst.pair ((hy.clm_apply h.snd.fst).pair hp) :)

lemma ncAt_point (hx : x ∈ dom I C) : NCAt (point I C) x :=
  (epochOK hx).nc.fun_comp (ncAt_args hx)

lemma analyticAt_state (h : CrossingAPI) (hp : Slot.Phys x.1) (hx : x ∈ dom I C) :
    AnalyticAt ℝ (state I C) x := by
  have hc := (h.epoch I C.cut).analytic (a := args I C x) hp hx.2.2
  exact hc.comp (ncAt_args hx).1

lemma isOpen_dom (I : D.Idx) (C : HyperChart D.d) : IsOpen (dom I C) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  let h := continuousAt_fst.prodMk continuousAt_snd.fst (x := x)
  filter_upwards [h.eventually hx.1.eventually,
    (ncAt_target hx.1).continuousAt.eventually (C.open_target.mem_nhds hx.2.1),
    (ncAt_args hx).continuousAt.eventually (isOpen_interior.mem_nhds hx.2.2)]
    with _ h1 h2 h3 using ⟨h1, h2, h3⟩

def act (g : D.Symmetry) (x : D.Inputs × Pt D) : D.Inputs × Pt D :=
  (g.inputs x.1, g.base x.2.1, x.2.2)

lemma target_act (g : D.Symmetry) (hg : x.1.Good I x.2.1) :
    target I (act g x) = target I x :=
  Prod.ext (Prod.ext (hg.j_symmetry g) rfl) rfl

lemma read_vargs (g : D.Symmetry) (hg : z.1.Good I z.2.1) :
    read I C (g.vargs z) = act g (read I C z) := by
  rw [read, loc_symmetry hg]
  exact Prod.ext rfl (Prod.ext (g.base_yaw ..).symm rfl)

lemma args_act (g : D.Symmetry) (hg : x.1.Good I x.2.1) :
    args I C (act g x) = g.vargs (args I C x) := by
  have e : loc I C (act g x) = loc I C x := by rw [loc, target_act g hg]; rfl
  rw [args, e]
  exact Prod.ext rfl (Prod.ext (g.base_yaw ..).symm rfl)

lemma state_act (h : CrossingAPI) (g : D.Symmetry) (hg : g.Diag)
    (hp : Slot.Phys x.1) (hx : x ∈ dom I C) (hy : act g x ∈ dom I C) :
    state I C (act g x) = g.state (state I C x) := by
  have hr := hy.2.2
  unfold state
  rw [args_act g hx.1] at hr ⊢
  exact (h.epoch I C.cut).equivariant g hg hp hx.2.2 hr

lemma deck_act : act D.deck x = (x.1, D.deckBase x.2.1, x.2.2) := by
  rw [act, D.deck_inputs, D.deck_base]; rfl

private lemma crossing_inj (c : Crossing D) (hc : c.Valid I) {u v}
    (hp : Slot.Phys u.1) (hu : u ∈ c.dom) (hv : v ∈ c.dom)
    (he : u.1 = v.1) (heq : c.emb u = c.emb v) :
    v = u ∨ v = D.deck.vargs u := by
  rcases u with ⟨α, u⟩
  rcases v with ⟨β, v⟩
  change α = β at he; subst β
  rcases hc.inj hp hu hv heq with rfl | rfl
  · exact .inl rfl
  · right
    rw [Dim.Symmetry.vargs, D.deck_inputs, D.deck_vbox]; rfl

lemma state_inj (h : CrossingAPI) {y : D.Inputs × Pt D}
    (hp : Slot.Phys x.1) (hx : x ∈ dom I C) (hy : y ∈ dom I C)
    (he : x.1 = y.1) (heq : state I C x = state I C y) :
    y = x ∨ y = (x.1, D.deckBase x.2.1, x.2.2) := by
  rw [← deck_act, ← read_args hy, ← read_args hx]
  rcases crossing_inj _ (h.epoch I C.cut) hp hx.2.2 hy.2.2 he heq with e | e
  · left; rw [e]
  · right; rw [e, read_vargs D.deck (epochOK hx).good]

def written (I : D.Idx) (C : HyperChart D.d) (t : ℝ)
    (y : D.Inputs × Pt D) : D.State :=
  I.write .B (y.1.w.mass I) t (point I C y)

/-- For NC prediction: scaled physical state on the ray-cut domain,
extending to zero field parameters. -/
def scaled (I : D.Idx) (C : HyperChart D.d) (y : D.Inputs × Pt D) : D.State :=
  y.1.lam • written I C 0 y + (written I C 1 y - written I C 0 y)

lemma ncAt_scaled {y} (hy : y ∈ dom I C) : NCAt (scaled I C) y := by
  have h := NCAt.id (x := y)
  have hm := (hy.1.pos.ncAt_mass I).fun_comp (x := y) h.fst.snd.fst
  have hpos := hy.1.pos.mass_pos I
  have q := ncAt_point hy
  have h0 := (I.ncAt_write_zero .B hpos D.d).fun_comp (x := y) hm
  have h1 := (I.ncAt_write .B hpos D.d one_ne_zero).fun_comp (x := y) (hm.pair .one)
  have hp0 : NCAt (written I C 0) y := (h0.clm_apply q :)
  have hp1 : NCAt (written I C 1) y := (h1.clm_apply q :)
  exact (h.fst.fst.fst.smul hp0).add (hp1.sub hp0)

lemma scaled_eq (hl : x.1.lam ≠ 0) : scaled I C x = x.1.lam • state I C x := by
  have e : state I C x = written I C 0 x +
      x.1.lam⁻¹ • (written I C 1 x - written I C 0 x) := I.write_decompose ..
  rw [e, smul_add, smul_inv_smul₀ hl]
  rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three.RayCut
