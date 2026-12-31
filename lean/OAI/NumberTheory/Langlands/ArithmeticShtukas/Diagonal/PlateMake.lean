module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Carousel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Plate

/-!
# Making plates from vertical slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve Border TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
    {L : T.Lock} {J J' : Type} [Finite J] [Finite J'] {X : B.R.N}
local notation "P" => L.prod J
local notation "Q" => L.prod J'
local notation "R" => T.prod J
local notation "ιₚ" => WireSys.Sub.incl (L.prodSub J)

namespace Carousel

variable {A : T.Atlas} (c : Carousel A L J J')
    {a b d t : ℝ} {u w : NNReal}

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Valid] [LevelSourceAPI] [HaveDiagLength]

variable {s : Bite T.K} (hs : s.Stable L.H)

def plate (s : Bite T.K) (D : ℝ) : Plate (P).op where
  r := {
    L := (A.tapeWire (s.width D)).op
    T b := (A.tapeWire (s.width b)).op
    read b := (probe A (s.width b) (s.width D)).op }
  film b _ p := (P).toOp _ (c.slot s (s.width D) b p)
  den b := (P).toOp _ (c.kernel s (s.width D) b)

omit [HaveDiagLength] in
theorem grade [A.Unit] (s : Bite T.K) {D : ℝ} (hD : 0 ≤ D)
    {σ : SpoolData B.R.N.op} (wt : ∀ X, σ.mass X = len B.R.N X.unop) :
    (c.plate s D).r.Grade σ D s.mass where
  size b := (wt _).trans ((length A _).trans (s.layer_mass _))
  total := (wt _).trans ((length A _).trans (s.coe_width hD))
  parts {a b} ha hab hb := by
    refine ⟨(probe A _ _).op,probe_seq A (s.width_mono hab) (s.width_mono hb),?_⟩
    have e : (s.width a : ℝ) + s.width (b-a) = s.width b := by
      rw [s.coe_width ha,s.coe_width (ha.trans hab),s.coe_width (sub_nonneg.mpr hab),
        ← add_mul,add_sub_cancel]
    obtain ⟨q,i,j,h⟩ := probe_parts A e
    exact ⟨_,q.op,(wt _).trans ((length A _).trans (s.coe_width (sub_nonneg.mpr hab))),
      i.op,j.op,h⟩

include hs
variable {D : ℝ}

theorem projected (hb : b ≤ D) (p : (P).pred X) :
    (c.plate s D).projected c.res.op b ((P).toOp _ p) =
      (Q).toOp _ (c.res.sp (c.slot s (s.width b) b p)) :=
  c.probeX hs le_rfl (s.width_mono hb) p

theorem flag (ha : a ≤ b) (hb : b ≤ D) (X : B.R.N) :
    (c.plate s D).flag c.res.op b a X.op =
      (Q).toOp _ (c.res.sp (c.slot s (s.width b) a (⊥ : (P).pred X))) :=
  c.probeX hs (s.width_mono ha) (s.width_mono hb) _

theorem clear (hb : b ≤ D) (p : (Q).pred X) :
    (c.plate s D).projected c.res.op b (c.inc.op ((Q).toOp _ p)) =
      (Q).op.ten.cyl _ ((Q).toOp _ p) := by
  rw [c.inc.op_apply,c.projected hs hb]
  suffices c.res.sp (c.slot s (s.width b) b (c.inc p)) = (Q).ten.cyl _ p by rw [this]; rfl
  apply c.wide.injective
  rw [c.res_slot hs le_rfl,c.wide.app_cyl]
  have hf : (s.layer b).mass ≤ s.width b := le_rfl
  exact (c.diag.clear hf (c.wide_const p)).trans
    (by rw [(c.dReady le_rfl).den_bot rfl,sup_bot_eq])

theorem cyl (hb : b ≤ D) (p : (P).pred X) (Y : B.R.N) :
    (Q).op.map (tAssoc Y.op X.op ((c.plate s D).r.T b)).hom
      ((c.plate s D).projected c.res.op b ((P).op.ten.lcyl Y.op ((P).toOp _ p))) =
    (Q).op.ten.lcyl Y.op ((c.plate s D).projected c.res.op b ((P).toOp _ p)) := by
  rw [← (P).toOp_lcyl,c.projected hs hb]
  erw [c.projected hs hb ((P).ten.lcyl Y p)]
  suffices
      (Q).pre (tAssoc Y X (A.tapeWire (s.width b))).inv
          (c.res.sp (c.slot s (s.width b) b ((P).ten.lcyl Y p))) =
        (Q).ten.lcyl Y (c.res.sp (c.slot s (s.width b) b p)) from
    this.trans ((Q).toOp_lcyl _ _)
  rw [← (Q).map_hom]
  apply c.wide.injective
  rw [c.wide.app_map,c.wide.app_lcyl,c.res_slot hs le_rfl,c.res_slot hs le_rfl,(ιₚ).app_lcyl]
  exact (c.dReady le_rfl).wCut_lcyl _ _

theorem facts :
    (c.plate s D).Facts c.res.op c.inc.op D where
  within hb _ p := c.within hs (s.width_mono hb.2) p
  mono _ hab hb _ p := c.anti hs hab (s.width_mono hb) p
  top hb X := (c.bot hs (s.width_mono hb.2) X.unop).trans ((P).toOp_lcyl _ _)
  size {b} hb := by
    let w := s.width D
    change rk ((P).toOp _ (c.kernel s w b)) = (P).op.mass (A.tapeWire (s.width b)).op
    have hw : s.width b ≤ w := s.width_mono hb.2
    rw [(P).rk_toOp, (P).mass_op, ← (ιₚ).rk_app,c.incl_kernel hs]
    change (R).mass _ - _ = (R).mass _
    rw [(c.vReady hw).mass,(c.vReady (le_refl (s.width b))).mass,(c.vReady hw).rk_kernel,
      ← mul_sub,sub_sub_cancel]
    rfl
  read hb := c.probeKernel hs (s.width_mono hb.2)
  cyl hb Y _ p := c.cyl hs hb.2 p Y.unop
  clear hb _ p := c.clear hs hb.2 p

theorem gap_le (hab : a ≤ b) (hb : b ≤ D) (p : (P).pred X) :
    (c.plate s D).gap a b ((P).toOp _ p) ≤ dist
      ((A.vertical c.y).gCut (s.width D) (s.layer a) (s.layer b) (ιₚ p))
      ((A.vertical c.y).capsule (s.width D) (s.layer a) (s.layer b) (ιₚ p)) := by
  let w := s.width D
  change gap ((P).toOp _ (c.slot s w b p))
    ((P).toOp _ ((P).ten.cyl _ p ⊓ c.slot s w a ⊥)) ≤ _
  rw [(P).gap_toOp, ← (ιₚ).gap_app,(ιₚ).app_inf,(ιₚ).app_cyl,c.incl_slot hs (s.width_mono hb),
    c.bot hs (s.width_mono (hab.trans hb)),(ιₚ).app_lcyl,c.incl_kernel hs,dist_comm]
  exact le_trans ((gap_mono_left le_sup_left _).trans (gap_anti_right inf_le_left _))
    (gap_le_rdist ..)

omit hs

variable {I : Type} {U : UFrame I} {S : I → Bite T.K}

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [HaveDiagLength] in
theorem near (H : Focus L.H U S) (y : J) (p : (P).pred X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ z ∈ (S i).cell, dist (T.actAt y z (ιₚ p)) (ιₚ p) ≤ ε := by
  have h := (T.continuous_actAt y (ιₚ p)).tendsto 1
  rw [T.actAt_one] at h
  filter_upwards [H.near (h (Metric.ball_mem_nhds _ hε))] with i hi z hz
  obtain ⟨u,hu,k,hk,rfl⟩ := hi z hz
  rw [T.actAt_mul]
  let f := T.actAt y (1,k)
  have e : f (ιₚ p) = ιₚ p := by
    rw [show f = _ from T.actAt_eq ..]
    exact fixedHere _ _ hk
  exact (show dist (f (T.actAt y u (ιₚ p))) (f (ιₚ p)) ≤ ε by rw [f.dist_app]; exact le_of_lt hu)
    |>.trans' (by rw [e])

theorem thin [A.Unit] (H : Focus L.H U S) (p : (P).pred X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ D → b-a ≤ δ →
      ∀ᶠ i in U.f,
        (c.plate (S i) D).gap a b ((P).toOp _ p) / (S i).mass ≤ ε * (b-a) := by
  obtain ⟨δ,hδ,thin⟩ := c.vertical.thin (ιₚ p) _ (half_pos hε)
  refine ⟨δ,hδ,fun {a b} ha hab hb h => ?_⟩
  filter_upwards [near H c.y p (half_pos hε)] with i hi
  let s := S i
  have hg : ∀ z, (s.layer b - s.layer a) z ≤ δ := fun z => by
    rw [s.layer_sub ha hab]
    exact (s.ceiling (sub_nonneg.mpr hab) z).trans h
  rw [div_le_iff₀ s.mass_pos]
  refine le_trans ((c.gap_le (H.stable i) hab hb p).trans
    (thin (s.layer_mono hab) (s.width_mono hb) hg _ (ε/2) ?_)) ?_
  · intro z hz
    rw [s.layer_sub ha hab] at hz
    exact hi z (by_contra fun h => hz (s.outside h _))
  · rw [A.mult,s.layer_sub ha hab,s.layer_mass,max_eq_right (sub_nonneg.mpr hab),
      add_halves,one_mul,mul_comm _ ε,mul_assoc]

end Carousel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
