module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Simplex
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.RetroTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Strip
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory

import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

/-!
# Configuration and comparison test for cone cost

We package all parameters and hypotheses of the estimate.
Write Y for the charged cone test and X for the cheaper test
on an enlarged vertical slot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones.CostProof

open Sheet

structure Case (W : Coh) [W.Coords] (Ps : GoodSet) [W.RRegular Ps]
    (E : Curve) (ι : Type) where
  y : Finset ℕ
  c : ℝ
  K : ℝ
  q : PacketRF W Ps E
  G : HMat ℕ → W.C.RF
  I : Finset ℕ
  z : Finset ℕ
  j : ℕ → ℕ
  B : Box
  A : HMat ℕ
  A' : HMat ℕ
  C : HMat ℕ
  L : ℝ
  T : ℝ
  N : ℕ
  M : W.C.Ob
  s : Finset ι
  τ : ι → ℕ → E.dyadic
  U : ι → W.G.Cut
  F : ℝ
  good : ∀ p ∈ Ps, E.Good p
  full : q.Full y c K
  retro : q.Retrofit y K G
  p : CostParams y I z j B A A' C L T N
  neutral : W.Neutral M
  cuts : ∀ a ∈ s, W.Reg M (U a)
  nn : 0 ≤ F
  fee : ∀ t ∈ Set.Icc 0 T, W.Fee (W.horiz E C * M)
    ((q.loom E .E A C).horizontalTest z (W.η.ob M) s τ U t) (F * W.r (W.horiz E C * M))

namespace Case

variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {ι : Type}
  (k : Case W Ps E ι)

abbrev w := k.B.mass
abbrev V := (k.G k.A).S k.B k.w
abbrev V' := (k.G k.A').S k.B k.w
abbrev Z := W.horiz E k.C
abbrev H := k.Z * k.M
abbrev Vg := k.q.gS k.A k.B k.w
abbrev Vg' := k.q.gS k.A' k.B k.w
abbrev Zg := W.η.ob k.Z
abbrev Mg := W.η.ob k.M
abbrev Hg := k.Zg * k.Mg

abbrev loom : Loom W E.dyadic := k.q.loom E .E k.A k.C
abbrev pair (τ : ℕ → E.dyadic) := Pairing.offset k.I k.j τ
abbrev shape := Shape.diag k.y k.z k.A k.C
abbrev net := k.loom.net k.B k.w
abbrev ambient := W.η.ob (k.loom.obj k.B k.w)
abbrev cone (τ : ℕ → E.dyadic) (t : ℝ) :=
  k.net.cone k.B (k.pair τ) (.const k.I t k.L)

abbrev Ages := Set.Icc 0 k.B.h
abbrev box (u : ℝ) := k.B.band.box u
abbrev pre (u : ℝ) :=
  (W.η.arr ((k.q.rf k.A').res k.B (k.box u) k.w)).ker

/-- Horizontal simplex test with spectator. -/
abbrev test := k.Zg.horizontalTest (W.hdy E .E k.C) k.z k.Mg k.s k.τ k.U

/-- Comparison test on V' × H. -/
def X (t : ℝ) :=
  meets (k.Vg' * k.Hg).full fun u : k.Ages =>
    k.Vg'.cross k.Hg (k.pre u) (k.test (t - k.L * u))

/-- Target test on V × H. -/
def Y (t : ℝ) :=
  fmeet (k.ambient * k.Mg).full k.s fun a =>
    k.ambient.cross k.Mg (k.cone (k.τ a) t) (k.U a)

theorem etaV : W.η.ob k.V = k.Vg := k.retro.eta k.p.dp _ _
theorem etaV' : W.η.ob k.V' = k.Vg' := k.retro.eta k.p.enlarged _ _
theorem etaH : W.η.ob k.H = k.Hg := W.η.ob_mulT _ _
theorem ambient_eq : k.ambient = k.Vg * k.Zg := W.η.ob_mulT _ _

theorem box_le {u} (hu : u ∈ k.Ages) : k.box u ≤ k.B :=
  Box.band_box_le hu.2

theorem etaX : W.η.ob (k.V' * k.H) = k.Vg' * k.Hg := by
  rw [W.η.ob_mulT, k.etaV', k.etaH]

theorem etaY : W.η.ob (k.V * k.H) = k.ambient * k.Mg := by
  rw [W.η.ob_mulT, k.etaV, k.etaH, k.ambient_eq, mul_assoc]

theorem ub {a} (ha : a ∈ k.s) : k.U a ≤ k.Mg.full := (k.cuts a ha).le

theorem bundleV : W.Bundle k.V := (k.retro.rf k.p.dp).bundle_S ..
theorem bundleV' : W.Bundle k.V' := (k.retro.rf k.p.enlarged).bundle_S ..

theorem neutralH [Coh.HorizontalAPI] : W.Neutral k.H :=
  (W.neutral_horiz E k.p.horiz.toPD).mul k.neutral

theorem L_nn : 0 ≤ k.L := (Real.exp_pos _).le.trans k.p.slope

theorem pre_bound (u) : k.pre u ≤ k.Vg'.full := by
  have h := W.η.arr_on ((k.retro.rf k.p.enlarged).valid.res k.B (k.box u) k.w)
  rw [pre, Vg', ← k.retro.res k.p.enlarged, ← k.retro.eta k.p.enlarged, ← h.src]
  exact Arr.ker_le_full _

theorem pre_anti : Antitone fun u : k.Ages => k.pre u := by
  intro u v h
  have le : k.box u ≤ k.box v := Box.box_le_box le_rfl h
  have rf := k.retro.rf k.p.enlarged
  dsimp only [pre]
  rw [← k.retro.res k.p.enlarged, ← k.retro.res k.p.enlarged,
    ← rf.res_comp (k.box_le v.property) le, W.η.arr_compT]
  · exact Arr.ker_le_ker_comp _ _
  · rw [(rf.valid.res ..).tgt, (rf.valid.res ..).src]

theorem test_bound (t) : k.test t ≤ k.Hg.full := Ob.horizontalTest_bound ..

theorem X_bound (t) : k.X t ≤ (k.Vg' * k.Hg).full := meets_le_self ..

theorem test_anti : Antitone k.test := Ob.horizontalTest_antitone ..

theorem X_anti : Antitone k.X :=
  fun _ _ le => meets_mono le_rfl fun _ =>
    Ob.cross_mono _ _ le_rfl (k.test_anti (sub_le_sub_right le _))

section
variable [Coh.HJetAPI]

theorem test_nonpos {t} (ht : t ≤ 0) : k.test t = k.Hg.full := by
  obtain ⟨i,hi⟩ := k.p.nonempty
  exact Ob.horizontalTest_nonpos _ ht ⟨_,k.p.bij.mapsTo hi⟩
    (fun _ hj => ((W.fam_hdy E k.p.horiz (Finset.Subset.refl _) k.p.axes).fan hj).zero)
    (fun _ ha => k.ub ha)

theorem X_nonpos {t} (ht : t ≤ 0) : k.X t = (k.Vg' * k.Hg).full := by
  refine le_antisymm (k.X_bound t) (le_meets le_rfl fun u => ?_)
  rw [k.test_nonpos (sub_nonpos.mpr (ht.trans (mul_nonneg k.L_nn u.property.1))),
    Ob.cross_full_right (k.pre_bound _)]

variable [Coh.HorizontalAPI]

theorem test_fee {t} (ht : t ≤ k.T) : W.Fee k.H (k.test t) (k.F * W.r k.H) := by
  rcases le_total 0 t with h|h
  · exact k.fee t ⟨h,ht⟩
  rw [k.test_nonpos h, ← k.etaH]
  exact fee_full k.neutralH.bundle (mul_nonneg k.nn (W.r_nonneg _))

end

/-- Frequency-height scale. -/
def R := k.B.nuLo * k.B.h / k.B.ell

theorem R_nn : 0 ≤ k.R :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le k.B.h_nonneg) k.B.ell_pos.le

def J := (k.K + 2) * k.R + k.F

theorem X_fee [Coh.HorizontalAPI] [Coh.HJetAPI]
    [PacketRF.RetrofitTheory] [W.TorComplete] [Coh.FeeTheory]
    {t} (ht : t ≤ k.T) : W.Fee (k.V' * k.H) (k.X t) (k.J * W.r (k.V' * k.H)) := by
  rw [X, J, ← k.etaV', ← k.etaH]
  refine stair k.bundleV' k.neutralH.bundle k.pre_anti ?_
    (mul_nonneg (add_nonneg k.full.K_nonneg (by norm_num)) k.R_nn) k.nn ?_ ?_
  · exact fun _ _ le => k.test_anti (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr le) k.L_nn) _)
  · intro u
    have eq : (k.K+2) * k.R * W.r k.V' =
        W.r k.V' * ((k.K+2) * k.B.nuLo * (k.B.h / k.B.ell)) := by unfold R; ring
    rw [eq]
    exact k.retro.pre k.full.K_nonneg k.p.enlarged k.B u.property
  · exact fun u => k.test_fee ((sub_le_self _ (mul_nonneg k.L_nn u.property.1)).trans ht)

theorem d_nonneg [SlotTheory] : 0 ≤ W.d k.V' :=
  let h := k.retro.rf k.p.enlarged
  h.d_S_nonneg (h.maxEval.eval_epi le_rfl)

theorem X_qdeg_nonneg [SlotTheory] [Coh.HorizontalAPI]
    (x) (hx : W.Reg (k.V' * k.H) x) : 0 ≤ W.qdeg (k.V' * k.H) x :=
  let h := (k.retro.rf k.p.enlarged).right k.neutralH
  h.qdeg_S_nonneg (h.maxEval.eval_epi (B := k.B) le_rfl) hx

theorem pair_valid (τ) : (k.pair τ).Valid k.y k.z :=
  ⟨k.p.left, fun _ hi => k.p.bij.mapsTo hi, k.p.bij.injOn⟩

theorem Y_bound (t) : k.Y t ≤ (k.ambient * k.Mg).full := fmeet_le_self ..

variable [LoomTheory] [W.TorComplete]

theorem law (τ) : k.net.Law k.B k.shape OAI.NumberTheory.HeckeWeil.AR.len k.loom.mult (k.pair τ) :=
  (LoomTheory.law E .E k.full k.good k.p.axes k.p.dp k.p.horiz (k.pair_valid τ)
    (fun _ _ => SignedTag.plus _)).generic k.B k.w

theorem cone_bound (τ t) : k.cone τ t ≤ k.ambient.full :=
  ((k.law τ).cone_mem le_rfl (Finset.Subset.refl _)).2

theorem Y_anti : Antitone k.Y :=
  fun _ _ le => fmeet_mono le_rfl fun _ _ =>
    Ob.cross_mono _ _ ((k.law _).cone_const_antitone _ le) le_rfl

theorem Y_nonpos {t} (ht : t ≤ 0) : k.Y t = (k.ambient * k.Mg).full := by
  refine le_antisymm (k.Y_bound t) (le_fmeet le_rfl fun a ha => ?_)
  have : k.cone (k.τ a) t = k.ambient.full := (k.law _).cone_const_nonpos _ ht k.p.nonempty
  rw [this, Ob.cross_full_left _ (k.ub ha)]

end Case
end OAI.NumberTheory.BSD.RADCOM.Cones.CostProof
