module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Config
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.Analysis.ODE.CompleteFlow.Basic
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
import OAI.Analysis.PotentialTheory.BiotSavart.Newton

/-!
# Periodic chamber validation

Bootstrap is on just the vorticity sup norm, because positive
viscosity gives the tame high norms and log control pays for the
worst gradient factor in energy.

This file also compares the variations recursively.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.ODE.CompleteFlow OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN.Audit

open Set VX Chamber
open scoped ContDiff FastVector

private lemma sm {L : ℝ} {I : Set ℝ} {u : Wind} {t : ℝ}
    (hu : CxRPer ∞ L u I) (ht : t ∈ I) : RHS.Smooth₂ u t :=
  (hu.slice _ ht).smooth.of_le (by decide)

section

variable (p : CostBounds)

/-- Error price allowed in the periodic approximation. -/
abbrev tolerance := (p.x 1.1205)⁻¹

/-- Smooth periodic approximation: high norm and tiny equation error. -/
structure Delivered (L : ℝ) (I : Set ℝ) (r f : Wind) : Prop where
  cx : CxPer ∞ L r I
  closed : Closed I r
  cost : Cost L I 96 r (scenePrice p)
  solves : Forced L I 96 r f (tolerance p)

structure Launch (L : ℝ) (u r : R3 → R3) : Prop where
  slice : SpatiallyPeriodic ∞ L u
  closed : coordDivergence u = 0
  close : JetBoundOn 96 1 1 (u - r) univ (tolerance p)

structure Lead (L : ℝ) (I : Set ℝ) (A : Chamber.Load) (r : Wind) : Prop
    extends Delivered p L I r (rhs₀ L A r) where
  low : Sup I r (p.S ^ (1.101 : ℝ))

/-- Successful validation of base approximation. -/
structure Pass (L : ℝ) (I : Set ℝ) (w r : Wind) : Prop where
  steady : Steady p L I w
  approx : Cost L I 96 r (scenePrice p)
  close : Cost L I 76 (w - r) (p.x 1.120)⁻¹

variable {p} {a b L : ℝ} {I J : Set ℝ} {A : Chamber.Load} {w r : Wind}

lemma Pass.mono (h : Pass p L I w r) (sub : J ⊆ I) : Pass p L J w r :=
  ⟨h.steady.mono sub, h.approx.mono sub, h.close.mono sub⟩

lemma Lead.mono (h : Lead p L I A r) (sub : J ⊆ I) : Lead p L J A r :=
  ⟨⟨h.cx.mono sub, fun t ht => h.closed t (sub ht), h.cost.mono sub, h.solves.mono sub⟩,
    fun t ht => h.low t (sub ht)⟩

/-! ## Low norm bootstrap -/

private lemma sup_iff {u : R3 → R3} (hu : SpatiallyPeriodic ∞ L u) (hL : 0 < L) (R) :
    bcNorm 0 u ≤ R ↔ ∀ x, ‖u x‖ ≤ R :=
  ⟨fun h x => ((hu.of_le (nat_le_infty 0)).norm_le hL x).trans h,
   fun h => JetBoundOn.sup_le (fun x _ =>
     ⟨hu.smooth.contDiffAt.of_le (by decide), jetNorm_zero_order.le.trans (h x)⟩) univ_nonempty⟩

variable [p.Ready]

private lemma bootstrap [Chamber.SpeedTheory] (c : Config p L a b A) {u : R3 → R3}
    (hu : SpatiallyPeriodic ∞ L u) {R} (hi : bcNorm 0 u ≤ R)
    (step : ∀ t ∈ Icc a b, ∀ w, Chamber.Sol L A w (Icc a t) → w a = u →
      Sup (Icc a t) w R → bcNorm 0 (w t) < R) :
    ∃ w, Chamber.Sol L A w (Icc a b) ∧ w a = u ∧ Sup (Icc a b) w R := by
  let w := chamberSpeed L A.ν A.σ A.H 0 a u
  have hiw : w a = u := chamberSpeed_initial
  have H t (ht : t ∈ Icc a b) (hw : Chamber.SpeedRegular ∞ L A.ν A.σ A.H 0 a u t) :
      Chamber.Sol L A w (Icc a t) ∧ Sup (Icc a t) w R := by
    have ct := c.mono le_rfl ht.1 ht.2
    have hs : Chamber.Sol L A w (Icc a t) := ⟨ct.pos, ct.reg.reg, ct.visc, hw.cx, hw.eqn⟩
    refine ⟨hs, ?_⟩

    suffices ∀ s ∈ uIcc a t, bcNorm 0 (w s) < R from fun s hx =>
      (sup_iff (hs.cx.slice _ hx) c.pos _).mp (this s (Icc_subset_uIcc hx)).le
    refine bootstrap_uIcc ?_ (hiw ▸ hi) ?_
    · rw [uIcc_of_le ht.1]
      exact (hs.cx.of_le (nat_le_infty 0)).continuousOn_bcNorm c.pos
    · rw [uIcc_of_le ht.1]
      intro v hv hy
      have hs' := hs.mono (Icc_subset_Icc_right hv.2)
      exact step v ⟨hv.1, hv.2.trans ht.2⟩ w hs' hiw
        fun s hx => (sup_iff (hs'.cx.slice _ hx) c.pos _).mp (hy _ (Icc_subset_uIcc hx))
  have h := Chamber.regular_of_bound_speed (by decide) le_rfl c.pos c.times c.visc c.reg.speed.reg
    c.reg.ambient.cx CxRPer.zero hu R
    (fun t ht hw => (H t ⟨ht.1, ht.2.le⟩ hw).2 t ⟨ht.1, le_rfl⟩)
  obtain ⟨hs, hs'⟩ := H b ⟨c.times, le_rfl⟩ h
  exact ⟨w, hs, hiw, hs'⟩

variable [KernelTheory] [Fund p]

/-- Low sup gives the high cost by the tame estimate: the feedback
condition is just linear growth in high norms. -/
private lemma tame (c : Config p L a b A) (hw : Chamber.Sol L A w (Icc a b))
    (hs : Sup (Icc a b) w (lowPrice p))
    (hi : bcNorm 96 (w a) ≤ p.big 928.64) :
    Cost L (Icc a b) 96 w (highPrice p) := by
  have hx := hw.cx.cxRPer c.pos isCompact_Icc
  have hv := c.reg.reg.vel hx c.pos
  have h96 := hw.cx.of_le (nat_le_infty 96)
  have jw (k) {t} (ht : t ∈ Icc a b) := ((hw.cx.slice _ ht).of_le (nat_le_infty k)).jetOn c.pos
  have jet {k t} (ht : t ∈ Icc a b) (hk : k ≤ 96) :=
    ((c.reg.ambient.order hk).jet _ ht).add
      ((JetBoundOn.biotSavart (jw k ht) c.pos).const_smul (A.σ t))
  have C : shellC 3 * newtonC = chamberBSC := rfl
  have hg : Chamber.TameGain 96 (p.V ^ 3) (p.big 928.64) a b (Chamber.vel L A w) w := by
    refine (Fund.tame (p := p)).gain (by spend []) c.pos c.visc c.lower
      (hv.of_le (by decide)) (F := 0) CxRPer.zero h96 (hw.cx.of_le (by decide))
      hw.eqn ?_ ?_ ?_ ?_
    · intro t ht x
      have h := (sup_iff (hw.cx.slice _ ht) c.pos _).mpr (hs t ht)
      exact ((jet ht (by decide : 0 ≤ 96)).everywhere x).norm_le.trans
        (by spend [C, c.period, c.speed.le t ht, chamberBSC_pos, Fund.bsc (p := p), h,
          (jw 0 ht).nonneg univ_nonempty])
    · exact fun t ht x => (hs t ht x).trans (by spend [])
    · exact fun _ _ => JetBoundOn.sup_le
        (fun _ _ => JetBoundAt.zero.weaken (by spend [])) univ_nonempty
    · intro t ht
      have h := (jw 96 ht).nonneg univ_nonempty
      exact ((jet ht le_rfl).sup_le univ_nonempty).trans
        (by spend [C, c.period, c.speed.le t ht, chamberBSC_pos, Fund.bsc (p := p), h])

  exact ⟨c.pos, hx, fun t ht => (jw 96 ht).weaken
    ((hg.through hi t ht).1.trans (by spend []))⟩

variable [Chamber.PreserveCore] [Chamber.VarPairTheory]

/-- Validate subject to a bootstrap bound. `stable` at the two base
points applies directly to the equation for their difference. -/
private lemma under (c : Config p L a b A) (hw : Chamber.Sol L A w (Icc a b))
    (hs : Sup (Icc a b) w (lowPrice p)) (hr : Lead p L (Icc a b) A r)
    (hi : Launch p L (w a) (r a)) :
    Pass p L (Icc a b) w r := by
  have hc : bcNorm 96 (w a) ≤ p.big 928.64 := by
    rw [← sub_add_cancel (w a) (r a)]
    exact ((hi.close.add (hr.cost.jet a ⟨le_rfl, c.times⟩)).sup_le univ_nonempty).trans
      (by spend [])
  have hw' : Steady p L (Icc a b) w :=
    ⟨tame c hw hs hc, hs, (hw.closed c.times hi.closed).div⟩
  have hr' : Steady p L (Icc a b) r :=
    ⟨hr.cost.weaken (by spend []),
      fun t ht x => (hr.low t ht x).trans (by spend []), hr.closed⟩
  refine ⟨hw', hr.cost, (stable c (by decide : 76 ≤ 80) hw' hr' (hw.cx.sub hr.cx)
    ((hr.solves.subtract (dt₀ hw) ?_).loosen (by decide) le_rfl)
    (hi.close.order (by decide))).weaken (by spend [])⟩
  intro t ht
  exact RHS.rhs₀_sub c.pos (sm hw'.cost.cx ht) (sm hr.cost.cx ht)
    (sm (hw'.velocity c).cx ht) (sm (hr'.velocity c).cx ht)

theorem baseline [Chamber.SpeedTheory] (c : Config p L a b A)
    (hr : Lead p L (Icc a b) A r)
    {u} (hi : Launch p L u (r a)) :
    ∃ w, Chamber.Sol L A w (Icc a b) ∧ w a = u ∧ Pass p L (Icc a b) w r := by
  refine Exists.elim (bootstrap c hi.slice (R := lowPrice p) ?_ ?_)
    (fun w ⟨hw, hwi, hws⟩ => ⟨w, hw, hwi, under c hw hws hr (hwi ▸ hi)⟩)
  · exact (sup_iff hi.slice c.pos _).mpr (fun x =>
      (norm_le_norm_sub_add _ _).trans
        ((add_le_add ((hi.close.everywhere x).norm_le)
          (hr.low a ⟨le_rfl, c.times⟩ x)).trans (by spend [])))
  · intro t ht w hw hwi hws
    have hp := under (c.mono le_rfl ht.1 ht.2) hw hws
      (hr.mono (Icc_subset_Icc_right ht.2)) (hwi ▸ hi)
    refine lt_of_le_of_lt ((sup_iff (hw.cx.slice t ⟨ht.1, le_rfl⟩) c.pos _).mpr
      (fun x => (norm_le_norm_sub_add _ _).trans
        (add_le_add (hp.close.le t ⟨ht.1, le_rfl⟩ x) (hr.low t ht x)))) ?_
    spend []

end

/-! ## Lipschitz accounting -/

section

variable {L : ℝ} {I : Set ℝ} {k : ℕ} {A : Chamber.Load} {a : ℝ → ℝ}
variable {u v r s : Wind} {R S : ℝ}

/-- Two approximations, paying for the difference in smaller units. -/
structure Twin (L : ℝ) (I : Set ℝ) (k : ℕ) (e : ℝ) (u v : Wind) (R : ℝ) : Prop where
  left : Cost L I k u R
  right : Cost L I k v R
  diff : Cost L I k (u - v) (R * e)
  pos : 0 ≤ e

namespace Twin

variable {e : ℝ}

lemma refl (hu : Cost L I k u R) (he : 0 ≤ e) : Twin L I k e u u R := by
  refine ⟨hu, hu, ?_, he⟩
  rw [sub_self]
  exact ⟨hu.pos, .zero, fun t ht _ _ =>
    JetBoundAt.zero.weaken (mul_nonneg ((hu.jet t ht).nonneg univ_nonempty) he)⟩

lemma add (h : Twin L I k e u v R) (g : Twin L I k e r s S) :
    Twin L I k e (u + r) (v + s) (R + S) := by
  refine ⟨h.left.add g.left, h.right.add g.right, ?_, h.pos⟩
  rw [add_sub_add_comm, add_mul]
  exact h.diff.add g.diff

lemma smul (h : Twin L I k e u v R) (ha : Rate I a S) :
    Twin L I k e (a • u) (a • v) (S * R) := by
  refine ⟨h.left.smul ha, h.right.smul ha, ?_, h.pos⟩
  rw [← smul_sub, mul_assoc]
  exact h.diff.smul ha

lemma rhs {T} (h : Twin L I (k + 2) e u v R) (g : Twin L I (k + 2) e r s S)
    (ha : Tested L I (k + 2) A T) :
    Cost L I k (rhs A u r - rhs A v s)
      (T * ((3 * (k + 1 : ℝ) * (k + 1 + 1)) * (S * e))
        + 9 * (k + 1 : ℝ) * R * (S * e) + 9 * (k + 1 : ℝ) * (R * e) * S) := by
  have a := h.left.rhs g.diff ha
  have b := (h.diff.order (k + 1).le_succ).drag (g.right.order (k + 1).le_succ)
  refine (a.sub b).congr ?_
  intro t ht
  rw [Pi.sub_apply, Pi.sub_apply,
    RHS.rhs_sub_right (sm g.left.cx ht) (sm g.right.cx ht),
    RHS.drag_sub_left (sm h.left.cx ht) (sm h.right.cx ht)]
  simp only [Audit.rhs, Pi.sub_apply]
  abel

variable [KernelTheory]

lemma selfField (h : Twin L I k e u v R) :
    Twin L I k e (selfField L u) (selfField L v) (chamberBSC * L * R) := by
  refine ⟨h.left.selfField, h.right.selfField, ?_, h.pos⟩
  rw [mul_assoc _ R]
  exact h.diff.selfField.congr fun _ ht =>
    (RHS.selfField_sub h.left.pos (sm h.left.cx ht) (sm h.right.cx ht)).symm

lemma vel (h : Twin L I k e u v R) (ha : Tested L I k A S) :
    Twin L I k e (Chamber.vel L A u) (Chamber.vel L A v) (S + S * (chamberBSC * L * R)) :=
  (Twin.refl ha.ambient h.pos).add (h.selfField.smul ha.speed)

end Twin

lemma Cost.addDiff (h : Cost L I k (u - v) R) (g : Cost L I k (r - s) S) :
    Cost L I k (u + r - (v + s)) (R + S) := by
  rw [add_sub_add_comm]; exact h.add g

end

variable {p : CostBounds} {a b L : ℝ} {I : Set ℝ} {A B C : Chamber.Load} {w z y r : Wind}
variable [p.Ready]

/-! ## Variation comparisons -/

abbrev Flight (p : CostBounds) (L : ℝ) (I : Set ℝ) (A : Chamber.Load) :=
  Tested L I 96 A (p.big 928.6)

private lemma twin {k ε} {u v}
    (hv : Cost L I k v (scenePrice p)) (hgap : Cost L I k (u - v) ε)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Twin L I k ε u v (highPrice p) :=
  ⟨sub_add_cancel u v ▸ (hgap.add hv).weaken (by spend [he, he']),
    hv.weaken (by spend []), hgap.weaken (by spend [he]), he⟩

variable [KernelTheory] [Fund p] [Chamber.VarPairTheory]
variable {s q : Wind} -- approximate variations

/- Both proofs (tangent and quadratic) first pay for changing
the lower data on which the current order depends (`hforcing`), then
compare to the exact solution at the new base by energy as above. -/

private lemma tangent (c : Config p L a b A)
    (hw : Pass p L (Icc a b) w r) (hb : Flight p L (Icc a b) B)
    (hs : Delivered p L (Icc a b) s (rhs₁ L A r B s))
    (hz : Chamber.Linearized L A w B z (Icc a b))
    {k ε} (hk : k ≤ 52) (he : 2 * (p.x 1.1195)⁻¹ ≤ ε)
    (hi : JetBoundOn (k + 12) 1 1 (z a - s a) univ ε) :
    Cost L (Icc a b) k (z - s) (fee p * ε) := by
  have hforcing : Forced L (Icc a b) 64 s (rhs₁ L A w B s) (2 * (p.x 1.1195)⁻¹) := by
    apply (hs.solves.loosen (by decide) (by spend [])).rebase
    have ha := c.reg.order (by decide : 66 ≤ 96)
    have hb := hb.order (by decide : 66 ≤ 96)
    have ht := twin (hw.approx.order (by decide : 66 ≤ 96))
      (hw.close.order (by decide)) (by spend []) (by spend [])
    have ht' := Twin.refl (hs.cost.order (by decide : 66 ≤ 96)) ht.pos
    have hv := (ht.vel hb).add (ht'.selfField.smul ha.speed)
    exact (((ht.vel ha).rhs (k := 64) ht' ha).addDiff (hv.rhs (k := 64) ht hb)).weaken
      (by spend [c.period, Fund.bsc (p := p), chamberBSC_pos])

  refine stable c (by omega) hw.steady hw.steady (hz.cx₁.sub hs.cx)
    ((hforcing.subtract (dt₁ hz) ?_).loosen (by omega) he) hi
  intro t ht
  have hwx := hw.steady.cost.cx
  have hzx := hz.cx₁.cxRPer c.pos isCompact_Icc
  exact RHS.rhs₁_sub c.pos (sm hzx ht) (sm hs.cost.cx ht)
    (sm (hz.reg.vel₁ hwx hb.reg hzx c.pos) ht)
    (sm (hz.reg.vel₁ hwx hb.reg hs.cost.cx c.pos) ht)

lemma tangent₁ (c : Config p L a b A)
    (hw : Pass p L (Icc a b) w r) (hb : Flight p L (Icc a b) B)
    (hs : Delivered p L (Icc a b) s (rhs₁ L A r B s))
    (hz : Chamber.Linearized L A w B z (Icc a b))
    (hi : JetBoundOn 64 1 1 (z a - s a) univ (tolerance p)) :
    Cost L (Icc a b) 52 (z - s) (p.x 1.119)⁻¹ :=
  (tangent c hw hb hs hz le_rfl le_rfl (hi.weaken (by spend []))).weaken (by spend [])

/-- The restart usage: Delivery for a zero variation rider is
compared to exact tangent when that rider is cut on this interval. -/
lemma cut_tangent (c : Config p L a b A)
    (hw : Pass p L (Icc a b) w r) (hb : Flight p L (Icc a b) B)
    (cut : ∀ t ∈ Icc a b, B.H t = 0 ∧ B.ν t = 0 ∧ B.σ t = 0)
    (hs : Delivered p L (Icc a b) s (rhs₁ L A r 0 s))
    (hz : Chamber.Linearized L A w B z (Icc a b))
    (hi : JetBoundOn 32 1 1 (z a - s a) univ (p.x 1.119)⁻¹) :
    Cost L (Icc a b) 20 (z - s) (p.x 1.118)⁻¹ := by
  have hs' : Delivered p L (Icc a b) s (rhs₁ L A r B s) := by
    obtain ⟨_, he, hd⟩ := hs.solves
    refine ⟨hs.cx, hs.closed, hs.cost, _, he, hd.congr (eqOn_refl ..) ?_⟩
    intro t ht
    obtain ⟨h₁, h₂, h₃⟩ := cut t ht
    simp only [rhs₁, rhs, Pi.add_apply, Pi.sub_apply, RHS.diffuse, drag, Chamber.vel₁,
      Chamber.vel, inducedSpeed, Pi.smul_apply', Load.H_zero, Load.ν_zero, Load.σ_zero,
      Pi.zero_apply, h₁, h₂, h₃]
  exact (tangent c hw hb hs' hz (by decide : 20 ≤ 52) (by spend []) hi).weaken (by spend [])

lemma tangent₂ (c : Config p L a b A)
    (hw : Pass p L (Icc a b) w r) (hb : Flight p L (Icc a b) B)
    (hs : Delivered p L (Icc a b) s (rhs₁ L A r B s))
    (hz : Cost L (Icc a b) 52 (z - s) (p.x 1.119)⁻¹)
    (hc : Flight p L (Icc a b) C)
    (hq : Delivered p L (Icc a b) q (rhs₂ L A r B s C q))
    (hy : Chamber.Quadratic L A w B z C y (Icc a b))
    (hi : Launch p L (y a) (q a)) :
    Cost L (Icc a b) 20 (y - q) (p.x 1.117)⁻¹ := by
  have hforcing : Forced L (Icc a b) 32 q (rhs₂ L A w B z C q) (2 * (p.x 1.118)⁻¹) := by
    apply (hq.solves.loosen (by decide) (by spend [])).rebase
    have ord : 34 ≤ 96 := by decide
    have ha := c.reg.order ord
    have hb := hb.order ord
    have hc := hc.order ord
    have h₁ := twin (hs.cost.order ord) (hz.order (by decide)) (by spend []) (by spend [])
    have ht := twin (hw.approx.order ord)
      ((hw.close.order (by decide)).weaken (by spend [])) h₁.pos (by spend [])
    have h₂ := Twin.refl (hq.cost.order ord) ht.pos
    have hv := (ht.vel hb).add (h₁.selfField.smul ha.speed)
    have hu := ((ht.vel hc).add (h₂.selfField.smul ha.speed)).add (h₁.selfField.smul hb.speed)
    exact (((ht.vel ha).rhs (k := 32) h₂ ha).addDiff
      ((hv.rhs (k := 32) h₁ hb).addDiff (hu.rhs (k := 32) ht hc))).weaken
      (by spend [c.period, Fund.bsc (p := p), chamberBSC_pos])

  refine (stable c (by decide : 20 ≤ 80) hw.steady hw.steady (hy.cx₂.sub hq.cx)
    (hforcing.subtract (dt₂ hy) ?_)
    ((hi.close.order (by decide)).weaken (by spend []))).weaken (by spend [])
  intro t ht
  have hwx := hw.steady.cost.cx
  have hzx := hy.cx₁.cxRPer c.pos isCompact_Icc
  have hyx := hy.cx₂.cxRPer c.pos isCompact_Icc
  exact RHS.rhs₂_sub c.pos (sm hyx ht) (sm hq.cost.cx ht)
    (sm (hy.reg.vel₂ hwx hb.reg hzx hc.reg hyx c.pos) ht)
    (sm (hy.reg.vel₂ hwx hb.reg hzx hc.reg hq.cost.cx c.pos) ht)

/-- Certification of periodic validation. -/
structure Certificate (p : CostBounds) (L : ℝ) (I : Set ℝ) (A B C : Chamber.Load)
    (r s q w z y : Wind) : Prop where
  pass : Pass p L I w r
  exact : Chamber.Quadratic L A w B z C y I
  closed₁ : Closed I z
  closed₂ : Closed I y
  close₁ : Cost L I 52 (z - s) (p.x 1.119)⁻¹
  close₂ : Cost L I 20 (y - q) (p.x 1.117)⁻¹

/-- Simultaneous validation from periodic deliveries at all three orders.
The comparisons (`tangent₁`, `cut_tangent`) are also used separately
when more than one approximation is available. -/
theorem certify [Chamber.PreserveCore] [Chamber.SpeedTheory] [Chamber.SpeedJetTheory]
    (c : Config p L a b A)
    (hb : Flight p L (Icc a b) B) (hc : Flight p L (Icc a b) C)
    (hr : Lead p L (Icc a b) A r)
    (hs : Delivered p L (Icc a b) s (rhs₁ L A r B s))
    (hq : Delivered p L (Icc a b) q (rhs₂ L A r B s C q))
    {u v f} (hu : Launch p L u (r a)) (hv : Launch p L v (s a)) (hf : Launch p L f (q a)) :
    ∃ w z y, Certificate p L (Icc a b) A B C r s q w z y ∧ w a = u ∧ z a = v ∧ y a = f := by
  obtain ⟨w, hw, rfl, hpass⟩ := baseline c hr hu
  obtain ⟨z, hz, rfl⟩ := Chamber.linearized_exists c.times hw hb.reg hv.slice
  obtain ⟨y, hy, rfl⟩ := Chamber.quadratic_exists c.times hz hc.reg hf.slice
  have hz' := (hz.closed₁ c.times hu.closed hv.closed).div
  have hy' := (hy.closed₂ c.times hu.closed hv.closed hf.closed).div
  have h₁ := tangent₁ c hpass hb hs hz (hv.close.order (by decide))
  exact ⟨w, z, y, ⟨hpass, hy, hz', hy',
    h₁, tangent₂ c hpass hb hs h₁ hc hq hy hf⟩, rfl, rfl, rfl⟩

end PressureFeedback.ChamberPackets.RN.Audit

end

end OAI.MathematicalPhysics.NavierStokes
