module

public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.FramesForCargoTransport
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Param


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Unpriced jets

Bookkeeping for regularity through *some* positive uniform width in `Cargo`.
-/

/-- Cap of directions for the isotropic estimate. -/
abbrev cdome {X : Type} [Norm X] (r : ℝ) : Set X := {v | ‖v‖ ≤ r}

lemma cdome_sub {X : Type} [Norm X] {r s : ℝ} (h : r ≤ s) :
    cdome (X := X) r ⊆ cdome s := fun _ hv => le_trans hv h

lemma cdome_ball {X : Type} [SeminormedAddCommGroup X] (r : ℝ) :
    Metric.closedBall (0 : X) r = cdome r := um_box_eq.symm

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

section

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Regular and bounded derivatives (including order zero). -/
structure Mild (f : X → Y) (U : Set X) : Prop where
  reg : RegularOn f U
  size : ∃ A r, 0 < r ∧ ∀ x ∈ U, JetBound (cdome r) f x A

/-- As mild, but only charge positive-order derivatives. -/
structure Modest (f : X → Y) (U : Set X) : Prop where
  reg : RegularOn f U
  size : ∃ A r, 0 < r ∧ ∀ x ∈ U, CJetOffset (cdome r) f x A

variable {f g : X → Y} {U U' : Set X}

namespace Modest

lemma const (c : Y) : Modest (fun _ => c) U :=
  ⟨.const _, _, _, one_pos, fun _ _ => .const c⟩

lemma prod {g : X → Z} (hf : Modest f U) (hg : Modest g U) :
    Modest (fun x => (f x, g x)) U := by
  obtain ⟨_, _, r, H⟩ := hf.size
  obtain ⟨_, _, s, K⟩ := hg.size
  exact ⟨hf.reg.prod hg.reg, _, _, lt_min r s, fun x hx =>
    ((H x hx).mono_set (cdome_sub (min_le_left ..))).prod
      ((K x hx).mono_set (cdome_sub (min_le_right ..)))⟩

lemma fst {f : X → Y × Z} (h : Modest f U) : Modest (fun x => (f x).1) U := by
  obtain ⟨_, _, r, H⟩ := h.size
  exact ⟨h.reg.fst, _, _, r, fun x hx => (H x hx).fst⟩

lemma snd {f : X → Y × Z} (h : Modest f U) : Modest (fun x => (f x).2) U := by
  obtain ⟨_, _, r, H⟩ := h.size
  exact ⟨h.reg.snd, _, _, r, fun x hx => (H x hx).snd⟩

lemma id [ModelVectorSpace X X₀] : Modest (fun x => x) U :=
  ⟨.id, 1, _, one_pos, fun x _ => varJet x⟩

variable [ModelVectorSpace Y Y₀]

/-- No constant term charge; shrink until even the first-order jets
map into the specified ball. -/
lemma map (h : Modest f U) {s : ℝ} (hs : 0 < s) :
    ∃ r, 0 < r ∧ ∀ x ∈ U, PositiveOrderJetBound (cdome r) f x (cdome s) := by
  obtain ⟨A, r, hr, H⟩ := h.size
  have id : Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  obtain ⟨t, ht, ht'⟩ := (((id.div_const r).mul_const A).eventually
    (gt_mem_nhds (by simpa using hs)) |>.and (Ioc_mem_nhdsGT hr)).exists
  exact ⟨t, ht'.1, fun x hx => (H x hx).toMap.narrow ht'.1 ht'.2 ht.le⟩

lemma comp [ModelVectorSpace Z Z₀] {g : Y → Z} {V} (hg : Modest g V) (hf : Modest f U)
    (hm : MapsTo f U V) : Modest (fun x => g (f x)) U := by
  obtain ⟨_, _, s, H⟩ := hg.size
  obtain ⟨_, r, K⟩ := hf.map s
  exact ⟨hg.reg.comp hf.reg hm, _, _, r, fun x hx => (H _ (hm hx)).comp (K x hx)⟩

lemma add (hf : Modest f U) (hg : Modest g U) :
    Modest (fun x => f x + g x) U := by
  obtain ⟨_, _, r, H⟩ := (hf.prod hg).size
  exact ⟨hf.reg.add hg.reg, _, _, r, fun x hx => (H x hx).fst.add (H x hx).snd⟩

lemma neg (h : Modest f U) : Modest (fun x => -f x) U := by
  obtain ⟨_, _, r, H⟩ := h.size
  exact ⟨h.reg.neg, _, _, r, fun x hx => (H x hx).neg⟩

lemma sub (hf : Modest f U) (hg : Modest g U) : Modest (fun x => f x - g x) U := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Modest

namespace Mild

lemma bound (h : Mild f U) : ∃ C, ∀ x ∈ U, ‖f x‖ ≤ C := by
  obtain ⟨_, _, _, H⟩ := h.size
  exact ⟨_, fun x hx => (H x hx).norm⟩

lemma modest [ModelVectorSpace Y Y₀] (h : Mild f U) : Modest f U := by
  obtain ⟨_, _, r, H⟩ := h.size
  exact ⟨h.reg, _, _, r, fun x hx => (H x hx).toOffset⟩

lemma mono (h : Mild f U) (hU : U' ⊆ U) : Mild f U' := by
  obtain ⟨_, _, r, H⟩ := h.size
  exact ⟨h.reg.mono hU, _, _, r, fun x hx => H x (hU hx)⟩

lemma const (c : Y) : Mild (fun _ => c) U :=
  ⟨.const _, _, _, one_pos, fun _ _ => .const c⟩

lemma joint {g : X → Z} (hf : Mild f U) (hg : Mild g U) :
    ∃ A B r, 0 < r ∧ (∀ x ∈ U, JetBound (cdome r) f x A) ∧
      ∀ x ∈ U, JetBound (cdome r) g x B := by
  obtain ⟨_, _, r, H⟩ := hf.size
  obtain ⟨_, _, s, K⟩ := hg.size
  exact ⟨_, _, _, lt_min r s,
    fun x hx => (H x hx).mono_set (cdome_sub (min_le_left ..)),
    fun x hx => (K x hx).mono_set (cdome_sub (min_le_right ..))⟩

section

variable [ModelVectorSpace Y Y₀]

lemma add (hf : Mild f U) (hg : Mild g U) :
    Mild (fun x => f x + g x) U := by
  obtain ⟨_, _, _, r, H, K⟩ := hf.joint hg
  exact ⟨hf.reg.add hg.reg, _, _, r, fun x hx => (H x hx).add (K x hx)⟩

lemma neg (h : Mild f U) : Mild (fun x => -f x) U := by
  obtain ⟨_, _, r, H⟩ := h.size
  exact ⟨h.reg.neg, _, _, r, fun x hx => (H x hx).neg⟩

lemma sub (hf : Mild f U) (hg : Mild g U) : Mild (fun x => f x - g x) U := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end

lemma comp [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]
    {g : Y → Z} {V} (hg : Mild g V) (hf : Modest f U)
    (hm : MapsTo f U V) : Mild (fun x => g (f x)) U := by
  obtain ⟨_, _, s, H⟩ := hg.size
  obtain ⟨_, r, K⟩ := hf.map s
  exact ⟨hg.reg.comp hf.reg hm, _, _, r, fun x hx => (H _ (hm hx)).comp (K x hx)⟩

lemma congr (hf : Mild f U) (ho : IsOpen U) (h : EqOn g f U) : Mild g U := by
  obtain ⟨_, _, r, H⟩ := hf.size
  exact ⟨hf.reg.congr h, _, _, r, fun x hx =>
    (H x hx).congr (mem_of_superset (ho.mem_nhds hx) h)⟩

lemma smul [ModelVectorSpace Y Y₀] {f : X → 𝓡} {g : X → Y} (hf : Mild f U) (hg : Mild g U) :
    Mild (fun x => f x • g x) U := by
  obtain ⟨_, _, _, r, H, K⟩ := hf.joint hg
  exact ⟨hf.reg.smul hg.reg, _, _, r, fun x hx => (H x hx).smul (K x hx)⟩

lemma inv {f : X → 𝓡} (hf : Mild f U) (h : ∀ x ∈ U, ‖f x‖ = 1) :
    Mild (fun x => (f x)⁻¹) U := by
  obtain ⟨_, r, H⟩ := hf.modest.map one_pos
  have hn x hx : f x ≠ 0 := norm_pos_iff.mp (by rw [h x hx]; exact one_pos)
  exact ⟨hf.reg.inv hn, _, _, r, fun x hx =>
    (((H x hx).toOffset zero_le_one).cjet (h x hx).le).inv (hn x hx) (h x hx).ge⟩

variable {F : X → AsymptoticMatrix3}

lemma mulVec {g : X → AsymptoticVector3} (hf : Mild F U) (hg : Mild g U) :
    Mild (fun x => F x *ᵥ g x) U := by
  obtain ⟨_, _, _, r, H, K⟩ := hf.joint hg
  exact ⟨hf.reg.mulVec hg.reg, _, _, r, fun x hx => (H x hx).mulVec (K x hx)⟩

lemma transpose (hf : Mild F U) : Mild (fun x => (F x).transpose) U := by
  obtain ⟨_, _, r, H⟩ := hf.size
  exact ⟨hf.reg.transpose, _, _, r, fun x hx => (H x hx).transpose⟩

lemma det (hf : Mild F U) : Mild (fun x => (F x).det) U := by
  obtain ⟨_, _, r, H⟩ := hf.size
  exact ⟨hf.reg.det, _, _, r, fun x hx => (H x hx).det⟩

lemma adjugate (hf : Mild F U) : Mild (fun x => (F x).adjugate) U := by
  obtain ⟨_, _, r, H⟩ := hf.size
  exact ⟨hf.reg.adjugate, _, _, r, fun x hx => (H x hx).adjugate⟩

lemma inverse (hf : Mild F U) (h : ∀ x ∈ U, ‖(F x).det‖ = 1) :
    Mild (fun x => (F x)⁻¹) U := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hf.det.inv h).smul hf.adjugate

end Mild

end

/-!
## Collar extension of symbol rates

Horizontal and angle jets on individual slices, uniformly through
the span, "+ some" isotropic jets on a collar, imply full symbol
jets (on a possibly smaller collar, possibly increasing the
vertical cost but with the same horizontal and angle rates).

This uses interpolation; the symbol needs mixed derivatives too.
-/

section

/-- Uniform room in space. -/
def Gap {E : Type} [PseudoMetricSpace E] (S : Set E) : Prop :=
  ∃ r, 0 < r ∧ ∀ x ∈ S, Metric.ball x r ⊆ S

omit [Scale] in
lemma Gap.isOpen {E : Type} [PseudoMetricSpace E] {S : Set E} (h : Gap S) : IsOpen S :=
  let ⟨_, r, H⟩ := h
  Metric.isOpen_iff.mpr fun _ hx => ⟨_, r, H _ hx⟩

/-- Mild on a collar with width arranged conveniently:
the isotropic cap has the collar radius, and that radius
is small enough to extrapolate in time and stay in bounds in space. -/
structure Shaded (w : Watch) (S : Set X) (f : 𝓡 × X → Y) (b : ℝ) : Prop where
  full : w.full b
  room (x) : x ∈ S → Metric.ball x (Real.exp (-b)) ⊆ S
  reg : RegularOn f (w.sea b ×ˢ S)
  jet : ∃ C, ∀ z ∈ w.sea b ×ˢ S, JetBound (cdome (Real.exp (-b))) f z C

namespace Shaded

variable {w : Watch} {S : Set X} {f : 𝓡 × X → Y} {b : ℝ}

lemma eventually_of_mild (hw : w.start < w.stop) (hg : Gap S)
    (hf : Mild f (w.sea b ×ˢ S)) : ∀ᶠ c in atTop, Shaded w S f c := by
  obtain ⟨_, _, r, hj⟩ := hf.size
  obtain ⟨_, d, hg⟩ := hg
  filter_upwards [w.eventually_full hw, eventually_ge_atTop b,
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds (lt_min r d))]
  intro a ha hb h
  obtain ⟨hr, hd⟩ := le_min_iff.mp h
  have i := prod_mono (w.sea_anti hb) (show S ⊆ S from subset_rfl)
  exact ⟨ha, fun x hx => (Metric.ball_subset_ball hd).trans (hg x hx),
    hf.reg.mono i, _, fun z hz => (hj _ (i hz)).mono_set (cdome_sub hr)⟩

lemma isOpen (h : Shaded w S f b) : IsOpen (w.sea b ×ˢ S) :=
  (w.isOpen_sea b).prod (Gap.isOpen ⟨_, Real.exp_pos _, h.room⟩)

lemma timeJet (h : Shaded w S f b) : ∃ C, ∀ x ∈ S, ∀ t ∈ w.sea b,
    JetBound (Metric.closedBall 0 (Real.exp (-b))) (fun s => f (s, x)) t C := by
  obtain ⟨C, j⟩ := h.jet
  refine ⟨C, fun x hx t ht => ?_⟩
  rw [cdome_ball]
  exact (j (t, x) ⟨ht, hx⟩).left fun _ hd => max_le hd (norm_zero.trans_le (Real.exp_pos _).le)

lemma deriv (h : Shaded w S f b) (vs : List (𝓡 × X)) :
    Shaded w S (cds univ vs f) b where
  full := h.full
  room := h.room
  reg := h.reg.cds_univ h.isOpen vs
  jet := by
    induction vs with
    | nil => exact h.jet
    | cons v vs ih =>
      obtain ⟨_, j⟩ := ih
      exact ⟨_, fun z hz => (j z hz).dirDerivWithin_of_ball_subset (Real.exp_pos _)
        (cdome_ball _).subset v⟩

variable [ModelVectorSpace Y Y₀]

lemma bound (h : Shaded w S f b) {x} (hx : x ∈ S) {A : ℝ}
    (ha : ∀ t ∈ w.span, ‖f (t, x)‖ ≤ A) : ∀ t ∈ w.sea b, ‖f (t, x)‖ ≤ A := by
  rintro t ⟨_, hs, d⟩
  obtain ⟨_, j⟩ := h.timeJet
  exact h.full.extrapolate (h.reg.holdRight hx) (j x hx) hs (fun s hs _ => ha s hs) t d

lemma eq (h : Shaded w S f b) {x x'} (hx : x ∈ S) (hx' : x' ∈ S)
    (he : ∀ t ∈ w.span, f (t, x) = f (t, x')) (t) (ht : t ∈ w.sea b) :
    f (t, x) = f (t, x') := by
  obtain ⟨_, hs, d⟩ := ht
  obtain ⟨_, j⟩ := h.timeJet
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (h.full.extrapolate
    ((h.reg.holdRight hx).sub (h.reg.holdRight hx'))
    (fun u hu => (j x hx u hu).sub (j x' hx' u hu))
    hs (fun u hu _ => ?_) t d))
  rw [he u hu, sub_self, norm_zero]

variable [ModelVectorSpace X X₀]

lemma sharpen (h : Shaded w S f b) {A : ℝ}
    (ha : ∀ z ∈ w.span ×ˢ S, ‖f z‖ ≤ A) :
    ∀ z ∈ w.sea b ×ˢ S, JetBound (cdome (Real.exp (-b))) f z A := by
  -- First extrapolate the values in time, then sharpen on the whole collar.
  have thick : JetThick (w.sea b ×ˢ S) (cdome (Real.exp (-b))) := by
    intro z hz v hv c hc
    have d := Metric.mem_ball.mp (step_ball_small (x := z) (Real.exp_pos _) hv hc)
    rw [Prod.dist_eq] at d
    exact ⟨w.ball_subset_sea hz.1 (max_lt_iff.mp d).1, h.room _ hz.2 (max_lt_iff.mp d).2⟩
  obtain ⟨_, j⟩ := h.jet
  exact h.reg.interp h.isOpen subset_rfl thick.step j
    (fun z hz => h.bound hz.2
      (fun t ht => ha (_, _) ⟨ht, hz.2⟩) _ hz.1)

/-- Also testing horizontal directions, through the closed span. -/
lemma deepen (h : Shaded w S f b) {Q : Set X} {A : ℝ}
    (hj : ∀ t ∈ w.span, ∀ x ∈ S, JetBound Q (MovingDomain.freeze f t) x A)
    {R} (hR : ∀ v ∈ R, ∃ q ∈ Q, ‖v - (0, q)‖ ≤ Real.exp (-b)) {z}
    (hz : z ∈ w.sea b ×ˢ S) : JetBound R f z A := by
  apply JetBound.combine (P := cdome (Real.exp (-b))) (Q := {0} ×ˢ Q)
  · intro vs hv
    -- After directional derivatives horizontally (Q-steps),
    -- recover jets through the collar at isotropic width by sharpening.
    refine (h.deriv vs).sharpen (fun ⟨t, x⟩ hy => ?_) _ hz
    have hy' : (t, x) ∈ w.sea b ×ˢ S := ⟨w.span_subset_sea b hy.1, hy.2⟩
    exact ((h.reg.regAt (h.isOpen.mem_nhds hy')).ofJetRight
      (hj _ hy.1 _ hy.2)).bound _ hv
  · intro v hv
    obtain ⟨q, hq, hv⟩ := hR v hv
    exact ⟨_, hv, (0, q), ⟨rfl, hq⟩, (sub_add_cancel ..).symm⟩

end Shaded

end

/-! ## Horizontal and angular width -/

section

variable [Params]

lemma hops_decomp {b : ℝ} (v) (hv : v ∈ Deck.cap b b) :
    ∃ w ∈ hops, ‖v - (0, w)‖ ≤ Real.exp (-b) := by
  obtain ⟨t, x, θ⟩ := v
  let y : AsymptoticVector3 := fun j => if j = 2 then 0 else x j
  have hy : ‖y‖ ≤ Real.exp (-horiz) := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => ?_
    dsimp only [y]
    split
    · exact norm_zero.trans_le (Real.exp_pos _).le
    · next hj => simpa only [ite_eq_right hj] using hv.1.2 j
  have hxy : ‖x - y‖ ≤ Real.exp (-b) := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => ?_
    dsimp only [Pi.sub_apply, y]
    split
    · next hj => simpa only [sub_zero, ite_eq_left hj] using hv.1.2 j
    · rw [sub_self, norm_zero]
      exact (Real.exp_pos _).le
  refine ⟨(y, θ), ⟨by simp [y], hy, hv.2⟩, ?_⟩
  change max ‖t - 0‖ (max ‖x - y‖ ‖θ - θ‖) ≤ _
  rw [sub_zero, sub_self, norm_zero]
  exact max_le hv.1.1 (max_le hxy (Real.exp_pos _).le)

lemma cap_floor (b h : ℝ) : ∃ r, 0 < r ∧ cdome r ⊆ Deck.cap b h := by
  simpa only [← cdome_ball] using
    Metric.nhds_basis_closedBall.mem_iff.mp (Deck.cap_nhds (b := b) (h := h))

variable {u v : XA}

lemma hops_add (a : u ∈ hops) (b : v ∈ hops) : u + v ∈ hops :=
  ⟨show u.1 2 + v.1 2 = 0 from by rw [a.1, b.1, add_zero],
    um_add a.2.1 b.2.1, fun i => um_add (a.2.2 i) (b.2.2 i)⟩

lemma hops_smul (a : u ∈ hops) {r : 𝓡} (hr : ‖r‖ ≤ 1) : r • u ∈ hops := by
  exact ⟨show r • u.1 2 = 0 from by rw [a.1, smul_zero],
    um_smul_left hr a.2.1, fun i => um_smul_left hr (a.2.2 i)⟩

/-- Translate of the step cap. -/
def stageCap (u : XA) := {v | v - u ∈ hops}

lemma cap_self (u : XA) : u ∈ stageCap u :=
  show _ ∈ hops from sub_self u ▸ hops_zero

lemma cap_thick (u) : JetThick (stageCap u) hops := by
  intro v hv d hd r hr
  show _ - u ∈ hops
  rw [add_sub_right_comm]
  exact hops_add hv (hops_smul hd hr.le)

lemma hops_fst (a : u ∈ hops) : (u.1, 0) ∈ hops :=
  ⟨a.1, a.2.1, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩

lemma Room.hop {S} (r : Room S) (hu : u.1 ∈ S) (hv : v ∈ stageCap u) : v.1 ∈ S := by
  simpa only [Prod.fst_sub, add_sub_cancel] using r.2 _ hu _ (hops_fst hv)

variable [ModelVectorSpace Y Y₀]

/-- Small movement through horizontal-angle steps controls all positive
order derivatives for composition on a ball. -/
lemma hopMap {S : Set XA} {f : XA → Y} {B C : ℝ}
    (o : IsOpen S) (h : RegularOn f S)
    (j : ∀ v ∈ stageCap u, JetBound hops f v B)
    (i : stageCap u ⊆ S)
    (near : ∀ v ∈ stageCap u, ‖f v - f u‖ ≤ C) :
    PositiveOrderJetBound hops f u (Metric.closedBall 0 C) := by
  have a := (h.sub (.const _)).interp o i (cap_thick u).step
    (fun v hv => (j v hv).sub (.const _)) near u (cap_self u)
  rw [cdome_ball]
  exact CJetOffset.toMap a

end

/-! ## Symbols with horizontal rates through the span -/

section

/-- A season on which we have collar extensions:
nonempty interior in time and uniform room in space. -/
structure Season (g : Deck) : Prop where
  long : g.start < g.stop
  gap : Gap g.W

lemma Season.space {g} (h : Season g) : Gap (g.W ×ˢ (univ : Set Relay.Ang)) := by
  obtain ⟨_, r, k⟩ := h.gap
  exact ⟨_, r, fun x hx y hy => ⟨k x.1 hx.1
    (max_lt_iff.mp ((Prod.dist_eq ..).symm.trans_lt hy)).1, trivial⟩⟩

variable [Params]

/-- Span-test criterion for a symbol through a season.
Only charge horizontal width on the actual span. -/
structure Shawl (g : Deck) (f : Pt → Y) : Prop where
  mild : ∃ b, Mild f (g.labels b)
  jet : ∃ C, ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ,
    JetBound hops (MovingDomain.freeze f t) (x, θ) C
  periodic : ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ i,
    f (t, x, θ + Pi.single i 1) = f (t, x, θ)
  quiet : ∀ t ∈ g.span, ∀ x ∈ g.W \ g.lanes, ∀ θ θ',
    f (t, x, θ) = f (t, x, θ')

variable {g : Deck} {f : Pt → Y}

lemma Shawl.shaded (h : Shawl g f) (w : Season g) :
    ∀ᶠ b in atTop, Shaded g.toWatch (g.W ×ˢ univ) f b :=
  let ⟨_, m⟩ := h.mild
  Shaded.eventually_of_mild w.long w.space m

lemma Shawl.symbol [ModelVectorSpace Y Y₀] (h : Shawl g f) (w : Season g) :
    ∀ᶠ b in atTop, g.Symbol b b f := by
  filter_upwards [h.shaded w] with b hb
  refine ⟨hb.reg, ?_, ?_, ?_⟩
  · obtain ⟨_, j⟩ := h.jet
    exact ⟨_, fun _ => hb.deepen (fun t ht _ hx => j t ht _ hx.1 _) hops_decomp⟩
  · rintro i ⟨t, x, θ⟩ hz
    change f (t + 0, x + 0, _) = _
    rw [add_zero, add_zero]
    exact hb.eq (x := (x, θ + Pi.single i 1)) ⟨hz.2.1, trivial⟩ hz.2
      (fun t ht => h.periodic t ht _ hz.2.1 _ _) _ hz.1
  · intro t ht x hx θ θ'
    exact hb.eq ⟨hx.1, trivial⟩ ⟨hx.1, trivial⟩ (fun t ht => h.quiet t ht x hx θ θ') t ht

lemma symbol_mild {b h} (hf : g.Symbol b h f) :
    Mild f (g.labels b) :=
  let ⟨_, r, sub⟩ := cap_floor b h
  let ⟨_, j⟩ := hf.jet
  ⟨hf.reg, _, _, r, fun z hz => (j z hz).mono_set sub⟩

lemma Shawl.of_symbol [ModelVectorSpace Y Y₀] {b h} (hf : g.Symbol b h f) : Shawl g f where
  mild := ⟨_, symbol_mild hf⟩
  jet := by
    obtain ⟨_, j⟩ := hf.jet
    refine ⟨_, fun t ht x hx θ => (j (t, x, θ) ⟨g.span_subset_sea b ht, hx, trivial⟩).comp
      (f := fun z => (t, z)) ?_⟩
    exact hops_map ..
  periodic t ht x hx θ i := by
    have a := hf.periodic i (t, x, θ) ⟨g.span_subset_sea b ht, hx, trivial⟩
    change f (t + 0, x + 0, _) = _ at a
    rwa [add_zero, add_zero] at a
  quiet t ht := hf.quiet t (g.span_subset_sea b ht)

end

/-! ## Probe spectrum through the collar -/

/-- Vanishing of nonstandard probe coefficients extends to the collar:
the coefficient has the time jets too. -/
lemma through_band {w : Watch} {b} (hw : w.full b) {F : 𝓡 → 𝓡 → 𝓡}
    (hf : RegularOn (fun z => F z.1 z.2) (w.sea b ×ˢ univ))
    {C} (hj : ∀ t ∈ w.sea b, ∀ x,
      JetBound (Metric.closedBall 0 (Real.exp (-b))) (fun u => F u x) t C)
    (hp : ∀ t ∈ w.sea b, Function.Periodic (F t) 1)
    (hg : ∀ t ∈ w.span, StdBandR (F t)) :
    ∀ t ∈ w.sea b, StdBandR (F t) := by
  intro t ht
  refine ⟨?_, fun x => congrArg _ (hp t ht x), ?_⟩
  · exact (hf.ofReal.holdLeft ht).ni
  intro k hk he
  simp only [pcf, inv_one, one_smul]
  let L (s x : 𝓡) := cchar 1 (-k) x * (F s x : 𝓒)
  have hL : RegularOn (fun z => L z.1 z.2) (w.sea b ×ˢ uIcc 0 1) := by
    refine RegularOn.mul ?_ (hf.ofReal.mono (prod_mono subset_rfl (subset_univ _)))
    unfold cchar
    fun_prop

  obtain ⟨_, hs, d⟩ := ht
  have o := w.isOpen_sea b
  exact norm_le_zero_iff.mp (hw.extrapolate
    (hL.intervalIntegral_const (f := L) (.of_isOpen o) o.uniqueDiffOn)
    (fun u hu => JetBound.ci (A := C) hL o hu fun x _ =>
      ((JetBound.const _).mul (hj u hu x).ofReal).mono
        (by rw [cchar, norm_wave, one_mul]))
    hs (fun u hu _ => by
      rw [norm_le_zero_iff]
      simpa only [pcf, inv_one, one_smul] using (hg u hu).tail hk he) t d)

abbrev ping : 𝓡 → Relay.Ang := Pi.single (M := fun _ => 𝓡) Relay.probe

lemma ping_add (a b : 𝓡) : ping (a + b) = ping a + ping b :=
  Pi.single_add (f := fun _ => 𝓡) Relay.probe a b

lemma ping_regular : Regular ping :=
  RegularOn.id.clm (.single 𝓡 (fun _ => 𝓡) Relay.probe)

lemma cycle_regularOn {g : Deck} {b} {f : Pt → Y} (hf : RegularOn f (g.labels b)) (T) :
    RegularOn (fun z => Deck.cycle f z.1 z.2) (g.labels b ×ˢ T) :=
  hf.comp (.prod RegularOn.id.fst.fst
    (.prod RegularOn.id.fst.snd.fst
      (RegularOn.id.fst.snd.snd.add (RegularOn.after ping_regular RegularOn.id.snd))))
    (fun _ hz => ⟨hz.1.1, hz.1.2.1, trivial⟩)

lemma cycle_periodic {Z : Type} {f : Pt → Z} {t : 𝓡} {x : AsymptoticVector3}
    (hp : ∀ θ, f (t, x, θ + ping 1) = f (t, x, θ)) (θ) :
    Function.Periodic (Deck.cycle f (t, x, θ)) 1 := by
  intro ξ
  change f (t, x, θ + ping (ξ + 1)) = _
  rw [ping_add, ← add_assoc, hp]
  rfl

variable [Params]

lemma cycle_per {g : Deck} {b h} {f : Pt → Y} (hf : g.Symbol b h f)
    {z} (hz : z ∈ g.labels b) : Function.Periodic (Deck.cycle f z) 1 := by
  obtain ⟨t, x, θ⟩ := z
  refine cycle_periodic (fun η => ?_) θ
  have e := hf.periodic Relay.probe (t, x, η) ⟨hz.1, hz.2.1, trivial⟩
  change f (t + 0, x + 0, _) = _ at e
  rwa [add_zero, add_zero] at e

/-- Standard harmonics along probe signal. -/
structure Hem (g : Deck) (f : PacketField) : Prop extends Shawl g f where
  tame : ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ i,
    StdBandR (fun ξ => Deck.cycle f (t, x, θ) ξ i)

variable {g : Deck} {f : PacketField}

lemma Hem.vector (hf : Hem g f) (w : Season g) :
    ∀ᶠ b in atTop, g.Vector b b f := by
  filter_upwards [hf.shaded w, hf.symbol w] with b sh sb
  refine ⟨sb, ?_⟩
  rintro ⟨t, x, θ⟩ ⟨ht, hx, _⟩ i
  obtain ⟨_, j⟩ := sh.timeJet
  refine through_band sh.full (F := fun u ξ => Deck.cycle f (u, x, θ) ξ i)
    ?_ (fun u hu ξ => (j (x, θ + ping ξ) ⟨hx, trivial⟩ u hu).apply i) ?_
    (fun u hu => hf.tame u hu x hx θ i) t ht

  · exact ((cycle_regularOn sh.reg univ).apply i).comp
      (f := fun z : 𝓡 × 𝓡 => ((z.1, x, θ), z.2))
      (.prod (.prod RegularOn.id.fst (.const _)) RegularOn.id.snd)
      (fun _ hz => ⟨⟨hz.1, hx, trivial⟩, hz.2⟩)
  · exact fun u hu ξ => congrFun (cycle_per sb (z := (u, x, θ)) ⟨hu, hx, trivial⟩ ξ) i

lemma Hem.of_vector {b h} (hf : g.Vector b h f) : Hem g f where
  toShawl := .of_symbol hf.toSymbol
  tame t ht x hx θ := hf.tame (t, x, θ) ⟨g.span_subset_sea b ht, hx, trivial⟩

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
