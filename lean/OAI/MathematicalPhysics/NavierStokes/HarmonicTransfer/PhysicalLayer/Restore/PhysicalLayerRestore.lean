module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Statement
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.Stress.Direction

/-!
# Verification criteria under restoration of slot units

`Trial.promote` restores slot units from terminal units. We check verbatim
that the dynamic criterion (`dynamic`) is preserved, and that the
SceneTag costs (`tag`) are controlled by fixed powers of the old costs
(taking them large enough for the unit changes themselves).

The maps from slot to terminal are `earlier` on base parameters,
`label` in the chart (no spatial scaling) and `lab` in lab space.
Since these are affine equivalences, we can and do prove all the
derivative transformations as global identities with no hypotheses.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalLayer.Restore

open Set Filter Analysis.AsymptoticField Slot Trial
open scoped Topology Matrix FastCol

variable [Scale]
variable {T : Trial} {s : Spot}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-! ## Scaling identities -/

theorem dirDerivWithin_rebase (m : AsymptoticVector3 ≃L[𝓡] AsymptoticVector3)
    (f : Spot → E) (s d : Spot) :
    dirDerivWithin univ d (fun z => f (earlier z.1, m z.2)) s =
      dirDerivWithin univ ((hStar⁻¹ * d.1.1, d.1.2), m d.2) f (earlier s.1, m s.2) := by
  let time := Units.mk0 hStar⁻¹ (inv_ne_zero hStar_pos.ne') • ContinuousLinearEquiv.refl 𝓡 𝓡
  let e := (time.prodCongr (.refl _ 𝓡)).prodCongr m
  have he (z : Spot) : (earlier z.1, m z.2) = e (z + -dt) := by
    change _ = ((hStar⁻¹ * (z.1.1 + -1), z.1.2 + -0), m (z.2 + -0))
    simp [earlier, term, sub_eq_add_neg, div_eq_inv_mul]
  simp only [he]
  refine (dirDerivWithin_comp_add_right (x := s) (f ∘ e) (-dt) d).trans ?_
  rw [dirDerivWithin_univ, dirDerivWithin_univ, e.comp_right_fderiv]
  rfl

theorem dirDerivWithin_label (f : Spot → E) (s d) :
    dirDerivWithin univ d (fun z => f (label z)) s =
      dirDerivWithin univ ((hStar⁻¹ * d.1.1, d.1.2), d.2) f (label s) :=
  dirDerivWithin_rebase (.refl _ _) f s d

theorem dirDerivWithin_spatial (f : Spot → E) (s w) :
    dirDerivWithin univ (0, w) (fun z => f (label z)) s = dirDerivWithin univ (0, w) f (label s) := by
  rw [dirDerivWithin_label]
  simp; rfl

theorem dirDerivWithin_scaled (f : Spot → E) (c : 𝓡) (s w) :
    dirDerivWithin univ (0, w) (fun z => c • f (label z)) s =
      c • dirDerivWithin univ (0, w) f (label s) := by
  rw [dirDerivWithin_smul_post, dirDerivWithin_spatial]

theorem speed (f : Spot → E) (s) :
    dirDerivWithin univ dt (f ∘ label) s = hStar⁻¹ • dirDerivWithin univ dt f (label s) := by
  refine (dirDerivWithin_label f _ _).trans ?_
  rw [← dirDerivWithin_smul_dir]
  simp [dt]

theorem earlier_regular : Regular earlier :=
  ((RegularOn.id.fst.sub (.const 1)).div_const _).prod RegularOn.id.snd

theorem label_regular : Regular label :=
  (earlier_regular.comp RegularOn.id.fst (mapsTo_univ ..)).prod RegularOn.id.snd

variable [Params]

theorem D (f : Spot → E) (s) :
    T.promote.D (fun z => f (label z)) s = hStar⁻¹ • T.D f (label s) := by
  unfold Trial.D
  rw [dirDerivWithin_label, ← dirDerivWithin_smul_dir]
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
  rfl

theorem D_scaled (f : Spot → E) (c : 𝓡) (s) :
    T.promote.D (fun z => c • f (label z)) s = (c / hStar) • T.D f (label s) := by
  rw [div_eq_mul_inv, mul_smul, ← D]
  exact dirDerivWithin_smul_post ..

/-- Particle velocity transformation (chart coordinates). -/
public theorem vel (s) : T.promote.V s = vStar • T.V (label s) :=
  D_scaled (T := T) T.Y rStar s

theorem axis_Y (s w) :
    dirDerivWithin univ (0, w) T.promote.Y s = rStar • dirDerivWithin univ (0, w) T.Y (label s) :=
  dirDerivWithin_scaled T.Y _ s w

theorem axis_p (s w) :
    dirDerivWithin univ (0, w) T.promote.p s = vStar ^ 2 * dirDerivWithin univ (0, w) T.p (label s) :=
  dirDerivWithin_scaled T.p (vStar ^ 2) s w

/-- Strand field transformation (chart coordinates). -/
public theorem strand (s) : T.promote.strand s = rStar • T.strand (label s) :=
  axis_Y s _

theorem J : T.promote.J = fun s => (rStar ^ 3) • T.J (label s) := by
  funext s
  let f (x) := T.Y (earlier s.1, x)
  change (jacobianWithin univ (fun x => rStar • f x) s.2).det = _
  rw [jacobianWithin_smul_left, Matrix.det_smul]
  rfl

theorem div_v (s) : divX T.promote.v s = hStar⁻¹ * divX T.v (label s) :=
  cdiv_smul_post (fun x => T.v (earlier s.1, x)) hStar⁻¹ _

theorem unit_scale (x) : unitVec (rStar • x) = unitVec x :=
  Raw.dir_smul rStar_pos x

theorem tension (s) : T.promote.tension s = T.tension (label s) := by
  have e : unitVec ∘ T.promote.strand = fun z => (unitVec ∘ T.strand) (label z) :=
    funext fun _ => by rw [Function.comp_apply, strand, unit_scale]; rfl
  rw [Trial.tension, e, dirDerivWithin_spatial]
  rfl

def shrink : AsymptoticVector3 ≃L[𝓡] AsymptoticVector3 :=
  Units.mk0 rStar⁻¹ (inv_ne_zero rStar_pos.ne') • ContinuousLinearEquiv.refl 𝓡 AsymptoticVector3

theorem Vvac (s) : T.promote.Vvac s = vStar • T.Vvac (lab s) :=
  (smul_add ..).symm

theorem vacuum_acc (s) :
    dirDerivWithin univ ((1, 0), T.promote.Vvac s) T.promote.Vvac s =
      (vStar / hStar) • dirDerivWithin univ ((1, 0), T.Vvac (lab s)) T.Vvac (lab s) := by
  have h (x) : shrink (vStar • x) = hStar⁻¹ • x := by
    change rStar⁻¹ • ((rStar / hStar) • x) = _
    rw [div_eq_mul_inv, mul_smul, inv_smul_smul₀ rStar_pos.ne']
  rw [funext Vvac, dirDerivWithin_smul_post, div_eq_mul_inv, mul_smul]
  congr 1
  rw [← dirDerivWithin_smul_dir]
  refine (dirDerivWithin_rebase shrink _ _ _).trans ?_
  simp only [h, mul_one, Prod.smul_mk, mul_zero, smul_eq_mul]
  rfl

open CrossMatrix in
theorem harmonic {f : Spot → AsymptoticVector3} (h : HarmonicAt f (lab s)) :
    HarmonicAt (fun z => vStar • f (lab z)) s := by
  let g x := f (earlier s.1, x)
  let quiet (M : AsymptoticMatrix3) := M.trace = 0 ∧ axial M = 0
  change quiet (jacobianWithin univ (fun x => vStar • g (rStar⁻¹ • x)) s.2)
  rw [jacobianWithin_smul_left, jacobianWithin_comp_smul, smul_smul]
  change quiet (jacobianWithin univ g (rStar⁻¹ • s.2)) at h
  simp only [quiet, Matrix.trace_smul, axial_smul, h.1, h.2, smul_zero, and_self]

/-! ## Passing the equations and geometry to slot units -/

theorem dot_balance {x y : AsymptoticVector3} {p} (h : x ⬝ᵥ y + p = 0) :
    ((vStar / hStar) • x) ⬝ᵥ (rStar • y) + vStar ^ 2 * p = 0 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    show vStar / hStar * rStar = vStar ^ 2 by unfold vStar; ring,
    ← mul_add, h, mul_zero]

theorem equations (e : T.EquationsAt (label s)) : T.promote.EquationsAt s := by
  constructor
  · rw [J, D_scaled, div_v, eq_neg_of_add_eq_zero_left e.continuity]
    simp only [smul_eq_mul]
    ring
  · intro i
    have hc : T.promote.coeff s.1 = (vStar / hStar) * T.coeff (label s).1 := rfl
    rw [funext vel, D_scaled, tension, hc, mul_smul, ← smul_sub, ax, axis_Y, axis_p]
    exact dot_balance (e.momentum i)
  · change T.promote.D (fun z => T.w (label z)) s = _
    rw [D, e.transported]
    exact (dirDerivWithin_scaled T.v _ _ _).symm
  · change (hStar⁻¹ • T.v (label s)) 2 * dirDerivWithin univ 1 T.a ((label s).2 2) = 0
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, e.weight, mul_zero]
  · change (hStar⁻¹ • T.v (label s)) 2 * dirDerivWithin univ 1 T.cut ((label s).2 2) = 0
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, e.cutoff, mul_zero]

theorem world (hs : s ∈ T.promote.world) : lab s ∈ T.world := ⟨hs.1, trivial⟩

theorem vacuum (hs : s ∈ T.promote.vacuum) : lab s ∈ T.vacuum := by
  rcases s with ⟨p, x⟩
  refine ⟨world hs.1, ?_⟩
  rintro ⟨⟨q, y⟩, hy, he⟩
  have hq : q = earlier p := congrArg Prod.fst he
  subst q
  apply hs.2
  refine ⟨(p, y), hy, Prod.ext rfl ?_⟩
  change rStar • T.Y (earlier p, y) = x
  have hv : T.Y (earlier p, y) = rStar⁻¹ • x := congrArg Prod.snd he
  rw [hv, smul_inv_smul₀ rStar_pos.ne']

theorem lab_place (s : Spot) : lab (T.promote.place s) = T.place (label s) :=
  Prod.ext rfl (inv_smul_smul₀ rStar_pos.ne' _)

theorem label_dx (s : Spot) : label (s + T.promote.dx) = label s + T.dx :=
  Prod.ext (by simp [label, Slab.dx]) rfl

omit [Params] in
theorem label_da (s : Spot) : label (s + Slab.da) = label s + Slab.da :=
  Prod.ext (by simp [label, Slab.da]) rfl

theorem periodic {U : Type} {f : Spot → U} (h : T.Periodic f) {I : Type} (k : U → I) :
    T.promote.Periodic (fun z => k (f (label z))) where
  meridian _ hs := by rw [label_dx, h.meridian _ hs]
  angle _ hs := by rw [label_da, h.angle _ hs]

theorem reg_label {E₀ : ℕ → Type} [Model E E₀] {f : Spot → E} (h : RegularOn f T.full) :
    RegularOn (f ∘ label) T.promote.full :=
  h.comp (label_regular.mono (subset_univ _)) (fun _ hs => hs)

theorem atlas (h : Atlas T.toSlab) : Atlas T.promote.toSlab where
  top_pos := h.top_pos
  period_pos := h.period_pos
  levels_open := h.levels_open
  cover := h.cover
  base_open := h.base_open.preimage (continuousOn_univ.mp earlier_regular.continuousOn)
  regular := (RegularOn.const _).smul (reg_label h.regular)
  nonsingular _ hs := by
    rw [J]
    exact mul_ne_zero (pow_ne_zero _ rStar_pos.ne') (h.nonsingular _ hs)
  periodic := periodic h.periodic (rStar • ·)
  embedded := by
    intro p x y hx hy he
    have hd := h.embedded (t := earlier p) (x := x) (y := y) hx hy
      (smul_right_injective _ rStar_pos.ne' he)
    exact ⟨hd.meridian, hd.angle, hd.height⟩

theorem interior (g : Interior T) : Interior T.promote where
  toAtlas := atlas g.toAtlas
  vReg := (RegularOn.const _).smul (reg_label g.vReg)
  pReg := (RegularOn.const _).mul (reg_label g.pReg)
  wReg := reg_label g.wReg
  vPeriodic := periodic g.vPeriodic (hStar⁻¹ • ·)
  wPeriodic := periodic g.wPeriodic id
  equations _ hs := equations (g.equations _ hs)
  aReg := g.aReg
  cutReg := g.cutReg
  buffer := g.buffer
  edge := g.edge
  coeffReg := (RegularOn.const _).mul
    (g.coeffReg.comp (earlier_regular.mono (subset_univ _)) (fun _ hs => hs))

theorem lab_regular : Regular lab :=
  (earlier_regular.comp RegularOn.id.fst (mapsTo_univ ..)).prod
    ((RegularOn.const _).smul RegularOn.id.snd)

theorem scene (g : Scene T) : Scene T.promote where
  toInterior := interior g.toInterior
  incidentReg := (RegularOn.const _).smul
    (g.incidentReg.comp (lab_regular.mono (subset_univ _)) (fun _ => world))
  incident s hs := by
    apply harmonic
    rw [lab_place]
    exact g.incident _ hs
  vacuumReg := by
    obtain ⟨S, ho, hi, hr⟩ := g.vacuumReg
    exact ⟨lab ⁻¹' S, ho.preimage (continuousOn_univ.mp lab_regular.continuousOn),
      (fun _ hz => hi (vacuum hz)),
      (RegularOn.const _).smul (hr.comp (lab_regular.mono (subset_univ _)) (fun _ hs => hs))⟩
  vacuum _ hs := harmonic (g.vacuum _ (vacuum hs))
  decay p hp := by
    have hd := g.decay (earlier p) hp
    have := (hd.comp shrink.antilipschitz.tendsto_cobounded).const_smul vStar
    rw [smul_zero] at this
    exact this

/-! ## Dynamic criterion -/

variable {t₀ : 𝓡}

omit [Params] in
theorem launch (ht : s.1.1 = slot t₀) : (label s).1.1 = t₀ := by
  change term _ = _
  rw [ht, term_slot]

theorem forward {F : Spot → AsymptoticVector3} (g : T.HasForward t₀ F) :
    T.promote.HasForward (slot t₀) (F ∘ label) where
  regular := reg_label g.regular
  maps s hs := g.maps (label s) hs
  boundary s hs := g.boundary (label s) hs
  periods := periodic g.periods id
  start s hs ht := g.start (label s) hs (launch ht)
  speed s hs := by
    rw [speed, g.speed _ hs]
    rfl
  covers s hs := g.covers (label s) hs

theorem closed (hc : T.ClosedAt (label s)) : T.promote.ClosedAt s := by
  intro i j
  rw [funext vel]
  specialize hc i j
  unfold ax at hc
  simp only [ax, dirDerivWithin_scaled, axis_Y, smul_dotProduct, dotProduct_smul, hc]

/-- Dynamic criterion passes to slot units. -/
public theorem dynamic (d : Dynamic T t₀) : Dynamic T.promote (slot t₀) where
  toScene := scene d.toScene
  interval p hp t ht := by
    have hm := term_mono.mapsTo_uIcc ht
    rw [term_slot] at hm
    exact d.interval (earlier p) hp _ hm
  forward := d.forward.elim fun _ g => ⟨_, forward g⟩
  angular _ hs ht := d.angular _ hs (launch ht)
  symmetric s hs ht := by
    have he := d.symmetric _ hs (launch ht)
    rw [ax] at he ⊢
    rw [J, dirDerivWithin_scaled, he, smul_zero]
  agrees s hs ht := by
    rw [vel, Vvac, lab_place, d.agrees _ hs (launch ht)]
  closed s hs ht := by
    have hm := d.closed _ hs (launch ht)
    filter_upwards [(label_regular.regAt univ_mem).diff.continuousAt.eventually hm] with z hz hi ht
    exact closed (hz hi (launch ht))
  kinematic s hs := by
    obtain ⟨w, hw, he⟩ := d.kinematic (label s) hs
    refine ⟨hStar⁻¹ • w, by rw [Pi.smul_apply, hw, smul_zero], ?_⟩
    rw [vel, Vvac, lab_place, ← smul_sub, he, axis_Y,
      show (0, hStar⁻¹ • w) = hStar⁻¹ • ((0 : 𝓡 × 𝓡), w) by simp, dirDerivWithin_smul_dir, smul_smul]
    rfl
  dynamic s hs i hi := by
    rw [vacuum_acc, lab_place, ax, axis_Y, axis_p]
    exact dot_balance (d.dynamic _ hs i hi)

/-! ## Cost tags -/

open Vortex

variable {A B D : ℝ}

omit [Params] in
theorem label_price (ha : 1 ≤ A) (hd : 0 < D)
    (hh : ‖hStar⁻¹‖ ≤ A) (hb : A ^ 2 ≤ B) (s) :
    PositiveOrderJetBound (priceDirs B D) label s (priceDirs A D) := by
  have hp := zero_lt_one.trans_le ha
  refine .of_dirDerivWithin_const (label_regular.regAt univ_mem) (.inr (price_zero hp hd.le)) ?_
  refine fun v hv => ⟨_, ?_, funext fun z => (dirDerivWithin_label id z v).trans
    (dirDerivWithin_id_univ _)⟩
  have hBA : A ≤ B := (le_self_pow₀ ha (by decide)).trans hb
  have hu := price_mem.mp (priceDirs_subset hp hBA le_rfl hd.le hv)
  have hk := price_mem.mp (priceDirs_subset (pow_pos hp _) hb le_rfl hd.le hv)
  refine price_mem.mpr ⟨?_, hu.2⟩
  dsimp only
  rw [norm_mul]
  refine (mul_le_mul hh hk.1 (norm_nonneg _) hp.le).trans (le_of_eq ?_)
  field_simp

omit [Params] in
theorem label_scale {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀] {f : Spot → E} {c : 𝓡}
    (hb : A ^ 3 ≤ B)
    (hl : PositiveOrderJetBound (priceDirs B D) label s (priceDirs A D))
    (hf : JetBound (priceDirs A D) f (label s) A) (hc : ‖c‖ ≤ A ^ 2) :
    JetBound (priceDirs B D) (fun z => c • f (label z)) s B :=
  (((JetBound.const c).mono hc).smul (hf.comp hl)).mono ((pow_succ _ _).symm.le.trans hb)

/-- Chart costs pass to slot units. -/
public theorem tag {p : 𝓡 × 𝓡} (hh : ‖hStar⁻¹‖ ≤ A) (hi : ‖rStar⁻¹‖ ≤ A) (hr : ‖rStar‖ ≤ A)
    (hb : A ^ 10 ≤ B) (g : SceneTag A D T (earlier p)) :
    SceneTag B D T.promote p := by
  have hp := zero_lt_one.trans_le g.large
  have hk (k : ℕ) (he : k ≤ 10) : A ^ k ≤ B :=
    (pow_le_pow_right₀ g.large he).trans hb
  have ha : A ≤ B := (pow_one A).symm.le.trans (hk 1 (by decide))
  have hl := label_price g.large g.pos hh (hk 2 (by decide))
  have hlo : A⁻¹ ≤ ‖rStar‖ := by
    simpa only [norm_inv, inv_inv] using inv_anti₀
      (norm_pos_iff.mpr (inv_ne_zero rStar_pos.ne')) hi
  have hr2 : ‖rStar‖ ≤ A ^ 2 := hr.trans (le_self_pow₀ g.large (by decide))
  have hv : ‖vStar‖ ≤ A ^ 2 := by
    rw [Slot.vStar, div_eq_mul_inv, norm_mul, sq]
    exact mul_le_mul hr hh (norm_nonneg _) hp.le
  exact {
    large := g.large.trans ha
    pos := g.pos
    jac x hx := by
      simp only [J, smul_eq_mul, norm_mul, norm_pow]
      apply (inv_anti₀ (by positivity) (hk 4 (by decide))).trans
      rw [← inv_pow, show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hlo _)
        (g.jac x hx) (by positivity) (by positivity)
    lower x hx := by
      rw [strand, norm_smul]
      apply (inv_anti₀ (by positivity) (hk 2 (by decide))).trans
      rw [← inv_pow, sq]
      exact mul_le_mul hlo (g.lower x hx) (by positivity) (norm_nonneg _)
    y := fun x hx => label_scale (hk 3 (by decide)) (hl (p, x)) (g.y x hx) hr2
    vel := by
      rw [funext vel]
      exact fun x hx => label_scale (hk 3 (by decide)) (hl (p, x)) (g.vel x hx) hv
    strand := by
      rw [funext strand]
      exact fun x hx => label_scale (hk 3 (by decide)) (hl (p, x)) (g.strand x hx) hr2
    a := fun x hx => ((g.a x hx).comp (f := label) (hl (p, x))).mono ha
    cut := fun x hx => ((g.cut x hx).comp (f := label) (hl (p, x))).mono ha
  }

end HarmonicTransfer.PhysicalLayer.Restore

end

end OAI.MathematicalPhysics.NavierStokes
