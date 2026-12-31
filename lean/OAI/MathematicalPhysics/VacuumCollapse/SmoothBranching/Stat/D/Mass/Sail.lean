module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MassAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatDMassIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Polar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Mass symbol regularity (V.D6)

First we check joint frequency deformations, then the cost and
regularity of the actual mass. Includes the proof of
`ForceTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow

set_option autoImplicit false

/-!
# Joint deformations on the wave cone

We bound the cost of the short principal symbol under moving
two spatial inputs together on their respective root sheets.

The sharp Face estimate takes as input that such a motion respects
the size of the spacetime sum through jets. We prove this:

* For the same sheet, evaluate the sum against the metric conormal
  (the inverse metric applied to the time covector), getting two
  numbers of the same sign, each individually detecting size.
* For opposite sheets, polarize the two null identities to control
  the time component. See `wav_diff`, `Sail.diff`.
* `Face.Smooth.frame` gives the resulting symbol cost through jets
  when deforming both spatial frequencies linearly together.

We also prepare two uses of a certain jet cost algebra:

* `hammer` is the hit integrand with the two face arrays explicit;
  `hammer_jets` bounds it from jet inputs.
* `Twin` for estimating stability to negligible error via first derivatives;
  `hammer_twin` obtained using `hammer_jets`.

`Medium` and `source` connect back to background and polarizations.
-/

noncomputable section

section
open SmoothBranching.Extensions
open scoped MGrow

open Ultra _root_.Filter Bichar _root_.Matrix EAlg
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

private theorem wav_diff {g : Mat 4 4} (hg : Sliced g)
    {u v : V 3} (hu : u ≠ 0) (hv : v ≠ 0) :
    let t := g⁻¹ *ᵥ (wav g u + wav g v)
    wav g u - wav g v = tx (-(sp t ⬝ᵥ (u - v)) / t 0) (u - v) := by
  intro t
  let d := wav g u - wav g v
  have h : t ⬝ᵥ d = 0 := by
    rw [dotProduct_comm]
    change bil g⁻¹ (wav g u - wav g v) (wav g u + wav g v) = _
    rw [bil_sub_left, bil_add_right, bil_add_right, (wav_spec hg hu).null, (wav_spec hg hv).null,
      zero_add, add_zero, bil_comm hg.isSymm.inv, sub_self]
  have ht : t 0 < 0 := by
    rw [show t 0 = aff g u + aff g v by simp [t, aff, mulVec_add]]
    exact add_neg (aff_neg hg hu) (aff_neg hg hv)
  have hd : sp d = u - v := by rw [show sp d = sp (wav g u) - sp (wav g v) by rfl, sp_wav, sp_wav]
  rw [← tx_sp d, hd, dot_tx] at h
  change d = _
  rw [← tx_sp d, hd]
  congr 1
  rw [eq_div_iff ht.ne]
  simpa [mul_comm] using eq_neg_of_add_eq_zero_left h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
public theorem nz {b : Budget} {ξ : Hy E} (hξ : ‖ξ‖ ≐[b] 1) : Ev (ξ ≠ 0) :=
  (show Ev (‖ξ‖ ≠ 0) by ugrow [hξ]).mono fun h => norm_ne_zero_iff.mp h

/-- Metric plot about a halo center. -/
public structure Air (b : Budget) (g : Hy (E → Mat 4 4)) : Prop where
  halo : Halo 2 {m | Sliced m} (g 0)
  jets : AllJetAt b 1 g 0
  good : Ev (∀ᶠ z in 𝓝 0, Sliced (g z))
  budget : sharp ≤ b

/-- Nonzero spatial frequency plot respecting its central size through jets. -/
public structure Sail (b : Budget) (u : Hy (E → V 3)) : Prop where
  ne : Ev (u 0 ≠ 0)
  jets : AllJetAt b ‖u 0‖ u 0

variable {b : Budget} {g : Hy (E → Mat 4 4)} {u v : Hy (E → V 3)}

public theorem Sail.unit (h : Sail b u) :
    AllJetAt b 1 (fun z => ‖u 0‖⁻¹ • u z) 0 := by jgrow [h.jets]

public theorem unit_halo {κ : Hy (V 3)} (hκ : Ev (κ ≠ 0)) :
    Halo 2 {z | z ≠ 0} (‖κ‖⁻¹ • κ) := by
  have h : ‖‖κ‖⁻¹ • κ‖ ≐[sharp] 1 := by vgrow [hκ]
  exact (Halo.univ_of_norm h.1).punctured h.2

public theorem Sail.out (hg : Air b g) (h : Sail b u) :
    AllJetAt b ‖u 0‖ (fun z => wav (g z) (u z)) 0 := by
  have hw := (hg.jets.prodMk h.unit).comp_left
    (((hg.halo.prod (unit_halo h.ne)).allJetAt (f := Function.uncurry wav)
      (fun _ hp => cd_wav hp.1 hp.2)).mono_budget hg.budget)
  have hj := hw.const_smul (show ‖u 0‖ ≲[b] ‖u 0‖ from .refl _)
  refine (hj.mono (B := ‖u 0‖) (by ugrow [])).congr ?_
  filter_upwards [h.ne] with _ hn
  exact .of_forall fun z => by
    dsimp only [Function.uncurry]
    rw [← wav_smul _ _ (norm_nonneg _), smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

public theorem Sail.size (hg : Air b g) (h : Sail b u) :
    ‖wav (g 0) (u 0)‖ ≐[b] ‖u 0‖ := by
  have : Ev (‖u 0‖ ≤ ‖wav (g 0) (u 0)‖) := by
    filter_upwards with _
    simpa only [sp_wav] using norm_sp_le (wav (g 0) (u 0))
  exact ⟨(h.out hg).val, by ugrow [this]⟩

private theorem Sail.recovers (hg : Air b g) (h : Sail b u) :
    ‖u 0‖ ≲[b] aff (g 0) (u 0) := by
  have hb := (((hg.halo.prod (unit_halo h.ne)).allJetAt
    (f := fun z => (aff z.1 z.2)⁻¹)
    (by
      rintro ⟨m, v⟩ ⟨hm, hv⟩
      refine ContDiffAt.fun_inv ?_ ?_
      · exact cd_aff hm hv
      · exact (aff_neg hm hv).ne)).mono_budget hg.budget).val
  have hEq : Ev (aff (g 0) (‖u 0‖⁻¹ • u 0) = ‖u 0‖⁻¹ * aff (g 0) (u 0)) :=
    .of_forall (aff_smul _ _ (inv_nonneg.mpr (norm_nonneg _)))
  have hn : Ev (aff (g 0) (u 0) < 0) := by
    filter_upwards [hg.good, h.ne] with _ hg hn
    exact aff_neg hg.self_of_nhds hn
  ugrow [hb, hEq, hn]

private theorem plus (hg : Air b g) (hu : Sail b u) (hv : Sail b v) :
    AllJetAt b (‖u 0‖ + ‖v 0‖) (fun z => wav (g z) (u z) + wav (g z) (v z)) 0 := by
  jgrow [hu.out hg, hv.out hg]

private theorem denom (hg : Air b g) (hu : Sail b u) (hv : Sail b v) :
    ‖u 0‖ + ‖v 0‖ ≲[b] ((g 0)⁻¹ *ᵥ (wav (g 0) (u 0) + wav (g 0) (v 0))) 0 := by
  simp only [mulVec_add, Pi.add_apply]
  change _ ≲[b] aff (g 0) (u 0) + aff (g 0) (v 0)
  have hm : Ev (Sliced (g 0)) := hg.good.mono fun h => h.self_of_nhds
  have hnu : Ev (aff (g 0) (u 0) < 0) := (hm.and hu.ne).mono fun h => aff_neg h.1 h.2
  have hnv : Ev (aff (g 0) (v 0) < 0) := (hm.and hv.ne).mono fun h => aff_neg h.1 h.2
  ugrow [hu.recovers hg, hv.recovers hg, hnu, hnv]

private theorem Air.inv (hg : Air b g) :
    AllJetAt b 1 (fun z => (g z)⁻¹) 0 := by
  exact hg.jets.comp_left ((hg.halo.allJetAt (f := fun m => m⁻¹)
    (fun _ hm => contDiffAt_id.matrix_inv (Lorentz.det_ne (Sliced.toLorentz hm)))).mono_budget
    hg.budget)

public theorem Sail.sum (hg : Air b g) (hu : Sail b u) (hv : Sail b v) :
    AllJetAt b ‖wav (g 0) (u 0) + wav (g 0) (v 0)‖
      (fun z => wav (g z) (u z) + wav (g z) (v z)) 0 := by
  let w : Hy (V 4) := wav (g 0) (u 0) + wav (g 0) (v 0)
  have h : ‖((g 0)⁻¹ *ᵥ w) 0‖ ≲[b] 1 * ‖w‖ :=
    ((AllJetAt.bilinear mulVecB hg.inv (.const (c := w) (.refl _))).apply 0).val
  exact (plus hg hu hv).mono ((denom hg hu hv).trans (by ugrow [h]))

public theorem Sail.diff (hg : Air b g) (hu : Sail b u) (hv : Sail b v) {A : Hy ℝ}
    (hd : AllJetAt b A (fun z => u z - v z) 0) :
    AllJetAt b A (fun z => wav (g z) (u z) - wav (g z) (v z)) 0 := by
  let t : Hy (E → V 4) := fun z => (g z)⁻¹ *ᵥ (wav (g z) (u z) + wav (g z) (v z))
  let C : Hy ℝ := ‖u 0‖ + ‖v 0‖
  have ht : AllJetAt b C t 0 :=
    (AllJetAt.bilinear mulVecB hg.inv (plus hg hu hv)).mono (by unfold C; ugrow [])
  have hn : AllJetAt b (C*A) (fun z => sp (t z) ⬝ᵥ (u z - v z)) 0 :=
    .bilinear dotProductB (ht.map (spCLM 3)) hd
  have htime : AllJetAt b A (fun z => -(sp (t z) ⬝ᵥ (u z - v z)) / t z 0) 0 := by
    have : C ≲[b] t 0 0 := denom hg hu hv
    have hc : Ev (0 < C) := hu.ne.mono fun h => add_pos_of_pos_of_nonneg
      (norm_pos_iff.mpr h) (norm_nonneg _)
    jgrow [hn, ht.apply 0, this, hc]
  refine ((htime.prodMk hd).map (txCLE 3)).congr ?_
  filter_upwards [hu.ne, hv.ne, (hu.jets 0).cd, (hv.jets 0).cd, hg.good]
    with _ hu hv cu cv hg
  filter_upwards [cu.continuousAt.eventually_ne hu, cv.continuousAt.eventually_ne hv, hg]
    with z hu hv hg
  exact wav_diff hg hu hv

public structure Frame (b : Budget) (S : Hy (E → Mat 3 3)) : Prop where
  center : Ev (S 0 = 1)
  jets : AllJetAt b 1 S 0

namespace Frame

variable {S : Hy (E → Mat 3 3)}

public theorem at_center (h : Frame b S) (ξ : Hy (V 3)) :
    Ev (S 0 *ᵥ ξ = ξ) := by
  filter_upwards [h.center] with _ hc
  rw [hc, one_mulVec]

public theorem move (h : Frame b S) (ξ : Hy (V 3)) :
    AllJetAt b ‖ξ‖ (fun z => S z *ᵥ ξ) 0 :=
  (AllJetAt.bilinear mulVecB h.jets (.const (c := ξ) (.refl _))).mono (by ugrow [])

public theorem sail (h : Frame b S) {ξ : Hy (V 3)} (hξ : Ev (ξ ≠ 0)) :
    Sail b (fun z => S z *ᵥ ξ) where
  ne := ((h.at_center ξ).and hξ).mono fun h => h.1.symm ▸ h.2
  jets := (h.move ξ).mono (by vgrow [h.at_center ξ])

end Frame

/-- Flip a frequency if `false`. -/
@[expose] public def signed {F : Type*} [Neg F] (r : Bool) (y : F) : F :=
  if r then y else -y

public theorem norm_signed {F : Type*} [SeminormedAddCommGroup F] (r : Bool) (y : F) :
    ‖signed r y‖ = ‖y‖ := by cases r; exact norm_neg _; rfl

public theorem sp_signed_wav (g : Mat 4 4) (r : Bool) (v : V 3) :
    sp (signed r (wav g v)) = signed r v := by
  cases r
  · change -sp (wav g v) = -v
    rw [sp_wav]
  · exact sp_wav ..

public theorem Sail.wjet (hg : Air b g) (hu : Sail b u) :
    AllJetAt b ‖wav (g 0) (u 0)‖ (fun z => wav (g z) (u z)) 0 :=
  (hu.out hg).mono (hu.size hg).2

public theorem Sail.sjet (hg : Air b g) (hu : Sail b u) (r : Bool) :
    AllJetAt b ‖signed r (wav (g 0) (u 0))‖
      (fun z => signed r (wav (g z) (u z))) 0 := by
  simp only [norm_signed]
  cases r
  · exact (hu.wjet hg).neg
  · exact hu.wjet hg

public theorem Sail.both (hg : Air b g) (hu : Sail b u) (hv : Sail b v)
    (hd : AllJetAt b ‖u 0 - v 0‖ (fun z => u z - v z) 0) (r : Bool) :
    AllJetAt b ‖wav (g 0) (u 0) + signed r (wav (g 0) (v 0))‖
      (fun z => wav (g z) (u z) + signed r (wav (g z) (v z))) 0 := by
  cases r
  · simp only [signed, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
    exact (hu.diff hg hv hd).mono (.of_le (.of_forall (norm_nonneg _)) (by
      filter_upwards with _
      simpa [sp_sub] using norm_sp_le (wav (g 0) (u 0) - wav (g 0) (v 0))))
  · exact hu.sum hg hv

open Mass.Face Ultra.Face in
public theorem Frame.joint {g : Hy (Params → Mat 4 4)} (hg : Air b g)
    {u : Hy (Params → V 3)} (hu : Sail b u)
    {S : Hy (Params → Mat 3 3)} (hS : Frame b S)
    (hSu : Ev (∀ z, u z = S z *ᵥ u 0))
    {ξ : Hy (V 3)} (hξ : Ev (ξ ≠ 0)) (r : Bool) :
    Joint b (fun z => wav (g z) (u z))
      (fun z => signed r (wav (g z) (S z *ᵥ ξ))) := by
  have hv := hS.sail hξ
  refine ⟨hu.wjet hg, hv.sjet hg r, hu.both hg hv ?_ r, S, hS.jets, hS.center, ?_, ?_⟩
  · refine (hS.move (u 0 - S 0 *ᵥ ξ)).congr ?_
    filter_upwards [hSu, hS.at_center ξ] with _ h e
    exact .of_forall fun z => by dsimp only; rw [e, mulVec_sub, ← h]
  · simpa only [sp_wav]
  · filter_upwards [hS.at_center ξ] with _ e z
    rw [sp_signed_wav, sp_signed_wav, e]
    cases r
    · exact (mulVec_neg _ _).symm
    · rfl

public theorem Sail.frame (h : Sail b u) :
    ∃ S : Hy (E → Mat 3 3), Frame b S ∧ Ev (∀ z, u z = S z *ᵥ u 0) := by
  let d : Hy (V 3) := (rad (u 0) ^ 2)⁻¹ • u 0
  have hd : AllJetAt b (‖u 0‖⁻¹) (fun _ : E => d) 0 := .const (by
    have : Ev (‖u 0‖ ≤ rad (u 0)) := .of_forall (norm_le_rad _)
    unfold d
    vgrow [this])
  refine ⟨fun z => 1 + vecMulVec (u z - u 0) d, ⟨.of_forall (by simp), ?_⟩, ?_⟩
  · refine .add (.const (by ugrow [])) ?_
    have hc := h.jets.sub (.const (c := u 0) (.refl _))
    have hm : AllJetAt b 1 (fun z i j => (u z - u 0) i * d j) 0 :=
      .pi fun i => .pi fun j => ((hc.apply i).mul (hd.apply j)).mono (by ugrow [])
    exact hm
  · filter_upwards [h.ne] with _ hu z
    have hz : d ⬝ᵥ u 0 = 1 := by
      unfold d
      rw [smul_dotProduct, ← rad_sq, smul_eq_mul,
        inv_mul_cancel₀ (pow_ne_zero _ (rad_pos_iff.mpr hu).ne')]
    rw [add_mulVec, one_mulVec, vecMulVec_mulVec, hz, op_smul_eq_smul, one_smul,
      add_sub_cancel]

/-! ## Symbol cost -/

@[expose] public def weight (ξ : V 3) : ℝ := 1 + ‖ξ‖ + ‖ξ‖⁻¹

public theorem one_weight (ξ : Hy (V 3)) : 1 ≲[b] weight ξ := by
  unfold weight
  ugrow []

@[expose] public def pole (κ ξ : V 3) : ℝ := 1 + ‖ξ + κ‖⁻¹

@[expose] public def fee (κ ξ : V 3) : ℝ := weight ξ ^ 3 * pole κ ξ ^ 2

public theorem one_fee (κ ξ : Hy (V 3)) : 1 ≲[b] fee κ ξ := by
  unfold fee pole
  ugrow [one_weight (b := b) ξ]

public theorem pay_fee (κ ξ : Hy (V 3)) :
    tail ξ ^ 15 * weight ξ ^ 8 * fee κ ξ ≲[b] envelope κ ξ := by
  unfold tail fee weight pole envelope falloff
  ugrow []

private theorem loss_bound {k l : Hy (V 4)} {κ ξ : Hy (V 3)}
    (hk : ‖k‖ ≐[b] 1) (hl : ‖l‖ ≐[b] ‖ξ‖)
    (hs : Ev (0 < ‖ξ + κ‖ ∧ ‖ξ + κ‖ ≤ ‖k + l‖)) :
    Face.loss k l ≲[b] fee κ ξ := by
  have h1 : max ‖k‖ ‖l‖ ≲[b] weight ξ := by mgrow [hk, hl] unfolding [weight]
  have h2 : ‖k + l‖⁻¹ ≲[b] pole κ ξ := by unfold pole; ugrow [hs]
  have hw := one_weight (b := b) ξ
  have hp : 1 ≲[b] pole κ ξ := by unfold pole; ugrow []
  have h3 : ‖l‖⁻¹ ≲[b] weight ξ := by unfold weight; ugrow [hl]
  have h4 : (min ‖k‖ (min ‖l‖ ‖k + l‖))⁻¹ ≲[b] weight ξ * pole κ ξ := by
    mgrow [hk, h3, h2, hw, hp]
  unfold Face.loss fee
  ugrow [h1, h2, h4]

namespace Face

private theorem loss_swap (k l : V 4) : loss l k = loss k l := by
  rw [loss, loss, add_comm l k, max_comm, min_left_comm]

public theorem Joint.swap {k l : Hy (Params → V 4)} (h : Joint b k l) : Joint b l k where
  jet_left := h.jet_right
  jet_right := h.jet_left
  jet_sum := by simpa only [add_comm] using h.jet_sum
  spatial := by
    obtain ⟨S,hS,h0,hk,hl⟩ := h.spatial
    exact ⟨S,hS,h0,hl,hk⟩

@[expose] public def both (p : Face) (x k l : V 4) :=
  (p x l k, p x k l)

variable [Freq]

private theorem Smooth.pair {p : Hy Face} (hp : Smooth p)
    (hb : sharp ≤ b) (hub : b ≤ subpow)
    {x : Hy (Params → V 4)} (hx : Ev (x 0 ≠ 0)) (hj : AllJetAt b (rad (x 0)) x 0)
    {k l : Hy (Params → V 4)} (hjnt : Joint b k l)
    {κ ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐ₛ 1)
    (hk : ‖k 0‖ ≐[b] 1) (hl : ‖l 0‖ ≐[b] ‖ξ‖)
    (hs : Ev (0 < ‖ξ + κ‖ ∧ ‖ξ + κ‖ ≤ ‖k 0 + l 0‖)) :
    AllJetAt b (fee κ ξ) (fun z => p.both (x z) (k z) (l z)) 0 := by
  have hloss := loss_bound hk hl hs
  have hs' : Ev (k 0 + l 0 ≠ 0) :=
    hs.mono fun h => norm_pos_iff.mp (h.1.trans_le h.2)
  have hk' : ‖k 0‖ ≐ₛ 1 := by ugrow [hub, hk]
  have hl' : ‖l 0‖ ≐ₛ 1 := by ugrow [hub, hl, hξ]
  have hswap := hp.sharp_jet hb hub hx hl' hk' (by simpa only [add_comm] using hs') hj hjnt.swap
  refine (hswap.mono ?_).prodMk ((hp.sharp_jet hb hub hx hk' hl' hs' hj hjnt).mono hloss)
  simpa only [loss_swap] using hloss

public theorem Smooth.frame {p : Hy Face} (hp : Smooth p)
    {g : Hy (Params → Mat 4 4)} (hg : Air b g) (hub : b ≤ subpow)
    {x : Hy (Params → V 4)} (hx : Ev (x 0 ≠ 0)) (hj : AllJetAt b (rad (x 0)) x 0)
    {u : Hy (Params → V 3)} (hu : Sail b u) (hk : ‖u 0‖ ≐[b] 1)
    {S : Hy (Params → Mat 3 3)} (hS : Frame b S) (hSu : Ev (∀ z, u z = S z *ᵥ u 0))
    {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐ₛ 1) (r : Bool) (hs : Ev (ξ + signed r (u 0) ≠ 0)) :
    AllJetAt b (fee (signed r (u 0)) ξ)
      (fun z => p.both (x z) (wav (g z) (u z)) (signed r (wav (g z) (S z *ᵥ ξ)))) 0 := by
  have hn : Ev (ξ ≠ 0) := nz hξ
  refine hp.pair hg.budget hub hx hj (hS.joint hg hu hSu hn r) hξ ?_ ?_ ?_
  · ugrow [hu.size hg, hk]
  · simp only [norm_signed]
    vgrow [(hS.sail hn).size hg, hS.at_center ξ]
  · filter_upwards [hs, hS.at_center ξ] with _ hs e
    refine ⟨norm_pos_iff.mpr hs, ?_⟩
    refine le_trans ?_ (norm_sp_le _)
    rw [e, sp_add, sp_wav, sp_signed_wav]
    cases r
    · simp only [signed, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg, norm_sub_rev, le_refl]
    · simp [signed, add_comm]

end Face

end

open Ultra Filter Bichar Matrix EAlg
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Algebra costs

Estimate the hit integrand also treating the two face arrays
as independent inputs, for use also in regularity and stability.
-/

@[expose] public section

abbrev Table := SymIx → SymIx → Ten ℝ

def feed (t : Table) (u v : Tone) : Jets ℂ :=
  (Face.run (fun _ _ _ => t) 0 u v).jet

def hammer (i : JetIx) (g : Ten ℝ) (u v : Tone) (t : Table × Table) : Ten ℂ :=
  braid (Jets.const g) (Pi.single i 1) u.jet v.jet (feed t.1 u v + feed t.2 v u)

/-- Cost of a tone plot. -/
structure Runs (b : Budget) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K A : Hy ℝ) (u : Hy (E → Tone)) : Prop where
  k : AllJetAt b K (fun z => (u z).k) 0
  amp : AllJetAt b A (fun z => (u z).amp) 0

end

variable {b : Budget} {K A C L : Hy ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Hy (E → Tone)}

public theorem Runs.jet (hu : Runs b K A u) (hK : 1 ≲[b] K) :
    AllJetAt b (K^2 * A) (fun z => (u z).jet) 0 :=
  Tone.jets hu.k hu.amp hK

public theorem Runs.paired {s : Hy (E → ℝ)} (hK : 1 ≲[b] K)
    (hu : Runs b K K u) (hs : AllJetAt b A s 0) (i : JetIx) :
    Runs b K (A*K^4) (fun z => ((u z).pair i).scale (s z)) where
  k := hu.k
  amp := (jets_csmul (hs.map Complex.ofRealCLM)
    (jets_csmul (((hu.jet hK).apply i).map Complex.conjCLE) hu.amp)).mono (by ugrow [])

private theorem feed_jets (hK : 1 ≲[b] K) (hu : Runs b K A u) (hv : Runs b K C v)
    {t : Hy (E → Table)} (ht : AllJetAt b L t 0) :
    AllJetAt b (K^2 * (A*C*L)) (fun z => feed (t z) (u z) (v z)) 0 := by
  unfold feed
  refine Tone.jets (K := K) (A := A*C*L) ?_ ?_ hK
  · exact hu.k.add hv.k
  · simp only [Face.run]
    exact .sum fun i _ => .sum fun j _ =>
      jets_csmul ((hu.amp.apply i).mul (hv.amp.apply j)) (jets_injectVec ((ht.apply i).apply j))

open scoped ContDiff in
private theorem cubic_cd' (g : Ten ℝ) (hg : Sliced (mat g)) :
    ContDiffAt ℝ ∞ (fun G => cubic (Jets.const G)) g :=
  ((cubic_cd (g := Jets.constL g) hg.det_ne).comp g Jets.constL.contDiff.contDiffAt).of_le le_top

public theorem hammer_jets (hK : 1 ≲[b] K) (hL : 1 ≲[b] L)
    (hu : Runs b K A u) (hv : Runs b K C v)
    {t : Hy (E → Table × Table)} (ht : AllJetAt b L t 0)
    {g : Hy (E → Ten ℝ)} (hg : Halo 2 {a | Sliced (mat a)} (g 0))
    (hj : AllJetAt b 1 g 0) (hb : sharp ≤ b) (i : JetIx) :
    AllJetAt b (K^4 * A * C * L) (fun z => hammer i (g z) (u z) (v z) (t z)) 0 := by
  have q : AllJetAt b 1 (fun z => quad (Jets.const (g z))) 0 :=
    hj.comp_left ((hg.allJetAt (f := quadTop)
      (fun _ h => (quadTop_cd (Lorentz.det_ne (Sliced.toLorentz h))).of_le le_top)).mono_budget hb)
  have c := hj.comp_left ((hg.allJetAt cubic_cd').mono_budget hb)
  have a := (feed_jets hK hu hv ht.fst).add ((feed_jets hK hv hu ht.snd).mono (by ugrow []))
  have e : AllJetAt b 1 (fun _ : E => (Pi.single i 1 : Jets ℂ)) 0 :=
    .const (by ugrow [])
  unfold hammer braid
  jgrow [allJetAt_act₂ q e a, allJetAt_act₃ c e (hu.jet hK) (hv.jet hK), hK, hL]

/-! ## A jet framework for stability estimates -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y z : Hy E} {f : Hy (E → F)}

/-- Recover jets from a centered plot. -/
public theorem uncenter
    (h : AllJetAt b A (fun z => f (x + z)) 0) : AllJetAt b A f x := by
  simpa only [add_neg_cancel_left] using AllJetAt.comp_add_left (-x) (x := x)
    (h.congr_point (.of_forall (by simp)))

section
variable [Freq]

/-- All-jet cost with no control whatsoever on the size:
useful when only regularity is needed. -/
public theorem giant_cost (b : Budget) (h : ∀ n : ℕ, Ev (ContDiffAt ℝ n f x)) :
    ∃ C : Hy ℝ, 1 ≲[b] C ∧ AllJetAt b C f x := by
  refine ⟨1 + jnorm ⌈Freq.N⌉₊ f x, ?_, fun n => ⟨h n, ?_⟩⟩
  · exact .of_le (.of_forall zero_le_one)
      (.of_forall (le_add_of_nonneg_right (jnorm_nonneg ..)))
  · refine .of_le (.of_forall (jnorm_nonneg ..)) ?_
    filter_upwards [Freq.huge.const_lt n] with _ hn
    exact le_add_of_nonneg_of_le zero_le_one (jnorm_mono
      (Nat.cast_le.mp (hn.le.trans (Nat.le_ceil _))))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
public structure Twin (x y : Hy E) : Prop where
  size : ‖x‖ ≲[poly] 1
  tiny : ‖x - y‖ ≺[poly] 1

namespace Twin

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

public theorem right (h : Twin x y) : ‖y‖ ≲[poly] 1 := by vgrow! [h.size, h.tiny]

public theorem dist (h : Twin x y) : Tiny (dist x y) := by
  simpa only [dist_eq_norm] using h.tiny

public theorem refl (hx : ‖x‖ ≲[poly] 1) : Twin x x :=
  ⟨hx, by simp only [sub_self, norm_zero]; exact Tiny.zero⟩

public theorem pair {u v : Hy F} (hx : Twin x y) (hu : Twin u v) : Twin (x, u) (y, v) where
  size := by vgrow [hx.size, hu.size]
  tiny := by
    change ‖(x - y, u - v)‖ ≺[poly] 1
    vgrow [hx.tiny, hu.tiny]

public theorem fst {x y : Hy (E × F)} (h : Twin x y) : Twin x.1 y.1 where
  size := by vgrow [h.size]
  tiny := by change ‖(x - y).1‖ ≺[poly] 1; vgrow [h.tiny]

public theorem snd {x y : Hy (E × F)} (h : Twin x y) : Twin x.2 y.2 where
  size := by vgrow [h.size]
  tiny := by change ‖(x - y).2‖ ≺[poly] 1; vgrow [h.tiny]

end

private theorem seg (h : Twin x y) (hz : Ev (z ∈ segment ℝ x y)) : Twin x z := by
  refine ⟨h.size, Tiny.of_bound h.tiny (.of_le (.of_forall (norm_nonneg _)) ?_)⟩
  filter_upwards [hz] with _ hz
  rw [norm_sub_rev x z, norm_sub_rev x y]
  exact norm_sub_le_of_mem_segment hz

public theorem via (h : Twin x y)
    (hf : ∀ z : Hy E, Twin x z → AllJetAt poly 1 f z) :
    Twin (f x) (f y) := by
  have hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      (hf z (h.seg hz) 1).cd.mono fun h => h.differentiableAt (by simp)
  obtain ⟨C,hC,_,hc⟩ := Budget.uniform poly (fun z => z ∈ segment ℝ x y)
    (fun z => ‖fderiv ℝ f z‖) (fun _ => 1) (fun z hz => (hf z (h.seg hz)).fderiv.val)
  refine ⟨(hf x (.refl h.size)).val, ?_⟩
  have hx : Ev (‖f x - f y‖ ≤ C * ‖x - y‖) := by
    filter_upwards [hd, hc] with _ hd hc
    simp only [abs_norm, abs_one, mul_one] at hc
    exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hd hc
      (right_mem_segment ..) (left_mem_segment ..)
  ugrow [h.tiny, poly.bound_one.mpr hC, hx]

/-- Stability via jet control on all small plots. -/
public theorem plots (h : Twin x y)
    (hf : ∀ z : Hy (E → E), Twin x (z 0) → AllJetAt poly 1 z 0 →
      AllJetAt poly 1 (fun w => f (z w)) 0) : Twin (f x) (f y) := by
  apply h.via
  intro z hz
  refine uncenter (hf (fun w => z + w) (by simpa) ?_)
  exact (.add (.const hz.right) (.id (by simp only [norm_zero]; ugrow [])))

public theorem clm (l : E →L[ℝ] F) (h : Twin x y) : Twin (l x) (l y) :=
  h.plots (fun _ _ hj => hj.map l)

public theorem bil {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u v : Hy F} (l : E →L[ℝ] F →L[ℝ] G)
    (hx : Twin x y) (hu : Twin u v) : Twin (l x u) (l y v) :=
  (hx.pair hu).plots (f := fun z => l z.1 z.2) (fun _ _ hj =>
    by simpa only [mul_one] using AllJetAt.bilinear l hj.fst hj.snd)

omit [NormedSpace ℝ E] in
public theorem congr {x' y' : Hy E} (h : Twin x y) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    Twin x' y' where
  size := by vgrow [h.size, hx]
  tiny := Tiny.of_eq h.tiny ((hx.and hy).mono fun h => by rw [h.1,h.2])

public theorem add {u v : Hy E} (h : Twin x y) (h' : Twin u v) :
    Twin (x + u) (y + v) :=
  (h.pair h').clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

omit [NormedSpace ℝ E] in
public theorem zero : Twin (E := E) 0 0 :=
  refl (by simp only [norm_zero]; ugrow [])

public theorem sum {ι : Type*} {x y : Hy (ι → E)} {s : Finset ι}
    (h : ∀ i, Twin (x i) (y i)) : Twin (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (E := E))
  | insert i s hi ih => simpa [hi] using (h i).add ih

public theorem pi {ι : Type*} [Fintype ι] {x y : Hy (ι → E)}
    (h : ∀ i, Twin (x i) (y i)) : Twin x y := by
  classical
  have e (i : ι) : Twin (E := ι → E) (Pi.single i (x i)) (Pi.single i (y i)) :=
    (h i).clm (.single ℝ (fun _ => E) i)
  simpa only [Finset.univ_sum_single] using sum (s := Finset.univ) e

open MeasureTheory

omit [Freq] in
private theorem max_integral {K : Set (V 3)} (hK : IsCompact K) {f : V 3 → E}
    (hf : Continuous f) (hs : ∀ x ∉ K, f x = 0) :
    ∃ x, ‖∫ y, f y‖ ≤ ‖f x‖ * volume.real K := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn h hf.norm.continuousOn
  exact ⟨x, norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (fun _ hy => hx hy)⟩

omit [Freq] in
private theorem integral_sub_max {K : Set (V 3)} (hK : IsCompact K) {f g : V 3 → E}
    (hf : Continuous f) (hg : Continuous g) (hs : ∀ x ∉ K, f x = 0) (ht : ∀ x ∉ K, g x = 0) :
    ∃ x, ‖(∫ y, f y) - ∫ y, g y‖ ≤ ‖f x - g x‖ * volume.real K := by
  rw [← integral_sub]
  · exact max_integral hK (hf.sub hg) (fun x hx => by rw [hs x hx, ht x hx, sub_self])
  · exact hf.integrable_of_hasCompactSupport (.of_support_subset_isCompact hK
      (fun x hx => by_contra fun h => hx (hs x h)))
  · exact hg.integrable_of_hasCompactSupport (.of_support_subset_isCompact hK
      (fun x hx => by_contra fun h => hx (ht x h)))

public theorem integral {K : Hy (Set (V 3))} (hK : Ev (IsCompact K))
    (hv : volume.real K ≲[poly] 1)
    {f g : Hy (V 3 → E)} (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    (hs : Ev (∀ x ∉ K, f x = 0)) (ht : Ev (∀ x ∉ K, g x = 0))
    (hp : ∀ x : Hy (V 3), Twin (f x) (g x)) :
    Twin (∫ x, f x) (∫ x, g x) where
  size := by
    have : Ev (∃ x, ‖∫ y, f y‖ ≤ ‖f x‖ * volume.real K) := by
      filter_upwards [hK,hf,hs] with _ k f s using max_integral k f s
    obtain ⟨x,hx⟩ := ev_exists.mp this
    ugrow [hx,hv,(hp x).size]
  tiny := by
    have : Ev (∃ x, ‖(∫ y, f y) - ∫ y, g y‖ ≤ ‖f x - g x‖ * volume.real K) := by
      filter_upwards [hK,hf,hg,hs,ht] with _ k f g s t using integral_sub_max k f g s t
    obtain ⟨x,hx⟩ := ev_exists.mp this
    ugrow [hx,hv,(hp x).tiny]

omit [NormedSpace ℝ E] in
public theorem halo [Later] {s : Set E} (h : Twin x y) (hx : Halo 2 s x) :
    Halo 2 s y := by
  have : ‖y - x‖ ≺[poly] 1 := by simpa only [norm_sub_rev] using h.tiny
  exact hx.perturb_norm (show ‖y - x‖ ≺[sharp] 1 by
    ugrow [this, sharp_le.trans subpow_le_poly])

end Twin

/-! ## Stability of the face-input algebra -/

public structure Parallel (v v' : Hy Tone) : Prop where
  k : Twin v.k v'.k
  amp : Twin v.amp v'.amp

private abbrev Signal := V 4 × Ten ℂ
private def un (d : Signal) : Tone := ⟨d.1, d.2⟩

private theorem runs_un {d : Hy (E → Signal)} (h : AllJetAt poly 1 d 0) :
    Runs poly 1 1 (fun z => un (d z)) :=
  ⟨h.fst, h.snd⟩

public theorem Parallel.paired {d d' : Hy Tone} (h : Parallel d d')
    {s s' : Hy ℝ} (hs : Twin s s') (i : JetIx) :
    Parallel ((d.pair i).scale s) ((d'.pair i).scale s') where
  k := h.k
  amp := by
    let f : Signal × ℝ → Ten ℂ := fun z => (((un z.1).pair i).scale z.2).amp
    refine ((h.k.pair h.amp).pair hs).plots (f := f) ?_
    intro z _ hj
    simpa only [one_pow, one_mul] using ((runs_un hj.fst).paired (.refl _) hj.snd i).amp

public theorem hammer_twin [Later] {u v u' v' : Hy Tone}
    {g g' : Hy (Ten ℝ)} {t t' : Hy (Table × Table)}
    (hg : Halo 2 {a | Sliced (mat a)} g) (hm : Twin g g')
    (hu : Parallel u u') (hv : Parallel v v') (ht : Twin t t') (i : JetIx) :
    Twin (hammer i g u v t) (hammer i g' u' v' t') := by
  let f : Ten ℝ × Signal × Signal × (Table × Table) → Ten ℂ :=
    fun z => hammer i z.1 (un z.2.1) (un z.2.2.1) z.2.2.2
  refine (hm.pair ((hu.k.pair hu.amp).pair ((hv.k.pair hv.amp).pair ht))).plots
    (f := f) ?_
  intro z hz hj
  have hb := sharp_le.trans subpow_le_poly
  have := hammer_jets (.refl _) (.refl _) (runs_un hj.snd.fst) (runs_un hj.snd.snd.fst)
    hj.snd.snd.snd (hz.fst.halo hg) hj.fst hb i
  simpa only [one_pow, one_mul] using this

public theorem Face.Smooth.both_twin {p p' : Hy Face} (hp : Smooth p) (hn : Near p p')
    {x k l k' l' : Hy (V 4)} (hx : Ev (x ≠ 0))
    (hk : ‖k‖ ≐ₛ 1) (hl : ‖l‖ ≐ₛ 1)
    (hnk : Twin k k') (hnl : Twin l l') :
    Twin (p.both x k l) (p'.both x k' l') := by
  refine Twin.pair ⟨?_, hn hx hl hk hnl.tiny hnk.tiny⟩ ⟨?_, hn hx hk hl hnk.tiny hnl.tiny⟩
  · fgrow [freq_tame 0.001, subpow_le_poly, hp.crude hx hl hk]
  · fgrow [freq_tame 0.001, subpow_le_poly, hp.crude hx hk hl]

end

open Render

/-! ## Metric plots from background -/

public structure Path (b : Budget) (x : Hy (E → V 4)) : Prop where
  nonzero : Ev (x 0 ≠ 0)
  jets : AllJetAt b (rad (x 0)) x 0
  budget : sharp ≤ b

public theorem Path.pull {x : Hy (E → V 4)} (hx : Path b x)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (V 4 → G)} (hf : CNice sharp 1 A f) :
    AllJetAt b A (fun z => f (x z)) 0 := by
  let y : Hy (E → V 4) := fun z => (rad (x 0))⁻¹ • (x z - x 0)
  have hy : AllJetAt b 1 y 0 := by
    unfold y
    jgrow [hx.jets, hx.jets.val]
  have hj := (hf.at_pt hx.nonzero).mono_budget hx.budget
  refine (hy.comp_left (hj.congr_point (.of_forall (by simp [y])))).congr ?_
  filter_upwards [hx.nonzero] with _ h
  exact .of_forall fun z => by simp [y, smul_inv_smul₀ (rad_pos_iff.mpr h).ne']

public theorem Path.const (hb : sharp ≤ b) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    Path b (fun _ : E => x) :=
  ⟨hx, .const (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _))), hb⟩

public structure Medium (b : Budget) (g : Hy (E → Ten ℝ)) (β : Hy (E → Block)) : Prop where
  budget : sharp ≤ b
  metric : Halo 2 {a | Sliced (mat a)} (g 0)
  pos : Halo 2 {a | Block.Pos a} (β 0)
  hm : AllJetAt b 1 g 0
  hb : AllJetAt b 1 β 0

public theorem Path.medium {x : Hy (E → V 4)} (hx : Path b x) {d : Hy Core}
    (hd : Background d) : Medium b (fun z => d.g (x z)) (fun z => d.block (x z)) :=
  ⟨hx.budget, hd.metric hx.nonzero, hd.blockPos hx.nonzero, hx.pull hd.g, hx.pull hd.block⟩

private theorem region : IsOpen {g : Ten ℝ | Sliced (mat g)} := by
  refine isOpen_iff_mem_nhds.mpr fun g (hg : Sliced (mat g)) => ?_
  filter_upwards [mat.continuous.continuousAt.eventually hg.eventually_symm]
    with _ h using h (isSymm_mat _)

public theorem Medium.air {g : Hy (E → Ten ℝ)} {β : Hy (E → Block)}
    (h : Medium b g β) : Air b (fun z => mat (g z)) where
  budget := h.budget
  halo := h.metric.map (f := mat) (fun _ _ => mat.continuous.continuousAt) (fun _ => id)
  jets := h.hm.map mat
  good := ((h.hm 0).cd.and (h.metric.mem region)).mono fun h =>
    h.1.continuousAt.eventually (region.eventually_mem h.2)

public theorem amplitude_smul (g : Ten ℝ) (β : Block) {r : ℝ} (hr : 0 < r) (κ : V 3) :
    Wave.amplitude g β (r • κ) = (√r)⁻¹ • Wave.amplitude g β κ :=
  Wave.amplitude_smul_of g β hr κ (wav_smul _ _ hr.le)

variable [Wave.PolarBase]

public theorem Medium.amp {g : Hy (E → Ten ℝ)} {β : Hy (E → Block)}
    (h : Medium b g β) {κ : Hy (E → V 3)} (hu : Sail b κ) :
    AllJetAt b (√‖κ 0‖)⁻¹ (fun z => Wave.amplitude (g z) (β z) (κ z)) 0 := by
  have hh := ((h.metric.prod h.pos).prod (unit_halo hu.ne)).allJetAt
    (f := fun z => Wave.amplitude z.1.1 z.1.2 z.2)
    (by
      rintro ⟨⟨m, b⟩, k⟩ ⟨⟨hm,hb⟩,hk⟩
      exact Wave.amplitude_cd contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd ⟨hm,hb⟩ hk)
  have ha := ((h.hm.prodMk h.hb).prodMk hu.unit).comp_left (hh.mono_budget h.budget)
  have hj := ha.const_smul (show (√‖κ 0‖)⁻¹ ≲[b] (√‖κ 0‖)⁻¹ from .refl _)
  refine AllJetAt.congr (show AllJetAt b (√‖κ 0‖)⁻¹ _ _ from hj.mono (by ugrow [])) ?_
  filter_upwards [hu.ne] with _ hn
  exact .of_forall fun z => by
    dsimp only
    have hn' := norm_pos_iff.mpr hn
    rw [← amplitude_smul _ _ hn', smul_inv_smul₀ hn'.ne']

omit [Wave.PolarBase] in
public theorem weight_small {ξ : Hy (V 3)} (h : ‖ξ‖ ≐[b] 1) :
    weight ξ ≲[b] 1 := by unfold weight; ugrow [h]

@[expose] public def source (g : Ten ℝ) (β : Block) (κ : V 3) : Mark → Tone :=
  asTone (wav (mat g) κ) (Wave.amplitude g β κ)

public theorem Medium.source_runs {g : Hy (E → Ten ℝ)} {β : Hy (E → Block)}
    (h : Medium b g β) {κ : Hy (E → V 3)} (hu : Sail b κ) (hw : weight (κ 0) ≲[b] K)
    (a : Mark) :
    Runs b K K (fun z => source (g z) (β z) (κ z) a) where
  k := (hu.sjet h.air a.1).mono (by
    simp only [norm_signed]
    unfold weight at hw
    ugrow [hu.size h.air, hw])
  amp := by
    have hm : AllJetAt b K (fun z i j => Wave.amplitude (g z) (β z) (κ z) i j) 0 :=
      (h.amp hu).mono (by unfold weight at hw; ugrow [hw])
    exact jets_injectVec (.pi fun i => (hm.apply i).apply a.2)

omit [Wave.PolarBase] in
public theorem Sail.const {ξ : Hy (V 3)} (h : Ev (ξ ≠ 0)) :
    Sail b (fun _ : E => ξ) :=
  ⟨h, .const (.refl _)⟩

omit [Wave.PolarBase] in
public theorem freq_size {d : Hy Core} (hd : Background d) (hb : sharp ≤ b)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0))
    {ξ : Hy (V 3)} (h : ‖ξ‖ ≐[b] 1) : ‖wav (mat (d.g x)) ξ‖ ≐[b] 1 := by
  ugrow [h, (Sail.const (nz h)).size ((Path.const (E := ℝ) hb hx).medium hd).air]

variable [Freq] [Later]

omit [Wave.PolarBase] in
public theorem metric_twin {d d' : Hy Core} (hd : Background d) (hn : Nudge d d')
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) : Twin (d.g x) (d'.g x) :=
  ⟨(hd.metric hx).bound.mono (sharp_le.trans subpow_le_poly), hn.g.norm_sub x⟩

omit [Wave.PolarBase] in
private theorem block_twin {d d' : Hy Core} (hd : Background d) (hn : Nudge d d')
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) : Twin (d.block x) (d'.block x) :=
  ⟨(hd.blockPos hx).bound.mono (sharp_le.trans subpow_le_poly), hn.block.norm_sub x⟩

public theorem root_twin {d d' : Hy Core} (hd : Background d) (hn : Nudge d d')
    {x : Hy (V 4)} (hx : Ev (x ≠ 0))
    {ξ : Hy (V 3)} (h : ‖ξ‖ ≐ₛ 1) (a : Mark) :
    Twin (wav (mat (d.g x)) ξ) (wav (mat (d'.g x)) ξ) ∧
      Twin (Wave.amplitude (d.g x) (d.block x) ξ) (Wave.amplitude (d'.g x) (d'.block x) ξ) ∧
      Parallel (baseTone d x ξ a) (baseTone d' x ξ a) := by
  let f : Hy (Ten ℝ × Block → V 4 × Mat 10 10 × Signal) :=
    fun z =>
    let s := source z.1 z.2 ξ a
    (wav (mat z.1) ξ, Wave.amplitude z.1 z.2 ξ, (s.k, s.amp))
  have ht : Twin (f (d.g x,d.block x)) (f (d'.g x,d'.block x)) := by
    apply ((metric_twin hd hn hx).pair (block_twin hd hn hx)).plots
    intro z hz hj
    have m : Medium poly (fun y => (z y).1) (fun y => (z y).2) :=
      ⟨sharp_le.trans subpow_le_poly,
        hz.fst.halo (hd.metric hx), hz.snd.halo (hd.blockPos hx), hj.fst, hj.snd⟩
    have hp : ‖ξ‖ ≐[poly] 1 := by ugrow [h, subpow_le_poly]
    have s := m.source_runs (Sail.const (nz h)) (weight_small hp) a
    refine (((Sail.const (nz h)).out m.air).mono hp.1).prodMk ?_
    exact ((m.amp (Sail.const (nz h))).mono (by ugrow [hp])).prodMk (s.k.prodMk s.amp)
  exact ⟨ht.fst, ht.snd.fst, ht.snd.snd.fst, ht.snd.snd.snd⟩

end

/-!
# Regularity of the coherent mass

We show the force matrix on root frequencies has bounded jets: both its
physical position and spatial frequency arguments may jointly vary, with
the position paying radius and the frequency being unit-sized in the given
budget. In particular the bound is sharp for sharp inputs.

* deform the integrated frequency along with the argument
  by a linear map;
* bound through jets by the integrable envelope with a second order pole;
* also prove joint regularity without estimates on the deformation,
  needed for a direct compact integral argument.

We also show stability of the force.
-/

noncomputable section

section

open Ultra Filter Bichar Matrix EAlg MeasureTheory
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem continuous_slice {f : E → V 3 → G}
    (hs : ∃ K, IsCompact K ∧ ∀ᶠ z in 𝓝 0, ∀ ξ ∉ K, f z ξ = 0)
    (hc : ∀ ξ, ContDiffAt ℝ 0 (Function.uncurry f) (0, ξ)) :
    ∀ᶠ z in 𝓝 0, Continuous (f z) ∧ Integrable (f z) := by
  obtain ⟨K,hK,hs⟩ := hs
  have hd : ∀ᶠ z in 𝓝 0, ∀ ξ ∈ K, ContDiffAt ℝ 0 (Function.uncurry f) (z, ξ) :=
    hK.eventually_forall_of_forall_eventually fun ξ _ => (hc ξ).eventually (by simp)
  filter_upwards [hs,hd] with z hs hd
  have h : Continuous (f z) := by
    refine continuous_iff_continuousAt.mpr fun ξ => ?_
    by_cases hξ : ξ ∈ K
    · exact (hd ξ hξ).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    · exact continuousAt_const.congr ((hK.isClosed.isOpen_compl.eventually_mem hξ).mono
        fun y hy => (hs y hy).symm)
  exact ⟨h, h.integrable_of_hasCompactSupport (.of_support_subset_isCompact hK
    (fun ξ hξ => by_contra fun hn => hξ (hs ξ hn)))⟩

private def Localized (f : Hy (E → V 3 → G)) : Prop :=
  Ev (∃ K, IsCompact K ∧ ∀ᶠ z in 𝓝 0, ∀ ξ ∉ K, f z ξ = 0)

private def Regular (f : Hy (E → V 3 → G)) : Prop :=
  ∀ n : ℕ, ∀ ξ : Hy (V 3), Ev (ContDiffAt ℝ n (Function.uncurry f) (0, ξ))

private theorem Regular.continuous {f : Hy (E → V 3 → G)}
    (hc : Regular f) (hs : Localized f) :
    Ev (∀ᶠ z in 𝓝 0, Continuous (f z) ∧ Integrable (f z)) := by
  have hd : Ev (∀ ξ, ContDiffAt ℝ (0 : ℕ) (Function.uncurry f) (0, ξ)) := ev_forall.mpr (hc 0)
  unfold Localized at hs
  filter_upwards [hs, hd] with _ hs hd
  exact continuous_slice hs (by simpa using hd)

private theorem regular_center {f : Hy (E → V 3 → G)}
    (h : ∀ ξ : Hy (V 3), ∀ n : ℕ,
      Ev (ContDiffAt ℝ n (fun z : E × V 3 => f z.1 (ξ + z.2)) 0)) :
    Regular f := by
  intro n ξ
  filter_upwards [h ξ n] with _ hd
  let r : E × V 3 → E × V 3 := fun z => (z.1,z.2 - ξ)
  rw [show (0:E × V 3) = r (0,ξ) by ext <;> simp [r]] at hd
  have hr : ContDiffAt ℝ n r (0,ξ) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
  change ContDiffAt ℝ n (fun z : E × V 3 => f z.1 z.2) (0,ξ)
  simpa [Function.comp_def,r] using hd.comp (0,ξ) hr

private theorem jet_int_sum {ι : Type} [Fintype ι] {f : Hy (ι → E → V 3 → G)} {b : Budget}
    (hc : ∀ a, Regular (f a)) (hs : ∀ a, Localized (f a))
    (hj : ∀ a, AllJetAt b 1 (fun z => ∫ ξ, f a z ξ) 0) :
    AllJetAt b 1 (fun z => ∫ ξ, ∑ a, f a z ξ) 0 := by
  have hi : Ev (∀ a, ∀ᶠ z in 𝓝 0, Integrable (f a z)) :=
    eventually_all.mpr fun a => ((hc a).continuous (hs a)).mono fun h => h.mono fun _ => And.right
  have h : AllJetAt b 1 (fun z => ∑ a, ∫ ξ, f a z ξ) 0 := .sum fun a _ => hj a
  refine h.congr ?_
  filter_upwards [hi] with _ hi
  filter_upwards [eventually_all.mpr hi] with z hz
  exact integral_finsetSum _ fun a _ => hz a

open Render

section
variable [Freq]

public theorem soft_ball_volume {R : Hy ℝ} (hR : R ≲ₛ 1) (hp : Ev (0 < R)) :
    volume.real (Metric.closedBall (0 : V 3) R) ≲ₛ 1 := by
  have h : Ev (volume.real (Metric.closedBall (0 : V 3) R) =
      R^3 * volume.real (Metric.ball (0 : V 3) 1)) := by
    filter_upwards [hp] with _ hp
    rw [Measure.addHaar_real_closedBall _ _ hp.le]
    simp [V]
  ugrow [h,hR]

public theorem Rapid.box {s : Hy Light} (hs : Rapid s) :
    ∃ K : Hy (Set (V 3)), Ev (IsCompact K) ∧ volume.real K ≲ₛ 1 ∧
      Ev (∀ x, x ≠ 0 → ∀ ξ, (x,ξ) ∈ tsupport (Function.uncurry s) → ξ ∈ K) := by
  obtain ⟨R,hR,hp,h⟩ := hs.cap
  refine ⟨Metric.closedBall 0 R, .of_forall (fun [_i : UIdx] => isCompact_closedBall ..),
    soft_ball_volume hR hp, ?_⟩
  filter_upwards [h] with _ h x hx ξ hm
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans (h _ hx _ hm)

/-- Inputs for force regularity. -/
public structure Mill (d : Hy Core) (s : Hy Light) (p : Hy Face) : Prop where
  day : Background d
  rapid : Rapid s
  smooth : Face.Smooth p

namespace Mill

private def flour (d : Core) (s : Light) (p : Face)
    (i : JetIx) (a : Mark) (x : V 4) (v : Tone) (ξ : V 3) : Ten ℂ :=
  hit d p x i (pt d s x i ξ a) v

omit [Freq] in
private theorem flour_zero {d : Core} {s : Light} {p : Face}
    {i : JetIx} {a : Mark} {x : V 4} {v : Tone} {ξ : V 3} (h : s x ξ = 0) :
    flour d s p i a x v ξ = 0 := by
  simp [flour,pt,hit_scale_left,h]

variable {d : Hy Core} {s : Hy Light} {p : Hy Face} {b : Budget}

private theorem localize (h : Mill d s p) (i : JetIx) (a : Mark)
    {x : Hy (E → V 4)} (hx : Path b x) (v : Hy (E → Tone)) :
    Localized (fun z => flour d s p i a (x z) (v z)) := by
  obtain ⟨K,hK,-,h⟩ := h.rapid.box
  unfold Localized
  filter_upwards [hK,h,hx.nonzero,(hx.jets 0).cd] with _ hK h hx hd
  refine ⟨K,hK,?_⟩
  filter_upwards [hd.continuousAt.eventually_ne hx] with z hz ξ hξ
  exact flour_zero (image_eq_zero_of_notMem_tsupport (f := Function.uncurry s)
    (x := (x z,ξ)) fun hm => hξ (h _ hz _ hm))

omit [Freq] in
private theorem dark {x : Hy (E → V 4)} {ξ : Hy (E → V 3)}
    (hx : Path b x) (hc : Ev (ContinuousAt ξ 0))
    (ho : Ev ((x 0, ξ 0) ∉ tsupport (Function.uncurry s))) (v : Hy (E → Tone))
    (i : JetIx) (a : Mark) (A : Hy ℝ) :
    AllJetAt b A (fun z => flour d s p i a (x z) (v z) (ξ z)) 0 := by
  refine AllJetAt.zero.congr ?_
  filter_upwards [ho,hc,(hx.jets 0).cd] with _ ho hc hd
  filter_upwards [(hd.continuousAt.prodMk_nhds hc).eventually
    (notMem_tsupport_iff_eventuallyEq.mp ho)] with z hz
  exact flour_zero hz

end Mill

variable [Wave.PolarBase]

public theorem Rapid.pt_runs {d : Hy Core} {s : Hy Light} {b : Budget}
    (hs : Rapid s) (hd : Background d)
    {x : Hy (E → V 4)} (hx : Path b x) {ξ : Hy (E → V 3)} (hξ : Sail b ξ)
    {K : Hy ℝ} (hw : weight (ξ 0) ≲[b] K) (i : JetIx) (a : Mark) (n : ℕ) :
    Runs b K (tail (ξ 0)^n * K^4) (fun z => pt d s (x z) i (ξ z) a) := by
  have hS := (hx.medium hd).source_runs hξ hw a
  have hj := hs.plot hx.budget hx.nonzero hx.jets
    ((hξ.jets.sub (.const hξ.jets.val)).mono (show ‖ξ 0‖ ≲[b] (tail (ξ 0))⁻¹ by
      simp only [tail, inv_inv]
      ugrow [])) n
  exact hS.paired ((one_weight _).trans hw) hj i

namespace Mill

variable {d : Hy Core} {s : Hy Light} {p : Hy Face} {b : Budget}

private def pairFace (d : Core) (p : Face) (a : Mark) (x : V 4) (v : Tone) (ξ : V 3) :=
  p.both x v.k (signed a.1 (wav (mat (d.g x)) ξ))

private theorem flour_jets (h : Mill d s p) (i : JetIx) (a : Mark)
    {x : Hy (E → V 4)} (hx : Path b x) {ξ : Hy (E → V 3)} (hξ : Sail b ξ)
    {v : Hy (E → Tone)} {C L K : Hy ℝ} (hv : Runs b 1 C v)
    (hw : weight (ξ 0) ≲[b] K) (hL : 1 ≲[b] L)
    (ht : AllJetAt b L (fun z => pairFace d p a (x z) (v z) (ξ z)) 0) (n : ℕ) :
    AllJetAt b (tail (ξ 0)^n * K^8 * C * L)
      (fun z => flour d s p i a (x z) (v z) (ξ z)) 0 := by
  have m := hx.medium h.day
  have hK := (one_weight _).trans hw
  have hv' : Runs b K C v := ⟨hv.k.mono hK, hv.amp⟩
  have hj := hammer_jets hK hL (h.rapid.pt_runs h.day hx hξ hw i a n)
    hv' ht m.metric m.hm m.budget i
  exact hj.mono (by ugrow [])

private structure Waves (v : Hy (E → Tone)) : Prop where
  freq : ‖(v 0).k‖ ≐ₛ 1
  runs : ∃ C : Hy ℝ, Runs subpow 1 C v

omit [Wave.PolarBase] in
private theorem SmoothFace_cd (h : Mill d s p)
    {x k l : Hy (E → V 4)} (hx : Path subpow x)
    (hk : ‖k 0‖ ≐ₛ 1) (hl : ‖l 0‖ ≐ₛ 1) (n : ℕ)
    (hc : Ev (ContDiffAt ℝ n k 0)) (hd : Ev (ContDiffAt ℝ n l 0)) :
    Ev (ContDiffAt ℝ n (fun z => p.both (x z) (k z) (l z)) 0) := by
  filter_upwards [h.smooth.reg hx.nonzero hl hk n, h.smooth.reg hx.nonzero hk hl n,
    (hx.jets n).cd, hc, hd] with _ h₁ h₂ hx hc hd
  exact (h₁.comp (f := fun z => (x z,l z,k z)) 0 (hx.prodMk (hd.prodMk hc))).prodMk
    (h₂.comp (f := fun z => (x z,k z,l z)) 0 (hx.prodMk (hc.prodMk hd)))

private theorem flour_cd (h : Mill d s p) (i : JetIx) (a : Mark)
    {x : Hy (E → V 4)} (hx : Path subpow x)
    {v : Hy (E → Tone)} (hv : Waves v)
    {ξ : Hy (E → V 3)} (hc : Ev (ContinuousAt ξ 0)) (hj : ‖ξ 0‖ ≐ₛ 1 → Sail subpow ξ)
    (n : ℕ) :
    Ev (ContDiffAt ℝ n (fun z => flour d s p i a (x z) (v z) (ξ z)) 0) := by
  by_cases ho : Ev ((x 0, ξ 0) ∉ tsupport (Function.uncurry s))
  · exact (dark hx hc ho v i a 1 n).cd
  have hz := h.rapid.supp hx.nonzero (not_not.mp (mt ev_not.mpr ho))
  have m := hx.medium h.day
  obtain ⟨C,hC⟩ := hv.runs
  have hξ := hj hz
  have t : ∀ m' : ℕ, Ev (ContDiffAt ℝ m'
      (fun z => pairFace d p a (x z) (v z) (ξ z)) 0) := by
    intro m'
    unfold pairFace
    refine h.SmoothFace_cd (k := fun z => (v z).k)
      (l := fun z => signed a.1 (wav (mat (d.g (x z))) (ξ z))) hx hv.freq ?_ m'
      (hC.k m').cd (hξ.sjet m.air a.1 m').cd
    simp only [norm_signed]
    ugrow [hξ.size m.air, hz]
  obtain ⟨L,hL,ht⟩ := giant_cost subpow t
  exact (h.flour_jets i a hx hξ hC (weight_small hz) hL ht 0 n).cd

private theorem flour_regular (h : Mill d s p) (i : JetIx) (a : Mark)
    {x : Hy (E → V 4)} (hx : Path subpow x)
    {v : Hy (E → Tone)} (hv : Waves v) :
    Regular (fun z => flour d s p i a (x z) (v z)) := by
  have ji : AllJetAt subpow 1 (fun z : E × V 3 => z) 0 :=
    .id (by simp only [norm_zero]; ugrow [])
  have hx' : Path subpow (fun z : E × V 3 => x z.1) :=
    ⟨hx.nonzero, ji.fst.comp_left hx.jets, hx.budget⟩
  have hv' : Waves (fun z : E × V 3 => v z.1) := by
    obtain ⟨C,hC⟩ := hv.runs
    exact ⟨hv.freq,C,⟨ji.fst.comp_left hC.k, ji.fst.comp_left hC.amp⟩⟩
  refine regular_center fun ξ => h.flour_cd i a hx' hv' ?_ ?_
  · exact .of_forall (fun [_i : UIdx] => continuousAt_const.add continuousAt_snd)
  · intro hξ
    refine ⟨nz hξ, ?_⟩
    simp only [Prod.snd_zero, add_zero] at hξ ⊢
    exact .add (.const (.refl _)) (ji.snd.mono hξ.2)

public theorem scatter_cont [Later] (h : Mill d s p) {x : Hy (V 4)} (hx : Ev (x ≠ 0))
    (i : JetIx) {v : Hy Tone} (hv : ‖v.k‖ ≐ₛ 1) :
    Ev (Continuous fun ξ => scatter d s p x i ξ v) := by
  have u := Path.const (E := ℝ) sharp_le hx
  have w : Waves (fun _ : ℝ => v) :=
    ⟨hv, ‖v.amp‖, ⟨.const hv.1, .const (.refl _)⟩⟩
  have t : Ev (∀ a, Continuous (flour d s p i a x v)) :=
    eventually_all.mpr fun a =>
      ((h.flour_regular i a u w).continuous (h.localize i a u _)).mono fun h =>
        h.self_of_nhds.1
  filter_upwards [t] with _ t
  exact continuous_finsetSum _ fun a _ => t a

/-! ## Sharp estimate -/

open Mass.Face Ultra.Face

private def contact (d : Core) (x : V 4) (u : V 3) (j : SymIx) : Tone :=
  ⟨wav (mat (d.g x)) u, Pi.single j 1⟩

section

variable {x : Hy (Params → V 4)} {u : Hy (Params → V 3)}

omit [Wave.PolarBase] in
private theorem contact_runs (h : Mill d s p)
    (hx : Path b x) (hu : Sail b u) (hk : ‖u 0‖ ≐[b] 1) (j : SymIx) :
    Runs b 1 1 (fun z => contact d (x z) (u z) j) where
  k := (hu.out (hx.medium h.day).air).mono hk.1
  amp := .const (c := Pi.single j 1) (by ugrow [])

private theorem flour_bound (h : Mill d s p) (i : JetIx) (a : Mark) (j : SymIx)
    (hub : b ≤ subpow)
    (hx : Path b x) (hu : Sail b u) (hk : ‖u 0‖ ≐[b] 1)
    {S : Hy (Params → Mat 3 3)} (hS : Frame b S)
    (hSu : Ev (∀ z, u z = S z *ᵥ u 0))
    (ξ : Hy (V 3)) (hnz : Ev (ξ + signed a.1 (u 0) ≠ 0)) :
    AllJetAt b (envelope (signed a.1 (u 0)) ξ) (fun z =>
      flour d s p i a (x z) (contact d (x z) (u z) j) (S z *ᵥ ξ)) 0 := by
  by_cases ho : Ev ((x 0, S 0 *ᵥ ξ) ∉ tsupport (Function.uncurry s))
  · exact dark hx (((hS.move ξ) 0).cd.mono fun h => h.continuousAt) ho _ i a _
  have e := hS.at_center ξ
  have hξ : ‖ξ‖ ≐ₛ 1 := by
    vgrow [h.rapid.supp hx.nonzero (not_not.mp (mt ev_not.mpr ho)), e]
  have ht := h.smooth.frame (hx.medium h.day).air hub hx.nonzero hx.jets hu hk hS hSu hξ a.1 hnz
  have hj := h.flour_jets i a hx (hS.sail (nz hξ)) (h.contact_runs hx hu hk j)
    (.refl _) (one_fee (signed a.1 (u 0)) ξ) ht 15
  refine hj.mono (.trans ?_ (pay_fee (signed a.1 (u 0)) ξ))
  exact .of_abs_le (e.mono fun h => by rw [h, mul_one])

private theorem contact_response (h : Mill d s p)
    (hub : b ≤ subpow)
    (hx : Path b x) (hu : Sail b u) (hk : ‖u 0‖ ≐[b] 1)
    (j : SymIx) :
    AllJetAt b 1 (fun z =>
      response d s p (x z) (contact d (x z) (u z) j)) 0 := by
  let v : Hy (Params → Tone) := fun z => contact d (x z) (u z) j
  have hx' : Path subpow x :=
    ⟨hx.nonzero, hx.jets.mono_budget hub, hx.budget.trans hub⟩
  have hv : Waves v := by
    have hv := h.contact_runs hx hu hk j
    refine ⟨?_,1,⟨hv.k.mono_budget hub,hv.amp.mono_budget hub⟩⟩
    exact freq_size h.day hx'.budget hx.nonzero (by ugrow [hub,hk])
  obtain ⟨S,hS,hSu⟩ := hu.frame
  unfold response
  refine .sum fun i _ => ?_
  have hs := fun a => h.localize i a hx v
  have hc := fun a => h.flour_regular i a hx' hv
  exact jet_int_sum hc hs fun a =>
    allJet_integral_frame (hs a) (hc a) hS.center hS.jets
      (h.flour_bound i a j hub hx hu hk hS hSu)

public theorem force_jets (h : Mill d s p)
    (hub : b ≤ subpow)
    (hx : Path b x) (hu : Sail b u) (hk : ‖u 0‖ ≐[b] 1) :
    AllJetAt b 1 (fun z => force d s p (x z) (wav (mat (d.g (x z))) (u z))) 0 := by
  simp only [force]
  have hh : AllJetAt b 1
      (fun z i j => (response d s p (x z) (contact d (x z) (u z) j) i).re) 0 :=
    .pi fun i => .pi fun j => ((h.contact_response hub hx hu hk j).apply i).map Complex.reCLM
  exact hh

end

/-! ## Stability -/

omit [Wave.PolarBase] in
private theorem value {x : Hy (V 4)} (h : Mill d s p) (hx : Ev (x ≠ 0)) (ξ : Hy (V 3)) :
    ‖s x ξ‖ ≲[sharp] 1 := by
  simpa [probe] using (h.rapid.lit ξ hx).val

variable [Later]

private structure Neighbors (d d' : Hy Core) (s s' : Hy Light) (p p' : Hy Face) : Prop where
  one : Mill d s p
  two : Mill d' s' p'
  data : Nudge d d'
  spectrum : Function.uncurry s ≋ Function.uncurry s'
  face : Face.Near p p'

variable {d' : Hy Core} {s' : Hy Light} {p' : Hy Face}
    {x : Hy (V 4)} {v v' : Hy Tone}

omit [Wave.PolarBase] [Later] in
private theorem absent (h : Mill d s p) (i : JetIx) (a : Mark) (hx : Ev (x ≠ 0))
    {ξ : Hy (V 3)} (hn : ¬ ‖ξ‖ ≐ₛ 1) (v : Hy Tone) :
    Ev (0 = flour d s p i a x v ξ) := by
  have ho := ev_not.mpr (mt (h.rapid.supp (ξ := ξ) hx) hn)
  filter_upwards [ho] with _ ho
  have hz := image_eq_zero_of_notMem_tsupport ho
  exact (flour_zero hz).symm

private theorem Neighbors.flour_twin (h : Neighbors d d' s s' p p')
    (hx : Ev (x ≠ 0)) (hk : ‖v.k‖ ≐ₛ 1) (hv : Parallel v v')
    (i : JetIx) (a : Mark) (ξ : Hy (V 3)) :
    Twin (flour d s p i a x v ξ) (flour d' s' p' i a x v' ξ) := by
  by_cases hξ : ‖ξ‖ ≐ₛ 1
  case neg =>
    exact Twin.zero.congr (h.one.absent i a hx hξ v) (h.two.absent i a hx hξ v')
  have hs : Twin (s x ξ) (s' x ξ) :=
    ⟨(h.one.value hx ξ).mono (sharp_le.trans subpow_le_poly), h.spectrum.norm_sub (x, ξ)⟩
  have ht : Parallel (pt d s x i ξ a) (pt d' s' x i ξ a) :=
    (root_twin h.one.day h.data hx hξ a).2.2.paired hs i
  have hl : ‖(pt d s x i ξ a).k‖ ≐ₛ 1 := by
    change ‖signed a.1 (wav (mat (d.g x)) ξ)‖ ≐ₛ 1
    simpa only [norm_signed] using freq_size h.one.day sharp_le hx hξ
  have hf := h.one.smooth.both_twin h.face hx hk hl hv.k ht.k
  have hr := hammer_twin (h.one.day.metric hx) (metric_twin h.one.day h.data hx) ht hv hf i
  exact hr

omit [Wave.PolarBase] [Later] in
private theorem compact_scatter (h : Mill d s p) (hx : Ev (x ≠ 0)) (i : JetIx) (v : Hy Tone) :
    ∃ K : Hy (Set (V 3)), Ev (IsCompact K) ∧ volume.real K ≲ₛ 1 ∧
      Ev (∀ ξ ∉ K, scatter d s p x i ξ v = 0) := by
  obtain ⟨K,hK,hv,hs⟩ := h.rapid.box
  refine ⟨K,hK,hv,?_⟩
  filter_upwards [hs,hx] with _ hs hx ξ ho
  have hz : s x ξ = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry s)
    (x := (x,ξ)) (fun h => ho (hs x hx ξ h))
  exact Finset.sum_eq_zero fun a _ => (flour_zero (i := i) (a := a) hz)

private theorem Neighbors.response_twin (h : Neighbors d d' s s' p p')
    (hx : Ev (x ≠ 0)) (hk : ‖v.k‖ ≐ₛ 1) (hk' : ‖v'.k‖ ≐ₛ 1) (hv : Parallel v v') :
    Twin (response d s p x v) (response d' s' p' x v') := by
  unfold response
  refine Twin.sum fun i => ?_
  obtain ⟨K,hK,h1,h2⟩ := h.one.compact_scatter hx i v
  obtain ⟨L,hL,h3,h4⟩ := h.two.compact_scatter hx i v'
  have hc : Ev (IsCompact (K ∪ L)) := (hK.and hL).mono fun h => h.1.union h.2
  have hm : volume.real (K ∪ L) ≲ₛ 1 :=
    .trans (.of_le (.of_forall measureReal_nonneg) (.of_forall (measureReal_union_le ..)))
      (h1.add h3)
  refine Twin.integral hc (hm.mono subpow_le_poly) (h.one.scatter_cont hx i hk)
    (h.two.scatter_cont hx i hk') ?_ ?_ ?_
  · exact h2.mono fun h ξ ho => h ξ fun hk => ho (.inl hk)
  · exact h4.mono fun h ξ ho => h ξ fun hk => ho (.inr hk)
  · intro ξ
    unfold scatter
    refine Twin.sum fun a => ?_
    exact h.flour_twin hx hk hv i a ξ

omit [Wave.PolarBase] [Later] in
private theorem gather {r r' : Hy (SymIx → Ten ℂ)}
    (h : ∀ j, Twin (r j) (r' j)) :
    Twin (Matrix.of fun i j => (r j i).re) (Matrix.of fun i j => (r' j i).re) := by
  have t : Twin (fun i j => (r j i).re) (fun i j => (r' j i).re) := by
    refine .pi fun i => .pi fun j => ?_
    have p : Twin (r j i) (r' j i) := (h j).clm (.proj i : Ten ℂ →L[ℝ] ℂ)
    exact p.clm Complex.reCLM
  exact t

private theorem Neighbors.force_all (h : Neighbors d d' s s' p p')
    (hx : Ev (x ≠ 0)) {k k' : Hy (V 4)} (hk : ‖k‖ ≐ₛ 1) (hk' : ‖k'‖ ≐ₛ 1) (ht : Twin k k') :
    Twin (force d s p x k) (force d' s' p' x k') := by
  simp only [force]
  refine gather (r := fun j => response d s p x ⟨k, Pi.single j 1⟩)
    (r' := fun j => response d' s' p' x ⟨k', Pi.single j 1⟩) ?_
  intro j
  refine h.response_twin hx hk hk' ⟨ht, ?_⟩
  change Twin (E := Ten ℂ) (Pi.single j 1) (Pi.single j 1)
  exact Twin.refl (by ugrow [])

public theorem force_twin (h : Mill d s p) (h' : Mill d' s' p')
    (hd : Nudge d d') (hs : Function.uncurry s ≋ Function.uncurry s')
    (hp : Face.Near p p')
    (hx : Ev (x ≠ 0)) {u : Hy (V 3)} (hu : ‖u‖ ≐ₛ 1) :
    Twin (force d s p x (wav (mat (d.g x)) u)) (force d' s' p' x (wav (mat (d'.g x)) u)) := by
  have hn : Neighbors d d' s s' p p' := ⟨h,h',hd,hs,hp⟩
  exact hn.force_all hx (freq_size h.day sharp_le hx hu) (freq_size h'.day sharp_le hx hu)
    (root_twin h.day hd hx hu (true,0)).1

end Mill

end

/-! ## Benchmark identity

The same pair integrand used in the force and in the benchmark gives,
for the geometric glint, the expected chartwise expression. We also
record continuity and size properties for quadrature.
-/

private def glimmer (d : Core) (x : V 4) (i : JetIx) (b : V 4) (ξ : V 3) : Jets ℂ :=
  ∑ a,
    let t := baseTone d x ξ a
    star (t.jet i) • t.atShift b

private theorem glimmer_eq (d : Core) (s : Light) (x : V 4) (i : JetIx) (b : V 4) (ξ : V 3) :
    (∑ a, (pt d s x i ξ a).atShift b) = s x ξ • glimmer d x i b ξ := by
  simp only [pt,Tone.pair,Tone.atShift_scale,Complex.coe_smul,glimmer,Finset.smul_sum]

private theorem glimmer_cont [Wave.PolarBase] (d : Core) (x : V 4)
    (h : Wave.GoodPair (d.g x) (d.block x)) (i : JetIx) (b : V 4)
    {ξ : V 3} (hξ : ξ ≠ 0) :
    ContinuousAt (fun z : V 4 × V 3 => glimmer d x i z.1 z.2) (b, ξ) := by
  refine ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0) ?_
  unfold glimmer
  refine .sum fun a _ => ?_
  let t (z : V 4 × V 3) := baseTone d x z.2 a
  have hk : ContDiffAt ℝ 0 (fun z => (t z).k) (b, ξ) := by
    change ContDiffAt ℝ 0 (fun z : V 4 × V 3 =>
      if a.1 then _ else _) (b,ξ)
    have hw := (cd_wav (n := 0) h.sliced hξ).comp (b, ξ)
      (f := fun z : V 4 × V 3 => (mat (d.g x), z.2)) (contDiffAt_const.prodMk contDiffAt_snd)
    by_cases ha : a.1
    · simp only [ha, ↓reduceIte]
      exact hw
    · simp only [ha]
      exact hw.neg
  have hm : ContDiffAt ℝ 0
      (fun z : V 4 × V 3 => Wave.amplitude (d.g x) (d.block x) z.2) (b,ξ) :=
    Wave.amplitude_cd contDiffAt_const contDiffAt_const contDiffAt_snd h hξ
  have hu : ContDiffAt ℝ 0
      (fun z : V 4 × V 3 => fun i j => Wave.amplitude (d.g x) (d.block x) z.2 i j) (b,ξ) := hm
  have hi : ContDiff ℝ 0 (injectVec (ι := SymIx) ℂ) :=
    (LinearMap.toContinuousLinearMap (injectVec (ι := SymIx) ℂ)).contDiff
  have ha : ContDiffAt ℝ 0 (fun z => (t z).amp) (b,ξ) :=
    hi.contDiffAt.comp (b,ξ)
      (f := fun z : V 4 × V 3 => fun i => Wave.amplitude (d.g x) (d.block x) z.2 i a.2)
      (contDiffAt_pi.mpr fun i => contDiffAt_pi.mp (contDiffAt_pi.mp hu i) _)
  have he := contDiffAt_pi.mp (Tone.contDiffAt_jet (t := t) hk ha) i
  exact (Complex.conjCLE.contDiff.comp_contDiffAt _ he).smul
    (Tone.contDiffAt_atShift (t := t) contDiffAt_fst hk ha)

public theorem chartTone_scale (c : Chart) (d : Core) (x y : V 4) (ζ : V 3)
    (h : 0 < c.rho y) (a : Mark) :
    chartTone c (d.g x) (d.block x) y ζ a =
      (baseTone d x (rayScale c y • ζ) a).scale (√(c.rho y)) := by
  simp only [chartTone,chartFreq,baseTone,rayScale,div_eq_mul_inv,mul_smul,
    wav_smul _ _ h.le,amplitude_smul _ _ h]
  refine Tone.ext rfl ?_
  simp only [Tone.scale,asTone,Complex.coe_smul,Matrix.smul_apply]
  rw [← map_smul]
  congr 1
  funext i
  exact (smul_inv_smul₀ (Real.sqrt_pos.mpr h).ne' _).symm

private theorem wave_scale (t : Tone) (i : JetIx) (b : V 4) {r : ℝ} (hr : 0 < r) :
    star ((t.scale (√r)).jet i) • (t.scale (√r)).atShift b =
      r • star (t.jet i) • t.atShift b := by
  rw [Tone.jet_scale,Tone.atShift_scale,Pi.smul_apply,smul_eq_mul,star_mul,
    Complex.star_def, Complex.conj_ofReal, mul_smul, Complex.coe_smul,
    Complex.coe_smul, ← mul_smul (√r), Real.mul_self_sqrt hr.le, smul_comm _ r]

public theorem Shell.benchmark [Wave.PolarBase]
    {c : Chart} {q : Spectrum} {x : V 4} {l u : ℝ}
    (h : Shell c q x l u) {d : Core} (hd : Wave.GoodPair (d.g x) (d.block x)) :
    Mass.benchmark d (glint c q) x = chartBenchmark c d q x := by
  funext i b
  simp only [Mass.benchmark, glimmer_eq]
  rw [h.integral_glint, chartBenchmark]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hr := h.rho j hj
    simp only [chartTone_scale _ _ _ _ _ hr, wave_scale _ _ _ hr, glimmer, Finset.smul_sum]
  · exact fun _ hξ => (glimmer_cont d x hd i b hξ).comp
      (f := fun ξ : V 3 => (b,ξ)) (continuousAt_const.prodMk_nhds continuousAt_id)

public theorem zero_benchmark {c : Chart} (hc : c.Works) (q : Spectrum) (d : Core) :
    benchmark d (glint c q) 0 = chartBenchmark c d q 0 := by
  funext i b
  simp [benchmark, glimmer_eq, glint, chartBenchmark,hc.rowsAt_zero]

public theorem good_pair {d : Hy Core} (hd : Background d) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    Ev (Wave.GoodPair (d.g x) (d.block x)) := by
  filter_upwards [hx,hd.good,hd.pos] with _ hx h p
  exact ⟨h x hx, p hx⟩

variable [Freq]

public theorem Rapid.glimmer [Wave.PolarBase]
    {s : Hy Light} (hs : Rapid s) {d : Hy Core} (hd : Background d)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (i : JetIx) :
    Ev (Continuous fun z : V 4 × V 3 => ∑ a, (pt d s x i z.2 a).atShift z.1) := by
  have ho : Ev ((x,0) ∉ tsupport (Function.uncurry s)) := by
    refine ev_not.mpr fun h => ?_
    exact ev_not.mp (nz (hs.supp hx h)) (.of_forall rfl)
  filter_upwards [hx, hs.lit.cd 0, good_pair hd hx, ho] with _ hx hc hg ho
  simp only [glimmer_eq]
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨b,ξ⟩
  have hi : ContinuousAt (fun z : V 4 × V 3 => (x,z.2)) (b,ξ) :=
    continuousAt_const.prodMk_nhds continuousAt_snd
  by_cases hξ : ξ = 0
  · subst ξ
    refine continuousAt_const (y := 0) |>.congr ?_
    filter_upwards [hi.eventually (notMem_tsupport_iff_eventuallyEq.mp ho)] with z hz
    change s x z.2 = 0 at hz
    simp [hz]
  · exact ((hc x hx ξ).continuousAt.comp (f := fun z : V 4 × V 3 => (x,z.2)) hi).smul
      (glimmer_cont d x hg i b hξ)

omit [Freq] in
public theorem mark_constant (a : Hy Mark) : ∃ j : Mark, Ev (a = j) := by
  by_contra! hn
  have : Ev (∀ j, a ≠ j) := eventually_all.mpr fun j => ev_not.mpr (hn j)
  exact ev_const.mp (this.mono fun h => h a rfl)

public theorem Rapid.pt_hard [Later] [Wave.PolarBase]
    {s : Hy Light} (hs : Rapid s) {d : Hy Core} (hd : Background d)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐ₛ 1)
    (i : JetIx) (a : Hy Mark) :
    ‖(pt d s x i ξ a).amp‖ ≲ₛ 1 ∧ ‖(pt d s x i ξ a).k‖ ≐ₛ 1 := by
  constructor
  · obtain ⟨j,he⟩ := mark_constant a
    have hp := hs.pt_runs hd (Path.const (E := ℝ) sharp_le hx)
      (Sail.const (nz hξ)) (weight_small hξ) i j 0
    have ha : ‖(pt d s x i ξ j).amp‖ ≲ₛ 1 := by simpa using hp.amp.val
    exact .trans (.of_abs_le (he.mono fun h => by rw [h])) ha
  · change ‖signed a.1 (wav (mat (d.g x)) ξ)‖ ≐ₛ 1
    simpa only [norm_signed] using freq_size hd sharp_le hx hξ

/-! ## Payment -/

private def clmul : Mat 10 10 →L[ℝ] Mat 10 10 →L[ℝ] Mat 10 10 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ _))

omit [Freq] in
public theorem chartFreq_wav (c : Chart) (g : Ten ℝ) (y : V 4) (ζ : V 3) :
    chartFreq c g y ζ = wav (mat g) (c.rho y • c.B⁻¹ • ζ) :=
  (wav_smul _ _ (c.rho_nonneg _)).symm

private theorem gather_pay [Wave.PolarBase]
    {d : Hy Core} {s : Hy Light} {p : Hy Face}
    {b : Budget} (h : Mill d s p) (hub : b ≤ subpow)
    {c : Hy Chart} (j : Hy ℤ) {Y : Hy (Face.Params → V 4)}
    (hB : c.B ≐[b] 1) (hr : c.rho (Y 0) ≐[b] 1)
    (hp : Path b (fun z => c.phys j (Y z)))
    (hy : AllJetAt b 1 (fun z => c.rho (Y z)) 0)
    {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐[b] 1) :
    AllJetAt b 1 (fun z => launch c d s p j (Y z) (ξ + z.2)) 0 := by
  simp only [launch, chartFreq_wav]
  let v : Hy (Face.Params → V 3) := fun z => c.B⁻¹ • (ξ + z.2)
  have hv : ‖v 0‖ ≐[b] 1 := by
    simp only [v,Prod.snd_zero,add_zero]
    vgrow [hB,hξ]
  have hsv : Sail b v := ⟨nz hv, (show AllJetAt b 1 v 0 from by
    unfold v
    jgrow [hB,hξ]).mono hv.2⟩
  have hu : ‖c.rho (Y 0) • v 0‖ ≐[b] 1 := by vgrow [hv,hr]
  have hf := h.force_jets (u := fun z => c.rho (Y z) • v z) hub hp
    ⟨nz hu, by jgrow [hu,hv,hsv.jets,hy]⟩ hu
  exact (hf.bilinear clmul ((hp.medium h.day).amp hsv)).mono (by ugrow [hv])

private structure LaunchPath (b : Budget) (c : Hy Chart) (j : Hy ℤ) (y : Hy (V 4)) : Prop where
  B : c.B ≐[b] 1
  rho : c.rho y ≐[b] 1
  path : Path b (fun z : Face.Params => c.phys j (y + c.step z.1))
  jets : AllJetAt b 1 (fun z : Face.Params => c.rho (y + c.step z.1)) 0

omit [Freq] in
private theorem step0 (c : Chart) : c.step 0 = 0 := by simp [Chart.step]

omit [Freq] in
private theorem makeForce [Wave.PolarBase]
    (geo : ∀ [Freq] [Later] {b : Budget} {c : Hy Chart},
      Chart.Valid c → sharp ≤ b → ∀ {y : Hy (V 4)}, Ev (y ∈ c.zone 1) →
      ∀ j : Hy ℤ, LaunchPath b c j y) : ForceTheory := by
  constructor
  · intro _ _ d c s p hc hd hs hp j b y ξ hb hub hy hξ
    have hy := geo hc hb hy j
    exact gather_pay ⟨hd,hs,hp⟩ hub j hy.B
      (by simpa only [Prod.fst_zero,step0,add_zero] using hy.rho)
      hy.path hy.jets hξ
  · intro _ _ d d' c s s' p p' hc hd hd' hs hs' hp hp' hdd hss hpp j y ξ hy hξ
    have hy := geo hc sharp_le hy j
    have hx : Ev (c.phys j y ≠ 0) := by
      simpa only [Prod.fst_zero,step0,add_zero] using hy.path.nonzero
    simp only [launch, chartFreq_wav]
    have hv : ‖c.B⁻¹ • ξ‖ ≐ₛ 1 := by vgrow [hy.B,hξ]
    have hu : ‖c.rho y • c.B⁻¹ • ξ‖ ≐ₛ 1 := by vgrow [hy.rho,hv]
    have hf := Mill.force_twin ⟨hd,hs,hp⟩ ⟨hd',hs',hp'⟩ hdd hss hpp hx hu
    exact (hf.bil clmul (root_twin hd hdd hx hv (true,0)).2.1).dist

omit [Freq] in
public theorem makeForceTheory [Wave.PolarBase] : ForceTheory := by
  apply makeForce
  intro _ _ b c hc hb y hy j
  have hd : Ev (c.D⁻¹ ≠ 0) := hc.dPos.mono fun h => inv_ne_zero h.ne'
  have e : Ev (stretch c.D⁻¹ (stretch c.D⁻¹⁻¹ y) = y) :=
    hd.mono fun h => stretch_inv_stretch h y
  have hz : Ev (stretch c.D⁻¹ (stretch c.D⁻¹⁻¹ y) ∈ c.zone 1) :=
    (hy.and e).mono fun h => h.2.symm ▸ h.1
  have hf : AllJetAt b 1 (fun z : Face.Params => z.1) 0 := by jgrow []
  refine ⟨by ugrow [hc.bSize,hb], by ugrow [hc.rho_bound hy,hb], ⟨?_,?_,hb⟩,?_⟩
  · simp only [Prod.fst_zero, step0, add_zero]
    exact (hc.works.and hy).mono fun h => h.1.phys_ne h.2 j
  · simp only [Prod.fst_zero, map_zero, add_zero, ← Chart.stretch_eq]
    have hp := hf.comp_left (((stretch_center_jet hd).mpr (hc.phys_jet hz j)).mono_budget hb)
    exact hp.mono (.of_ev_eq (e.mono fun h => by rw [h]))
  · simp only [← Chart.stretch_eq]
    exact hf.comp_left (((stretch_center_jet hd).mpr (hc.rho_jet hz)).mono_budget hb)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Mass.makeForceTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass
