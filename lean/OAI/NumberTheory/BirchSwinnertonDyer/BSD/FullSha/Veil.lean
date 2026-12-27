module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.GainResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Races

/-!
# Uniting branch flags

The mask on the slot tensored with the spectator, its pricing
and independence from regular cuts. Assembly of the band.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat P2 P2.H
open scoped SimpleScore

open Classical
namespace Cubby.Net
variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
    {K₀ K K' : Level} {p : Nat.Primes} {h : K₀ ≤ K} {h' : K ≤ K'}
    {V M : A.C} {Q : Pins K p → SimpleScore (Cut V)}
    [Neutral V] [Neutral M] {d : Drum s p K'}
    {U : d.Point → Gate V M} {Y : SimpleScore (Cut M)}
    {c : Cubby s h} {T : Tape A} [T.Base]
    (W : c.Net Q T) (L : Loaded s Q h h' d U Y)

variable (M) in
/-- Spectator extension of the net. -/
def xt : Unite ((c.slot Q T : A.C) ⊗ M) (c.twig M Q T) (c.total T ⊗ (V ⊗ M)) :=
  W.tx (fun _ => α_ _ _ M) (α_ _ _ _)

variable (M) in
omit [Neutral V] [T.Base] in
lemma xt_vent (σ) : (W.xt M).vent σ = c.drain M Q T σ := by
  rw [xt, Unite.vent_tx, W.vents, drain]
  monoidal

/-- Proposed mask. -/
def veil := (W.xt M).unite (L.F c T)

lemma rational_veil : (W.veil L).Rational :=
  (W.xt M).rational_unite _ (L.rational_F c T)

lemma bounds_veil : 0 ≤ W.veil L ∧ W.veil L ≤ SimpleScore.const (4*s.L) :=
  (W.xt M).bounds _ (L.F_bounds c T)

open SimpleScore

lemma start : W.wake ⊠ₐ Y = (W.xt M).unite (L.G c T) := by
  rw [wake, W.toUnite.tensor_unite (fun _ => α_ _ _ M) (α_ _ _ _), xt]
  congr 1
  funext σ
  rw [← tensor_zero, tensor_assoc, zero_tensor]
  rfl

lemma size_veil (t) :
    size ((W.veil L).level t) = size ((W.wake ⊠ₐ Y).level t) := by
  rw [W.start L]
  simp only [veil, Unite.level_unite, Unite.size_meet, L.size_F]

variable (i : d.Point)

/-- Holding a target gate. -/
lemma target (g : Gate (c.slot Q T : A.C) M)
    (hg : Gate.Hom (c.slot Q T).arrow g ((U i).before (c.S T))) :
    g ▶ₐ Y.cylR _ = (W.xt M).unite (L.H c T i) := by
  let m (σ : Branch h) := L.ink.gate σ (U i) (L.fixes i)
  let b σ := c.branch T σ ◁ᵢ m σ
  have h σ : g.hom ≫ (W.xt M).leg σ = (W.xt M).leg σ ≫ (b σ).hom := by
    have h := W.hom_leg L.ink _ (L.fixes i) hg σ
    unfold Gate.Hom at h
    rw [xt, Unite.leg_tx, ← Category.assoc, h, Gate.before]
    simp [b,m]
  have h0 : W.unite (fun _ => (0 ⊠ₐ 0)) = 0 := by
    simp only [zero_tensor, cylR_zero]
    exact W.unite_const 0
  rw [← zero_tensor, ← h0, W.toUnite.tensor_unite (fun _ => α_ _ _ M) (α_ _ _ _),
    ← xt, (W.xt M).slide g b h]
  congr 1
  funext σ
  unfold b
  rw [tensor_assoc, slide_whiskerLeft, zero_tensor (s.cell Q σ : A.C)]
  rfl

omit [Neutral V] [T.Base] in
lemma release (f : ∀ σ, SimpleScore (Cut (c.twig M Q T σ))) :
    (W.xt M).release f = c.drainSize T f := by
  funext
  simp only [drainSize, Unite.release, W.xt_vent M]

lemma cost_veil :
    (W.veil L).cost - (W.wake ⊠ₐ Y).cost =
    c.gain T (L.F c T) - c.gain T (L.G c T) +
      ∑ σ, ((L.F c T σ).cost - (L.G c T σ).cost) := by
  rw [W.start L, veil, (W.xt M).cost_diff _ _ _ (L.rational_F c T) (L.rational_G c T)
    (L.F_bounds c T) (L.G_bounds c T)
    (by rw [W.release]; exact c.integrable_drainSize T (L.rational_F c T))
    (by rw [W.release]; exact c.integrable_drainSize T (L.rational_G c T))
    (L.size_F c T)]
  simp only [W.release, gain]

variable (links : c.Links T h')
include links

lemma gap (g : Gate (c.slot Q T : A.C) M)
    (hg : Gate.Hom (c.slot Q T).arrow g ((U i).before (c.S T))) :
    (∫ t, dist ((d.depth A i).spec ((W.veil L).level t))
      ((d.depth A i).spec (g.target (Y.level t)))) =
      ∑ σ, L.discrepancy c T i σ := by
  change (∫ t, dist _ ((d.depth A i).spec ((g ▶ₐ Y.cylR _).level t))) = _
  rw [W.target L i g hg]
  exact (W.xt M).distance _ _ (L.rational_F c T) (L.rational_H c T i)
    (links.kill_total.tensor_right _)
    ((s.postDepth_coprm_shiftP L.unram _).symm.of_le_left (d.depth_le_shiftP A i))

lemma fee (hg : s.GainOK A) (g : d.Point → Gate (c.slot Q T : A.C) M)
    (hi : ∀ i, Gate.Hom (c.slot Q T).arrow (g i) ((U i).before (c.S T))) :
    (d.events A).fee g Y (W.veil L) ≤
      (W.wake ⊠ₐ Y).cost + c.μ*s.θ*s.L^(-11:ℝ) := by
  rw [Terminal.Events.fee_expand, d.depth_events]
  simp_rw [fun i => W.gap L i links (g i) (hi i)]
  rw [Finset.sum_comm]
  have h := hg L c T links
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← add_assoc, ← W.cost_veil L] at h
  linarith only [h]

end Cubby.Net
end BSD.FullSha

namespace BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat P2 P2.H
open scoped SimpleScore

open Classical
namespace Cubby.Net

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
    {K₀ K K' : Level} {p : Nat.Primes} {h : K₀ ≤ K} {h' : K ≤ K'}
    {V M : A.C} {Q : Pins K p → SimpleScore (Cut V)}
    [Neutral V] [Neutral M] {d : Drum s p K'}
    {U : d.Point → Gate V M} {Y : SimpleScore (Cut M)}
    {c : Cubby s h} {T : Tape A} [T.Base]
    (W : c.Net Q T) (L : Loaded s Q h h' d U Y)

variable {x : Cut (c.slot Q T : A.C)} (hx : c.Regular Q T x)
  (σ : Branch h)

variable (x) in
def leaf : Cut (c.node Q T σ) := pushCut (W.leg σ) x

omit [Neutral V] [T.Base] in
lemma push_leaf : pushCut (c.untie Q T σ) (W.leaf x σ) =
    pushCut ((c.slot Q T).arrow ≫ c.proj T σ ▷ V) x := by
  rw [leaf, ← pushCut_comp, W.legs]

include hx
omit [Neutral V] in
lemma size_leaf_age (i : unitInterval) :
    size (W.leaf x σ ⊓ c.ageB T σ i ⊗ₖ ⊤) = (1 - i.val)*size x / Nat.card (Branch h) := by
  rw [← pull_untie, ← size_pushCut_mono (c.untie Q T σ)]
  rw [pushCut_inf_pullCut, push_leaf]
  exact (hx σ).2 i

omit [Neutral V] in
lemma meet_leaf : x = W.meet (W.leaf x) := by
  apply eq_of_le_of_size_le ((W.le_meet _ _).mpr (fun _ => le_rfl))
  have hs j : size (W.leaf x j) = size x / Nat.card (Branch h) := by
    simpa [c.ageB_zero] using W.size_leaf_age hx j 0
  rw [W.size_meet]
  unfold leaf at hs
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

lemma size_inf_wake (hV : mass V = 1) (t) :
    size (x ⊓ W.wake.level t) = size x / c.μ * size (W.wake.level t) := by
  conv_lhs => rw [W.meet_leaf hx]
  rw [W.size_wake hV, W.level_wake, W.inf_meet, W.size_meet]
  simp_rw [W.size_leaf_age hx]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have := c.μ_pos
  field_simp

omit hx

variable (M x) in
def disc : Cut (c.twig M Q T σ) :=
  pushCut (α_ _ _ M).hom (W.leaf x σ ⊗ₖ ⊤)

include hx

variable (M) in
omit [Neutral V] in
lemma disc_meet :
    x ⊗ₖ ⊤ = (W.xt M).meet (W.disc M x) := by
  conv_lhs => rw [W.meet_leaf hx]
  exact W.tensor_meet _ _ _ _

lemma disc_fixed :
    ((s.cellTrans Q σ (L.move σ)).left (c.branch T σ)).push (W.disc M x σ) =
      W.disc M x σ := by
  let e := RIso.lattice _ (s.liftCut_cell Q σ)
  let r := (e.right M).left (c.branch T σ)
  have he : r.push (W.disc M x σ) = pushCut (α_ _ _ M).hom
      (pushCut ((c.slot Q T).arrow ≫ c.proj T σ ▷ V) x ⊗ₖ ⊤) := by
    unfold r e RIso.push
    rw [RIso.left_hom, RIso.right_hom, RIso.lattice_hom, ← RHom.map_whiskerRight,
      ← RHom.map_whiskerLeft]
    change pushCut _ (W.disc M x σ) = _
    rw [disc, ← pushCut_comp, ← associator_naturality_middle, pushCut_comp,
      ← untie, pushCut_whiskerRight, W.push_leaf]
  rw [Stage.cellTrans, RIso.conjIso_apply, RIso.left_trans, RIso.left_trans, RIso.push_trans,
    RIso.push_trans]
  change r.symm.push (((L.move σ).left _).push (r.push _)) = _
  rw [he, L.keeps σ _ (hx σ).1, ← he, RIso.symm_push]

lemma size_inf_disc (t) :
    size (W.disc M x σ ⊓ (L.F c T σ).level t) =
    size (W.disc M x σ ⊓ (L.G c T σ).level t) := by
  rw [L.F_eq, RIso.level_act]
  conv_lhs => rw [← W.disc_fixed L hx σ]
  let g := (s.cellTrans Q σ (L.move σ)).left (c.branch T σ)
  have hg (u v) : g.push u ⊓ g.push v = g.push (u ⊓ v) :=
    (Subobject.push_inf ..).symm
  rw [hg, RIso.size_push]

lemma independent (t) :
    size (x ⊗ₖ ⊤ ⊓ (W.veil L).level t) =
    size x * (size ((W.veil L).level t) / mass (c.slot Q T : A.C)) := by
  rw [W.size_veil L, L.ink.mass_slot c T L.massV, ← mul_div_assoc, ← div_mul_eq_mul_div,
    ← SimpleScore.tensor_indep (W.size_inf_wake hx L.massV),
    W.start L, W.disc_meet M hx, veil]
  simp only [Unite.level_unite, Unite.inf_meet, Unite.size_meet, W.size_inf_disc L hx]

end Cubby.Net
end BSD.FullSha

namespace BSD.FullSha

open P2 H SimpleScore Filter

/-- Loaded transfers give bands. -/
theorem band_impl (K₀ : Level)
    {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection] :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, s.BandReady K₀ T := by
  refine Eventually.of_forall fun k => ?_
  have scalar : ∀ᶠ s in k.life,
      16*s.P^(0.5:ℝ) + s.P^(10*k.a) + s.θ*s.L^(-11:ℝ) ≤ s.θ*s.L^(-10:ℝ) := by races
  filter_upwards [scalar, gain_ok A k, TapePrice.ready k T K₀] with s hs hgain hr
  intro K K' h h' p V M _ _ Q d U Y L
  constructor
  · intro c
    obtain ⟨links⟩ := c.links T h'
    obtain ⟨W⟩ := c.net T links L.unram L.ink
    exact W.under L.ink L.massV hr
  intro c
  obtain ⟨links⟩ := c.links T h'
  obtain ⟨W⟩ := c.net T links L.unram L.ink
  choose g hg using fun i => c.slotLift T L.ink _ (L.fixes i)
  refine ⟨g, W.veil L, W.rational_veil L, (W.bounds_veil L).1, (W.bounds_veil L).2,
    (W.fee L links hgain g hg).trans ?_, hg, fun _ hx => W.independent L hx⟩
  rw [cost_tensor W.rational_wake L.rational, L.massM, L.ink.mass_slot c T L.massV]
  linarith only [W.cost_wake L.ink L.massV hr,
    mul_le_mul_of_nonneg_left L.cost c.μ_pos.le, mul_le_mul_of_nonneg_left hs c.μ_pos.le]

end BSD.FullSha

end OAI.NumberTheory.BirchSwinnertonDyer
