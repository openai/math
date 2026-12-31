module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Rail
import OAI.NumberTheory.Langlands.PlacePt.PointRational

/-!
# Spray coupons
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

open Real (exp)
open Set TimeGroup
open scoped NNReal

variable {p : Rail K}

/-- The price b covers p with a pin at the other axis of duration a. -/
def Pays (p : Rail K) (a b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ ⦃i j⦄, i ≠ j → F.Suffices (p.cut i j) (F.pin j a) (F.pin i b)

namespace Oil

variable {F} (o : F.Oil)

include o in
theorem pay (ha : 0 ≤ a) (hb : 0 ≤ b) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (hst : s+t=1)
    (h : ∀ x : PlacePt K, x.rational = F.v →
      let u := s⁻¹ • p.profile
      let d := (t:ℝ)⁻¹ * a
      let X := drop F.v b
      SprayRules x u d X → SprayPass x u d X) :
    F.Pays p a b := by
  have nb := drop_nonneg F.v hb
  refine ⟨hb,fun i j ij => o.spray ij ha hb hs ht hst (ConeSpray.of_pos nb ?_)⟩
  intro x d
  change 0 < (↑(t⁻¹) : ℝ) * drop _ a _ at d
  change SprayPass _ _ ((↑(t⁻¹) : ℝ) * drop _ a _) _
  rw [drop_apply,NNReal.coe_inv] at *
  split at d
  · rename_i e
    rw [ite_eq_left e]
    apply h x e
    apply o.rules x _ d nb
    exact continuous_const.mul p.val.continuous
  simp at d

private theorem cost {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) {x : PlacePt K}
    (e : x.rational = F.v) {r w : ℝ}
    (h : ∀ z, 0 < p z → r * p z ≤ s*b ∧ w*a ≤ scale z * (t*b)) :
    TP.Pays x (s⁻¹ • p.profile) ((t:ℝ)⁻¹ * a) (drop F.v b) r w := by
  intro z pos
  rw [Profile.smul_apply,NNReal.coe_inv] at pos ⊢
  obtain ⟨x₁,x₂⟩ := h z (pos_of_mul_pos_right pos (by positivity))
  rw [drop_apply,ite_eq_left (show (z • x).pinPoint.rational = F.v from
    (x.rational_smul z).trans e)]
  rw [mul_left_comm r, mul_left_comm w]
  exact max_le ((inv_mul_le_iff₀ (by positivity : 0 < (s:ℝ))).mpr x₁)
    ((div_le_iff₀' (scale_pos _)).mpr ((inv_mul_le_iff₀ (by positivity : 0 < (t:ℝ))).mpr
      (by rwa [mul_left_comm (t:ℝ)])))

end Oil

/-- Support criterion justifying the rate. Either short span, or single
lane. -/
inductive Exact (p : Rail K) : ℝ → Prop
| short {l w : ℝ} (hw : 0 ≤ w) (hw' : w < F.v.period)
    (h : ∀ z, 0 < p z → z.1.toAdd ∈ Icc l (l+w)) :
    Exact p F.v.period
| lane {r : ℝ} (pos : 0 < F.v.period)
    (h : ∀ x : PlacePt K, x.rational = F.v → ∃ E : GField, shard x E ≤ r ∧
      ∀ a b, 0 < p a → 0 < p b → a • x = b • x → a.1 = b.1 ∧
        GalCompact.artin K E a.2 = GalCompact.artin K E b.2) :
    Exact p r

namespace Oil

variable {F} (o : F.Oil)
include o

theorem exact_cost (ha : 0 ≤ a) (hb : 0 ≤ b) {r} (ex : F.Exact p r)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (h : ∀ z, 0 < p z → r * p z ≤ (1-ε)*b ∧ a ≤ scale z * (ε*b)) :
    F.Pays p a b := by
  let s : ℝ≥0 := ⟨1-ε, (sub_pos.mpr he').le⟩
  let t : ℝ≥0 := ⟨ε, he.le⟩
  have hs : 0 < s := sub_pos.mpr he'
  have ht : 0 < t := he
  apply o.pay ha hb hs ht (Subtype.ext (sub_add_cancel ..))
  intro x e _ _ _ k
  have c := cost hs ht e (r := r) (w := 1) (a := a) (b := b) (p := p)
    (fun z u => by rw [one_mul]; exact h z u)
  have live {z} (l : 0 < (s⁻¹ • p.profile) z) : 0 < p z :=
    pos_of_mul_pos_right l (NNReal.coe_nonneg s⁻¹)
  cases ex with
  | short hw hw' w =>
    apply k.short hw ⟨_,fun z l => w z (live l)⟩ (by rwa [e])
    rwa [e]
  | lane pos w =>
    obtain ⟨E,g,y⟩ := w x e
    exact k.punct (by rwa [e])
      (fun _ _ l m u => (y _ _ (live l) (live m) u).2)
      (fun _ _ l m u => (y _ _ (live l) (live m) u).1)
      (c.mono (by positivity) g le_rfl)

theorem clearance (ha : 0 ≤ a) (L H l : ℝ) (hL : 0 ≤ L) :
    ∃ b, ∀ p : Rail K, ∀ u, l ≤ u →
      (∀ z, 0 < p z → z.1.toAdd ∈ Icc u (u+L) ∧ p z ≤ H) →
      F.Pays p a b := by
  let r := (L + 3 * (F.v.period+1)) / (1/2)
  let w : ℝ := (1-1/2)⁻¹
  let b := max (w*a / exp l) (r*H)
  have hb : 0 ≤ b := le_max_of_le_left (by unfold w; positivity)
  let s : ℝ≥0 := 1/2
  have hs : 0 < s := by unfold s; norm_num
  refine ⟨b+b,fun p u e h => ?_⟩
  apply o.pay ha (add_nonneg hb hb) hs hs (by unfold s; norm_num)
  intro x g _ _ _ k
  apply k.long hL ⟨u, fun z j =>
    (h z (pos_of_mul_pos_right j (NNReal.coe_nonneg s⁻¹))).1⟩
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [g]
  apply cost hs hs g
  intro z j
  rw [show s * (b+b) = b by simp only [s]; push_cast; ring]
  obtain ⟨⟨z₁,-⟩,z₂⟩ := h z j
  have r₀ : 0 ≤ r := by have := F.v.period_nonneg; unfold r; positivity
  exact ⟨(mul_le_mul_of_nonneg_left z₂ r₀).trans (le_max_right ..),
    ((div_le_iff₀' (Real.exp_pos l)).mp (le_max_left _ (r*H))).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (e.trans z₁)) hb)⟩

end Oil

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
