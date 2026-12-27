module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {p q : I → Pole}

namespace Pole

instance : Controls Pole where
  controlled u p :=
    (∃ F, ∀ i, (p i).AtLevel F) ∧ ∃ B, ExpLin u B ∧ ∀ i, (p i).BoundedBy (B i)
  const u p := by
    obtain ⟨F,hF⟩ := p.exists_atLevel
    obtain ⟨B,hB⟩ := p.exists_boundedBy
    exact ⟨⟨F, fun _ => hF⟩, _, ExpLin.const u B, fun _ => hB⟩
  add := by
    rintro _ _ _ _ ⟨⟨F,hF⟩,_,hB,hb⟩ ⟨⟨L,hL⟩,_,hC,hc⟩
    exact ⟨⟨F ⊔ L, fun i => ((hF i).mono le_sup_left).add ((hL i).mono le_sup_right)⟩,
      _, hB.add hC, fun i => (hb i).add (hc i)⟩
  neg := by
    rintro _ _ _ ⟨⟨F,hF⟩,_,hB,hb⟩
    exact ⟨⟨F, fun i => (hF i).neg⟩, _, hB, fun i => (hb i).neg⟩
  ite := by
    rintro _ _ _ _ t _ ⟨⟨F,hF⟩,_,hB,hb⟩ ⟨⟨L,hL⟩,_,hC,hc⟩
    refine ⟨⟨F ⊔ L, fun i => ?_⟩, _, ExpLin.ite t hB hC, fun i => ?_⟩
    · dsimp only
      split; exact (hF i).mono le_sup_left; exact (hL i).mono le_sup_right
    · dsimp only
      split; exact hb i; exact hc i
  reindex := by
    rintro _ _ _ _ _ r hr ⟨⟨F,hF⟩,_,hB,hb⟩
    exact ⟨⟨F, fun _ => hF _⟩, _, (hB.comp r).mono hr, fun _ => hb _⟩

lemma controlled_iff :
    Controlled u p ↔ (∃ F, ∀ i, (p i).AtLevel F) ∧ ∃ B, ExpLin u B ∧ ∀ i, (p i).BoundedBy (B i) :=
  Iff.rfl

end Pole

namespace Controlled

variable (hp : Controlled u p)
include hp

lemma pole_level : ∃ F, ∀ i, (p i).AtLevel F := hp.1
lemma pole_bound : ∃ B, ExpLin u B ∧ ∀ i, (p i).BoundedBy (B i) := hp.2

lemma pole_of_le (h : ∀ i, |q i| ≤ |p i|) (hl : ∃ F, ∀ i, (q i).AtLevel F) :
    Controlled u q := by
  obtain ⟨_,hB,hb⟩ := hp.pole_bound
  exact ⟨hl, _, hB, fun i => (hb i).of_le (h i)⟩

lemma pole_mass : ExpLin u (fun i => (p i).width) := by
  obtain ⟨_,hB,hb⟩ := hp.pole_bound
  exact (hB.mul ((ExpLin.const _ 3).mul (hB.add (ExpLin.const _ 1)))).of_le'
    (fun i => (hb i).width)

lemma pole_apply (x : I → Label) : ExpLin u (fun i => p i (x i)) := by
  obtain ⟨_,hB,hb⟩ := hp.pole_bound
  exact hB.of_le' (fun i => (hb i).depth _)

lemma pole_smul {c : I → ℝ} (hc : ExpLin u c) : Controlled u (fun i => c i • p i) := by
  obtain ⟨⟨F,hF⟩,_,hB,hb⟩ := hp
  exact ⟨⟨F, fun i => (hF i).smul _⟩,
    _, (hc.abs.mul hB).max hB, fun i => (hb i).smul _⟩

lemma pole_mul (hq : Controlled u q) : Controlled u (fun i => p i * q i) := by
  obtain ⟨⟨F,hF⟩,_,hB,hb⟩ := hp
  obtain ⟨⟨L,hL⟩,_,hC,hc⟩ := hq
  exact ⟨⟨F ⊔ L, fun i => ((hF i).mono le_sup_left).mul ((hL i).mono le_sup_right)⟩,
    _, (hB.mul hC).max hB, fun i => (hb i).mul (hc i)⟩

lemma pole_pin : Controlled u (fun i => (p i).pin) := by
  obtain ⟨F,hF⟩ := hp.pole_level
  exact hp.pole_of_le (by rintro i (x|z) <;> simp) ⟨F, fun i => (hF i).pin⟩

lemma pole_anchor : Controlled u (fun i => (p i).anchor) := by
  obtain ⟨F,hF⟩ := hp.pole_level
  exact hp.pole_of_le (by rintro i (x|z) <;> simp) ⟨F, fun i => (hF i).anchor⟩

lemma pole_posPart : Controlled u (fun i => (p i)⁺) := by
  obtain ⟨F,hF⟩ := hp.pole_level
  refine hp.pole_of_le (fun i => ?_) ⟨F, fun i => (hF i).sup (.zero _)⟩
  rw [abs_of_nonneg (posPart_nonneg _)]
  exact sup_le (le_abs_self _) (abs_nonneg _)

lemma pole_sup (hq : Controlled u q) : Controlled u (fun i => p i ⊔ q i) := by
  refine ((hp.sub hq).pole_posPart.add hq).congr (fun i => ?_)
  change ((p i - q i) ⊔ 0) + q i = _
  rw [sup_add, sub_add_cancel, zero_add]

lemma pole_inf (hq : Controlled u q) : Controlled u (fun i => p i ⊓ q i) :=
  (hp.neg.pole_sup hq.neg).neg.congr (fun _ => by rw [neg_sup, neg_neg, neg_neg])

omit hp

lemma pole_band {a b : I → ℝ} (ha : ExpLin u a) (hb : ExpLin u b) :
    Controlled u (fun i => Pole.band (a i) (b i)) := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  exact ⟨⟨F, fun _ => Pole.atLevel_band ..⟩, _, (ExpLin.const _ 1).max (ha.abs.max hb.abs),
    fun _ => .band _ _⟩

lemma pole_atBase {v : I → Place ℚ} (h : ExpLin u (fun i => (v i).size)) :
    Controlled u (fun i => Pole.atBase (v i)) := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  exact ⟨⟨F, fun _ => Pole.atLevel_atBase ..⟩, _, h, fun _ => Pole.boundedBy_atBase _⟩

lemma pole_fence {B} (h : ExpLin u B) : Controlled u (fun i => Pole.fence (B i)) := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  exact ⟨⟨F, fun _ => Pole.atLevel_fence ..⟩, _, (ExpLin.const _ 1).max h,
    fun _ => Pole.boundedBy_fence _⟩

end Controlled

namespace Pole

instance : ControlsLattice Pole where
  sup := Controlled.pole_sup
  inf := Controlled.pole_inf

instance : ControlsSMul Pole where
  smul_control hc hp := hp.pole_smul hc

instance : ControlsMass Pole where
  mass_control := Controlled.pole_mass

end Pole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
