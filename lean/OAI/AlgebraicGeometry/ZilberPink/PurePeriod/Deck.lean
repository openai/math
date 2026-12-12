module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotientBasic

/-!
# Deck markings

Use an arbitrary choice to assign a group element even to
pairs in different fibers.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Set Filter Topology
open scoped Matrix.Norms.Operator

open AG

namespace PeriodQuotient
variable {s : PureDomain} (V : PeriodQuotient s)

private lemma exists_tag (d : s.D) :
    ∃ g ∈ V.Γ, g • Function.invFun V.p (V.p d) = d :=
  (V.fiber _ _).mp (Function.invFun_eq ⟨_,rfl⟩)

private def tag (d) := (V.exists_tag d).choose

private lemma mem_tag (d) : V.tag d ∈ V.Γ := (V.exists_tag d).choose_spec.1

private lemma tag_smul {g} (hg : g ∈ V.Γ) (d) :
    V.tag (g • d) = g * V.tag d := by
  have ht (x) : V.tag x • Function.invFun V.p (V.p x) = x := (V.exists_tag x).choose_spec.2
  exact V.smul_inj (V.mem_tag _) (V.Γ.mul_mem hg (V.mem_tag _)) ((ht _).trans
    (by rw [V.p_smul hg, mul_smul, ht]))

/-- Deck marking from a to b (a sent to b provided they're in the same fiber). -/
def deck (a b : s.D) := V.tag b * (V.tag a)⁻¹

lemma deck_mem (a b) : V.deck a b ∈ V.Γ := V.Γ.mul_mem (V.mem_tag _) (V.Γ.inv_mem (V.mem_tag _))

lemma deck_left {g} (hg : g ∈ V.Γ) (a b) :
    V.deck (g • a) b = V.deck a b * g⁻¹ := by
  rw [deck,V.tag_smul hg,mul_inv_rev,deck,mul_assoc]

lemma deck_right {g} (hg : g ∈ V.Γ) (a b) :
    V.deck a (g • b) = g * V.deck a b := by
  rw [deck,V.tag_smul hg,deck,mul_assoc]

lemma deck_eq {g} (hg : g ∈ V.Γ) {a b} (e : g • a = b) : V.deck a b = g := by
  rw [← e, V.deck_right hg, deck, mul_inv_cancel, mul_one]

lemma deck_smul {a b} (h : V.p a = V.p b) : V.deck a b • a = b := by
  obtain ⟨g,hg,e⟩ := (V.fiber _ _).mp h
  rw [V.deck_eq hg e,e]

lemma deck_limit {Y : Type*} {l : Filter Y} {a b} {f g : Y → s.D}
    (e : V.p a = V.p b) (ha : Tendsto f l (𝓝 a)) (hb : Tendsto g l (𝓝 b))
    (h : ∀ᶠ y in l, V.p (f y) = V.p (g y)) :
    ∀ᶠ y in l, V.deck (f y) (g y) = V.deck a b := by
  obtain ⟨U,hU,inj⟩ := (V.holIsoAt b).holImmersionAt.injOn
  have hd := ((s.continuous_smul (V.deck a b)).tendsto _).comp ha
  rw [V.deck_smul e] at hd
  filter_upwards [h,hd hU,hb hU] with y hy hd hg
  exact V.deck_eq (V.deck_mem _ _) (inj hd hg ((V.p_smul (V.deck_mem _ _) _).trans hy))

end PeriodQuotient
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
