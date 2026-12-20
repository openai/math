module

public import OAI.NumberTheory.BSD.Cat.SeedPair
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Degrees on a model

Additive seed and evaluation in a complete strict stage subject to the basic degree rules:
a closed degree function on the cut lattice of each generator; invariance under
isomorphisms in the seed; costs add on binary direct sums. This is a common ingredient
of the input and output to the extension theorem, and each trial for its extremal argument.

Here also is the additive part of variation, i.e. Lipschitz change along a generic isomorphism,
not necessarily a seed arrow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD
open HeckeWeil.AR ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed

variable {S : AddSeed} {G : Stage} [G.Full]

/-- Costs on a model. -/
structure Costs (m : S.Model G) where
  d (x : S.Obj) : Degree (m.obj x).Cut
  closed (x) : (d x).Closed
  prod {x y} (U : (m.obj x).Cut) (V : (m.obj y).Cut) :
    (d _).extd (m.prodCut U V) = (d x).extd U + (d y).extd V
  iso {x y} (e : x ≅ₚ y) (U : (m.obj x).Cut) :
    (d y).extd ((m.mapIso e).hom.map U) = (d x).extd U

namespace Costs
variable {m : S.Model G} (c : Costs m) {x y z : S.Obj}

/-! ## Constructor support -/

section
variable (d : (x : S.Obj) → Degree (m.obj x).Cut)

theorem prod_of (x y : S.Obj) (U : (m.obj x).Cut) (V : (m.obj y).Cut)
    (hr : (d _).reg (m.prodCut U V) ↔ (d x).reg U ∧ (d y).reg V)
    (hd : (d x).reg U → (d y).reg V →
      (d _).d (m.prodCut U V) = (d x).d U + (d y).d V) :
    (d _).extd (m.prodCut U V) = (d x).extd U + (d y).extd V := by
  by_cases hU : (d x).reg U
  · by_cases hV : (d y).reg V
    · rw [Degree.extd_eq _ (hr.mpr ⟨hU,hV⟩), Degree.extd_eq _ hU,
          Degree.extd_eq _ hV, hd hU hV, WithBot.coe_add]
    · rw [Degree.extd_not _ hV, WithBot.add_bot]
      exact Degree.extd_not _ fun h => hV (hr.mp h).2
  · rw [Degree.extd_not _ hU, WithBot.bot_add]
    exact Degree.extd_not _ fun h => hU (hr.mp h).1

theorem iso_of (e : x ≅ₚ y) (U : (m.obj x).Cut)
    (hr : (d y).reg ((m.mapIso e).hom.map U) ↔ (d x).reg U)
    (hd : (d x).reg U → (d y).d ((m.mapIso e).hom.map U) = (d x).d U) :
    (d y).extd ((m.mapIso e).hom.map U) = (d x).extd U := by
  by_cases h : (d x).reg U
  · rw [Degree.extd_eq _ (hr.mpr h), Degree.extd_eq _ h, hd h]
  · rw [Degree.extd_not _ (hr.not.mpr h), Degree.extd_not _ h]

end

/-! ## The basic laws -/

theorem prod_reg (U : (m.obj x).Cut) (V : (m.obj y).Cut) :
    (c.d _).reg (m.prodCut U V) ↔ (c.d x).reg U ∧ (c.d y).reg V := by
  rw [← Degree.extd_ne_bot, c.prod, WithBot.add_ne_bot]
  simp only [Degree.extd_ne_bot]

theorem prod_d {U : (m.obj x).Cut} {V : (m.obj y).Cut} (hU : (c.d x).reg U)
    (hV : (c.d y).reg V) :
    (c.d _).d (m.prodCut U V) = (c.d x).d U + (c.d y).d V := by
  apply WithBot.coe_eq_coe.mp
  rw [← Degree.extd_eq _ ((c.prod_reg ..).mpr ⟨hU,hV⟩), c.prod, Degree.extd_eq _ hU,
      Degree.extd_eq _ hV, WithBot.coe_add]

theorem iso_reg (e : x ≅ₚ y) (U : (m.obj x).Cut) :
    (c.d y).reg ((m.mapIso e).hom.map U) ↔ (c.d x).reg U := by
  rw [← Degree.extd_ne_bot, c.iso, Degree.extd_ne_bot]

theorem iso_d (e : x ≅ₚ y) (U : (m.obj x).Cut) :
    (c.d y).d ((m.mapIso e).hom.map U) = (c.d x).d U := by
  by_cases h : (c.d x).reg U
  · apply WithBot.coe_eq_coe.mp
    rw [← Degree.extd_eq _ ((c.iso_reg e U).mpr h), c.iso, Degree.extd_eq _ h]
  · rw [Degree.d_eq_zero _ ((c.iso_reg e U).not.mpr h), Degree.d_eq_zero _ h]

/-- A regular cut in a product has regular grades with no smaller total degree. -/
theorem split {W : (m.obj (S.prod x y)).Cut} (h : (c.d _).reg W) :
    (c.d x).reg ((m.map (S.inl x y)).comap W) ∧
    (c.d y).reg ((m.map (S.snd x y)).map W) ∧
    (c.d _).d W ≤
      (c.d x).d ((m.map (S.inl x y)).comap W) + (c.d y).d ((m.map (S.snd x y)).map W) := by
  have h₁ := (c.prod_reg ..).mpr ⟨(c.d x).reg_top, (c.d y).reg_bot⟩
  have h₂ := (c.d _).reg_inf h₁ h
  have h₃ := (c.d _).reg_sup h₁ h
  rw [m.prodCut_inf_left, c.prod_reg] at h₂
  rw [m.prodCut_sup_left, c.prod_reg] at h₃
  refine ⟨h₂.1, h₃.2, ?_⟩
  have h₄ := (c.d _).supermod h₁ h
  rw [m.prodCut_inf_left, m.prodCut_sup_left, c.prod_d (c.d x).reg_top (c.d y).reg_bot,
      c.prod_d h₂.1 h₂.2, c.prod_d h₃.1 h₃.2] at h₄
  cash only [h₄]

/-- Regularity is preserved under preimage along any seed arrow. -/
theorem comap_reg (f : x ⟶ₚ y) {V : (m.obj y).Cut} (h : (c.d y).reg V) :
    (c.d x).reg ((m.map f).comap V) := by
  rw [← S.snd_shear_inl f, m.map_comp, m.map_comp, Obj.Hom.comp_comap, Obj.Hom.comp_comap]
  refine (c.split ?_).1
  apply (c.iso_reg (S.shear f) _).mp
  rw [← m.mapIso_hom, Obj.Hom.map_comap_of_surjective (m.mapIso _).bijective.2,
      ← m.prodCut_top_left, c.prod_reg]
  exact ⟨Degree.reg_top _, h⟩

/-- Regularity is preserved under image along any seed arrow. -/
theorem map_reg (f : x ⟶ₚ y) {U : (m.obj x).Cut} (h : (c.d x).reg U) :
    (c.d y).reg ((m.map f).map U) := by
  rw [← S.snd_shear_inl f, m.map_comp, m.map_comp, Obj.Hom.comp_map, Obj.Hom.comp_map]
  refine (c.split ?_).2.1
  rw [← m.mapIso_hom, c.iso_reg, ← m.prodCut_bot_right, c.prod_reg]
  exact ⟨h, Degree.reg_bot _⟩

/-! ## Variations -/

/--
A generic isomorphism that transports regularity, with Lipschitz difference of degrees.
No graph condition on the isomorphism.
-/
structure Var (x y : S.Obj) (e : m.obj x ≅ₒ m.obj y) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  reg (U) : (c.d y).reg (e.hom.map U) ↔ (c.d x).reg U
  lip (U V) (hU : (c.d x).reg U) (hV : (c.d x).reg V) :
    |((c.d y).d (e.hom.map U) - (c.d x).d U) -
     ((c.d y).d (e.hom.map V) - (c.d x).d V)| ≤ L * dist U V

theorem iso_var (e : x ≅ₚ y) : c.Var x y (m.mapIso e) 0 :=
  ⟨le_refl _, c.iso_reg e, by intros; simp only [c.iso_d, sub_self, abs_zero, zero_mul, le_refl]⟩

namespace Var

variable {c} {e : m.obj x ≅ₒ m.obj y} {L : ℝ} (h : c.Var x y e L)
include h

theorem trans {f : m.obj y ≅ₒ m.obj z} {M : ℝ} (k : c.Var y z f M) :
    c.Var x z (e.trans f) (L + M) := by
  have act (U) : (e.trans f).hom.map U = f.hom.map (e.hom.map U) :=
    Obj.Hom.comp_map ..
  refine ⟨add_nonneg h.nonneg k.nonneg, fun U => by rw [act, k.reg, h.reg], ?_⟩
  intro U V hU hV
  rw [act, act]
  have hh := h.lip U V hU hV
  have hk := (k.lip _ _ ((h.reg U).mpr hU) ((h.reg V).mpr hV)).trans
    (mul_le_mul_of_nonneg_left (e.hom.dist_map_le U V) k.nonneg)
  cash only [hh, hk]

theorem symm : c.Var y x e.symm L := by
  have act (V) : e.hom.map (e.symm.hom.map V) = V := by
    have i : e.hom.comp e.symm.hom = (m.obj y).id := Obj.Hom.ext e.apply_symm_apply
    rw [← Obj.Hom.comp_map, i, Obj.Hom.id_map]
  have reg' (V) : (c.d x).reg (e.symm.hom.map V) ↔ (c.d y).reg V := by
    rw [← h.reg, act]
  refine ⟨h.nonneg, reg', ?_⟩
  intro U V hU hV
  have hh := (h.lip _ _ ((reg' U).mpr hU) ((reg' V).mpr hV)).trans
    (mul_le_mul_of_nonneg_left (e.symm.hom.dist_map_le U V) h.nonneg)
  rw [act, act] at hh
  cash only [hh]

end Var
end Costs
end OAI.NumberTheory.BSD.C03.ExtD
