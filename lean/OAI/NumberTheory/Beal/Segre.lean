/-
Compare Mathlib.FieldTheory.Finite.Trace.
The Fact instance.

Copyright (c) 2022 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import OAI.NumberTheory.Beal.Segre.Laws
public import OAI.NumberTheory.Beal.WindowPrice.System
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Degree.DegreeBound
import OAI.NumberTheory.Beal.Segre.Thermal
import OAI.NumberTheory.Beal.Segre.Read
import OAI.NumberTheory.Transcendence.Arith.Place.Below

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Degree WindowPrice Filter Real

variable (K : Type) [Field K] [NumberField K]

section
variable (F : Type) [Field F] [Finite F]

private lemma encode (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ (n : ℕ) (e : F →+ (Fin n → ModO K p)), Function.Injective e := by
  have : Nontrivial (ModO K p) := by
    rw [← Finite.one_lt_card_iff_nontrivial, ModO.card]
    exact one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt Module.finrank_pos.ne'
  let i : ZMod p →+* ModO K p := ZMod.castHom (ringChar.dvd (ModO.cast_self _)) _
  let := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let b := Module.finBasis (ZMod p) F
  exact ⟨_, AddMonoidHom.pi (fun j => i.toAddMonoidHom.comp (b.coord j).toAddMonoidHom),
    fun _ _ h => b.equivFun.injective (funext fun j => i.injective (congrFun h j))⟩

private lemma mask_test (p : ℕ) [Fact p.Prime] [CharP F p]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (c : Cut) (f : X → F) (hf : A.Typed c.I f) (t : ℝ) :
    ∃ τ : Test K A, τ.Taps ∧
      ∀ (v : FinPlace K) (κ : ℝ) (Z : ScaledModel v κ), τ.read Z =
        (Probe.mask (I := c.I) c.J 0 (up t)).read (fun _ => f) := by
  obtain ⟨n,e,he⟩ := encode K F p
  choose lift hl using (modO_surjective (K := K) (n := p))
  let g (i : Fin n) (a : F) := lift (e a i)
  let τ (i) : Tap K A := ⟨c, g i ∘ f, hf.post _, p⟩
  refine ⟨∑ i, Test.tap (τ i) t, ?_, ?_⟩
  · exact (Test.all_sum ..).mpr fun _ _ => Test.all_tap _ _ _
  intro v κ Z
  rw [Test.read_sum]
  have hread (i) : (Test.tap (τ i) t).read Z =
      (Probe.mask (I := c.I) c.J 0 (up t)).read (fun _ x => e (f x) i) := by
    rw [Test.read_tap, Tap.read]
    dsimp only [τ]
    rw [Read.tapMod_ne_zero]
    simp only [Function.comp_apply, g, hl]
  simp_rw [hread]
  refine Read.ext fun W x hx => ?_
  have hg (i) : ∀ᶠ _ : Z.ι in Z.U, A.Typed c.I (fun y => e (f y) i) :=
    .of_forall fun _ => hf.post (fun z => e z i)
  rw [World.sees_finset_sup, World.sees_read (.of_forall fun _ => hf)]
  simp only [World.sees_read (hg _), hx, true_and, Finset.mem_univ, forall_true_left]
  refine (World.has_mask_pi c.le (fun j ω => e (f (x j ω)))).symm.trans ?_
  exact ⟨World.has_mask_of_injective c.le (fun _ => e) (.of_forall fun _ => he),
    fun h => h.mask_map c.le _⟩

private lemma standard {ι : Type} {u : Ultrafilter ι} (L : Series u)
    (g : Angle) (n : ℕ) (t : ℝ) :
    Asymptotic.const u (Asymptotic.st (taps L g n F t).cost) = (taps L g n F t).cost := by
  let P : Probe L g.all (fun _ => F) := Probe.mask g.mid 0 (up t)
  have h : (taps L g n F t).UB
      (Finset.univ.sup (fun _ : Fin (2*n-1) => ⊥))
      (∑ _ : Fin (2*n-1), P.defect (Probe.tap 0)) :=
    Read.ub_finset_sup (d := (Finset.univ : Finset (Fin (2*n-1))))
      fun k _ => Probe.read_ub_bot (typed_output k) P
  have hc := h.cost
  unfold P Probe.mask at hc
  rw [Finset.sup_bot, Read.cost_bot, zero_add,
    ← Probe.focus_tap 0 g.mid_le, Probe.defect_focus _ _ _ g.mid_le,
    Probe.defect_tap, Asymptotic.mk_const, ← map_sum] at hc
  exact Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) hc

private lemma test (p : ℕ) [Fact p.Prime] [CharP F p]
    (g : Angle) (n : ℕ) (t : ℝ) :
    ∃ τ : Test K (env g n F), τ.Taps ∧
      ∀ {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ),
        Asymptotic.const Z.U (Z.testPrice.cost τ) = (taps Z.series g n F t).cost := by
  choose τ ht hr using fun k : Fin (2*n-1) =>
    mask_test K F p ⟨_,_,g.mid_le⟩ (fun x => coeff x k)
      (typed (n := n) _) t
  refine ⟨∑ k, τ k, (Test.all_sum ..).mpr (fun k _ => ht k), ?_⟩
  intro v κ Z
  unfold ScaledModel.testPrice
  dsimp only
  rw [Test.read_sum]
  simp_rw [hr]
  exact standard ..

end

variable {K}

/-- Finite-field Segre saturation for any lab whose bill agrees with
the system's cold bill on pure tap tests. -/
public theorem saturated [Profiles] [Bose] [SegreTheory] (P : WindowPrice.System K)
    {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ)
    (h : Z.testPrice.SameTaps P.C) : Saturated Z.series := by
  intro g n F _ _ t ht
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨w,hw⟩ := pPlaces_nonempty K (ringChar F)
  obtain ⟨τ,hτ,hr⟩ := test K F (ringChar F) g n t
  have : CharP F w.resPrime.val := (mem_pPlaces.mp hw).symm ▸ inferInstanceAs (CharP F (ringChar F))
  rw [← hr Z, Asymptotic.const_le, h hτ, ← P.taps w one_pos hτ]
  refine (P.W_transfer w one_pos).le (.const _) (.cost τ) fun L => ?_
  rw [← Asymptotic.const_le (u := L.U), hr]
  exact thermal L g n F one_pos ht

end OAI.NumberTheory.Beal.Segre
