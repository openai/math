module

public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.C14.Dual.Basic
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Transport of a local panel through integral isomorphism
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.LocalPanel
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {G H : Type*} {a b : ℝ} {B D : A.Bundle} {y : G → ℝ → B.DCut}

theorem iso (h : LocalPanel V B a y) (e : B ≅ᵦ D) :
    LocalPanel V D a (fun g t => e.fiber.hom.dcomap (y g t)) where
  pos := h.pos
  mono g := e.fiber.dmapIso.symm.monotone.comp (h.mono g)
  good g d := (h.good g d).map e.hom
  law s d := by
    rw [show (s.sup fun g => e.fiber.hom.dcomap (y g (d g))) =
      e.fiber.dmapIso.symm (s.sup fun g => y g (d g)) from
        (map_finset_sup e.fiber.dmapIso.symm _ _).symm,
      Iso.dmapIso_symm_apply, Iso.len_dcomap, h.law]
    exact congrArg (· * _) e.fiber.vol_eq
  spread p t ht s d hs := by
    let v := V.place p
    let E := ((v.red t).mapIso e.symm.obj).dmapIso.symm
    apply E.injective
    rw [map_finset_sup, TopHomClass.map_top]
    refine le_antisymm le_top ((h.spread p ht s d hs).symm.le.trans ?_)
    refine Finset.sup_mono_fun ?_
    intro g _
    exact v.map_spec_le t e.symm.hom (e.fiber.symm_hom_map _).le

theorem iso' {z : G → ℝ → D.DCut}
    (h : LocalPanel V B a y) (e : B ≅ᵦ D)
    (he : ∀ g t, e.fiber.hom.dcomap (y g t) = z g t) :
    LocalPanel V D a z := by
  rw [← show (fun g t => e.fiber.hom.dcomap (y g t)) = z from funext fun _ => funext (he _)]
  exact h.iso e

theorem stable_iso {z : G → ℝ → D.DCut} (h : LocalPanel V B a y)
    (h' : LocalPanel V D a z) (e : B ≅ᵦ D)
    (he : ∀ g t, e.fiber.hom.dcomap (y g t) = z g t)
    {x : B.DCut} (hx : h.panel.Stable x) :
    h'.panel.Stable (e.fiber.hom.dcomap x) := by
  intro s d hs
  have H := congrArg e.fiber.dmapIso.symm (hx s d hs)
  simp only [map_finset_sup, Function.comp_def, map_inf,
    Iso.dmapIso_symm_apply, pkt, he] at H
  exact H

theorem comm_iso {z : H → ℝ → B.DCut} {y' : G → ℝ → D.DCut} {z' : H → ℝ → D.DCut}
    (h : LocalPanel V B a y) (k : LocalPanel V B b z)
    (h' : LocalPanel V D a y') (k' : LocalPanel V D b z')
    (e : B ≅ᵦ D)
    (hey : ∀ g t, e.fiber.hom.dcomap (y g t) = y' g t)
    (hez : ∀ g t, e.fiber.hom.dcomap (z g t) = z' g t)
    (hc : h.panel.Comm k.panel) :
    h'.panel.Comm k'.panel := by
  intro g t
  rw [pkt, ← hez]
  exact h.stable_iso h' e hey (hc g t)

end OAI.NumberTheory.BSD.LocalPanel
