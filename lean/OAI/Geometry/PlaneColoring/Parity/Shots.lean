module

public import OAI.Geometry.PlaneColoring.Parity.Tests

/-!
# Shots and exits

Bundles a phase and the two samples as used in geometric arguments. A valid
shot requires samples drawn from clusters. See Scene for the connection with
Fan (later).
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Parity

open Words Set Filter _root_.Topology
open scoped ComplexConjugate

def shot (θ : ℝ) (u v : Word) : Shot :=
  ⟨θ, fun t => if t then v else u⟩

def Shot.rot (p : Shot) (k : Hex) : Shot :=
  ⟨p.α + k.val, fun t => rho k (p.w t)⟩

def Shot.reflect (p : Shot) : Shot :=
  ⟨-p.α, fun t => mirror (p.w (!t))⟩

def Shot.relabel (p : Shot) (σ : Equiv.Perm Color) : Shot :=
  ⟨p.α, fun t => rename σ (p.w t)⟩

variable {H : Cover} {x : ℂ} {θ a b : ℝ} {t : Bool} {u v : Word} {p : Shot}

lemma Valid.rot (hp : Valid H x p) (k : Hex) : Valid H x (p.rot k) :=
  fun t => (H.cl_add_hex ..).mpr (hp t)

lemma Valid.reflect (hp : Valid H x p) : Valid H.reflect (conj x) p.reflect := by
  intro t
  simpa only [Bool.not_not,Shot.reflect] using (H.cl_reflect ..).mpr (hp (!t))

lemma Valid.relabel (hp : Valid H x p) (σ : Equiv.Perm Color) :
    Valid (H.relabel σ) x (p.relabel σ) :=
  fun t => (H.cl_relabel ..).mpr (hp t)

lemma valid_shot (hu : u ∈ (H.plot x).cl θ false) (hv : v ∈ (H.plot x).cl θ true) :
    Valid H x (shot θ u v) := by
  rintro (_|_)
  · exact hu
  · exact hv

lemma valid_plot (hu : H.plot x θ u) : Valid H x (shot θ u u) :=
  valid_shot ((H.plot x).mem_cl hu _) ((H.plot x).mem_cl hu _)

lemma exists_shot (H : Cover) (x : ℂ) (θ : ℝ) : ∃ p, Valid H x p ∧ p.α = θ := by
  obtain ⟨u,hu⟩ := (H.plot x).nonempty_cl θ false
  obtain ⟨v,hv⟩ := (H.plot x).nonempty_cl θ true
  exact ⟨_,valid_shot hu hv,rfl⟩

/-- Exit rule, returning a shot (violating right sample included). -/
lemma exit_shot (P : Word → Prop) (h : a < b)
    (hu : u ∈ (H.plot x).cl a true) (hv : v ∈ (H.plot x).cl b false)
    (h₁ : P u) (h₂ : ¬ P v) :
    ∃ p, Valid H x p ∧ a < p.α ∧ p.α < b ∧
      (∀ w ∈ (H.plot x).cl p.α false, P w) ∧ ¬ P (p.w true) := by
  obtain ⟨θ,hθ,left,right⟩ := (H.plot x).exit {w | P w} h hu hv h₁ h₂
  obtain ⟨u,hu⟩ := (H.plot x).nonempty_cl θ false
  obtain ⟨v,hv,hn⟩ := not_subset.mp right
  exact ⟨_,valid_shot hu hv,hθ.1,hθ.2,fun _ hw => left hw,hn⟩

/-- Both values cluster on the same side: get an exit arbitrarily close. -/
lemma exit_near (P : Word → Prop)
    (hu : u ∈ (H.plot x).cl θ t) (hv : v ∈ (H.plot x).cl θ t)
    (h₁ : P u) (h₂ : ¬ P v)
    {E : ℝ → Prop} (near : ∀ᶠ y in germ θ t, E y) :
    ∃ p, Valid H x p ∧ E p.α ∧
      (∀ w ∈ (H.plot x).cl p.α false, P w) ∧ ¬ P (p.w true) := by
  cases t
  · obtain ⟨a,ha,he⟩ := (nhdsLT_basis _).eventually_iff.mp near
    obtain ⟨b,hb,hu'⟩ := (H.plot x).occ_left hu ha
    obtain ⟨p,hp,hl,hr,h⟩ := exit_shot P hb.2 ((H.plot x).mem_cl hu' _) hv h₁ h₂
    exact ⟨p,hp,he ⟨hb.1.trans hl,hr⟩,h⟩
  · obtain ⟨a,ha,he⟩ := (nhdsGT_basis _).eventually_iff.mp near
    obtain ⟨b,hb,hv'⟩ := (H.plot x).occ_right hv ha
    obtain ⟨p,hp,hl,hr,h⟩ := exit_shot P hb.1 hu ((H.plot x).mem_cl hv' _) h₁ h₂
    exact ⟨p,hp,he ⟨hl,hr.trans hb.2⟩,h⟩

end OAI.Geometry.PlaneColoring.Parity
