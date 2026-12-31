module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Scroll

/-!
# Unrefined dispatch

It's convenient to send solutions to the colder **raw** test, known
to fit inside the refined test. We'll have extra index parameters
in the latter but not the former.

`Throughout` lets us run the same arguments also when we have sharper
inputs. The default verdict is **asymptotic** along some filter of
parameters; the sharp verdict is also valid at **individual**
parameters (eventually).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Filter
open scoped NNReal

variable {I J : Type} {l : Filter I} {acute : Prop}

def Throughout (acute : Prop) (l : Filter I) (P : Filter I → Prop) : Prop :=
  P l ∧ (acute → ∀ᶠ i in l, P (pure i))

theorem Throughout.climb {P Q : Filter I → Prop} [l.NeBot]
    (h : Throughout acute l P) (step : ∀ l, l.NeBot → P l → Q l) :
    Throughout acute l Q :=
  ⟨step l ‹_› h.1, fun a ↦ (h.2 a).mono fun _ ↦ step _ inferInstance⟩

structure Vial (E : Point) where
  full : Ob E.R
  cold : Ob E.R
  q : full →ₗ[E.R] cold
  raw : Submodule E.R full

variable {E : Point}

namespace Vial
variable (v : Vial E) (F : Submodule E.R v.full)

abbrev fill := Scroll.fromMap (v.q ∘ₗ F.subtype)

abbrev send (Δ : Type) : (Δ → Bool → v.full) →ₗ[E.R] (Δ → Bool → v.cold) :=
  LinearMap.piMap fun _ ↦ LinearMap.piMap fun _ ↦ v.q

theorem hem :
    E.length (v.fill F).hem = E.length ↥(F ⊓ v.q.ker) := by
  let h := (v.fill F).hem
  have e : h.map F.subtype = F ⊓ v.q.ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Submodule.mem_inf, LinearMap.mem_ker]
      change (v.fill F).peel x = 0 at hx
      exact ⟨x.property, congrArg Subtype.val hx⟩
    · rintro ⟨hy, hq⟩
      refine ⟨⟨y, hy⟩, LinearMap.mem_ker.mpr (Subtype.ext ?_), rfl⟩
      exact hq
  rw [← e]
  exact E.length_equiv (Submodule.equivMapOfInjective F.subtype F.subtype_injective h)

/-- When landing in the test, use corestriction. -/
private lemma load {W Δ : Type} [AddCommGroup W] [Module E.R W]
    (f : W →ₗ[E.R] Δ → Bool → v.full) :
    ∃ g : W →ₗ[E.R] ((v.fill F).bill Δ).H,
      (∀ w i j, f w i j ∈ F) →
        (((v.fill F).bill Δ).peel ∘ₗ g).ker ≤ (v.send Δ ∘ₗ f).ker := by
  by_cases h : ∀ w i j, f w i j ∈ F
  · let g : W →ₗ[E.R] Δ → Bool → F :=
      LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
        (LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ f).codRestrict F (fun w ↦ h w i j)
    refine ⟨g, fun _ w hw ↦ LinearMap.mem_ker.mpr ?_⟩
    exact funext fun i ↦ funext fun j ↦
      congrArg Subtype.val (congrFun (congrFun (LinearMap.mem_ker.mp hw) i) j)
  · exact ⟨0, fun hh ↦ (h hh).elim⟩

end Vial

variable {X : Type} [AddCommGroup X] [Module E.R X]
  {g : Gaze E X} {u : I → Vial E} {Δ : Type}

def Tracks (g : Gaze E X) (l : Filter I) (u : I → Vial E)
    (p : ∀ i, (Δ → X) →ₗ[E.R] (Δ → Bool → (u i).full)) : Prop :=
  ∀ d, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ i in l,
    E.h (((u i).send Δ ∘ₗ p i).ker : Set (Δ → X)) ((g.batch Δ).ker d) ≤ ε

def Dispatch (g : Gaze E X) (Δ : Type) (acute : Prop) (l : Filter I) (u : I → Vial E) : Prop :=
  ∃ p : ∀ i, (Δ → X) →ₗ[E.R] (Δ → Bool → (u i).full),
    (∀ᶠ i in l, ∀ z i' j, p i z i' j ∈ (u i).raw) ∧
    Throughout acute l (fun l ↦ Tracks g l u p)

theorem Dispatch.unload (h : Dispatch g Δ acute l u)
    {m : Filter J} {π : J → I} (t : Tendsto π m l)
    (F : ∀ j, Submodule E.R (u (π j)).full)
    (fits : ∀ᶠ j in m, (u (π j)).raw ≤ F j) :
    let s := fun j ↦ (u (π j)).fill (F j)
    ∃ q : Ray X Δ s, Throughout acute m (fun m ↦ Leads g m s q) := by
  intro s
  obtain ⟨p, raw, lead, sharp⟩ := h
  choose q hq using fun j ↦ (u (π j)).load (F j) (p (π j))
  have ker : ∀ᶠ j in m,
      (((s j).bill Δ).peel ∘ₗ q j).ker ≤ ((u (π j)).send Δ ∘ₗ p (π j)).ker := by
    filter_upwards [fits, t.eventually raw] with j hj mem using
      hq j (fun _ _ _ ↦ hj (mem ..))
  refine ⟨q, fun d ε he ↦ ?_, fun a ↦ ?_⟩
  · filter_upwards [ker, t.eventually (lead d ε he)] with j kj hj
    exact (E.h_mono kj Set.Subset.rfl).trans hj
  · filter_upwards [ker, t.eventually (sharp a)] with j kj hj
    intro d ε he
    rw [eventually_pure]
    exact (E.h_mono kj Set.Subset.rfl).trans (eventually_pure.mp (hj d ε he))

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
