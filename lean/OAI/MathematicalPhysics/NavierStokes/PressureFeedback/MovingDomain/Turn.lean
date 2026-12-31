module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs

/-!
# Ledger with extra angles

`Ledger.turn` adds dummy angular coordinates to the pricing space, with
a fixed aperture for them; no increase needed in prices on restriction
to a fixed angle, or extension constant in those angles.
-/

open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.MovingDomain

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

/-- Add angle coordinates, with fixed angular rates da. -/
def Ledger.turn {I : Type} (L : MovingDomain.Ledger AsymptoticVector3) (da : I → 𝓡) :
    MovingDomain.Ledger (AsymptoticVector3 × (I → 𝓡)) where
  clock := L.clock
  cap t x := (L.cap t x.1, da * x.2)
  dom := {p | (p.1, p.2.1) ∈ L.dom}

/-- Add angle coordinates to a sky (same axis in labels). -/
def Sky.turn (I : Type) (s : Sky AsymptoticVector3) : Sky (AsymptoticVector3 × (I → 𝓡)) where
  color := s.color
  axis := (s.axis, 0)
  dom := s.dom ×ˢ univ

variable {I : Type} [Fintype I]
variable {L : MovingDomain.Ledger AsymptoticVector3} {da : I → 𝓡}

theorem Ledger.OK.turn (h : L.OK) (hd : ∀ i, da i ≠ 0) : (Ledger.turn L da).OK where
  clock := h.clock
  time := fun hp => h.time hp
  mem {p q} hp hpq :=
    h.mem hp ⟨hpq.1, lt_of_le_of_lt (norm_fst_le ((Ledger.turn L da).cap p.1 (q.2 - p.2))) hpq.2⟩
  cap_eq ht eq := by
    simp only [Ledger.turn]
    rw [h.cap_eq ht eq]
  linear {t} ht := by
    constructor
    · intro x y
      simp only [Ledger.turn, Prod.fst_add, Prod.snd_add, (h.linear ht).map_add,
        mul_add]
      rfl
    · intro r x
      simp only [Ledger.turn, Prod.smul_fst, Prod.smul_snd, (h.linear ht).map_smul,
        mul_smul_comm]
      rfl
  upper := by
    obtain ⟨C, hC⟩ := h.upper
    refine ⟨max C ‖da‖, fun t ht v => ?_⟩
    rw [Prod.norm_def]
    refine max_le ((hC t ht _).trans ?_) ((norm_mul_le _ _).trans ?_)
    · exact mul_le_mul (le_max_left ..) (norm_fst_le v) (norm_nonneg _)
        ((norm_nonneg _).trans (le_max_right _ _))
    · exact mul_le_mul (le_max_right ..) (norm_snd_le _) (norm_nonneg _)
        ((norm_nonneg _).trans (le_max_right _ _))
  lower := by
    obtain ⟨C, hC⟩ := h.lower
    refine ⟨max C ‖da⁻¹‖, fun t ht v => ?_⟩
    let z := (Ledger.turn L da).cap t v
    have hc : 0 ≤ max C ‖da⁻¹‖ := (norm_nonneg _).trans (le_max_right _ _)
    rw [Prod.norm_def]
    refine max_le ((hC t ht _).trans ?_) ?_
    · exact mul_le_mul (le_max_left ..) (norm_fst_le z) (norm_nonneg _) hc
    · have e : da⁻¹ * z.2 = v.2 := funext fun i => inv_mul_cancel_left₀ (hd i) _
      rw [← e]
      exact (norm_mul_le _ _).trans
        (mul_le_mul (le_max_right ..) (norm_snd_le z) (norm_nonneg _) hc)

theorem Ledger.mem_pet_turn {t v} :
    v ∈ (Ledger.pet (Ledger.turn L da)) t ↔ v.1 ∈ (Ledger.pet L) t ∧ ‖da * v.2‖ < 1 := by
  change ‖(L.cap t _, da * v.2)‖ < 1 ↔ _
  rw [Prod.norm_def, max_lt_iff]
  rfl

private theorem Ledger.pet_turn_eq {t u} (h : (Ledger.pet L) t = (Ledger.pet L) u) :
    (Ledger.pet (Ledger.turn L da)) t = (Ledger.pet (Ledger.turn L da)) u := by
  ext; simp only [mem_pet_turn, h]

theorem Epoch.turn {a b stars} (h : Epoch L a b stars) (hd : ∀ i, da i ≠ 0) :
    Epoch (Ledger.turn L da) a b (Sky.turn I '' stars) where
  ok := Ledger.OK.turn h.ok hd
  start := h.start
  stop := h.stop
  le := h.le
  connected := h.connected
  product := Set.ext fun p => show (p.1, p.2.1) ∈ L.dom ↔ _ by rw [h.product]; rfl
  mono ht hu le _ hv := by
    rw [Ledger.mem_pet_turn] at hv ⊢
    exact ⟨h.mono ht hu le hv.1, hv.2⟩
  dichotomy ht := (h.dichotomy ht).imp Ledger.pet_turn_eq Ledger.pet_turn_eq
  dom := by
    rintro _ ⟨s, hs, rfl⟩
    ext
    simp only [Sky.turn, mem_prod, mem_univ, and_true, h.dom hs]
    rfl
  launch := by rintro _ ⟨s, hs, rfl⟩; exact h.launch hs
  gate := by rintro _ ⟨s, hs, rfl⟩; exact h.gate hs
  wide := by rintro _ ⟨s, hs, rfl⟩; exact Ledger.pet_turn_eq (h.wide hs)
  width := by
    rintro _ ⟨s, hs, rfl⟩ d hv
    rw [Ledger.mem_pet_turn]
    exact ⟨h.width hs d hv, by simp [Sky.turn]⟩
  jump := by
    rcases h.jump with h' | ⟨s, hs, g⟩
    · exact .inl (Ledger.pet_turn_eq h')
    refine .inr ⟨s.turn I, mem_image_of_mem _ hs, ?_⟩
    intro v hv
    rw [Ledger.mem_pet_turn] at hv
    obtain ⟨d, hd', hm⟩ := g _ hv.1
    refine ⟨d, hd', Ledger.mem_pet_turn.mpr ⟨hm, ?_⟩⟩
    simpa [Sky.turn] using hv.2

/-! ## Prices through `turn` -/

open NonlinearStack

variable (L) (da)

local notation "ST" => 𝓡 × AsymptoticVector3

/-- Projection maps ray tests. -/
theorem Ledger.aspect :
    (Ledger.turn L da).sheet.Maps L (fun p => (p.1, p.2.1)) where
  ni := NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst
  maps := fun _ hp => hp
  dir := by
    intro p v hr
    refine ⟨(v.1, v.2.1), ?_, fun _ _ => rfl⟩
    rcases hr.dir with (h|h) | rfl
    · exact .inl (.inl ⟨congrArg Prod.fst h.1, h.2⟩)
    · exact .inl (.inr ⟨h.1, (Ledger.mem_pet_turn.mp h.2).1⟩)
    · exact .inr rfl

/-- Inclusion with a fixed angle. -/
theorem Ledger.panel (b : I → 𝓡) :
    L.sheet.Maps (Ledger.turn L da) (fun p => (p.1, p.2, b)) where
  ni := NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.prod (.const b))
  maps := fun _ hp => hp
  dir := by
    intro p v hr
    refine ⟨(v.1, v.2, 0), ?_, ?_⟩
    · rcases hr.dir with (h|h) | rfl
      · exact .inl (.inl ⟨Prod.ext h.1 rfl, h.2⟩)
      · exact .inl (.inr ⟨h.1, Ledger.mem_pet_turn.mpr ⟨h.2, by simp⟩⟩)
      · exact .inr rfl
    · intro t ht
      exact Prod.ext rfl (Prod.ext rfl (by simp))

section

variable {E E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {L} {A : ℝ}

theorem Loan.aside {f : ST → E} (h : MovingDomain.LineExtensionBound L f A) :
    MovingDomain.LineExtensionBound (Ledger.turn L da) (aside (I := I) f) A :=
  h.comp (Ledger.aspect L da)

theorem Filed.aside {f : ST → E} (h : MovingDomain.HasLineExtensionBound L f) :
    MovingDomain.HasLineExtensionBound (Ledger.turn L da) (aside (I := I) f) :=
  h.comp (Ledger.aspect L da)

variable {da}

theorem Loan.mute {f : SymbolAlgebra.Pt I → E}
    (h : MovingDomain.LineExtensionBound (Ledger.turn L da) f A) :
    MovingDomain.LineExtensionBound L (NonlinearStack.mute f) A :=
  h.comp (Ledger.panel L da 0)

theorem Filed.mute {f : SymbolAlgebra.Pt I → E}
    (h : MovingDomain.HasLineExtensionBound (Ledger.turn L da) f) :
    MovingDomain.HasLineExtensionBound L (NonlinearStack.mute f) :=
  h.comp (Ledger.panel L da 0)

end

variable {E : Type} [AddCommGroup E] [Module 𝓡 E] {s : Sky AsymptoticVector3}
omit [Fintype I]

theorem Lit.aside {f : ST → E} (h : Lit s f) : Lit (s.turn I) (aside f) :=
  fun _ hx _ hd => h hx.1 hd

theorem Lit.mute {f : SymbolAlgebra.Pt I → E}
    (h : Lit (s.turn I) f) : Lit s (NonlinearStack.mute f) := by
  intro x hx d hd
  have e : (fun p => NonlinearStack.mute f (s.line x d p)) =
    (fun p => f ((s.turn I).line (x, 0) d p)) :=
    funext fun _ => congrArg f (Prod.ext rfl (Prod.ext rfl (by simp [Sky.line, Sky.turn])))
  rw [e]
  exact h ⟨hx, trivial⟩ hd

end PressureFeedback.MovingDomain

end

end OAI.MathematicalPhysics.NavierStokes
