module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Path
public import OAI.NumberTheory.Langlands.UFrame.Reindex.Spreads
public import OAI.NumberTheory.Langlands.EmissionGather

/-!
# Canonical trajectory: repetition and sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice

variable {n : ℕ} {s : Stage n} {Ang : Type} {P : Nat.Primes}
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame K}

variable (P) (x : s.Packet) (Ω : UFrame Ang) (ν : I → Multiplier)

abbrev dropYear (f : J → I) : Ix s Ang P J → Ix s Ang P I :=
  VTraj.map (VTraj.AddAngle.remap f)

lemma bridge_path (U : UFrame I) (V : UFrame J) (f : J → I) :
    (path P x U Ω ν).Bridges (path P x V Ω (ν ∘ f)) f (dropYear P f) :=
  VTraj.AddAngle.bridges_path P x U Ω (ν ∘ Sigma.fst) V f

abbrev echoYear (f : V.Reindex U) :
    (frame P x V Ω (ν ∘ f)).Reindex (frame P x U Ω ν) :=
  ⟨dropYear P f, (bridge_path P x Ω ν U V f).tendsto f.tendsto⟩

section Samples

variable {S : J → Type} {Y : ∀ j, UFrame (S j)}

abbrev gatherYear (f : (V.bind Y).Reindex U) :
    (V.bind fun j => frame P x (Y j) Ω (ν ∘ f.piece j)).Reindex
      (frame P x U Ω ν) :=
  (((f.spreadsSample (fun _ => Ω)).spreadsSample
    (fun _ => (VTraj.jet s.Packet).u)).spreadsSample
    (fun _ => UFrame.omega)).spreadsSample (VTraj.last P x (ν ∘ Sigma.fst))

lemma gatherYear_bij {f : (V.bind Y).Reindex U} (hf : Function.Bijective f) :
    Function.Bijective (gatherYear P x Ω ν f) := by
  constructor
  · rintro ⟨j,⟨⟨⟨i,a⟩,k⟩,m⟩,z⟩ ⟨j',⟨⟨⟨i',a'⟩,k'⟩,m'⟩,z'⟩ h
    change (⟨⟨⟨⟨f ⟨j,i⟩,a⟩,k⟩,m⟩,z⟩ : Ix s Ang P I) =
      ⟨⟨⟨⟨f ⟨j',i'⟩,a'⟩,k'⟩,m'⟩,z'⟩ at h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨⟨⟨⟨h,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    obtain ⟨⟩ := hf.1 h
    rfl
  · rintro ⟨⟨⟨⟨i,a⟩,k⟩,m⟩,z⟩
    obtain ⟨⟨j,l⟩,rfl⟩ := hf.2 i
    exact ⟨⟨j,⟨⟨⟨l,a⟩,k⟩,m⟩,z⟩,rfl⟩

end Samples

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice
