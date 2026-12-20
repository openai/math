module

public import OAI.NumberTheory.BSD.C09.Vol.PGraph
public import OAI.NumberTheory.BSD.C09.Vol.Numerics
public import OAI.NumberTheory.BSD.C09.Wave.AsProfile

/-! # Wave graphs to profile graphs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Edges

variable {ι κ : Type}

/-- Realize wave sums on a standard phase group (mass compatibility
in `ProfileMass`). -/
def profile (P : WGraph ι) (G : PhaseGroup) : PGraph G ι :=
  P.map (fun p => p.profile G) (by simp) (fun _ => by simp)

variable (P P' : WGraph ι) (Q : WGraph κ) (G : PhaseGroup)

@[simp] theorem profile_apply (i j) :
    P.profile G i j = (P i j).profile G := rfl

@[simp] theorem profile_zero :
    (0 : WGraph ι).profile G = 0 := ext fun _ _ => by simp

@[simp] theorem profile_add :
    (P+P').profile G = P.profile G + P'.profile G := ext fun _ _ => by simp

@[simp] theorem profile_sum {τ : Type*} (s : Finset τ) (P : τ → WGraph ι) :
    (∑ t ∈ s, P t).profile G = ∑ t ∈ s, (P t).profile G :=
  ext fun _ _ => by simp

theorem profile_sub (f : κ → ι) :
    (P.sub f).profile G = (P.profile G).sub f := rfl

theorem profile_block (p : ι → κ → WaveSum) :
    (P.block Q p).profile G =
      (P.profile G).block (Q.profile G) (fun i j => (p i j).profile G) :=
  ext (by rintro (_|_) (_|_) <;> simp)

theorem profile_join :
    (P.join Q).profile G = (P.profile G).join (Q.profile G) :=
  ext (by rintro (_|_) (_|_) <;> simp)

theorem profile_aug (p : ι → WaveSum) :
    (P.aug p).profile G = (P.profile G).aug (fun i => (p i).profile G) :=
  by rw [aug, profile_block, profile_zero, aug]

theorem profile_single (i j : ι) (p : WaveSum) :
    (single i j p).profile G = single i j (p.profile G) := by
  classical
  apply ext
  intro a b
  simp only [profile_apply, single_apply]
  repeat' split
  all_goals simp

end OAI.NumberTheory.BSD.C09.Edges
