module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Phase

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

@[ext (iff := false)]
structure PhaseV (T : Tower) (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P] (G : QGroup)
    extends VMark T .E W P where
  proj : HMat ℕ → Box → ℝ → Set (Z G) → W.G.Arr
  intensity : Intensity G
  proj_on (A B w m) : proj A B w m :ₒ q.gS A B w ⟶ q.gS A B w

namespace PhaseV

variable {T : Tower} {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]
variable {G : QGroup} (v : PhaseV T W P G)

/-- Phase masks at a fixed width. -/
def phase (A : HMat ℕ) : PhaseRF W P G where
  fam := v.q.rf A
  proj := v.proj A
  intensity := v.intensity
  proj_on := v.proj_on A

@[simp] lemma phase_fam (A) : (v.phase A).fam = v.q.rf A := rfl
@[simp] lemma phase_proj (A) : (v.phase A).proj = v.proj A := rfl
@[simp] lemma phase_intensity (A) : (v.phase A).intensity = v.intensity := rfl

@[simp]
lemma src_proj (A B w m) : (v.proj A B w m).src = v.q.gS A B w := (v.proj_on ..).src
@[simp]
lemma tgt_proj (A B w m) : (v.proj A B w m).tgt = v.q.gS A B w := (v.proj_on ..).tgt

/-- The phase masks on positive diagonal widths each satisfy the phase laws,
and are compatible with the actions and packets. -/
structure Masks (y : Finset ℕ) : Prop where
  phase {A : HMat ℕ} : A.DP y → (v.phase A).Valid
  proj_packet {A : HMat ℕ} : A.DP y → ∀ B w ⦃m⦄, MeasurableSet m → ∀ ⦃i⦄, i ∈ y → ∀ g b,
    (v.proj A B w m).map (v.q.axes A i B w g b) ≤ v.q.axes A i B w g b
  proj_map {A A' : HMat ℕ} {s} : A.DP y → A'.DP y → s ∈ T.H (A'-A) →
    ∀ B w ⦃m⦄, MeasurableSet m →
      v.proj A' B w m ⊚ (v.vertical B w).gen.map A A' s =
      (v.vertical B w).gen.map A A' s ⊚ v.proj A B w m
  proj_wall {A : HMat ℕ} {i} {r : ℝ} : A.DP y → i ∈ y → RatReal r → 0 ≤ r →
    ∀ B w ⦃m⦄, MeasurableSet m →
      let p : Wall ℤ := ⟨QMat.unitRow i, 0, r⟩
      let f := (W.gv P (.slot B w)).arr (v.q.d p A)
      v.proj (A+p.wt) B w m ⊚ f = f ⊚ v.proj A B w m

end PhaseV

end OAI.NumberTheory.BSD.RADCOM
