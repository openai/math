module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.CostDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {d : ℕ} {T : Tower} {W : Coh} (M : Marks d) (B : Pen T W.C)

/-- Gain under a pure free-block twist. Applies to nested cuts on
the free slice. -/
def Energy (ν : ℝ) : Prop :=
  ∀ Q ∈ B.dom,
    let F := B.slice M.free Q
    ∀ {X Y}, F.RegCut X → F.RegCut Y →
      F.gen.LexCut X → F.gen.LexCut Y →
      (∀ u ∈ F.dom, X u ≤ Y u) →
      ∀ (i : Fin d) {a b : ℚ}, 0 ≤ a → 0 ≤ b →
        let r := a • (QMat.unitRow M.vl).sq - b • (QMat.unitRow (M.vr i)).sq
        F.cutDeg Y 0 - F.cutDeg X 0 + (a * ν - b) * (len (Y 0) - len (X 0))
          ≤ F.cutDeg Y r - F.cutDeg X r

def diff₂ (f : HMat ℕ → ℝ) (Q Y : HMat ℕ) : ℝ :=
  f Q + f (Q+Y+Y) - 2 * f (Q+Y)

/-- Independence of second differences from the cross and free blocks. -/
def Second (X : HMat ℕ → W.G.Cut) : Prop :=
  ∀ Q ∈ B.dom, ∀ R ∈ B.dom, Q.onSet M.markers = R.onSet M.markers →
    ∀ (i : Fin d) {q : ℚ}, 0 < q →
      let Y := q • (QMat.unitRow (M.Y i)).sq
      diff₂ (B.cutDeg X) Q Y = diff₂ (B.cutDeg X) R Y

/-- Constancy from the diagonal to all matched centers. -/
def Conserved (ta tw : ℚ) (f : HMat ℕ → ℝ) : Prop :=
  ∀ {a w : Fin d → ℚ}, (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ t, f (M.center a w t) = f (M.diag a w)

/-- Primary cut hypotheses. -/
structure Primary (ta tw : ℚ) (X : HMat ℕ → W.G.Cut) : Prop where
  reg : B.RegCut X
  flat : B.gen.FlatCut X
  conserved : Conserved M ta tw (B.cutDeg X)
  second : Second M B X

/-- Intersection of finitely many primary cuts. -/
def Joint (ta tw : ℚ) (N : HMat ℕ → W.G.Cut) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (X : ι → HMat ℕ → W.G.Cut),
    (∀ i, Primary M B ta tw (X i)) ∧
    ∀ u ∈ B.dom, N u = meets (B.gen.full u) fun i => X i u

lemma joint [W.Metric] {ta tw : ℚ} {N : HMat ℕ → W.G.Cut}
    {ι : Type*} [Finite ι] (X : ι → HMat ℕ → W.G.Cut)
    (hX : ∀ i, Primary M B ta tw (X i))
    (hN : ∀ u ∈ B.dom, N u = meets (B.gen.full u) fun i => X i u) :
    Joint M B ta tw N := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨Fin n, inferInstance, X ∘ e.symm, fun _ => hX _, fun u hu => ?_⟩
  rw [hN u hu]
  exact (meets_comp_surjective _ (fun i => X i u) e.symm.surjective).symm

/-- Module-level hypotheses. -/
structure Background (ta tw : ℚ) (ν ρ : ℝ) : Prop extends B.Ex where
  marks : M.Valid
  supp : B.supp = M.all
  dom_eq : B.dom = M.dom ta tw
  ta_nonneg : 0 ≤ ta
  tw_nonneg : 0 ≤ tw
  bun : B.Bun
  pos : 0 < ρ
  rank {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    W.r (B.obj (M.diag a w)) = ρ * (∏ i, (a i : ℝ)) * (∏ i, (w i : ℝ))
  put {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ t, (W.slope (B.obj (M.center a w t))).put 0 = 0
  conserved : Conserved M ta tw (fun u => W.d (B.obj u))
  energy : Energy M B ν

/-- Normalized cost at constant diagonal widths. -/
def cost (N : HMat ℕ → W.G.Cut) (V A : ℚ) : ℝ :=
  B.qdeg N (M.tail V A) / W.r (B.obj (M.tail V A))

/-- The vertical width threshold for amplification. -/
def threshold (d : ℕ) (A : ℚ) (ν : ℝ) : ℝ :=
  10^8 * (d : ℝ)^2 * A / ν

/-- Uniform choice. Applies simultaneously to all admissible joint
cuts, to allow choosing the cone threshold afterwards. -/
structure Choice (d : ℕ) (ν : ℝ) (V A a w : ℚ) : Prop where
  v_lo : threshold d A ν ≤ a
  v_hi : a ≤ 3 * threshold d A ν
  h_lo : A ≤ w
  h_hi : w ≤ (1 + 1 / (20 * d)) * A
  compare {T : Tower} [T.Laws] {W : Coh} [W.Strict] [W.Metric]
    {M : Marks d} {B : Pen T W.C} {ta tw : ℚ} {ρ : ℝ} {N} :
    Background M B ta tw ν ρ →
    (ta : ℝ) ≤ 2 * A / ν → tw < A →
    Joint M B ta tw N →
    Conserved M ta tw (B.cutDeg N) →
    cost M B N V A ≤ 2 * cost M B N a w

class Service : Prop where
  exists_choice {d : ℕ} {ν : ℝ} {V A : ℚ} :
    0 < d → 0 < ν → 0 < A → threshold d A ν ≤ V →
    ∃ a w, Choice d ν V A a w

end OAI.NumberTheory.BSD.RADCOM.C13.Amp
