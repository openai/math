module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Map
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Vec

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Topology

variable {ι E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {S : Set E}

/-- Small on unit scales with *some* bound going to zero. -/
def GSmall (f : LGerm l S F) : Prop :=
  ∃ ε, Tendsto ε l (𝓝 0) ∧ GEst ε f

omit [CompleteSpace E] in
theorem GEst.small {f : LGerm l S F} {ε} (h : GEst ε f) (hε : Tendsto ε l (𝓝 0)) :
    GSmall f :=
  ⟨ε, hε, h⟩

omit [CompleteSpace E] in
theorem Cal.Est.small {s : Cal.Scale l} {p} {f : LGerm l S F}
    (h : Cal.Est s p f) (hp : p < 0) : GSmall f :=
  GEst.small h (s.tendsto_w_neg hp)

/-- The ordinary vector field on the locus of analyticity. -/
def analyticField (v : E → E) : VF E where
  dom := {x | AnalyticAt ℝ v x}
  vec := v
  isOpen := isOpen_analyticAt ℝ v
  contDiff _ hx := (show AnalyticAt ℝ v _ from hx).contDiffAt.contDiffWithinAt

/-- `φ` represents the full spacetime flow, defined locally uniformly for any representative. -/
structure IsFlowPath (X : LGerm l S E) (φ : LMap l (Set.univ (α := ℝ) ×ˢ S) S) : Prop where
  defined {v} (hv : X.Rep v) :
    ∀ᶠ z in (ADom.local l (Set.univ ×ˢ S)).filter,
      z.2.1 ∈ (analyticField (v z.1)).times z.2.2
  rep {v} (hv : X.Rep v) :
    φ.Rep (fun i z => (analyticField (v i)).flow z.1 z.2)

/-- Has a flow in the germ sense. -/
def GComplete (X : LGerm l S E) : Prop :=
  ∃ φ, IsFlowPath X φ

variable {X : LGerm l S E} {φ : LMap l (Set.univ (α := ℝ) ×ˢ S) S}

/-- Spacetime flow. -/
@[no_expose] def GComplete.path (h : GComplete X) : LMap l (Set.univ (α := ℝ) ×ˢ S) S := h.choose

theorem GComplete.isFlowPath (h : GComplete X) : IsFlowPath X h.path := h.choose_spec

theorem IsFlowPath.complete (h : IsFlowPath X φ) : GComplete X := ⟨φ, h⟩

theorem IsFlowPath.eq_path (h : IsFlowPath X φ) : φ = h.complete.path :=
  (h.rep X.rep_ok).eq' (h.complete.isFlowPath.rep X.rep_ok)

/-- Time-one flow. This is totalized by an arbitrary value if no such unit germ exists.
Use for `X` satisfying `GComplete`. -/
@[no_expose] def flowExp (X : LGerm l S E) : (LGEnd l S)ˣ :=
  Classical.epsilon fun f =>
    (f : LGEnd l S).Rep (fun i => (analyticField (X.rep i)).flow 1)

theorem flowExp_eq_of_rep (f : (LGEnd l S)ˣ)
    (hf : (f : LGEnd l S).Rep (fun i => (analyticField (X.rep i)).flow 1)) :
    flowExp X = f := by
  have hex : ∃ f : (LGEnd l S)ˣ,
      (f : LGEnd l S).Rep (fun i => (analyticField (X.rep i)).flow 1) := ⟨f, hf⟩
  exact Units.ext (LMap.Rep.eq' (Classical.epsilon_spec hex) hf)

end OAI.MathematicalPhysics.NewtonianGravity.Three

end
end

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

open Filter Topology

/-- For sampling: phase space with a slow-time coordinate centered at zero. -/
abbrev slow {E : Type} (S : Set E) : Set (ℝ × E) := {0} ×ˢ S

/-- Analytic BCH results. -/
structure Results : Prop where
  /-- BCH, fixed list. -/
  realize {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} {S : Set E} (k : ℕ) (xs : List (LGerm l S E)) {ε : ι → ℝ}
    (pos : ∀ᶠ i in l, 0 < ε i) (small : Tendsto ε l (𝓝 0)) (est : ∀ X ∈ xs, GEst ε X) :
    LMap.Near (ε ^ (k + 1)) (xs.map flowExp).prod.val (flowExp (vecTrunc k xs)).val

  /-- BCH, varying list length `m`, with fields uniformly small. -/
  vrealize {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} {S : Set E} (k : ℕ) (m : ι → ℕ)
    (X : LGerm (widenFin l m) S E) {ε w : ι → ℝ}
    (pos : ∀ᶠ i in l, 0 < ε i) (small : Tendsto ε l (𝓝 0))
    (bound : (fun i => m i * w i) =O[l] ε)
    (est : GEst (w ∘ Sigma.fst) X) :
    LMap.Near (ε ^ (k + 1)) (LMap.vprod m (flowExp X).val) (flowExp (vtrunc k m X)).val

  /-- Transport the perturbation `X` through `Y` by a truncated adjoint,
  with an error controlled by the first omitted commutator. -/
  transport {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} {S : Set E} {k : ℕ} {X Y : LGerm l S E} {w : ι → ℝ}
    (hX : GSmall X) (hY : GComplete Y) (est : GEst w (vecIter k (-Y) X)) :
    LMap.Near w
      ((flowExp X).val * (flowExp Y).val)
      ((flowExp Y).val * (flowExp (vecExp k (-Y) X)).val)

  /-- Approximate ordered flow by composition of finitely many frozen
  samples. `τ` is the velocity in the slow-time variable. The samples are
  given by a fixed list of pairs (slow-time multiplier, weight), in flow
  composition order, constructed for each requested accuracy order. -/
  samples (k : ℕ) :
    ∃ ps : List (ℚ × ℚ), (ps.map Prod.snd).sum = 1 ∧
      ∀ {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        {l : Filter ι} {S : Set E} {ε : ι → ℝ} (τ : ι → ℝ) (X : LGerm l (slow S) E)
        (slice : ℚ → LMap l S (slow S)),
        (∀ a, (slice a).Rep (fun i x => ((a : ℝ) * τ i, x))) →
        (∀ᶠ i in l, 0 < ε i) → Tendsto ε l (𝓝 0) → τ =O[l] ε → GEst ε X →
        LMap.Near (ε ^ (k + 1))
          (LMap.snd.comp ((flowExp ((AGerm.const τ).pair X)).val.comp (slice 0)))
          (ps.map (fun p => flowExp ((p.2 : ℝ) • X.pre (slice p.1)))).prod.val

end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH
