module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Stage
public import OAI.NumberTheory.Langlands.Jensen.Curve

/-!
# Wings

Joint Jensen scenes in open collars of every boundary vertex, plus a
scene on the trunk. Signed expressions will live on the **stage**.
Their comparisons on the collars **and using the center** follow from
the existence of an expression which tracks on the trunk (wings). Linkage
propagates through operations; the call/valuation inequalities then
transfer by scalar maximum principle.

This lets us work with all harmonic prescriptions, even if the collars
are open and the functions not assumed bounded up to their edges. We
only interpolate the vertex values of these prescriptions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open BLine Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac} [Tensor C] [Rows C]

/-- Joint Jensen scenes. -/
structure Wings (b : Box K) (S : LMS C) where
  U : BLine K → Set (BLine K)
  mem : ∀ x ∈ b.bd, x ∈ U x
  isOpen : ∀ x ∈ b.bd, IsOpen (U x)
  gens : Rack.Gens S K
  collar : BLine K → Rack.Gens S K
  on : Jensen.On S b.trunk gens
  collarOn : ∀ x ∈ b.bd, Jensen.On S (U x) (collar x)

namespace Wings

variable {Ω : Type} {b : Box K} {S : LMS C} (W : Wings b S) (s : Stage b Ω)

/-- Harmonic prescription (mixed:boundary). -/
structure Prescription (f : Ω → ℝ) [IsAlgClosed K] : Prop where
  harm : ∀ x ∈ b.bd, HarmOn (W.U x) (s.germ f x)
  center : f s.o = s.edge f

/-- Boundary subharmonicity (mixed:boundary). -/
structure Comparison (f : Ω → ℝ) [IsAlgClosed K] : Prop where
  wpsh : ∀ x ∈ b.bd, WPSHOn (W.U x) (s.germ f x)
  le : f s.o ≤ s.edge f

abbrev Rule (S : LMS C) (K : Type) [NontriviallyNormedField K] (α : Type*) :=
  Set (BLine K) → Rack.Gens S K → (K → α) → Prop

variable {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]

/-- Property holds on collars and links to a family with the property
on the trunk, both relative to the given scenes. -/
structure Plays (F : Rule S K α) (f : Ω → α) : Prop where
  collar : ∀ x ∈ b.bd, F (W.U x) (W.collar x) (s.germ f x)
  trunk : ∃ g, F b.trunk W.gens g ∧ s.Link f g

variable {W s} {F : Rule S K α} {G : Rule S K β} {H : Rule S K γ}

theorem plays_const (c : α) (h : ∀ {U g}, IsOpen U → Jensen.On S U g → F U g (fun _ ↦ c)) :
    W.Plays s F (fun _ ↦ c) where
  collar x hx := h (W.isOpen x hx) (W.collarOn x hx)
  trunk := ⟨_, h b.isOpen_trunk W.on, s.link_const c⟩

theorem Plays.map {f : Ω → α} (hf : W.Plays s F f)
    {φ : α → β} (hφ : UniformContinuous φ)
    (h : ∀ {U g y}, IsOpen U → Jensen.On S U g → F U g y → G U g (fun z ↦ φ (y z))) :
    W.Plays s G (fun i ↦ φ (f i)) where
  collar x hx := h (W.isOpen x hx) (W.collarOn x hx) (hf.collar x hx)
  trunk := by
    obtain ⟨_, ht, l⟩ := hf.trunk
    exact ⟨_, h b.isOpen_trunk W.on ht, l.map hφ⟩

theorem Plays.map₂ {f : Ω → α} {f' : Ω → β} (hf : W.Plays s F f) (hf' : W.Plays s G f')
    {φ : α × β → γ} (hφ : UniformContinuous φ)
    (h : ∀ {U g y y'}, IsOpen U → Jensen.On S U g → F U g y → G U g y' →
      H U g (fun z ↦ φ (y z, y' z))) :
    W.Plays s H (fun i ↦ φ (f i, f' i)) where
  collar x hx := h (W.isOpen x hx) (W.collarOn x hx) (hf.collar x hx) (hf'.collar x hx)
  trunk := by
    obtain ⟨_, ht, l⟩ := hf.trunk
    obtain ⟨_, ht', l'⟩ := hf'.trunk
    exact ⟨_, h b.isOpen_trunk W.on ht ht', (l.pair l').map hφ⟩

variable [IsAlgClosed K]

theorem Plays.compare [CompleteSpace K] {f}
    (hf : W.Plays s (fun U _ ↦ WPSHOn U) f) : W.Comparison s f where
  wpsh := hf.collar
  le := by
    obtain ⟨_, ht, l⟩ := hf.trunk
    exact l.compare (fun x hx ↦ hf.collar x hx _ (W.mem x hx)) ht

private noncomputable def fill (s : Stage b Ω) (f : Ω → ℝ) : K → ℝ :=
  b.interp (fun x ↦ extend (s.germ f x) x)

private theorem fill_link {f} (hf : W.Prescription s f) :
    s.Link f (fill s f) where
  center := by
    have hc := b.trunk_subset s.mem
    rw [hf.center, fill, ← (b.harmOn_interp _ _ hc).extend_pt, b.extend_interp _ hc]
    rfl
  near x hx := by
    let φ y := extend (s.germ f y) y
    have hg : Tendsto (s.germ f x) x.cn (𝓝 (φ x)) :=
      (hf.harm x hx _ (W.mem x hx)).tendsto
    have ht : Tendsto (fill s f) x.cn (𝓝 (φ x)) := by
      rw [← b.extend_interp_of_mem_bd φ hx]
      exact (b.harmOn_interp _ _ (b.bd_subset hx)).tendsto
    simpa only [dist_self] using (hg.dist ht).mono_left
      (inf_le_left (b := 𝓟 (pt ⁻¹' b.trunk)))

theorem Prescription.plays {f} (hf : W.Prescription s f) :
    W.Plays s (fun U _ ↦ HarmOn U) f where
  collar := hf.harm
  trunk := ⟨fill s f, (b.harmOn_interp _).mono b.trunk_subset, fill_link hf⟩

theorem Prescription.unit {f : Ω → unitInterval} (hf : W.Prescription s (fun i ↦ f i)) :
    W.Plays s (fun U _ (g : _ → unitInterval) ↦ HarmOn U (fun z ↦ g z)) f where
  collar := hf.harm
  trunk := by
    let F := fill s (fun i ↦ f i)
    have hF : HarmOn b.set F := b.harmOn_interp _
    refine ⟨fun z ↦ Set.projIcc 0 1 zero_le_one (F z),
      (hF.mono b.trunk_subset).congr ?_, ?_⟩
    · intro x hx
      filter_upwards [x.tendsto_pt_cn.eventually (b.isOpen_trunk.mem_nhds hx)] with z hz
      have hz' := b.trunk_subset hz
      have h : F z ∈ Set.Icc (0:ℝ) 1 := by
        rw [← (hF _ hz').extend_pt]
        dsimp only [F]
        rw [fill, b.extend_interp _ hz']
        refine (convex_Icc 0 1).sum_mem (fun _ _ ↦ b.weight_nonneg hz' _) (b.sum_weight hz') ?_
        intro y hy
        exact isClosed_Icc.mem_of_tendsto ((hf.harm y hy) _ (W.mem y hy)).tendsto
          (Eventually.of_forall (fun z ↦ (f (s.read y z)).prop))
      rw [Set.projIcc_of_mem _ h]
    · simpa using (fill_link hf).map (LipschitzWith.projIcc zero_le_one).uniformContinuous

end Wings
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
