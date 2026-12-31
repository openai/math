module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Rendering

/-!
# Spanning at far arcs

Patch the emitted vectors into safe frames.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter Grant Topology EN Probability.Langlands.Cov

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {I : Type} [Fintype I]

lemma safe_patch [DecidableEq I] {A} {X : Matrix I I ℂ}
    (h : Tendsto A home.f (𝓝 X)) (u : IsUnit X) :
    ∃ F : ℕ → Frame I, Safe Cal.reach F ∧ ∀ᶠ k in home.f, A k = (F k).val := by
  classical
  have e : IsOpenEmbedding (Units.val : Frame I → _) := Units.isOpenEmbedding_val
  have d := h.eventually (e.isOpen_range.mem_nhds (show X ∈ Set.range Units.val from u))
  obtain ⟨F,c⟩ := eventually_iff_exists_mem.mp d
  let Y := fun k => if t : k ∈ F then (c.2 k t).choose else u.unit
  have eq : ∀ᶠ k in home.f, A k = (Y k).val := by
    filter_upwards [c.1] with k t
    simpa [Y,t] using (c.2 k t).choose_spec.symm
  exact ⟨Y, Safe.of_limit u.unit (e.isInducing.tendsto_nhds_iff.mpr (h.congr' eq)),eq⟩

lemma select_basis {L : Type} (v : L → I → ℂ)
    (t : Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ l : I → L, LinearIndependent ℂ fun i => v (l i) := by
  have u := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  rw [t,finrank_top,Module.finrank_fintype_fun_eq_card] at u
  obtain ⟨g,d,_,li⟩ := u
  choose l p using d
  exact ⟨fun i => l (Fintype.equivFin I i), by
    simp_rw [p]
    exact li.comp _ (Fintype.equivFin I).injective⟩

variable {μ : Mission} {n : ℕ}

lemma wash_one (r : Face μ) : (wash μ r).T 1 = 1 := by
  cases r with
  | none => rfl
  | some r => exact (μ.valid.tint r).T_one

lemma wash_span (r : Face μ) :
    Submodule.span ℂ (Set.range (fun l : Label μ => (wash μ r).T l.val)) = ⊤ := by
  rw [eq_top_iff]
  cases r with
  | none =>
    intro X _
    have e : X = X 0 0 • (1 : Tabloid 1 ℂ) := by
      change Tabloid 1 ℂ at X
      exact Matrix.ext fun i j => by simp [Subsingleton.elim i 0,Subsingleton.elim j 0]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩)
  | some r =>
    rw [← (μ.valid.tint r).span, Submodule.span_le]
    rintro _ ⟨l,rfl⟩
    by_cases h : μ.C.paint l = 1
    · exact Submodule.subset_span ⟨⟨l,h⟩,rfl⟩
    · rw [(μ.valid.tint r).T_zero h]
      exact Submodule.zero_mem _

lemma aura_ne (x) : aura x ≠ 0 := by
  simp [← norm_ne_zero_iff,aura_norm]


lemma wash_basis (r : Face μ) (s : Turn) (x : Label μ → ℝ)
    (f : Tabloid (rank μ r) ℂ →ₗ[ℂ] (I → ℂ))
    (u : Function.Surjective f) :
    ∃ l : I → Label μ, LinearIndependent ℂ fun i =>
      aura (x (l i)) • f ((wash μ r).T (s.flip (l i).val)) := by
  apply select_basis (fun l => aura (x l) • f ((wash μ r).T (s.flip l.val)))
  rw [eq_top_iff, ← LinearMap.range_eq_top.mpr u, LinearMap.range_eq_map,
    ← wash_span r, Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨l,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [← Submodule.smul_mem_iff _ (aura_ne (x (s.flip l)))]
  exact Submodule.subset_span ⟨s.flip l, by cases s <;> simp [Turn.flip]⟩

private def vecC (n : ℕ) : Tabloid n ℂ →ₗ[ℂ] (Sq n → ℂ) where
  toFun X i := X i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def vecR (n : ℕ) : Tabloid n ℂ →ₗ[ℂ] (Sq n → ℂ) where
  toFun X i := X i.2 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma safe_column (r : Face μ) (c : ℤ)
    {t : Label μ → ℕ → Tone μ} {x : Label μ → ℝ}
    (h : ∀ l, Heard home (t l) (x l) l.val) :
    ∃ F : ℕ → Frame (Sq (rank μ r)), Safe Cal.reach F ∧ ∀ j,
      ∃ l, ∀ᶠ k in home.f, toColumn ((primary r c).archive k (t l k)) =
        Matrix.of (fun i _ => (F k).val i j) := by
  let G := primary r c
  obtain ⟨l,u⟩ := wash_basis r .face (fun a => G.slope * x a) (vecC _)
    (fun v => ⟨Matrix.of (fun i j => v (i,j)),rfl⟩)
  let X := Matrix.of fun i j => G.arch (x (l j)) (l j).val i sole
  have unit : IsUnit X := Matrix.linearIndependent_cols_iff_isUnit.mp u
  let A := fun k => Matrix.of fun i j => G.archive k (t (l j) k) i sole
  have cv : Tendsto A home.f (𝓝 X) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((h (l j)).render G) i) sole
  obtain ⟨F,s,e⟩ := safe_patch cv unit
  exact ⟨F,s,fun j => ⟨l j,e.mono fun k a => by rw [← a]; rfl⟩⟩

lemma safe_row (r : Face μ) (c : ℤ)
    {t : Label μ → ℕ → Tone μ} {x : Label μ → ℝ}
    (h : ∀ l, Heard home (t l) (x l) l.val) :
    ∃ F : ℕ → Frame (Sq (rank μ r)), Safe Cal.reach F ∧ ∀ j,
      ∃ l, ∀ᶠ k in home.f, toRow ((chirp r c).archive k (t l k)) =
        Matrix.of (fun _ i => (F k).val j i) := by
  let G := chirp r c
  obtain ⟨l,u⟩ := wash_basis r .back (fun a => G.slope * x a) (vecR _)
    (fun v => ⟨Matrix.of (fun i j => v (j,i)),rfl⟩)
  let X := Matrix.of fun j i => G.arch (x (l j)) (l j).val sole i
  have unit : IsUnit X := Matrix.linearIndependent_rows_iff_isUnit.mp u
  let A := fun k => Matrix.of fun j i => G.archive k (t (l j) k) sole i
  have cv : Tendsto A home.f (𝓝 X) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((h (l j)).render G) sole) i
  obtain ⟨F,s,e⟩ := safe_patch cv unit
  exact ⟨F,s,fun j => ⟨l j,e.mono fun k a => by rw [← a]; rfl⟩⟩

lemma safe_operator (r : Face μ) (s : Turn) (c : ℤ)
    {t : ℕ → Tone μ} {x} (h : Heard home t x 1) :
    let G : Glyph μ (rank μ r) (rank μ r) := ⟨r,s,c,Pin.op _⟩
    ∃ F : ℕ → Frame (Sq (rank μ r)), Safe Cal.reach F ∧
      ∀ᶠ k in home.f, G.archive k (t k) = (F k).val := by
  intro G
  refine safe_patch (h.render G) ?_
  have b : G.motif 1 = 1 := by
    change (Pin.op _).cut ((wash μ r).T (s.flip 1)) = 1
    rw [show s.flip (1 : μ.C.base.G) = 1 by cases s <;> simp [Turn.flip],
      wash_one,Pin.op_cut,opPin_one]
  rw [Glyph.arch,b]
  exact IsUnit.smul (Units.mk0 _ (aura_ne _)) isUnit_one


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
