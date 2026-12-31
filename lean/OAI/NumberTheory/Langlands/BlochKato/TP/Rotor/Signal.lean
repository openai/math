module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Anchor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Anchors reading a compact sample to high accuracy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Rotor

open Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {r : Rotor K p J}

private def grid (M δ : ℝ) : ℕ := ⌊(2*M)/δ⌋₊+1


private theorem bins {X ι : Type} [Nonempty X] {M δ : ℝ} (hδ : 0 < δ)
    (f : X → ι → ℝ) (hf : ∀ x j, |f x j| ≤ M) :
    ∃ q : (ι → Fin (grid M δ)) → X, ∀ x, ∃ k, ∀ j, |f x j - f (q k) j| ≤ δ := by
  let u x j := (f x j + M)/δ
  have lo x j : 0 ≤ u x j :=
    div_nonneg (by linarith [(abs_le.mp (hf x j)).1]) hδ.le
  let g x j : Fin (grid M δ) := ⟨⌊u x j⌋₊, Nat.lt_succ_of_le <| Nat.floor_mono <|
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hf x j)).2]) hδ.le⟩
  refine ⟨invFun g, fun x => ⟨g x, fun j => ?_⟩⟩
  generalize hy : invFun g (g x) = y
  have eq : ⌊u y j⌋₊ = ⌊u x j⌋₊ := by
    subst y
    exact congrArg Fin.val (congrFun (invFun_eq (f := g) ⟨x,rfl⟩) j)
  have unit : |u x j - u y j| ≤ 1 := by
    have lx := Nat.floor_le (lo x j); have ux := Nat.lt_floor_add_one (u x j)
    have ly := Nat.floor_le (lo y j); have uy := Nat.lt_floor_add_one (u y j)
    rw [eq] at ly uy
    rw [abs_le]; constructor <;> linarith
  dsimp [u] at unit
  rwa [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hδ, div_le_one hδ] at unit


private theorem tent {ι : Type} [Fintype ι] (u : K → ι → ℝ) (uc : Continuous u)
    (cy : Cylindrical (fun z : TimeGroup K => u z.2)) (v : K) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Anchor K, 0 ≤ a ∧ (∀ z, a z ≤ 2) ∧
      (∀ z, a z ≠ 0 → |z.1.toAdd-t| ≤ ε ∧ ∀ j, |u z.2 j-u v j| ≤ ε) ∧
      ∀ z, |z.1.toAdd-t| ≤ ε/2 → (∀ j, |u z.2 j-u v j| ≤ ε/2) → 1 ≤ a z := by
  let d (z : TimeGroup K) := max |z.1.toAdd-t| ‖u z.2-u v‖
  let a (z : TimeGroup K) := max 0 (2 - 2*d z/ε)
  have ac : Continuous a := by unfold a d; fun_prop
  have ann z : 0 ≤ a z := le_max_left ..
  have bd z : a z ≤ 2 :=
    max_le (by norm_num) (sub_le_self _ (by dsimp [d]; positivity))
  have pos z (h : a z ≠ 0) : |z.1.toAdd-t| ≤ ε ∧ ∀ j, |u z.2 j-u v j| ≤ ε := by
    have : d z ≤ ε := by
      have := (lt_or_gt_of_ne h).resolve_left (not_lt.mpr (ann z))
      have := (lt_max_iff.mp this).resolve_left (lt_irrefl _)
      rw [sub_pos, div_lt_iff₀ hε] at this
      linarith
    exact ⟨(max_le_iff.mp this).1, (pi_norm_le_iff_of_nonneg hε.le).mp (max_le_iff.mp this).2⟩
  refine ⟨⟨a, show Anchor.Good a from ?_⟩, ann, bd, pos, ?_⟩
  · refine ⟨⟨ac.measurable, ?_, 2, fun z => by simpa [abs_of_nonneg (ann z)] using bd z⟩,
      .of_forall fun _ => ac.continuousAt, ?_⟩
    · apply (Anchor.compact_slab (K := K) (t-ε) (t+ε)).of_isClosed_subset (isClosed_tsupport _)
      apply closure_mono
      intro z hz
      have := abs_le.mp (pos z hz).1
      exact ⟨by linarith, by linarith⟩
    · apply Cylindrical.map₂ (Cylindrical.time id) cy
        (fun x y => max 0 (2 - 2*max |x-t| ‖y-u v‖/ε))
  · intro z h k
    change 1 ≤ max _ _
    apply le_max_of_le_right
    rw [le_sub_comm, div_le_iff₀ hε]
    have : d z ≤ ε/2 :=
      max_le h ((pi_norm_le_iff_of_nonneg (by positivity)).mpr k)
    linarith


private theorem width_bound {ι : Type} [Fintype ι] (u : K → ι → ℝ)
    (v : K) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (a : Anchor K) (ann : 0 ≤ a)
    (inside : ∀ z, |z.1.toAdd-t| ≤ ε/2 → (∀ j, |u z.2 j-u v j| ≤ ε/2) → 1 ≤ a z)
    {S : Type} [Fintype S] (g : S → K)
    (cover : ∀ x : K, ∃ k, ∀ j, |u (g k*x) j-u v j| ≤ ε/2) :
    ε ≤ Fintype.card S * Anchor.width a := by
  let zid (x : K) : TimeGroup K := (1,x)
  have le : Anchor.bar K (t-ε/2) (t+ε/2) 1 ≤ ∑ k, a.left ((zid (g k))⁻¹) := by
    intro z
    obtain ⟨k,hk⟩ := cover z.2
    rw [Anchor.bar_apply, Voice.sum_apply]
    simp only [Anchor.left_apply, inv_inv]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => ann (zid (g i)*z)) (Finset.mem_univ k))
    split
    next hz =>
      apply inside _ _ hk
      change |0 + z.1.toAdd - t| ≤ _
      rw [Set.mem_Icc] at hz
      rw [abs_le]; constructor <;> linarith
    exact ann _
  have := Anchor.width_mono le
  rw [map_sum] at this
  simpa [show t+ε/2-(t-ε/2)=ε by ring, hε.le] using this


omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
private theorem near (s : r.Sound) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ (∀ g i j, |r.U g i j| ≤ M) ∧
      ∀ (δ : ℝ), 0 ≤ δ → ∀ g v x : K, (∀ i j, |r.U x i j-r.U g i j| ≤ δ) →
        ∀ i j, |r.U (v/g*x) i j-r.U v i j| ≤ L*δ := by
  obtain ⟨M,hM,b⟩ := s.X_bound
  have bh (g : K) (i j) : |r.U g i j| ≤ M := by simpa [U] using b (1,g) i j
  refine ⟨Fintype.card J*M+1, M, by positivity, hM, bh, ?_⟩
  intro δ hd g v x hx i j
  rw [show r.U v = r.U (v/g)*r.U g by rw [← s.U_mul, div_mul_cancel], s.U_mul,
    Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (g := fun _ => M*δ) ?_).trans
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    gcongr; simp
  · intro l _
    rw [abs_mul]
    exact mul_le_mul (bh ..) (hx ..) (abs_nonneg _) hM.le


/-- A positive anchor of unit mass through a sample, to accuracy ε on all matrix entries.
Height cost polynomial in the requested precision. -/
theorem Sound.signal (s : r.Sound) {l : LieQuotient K} (hl : r.Lesser l) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (v : K) (t : ℝ),
    ∃ a : Anchor K, 0 ≤ a ∧ Anchor.width a = 1 ∧
      (∀ z, a z ≤ C/ε^d) ∧
      ∀ z, a z ≠ 0 → |z.1.toAdd-t| ≤ ε ∧ ∀ i j, |r.U z.2 i j-r.U v i j| ≤ ε := by
  obtain ⟨L,M,hL,hM,bh,bn⟩ := near s
  let N := Fintype.card (J × J)
  refine ⟨N+1, (4*M*L+1)^N*2, by positivity, ?_⟩
  intro ε hε eps v t
  let δ := (ε/2)/L
  have hδ : 0 < δ := by unfold δ; positivity
  let u (g : K) (i : J×J) := r.U g i.1 i.2
  have uc : Continuous u := continuous_pi fun i =>
    s.U_continuous.matrix_elem _ _
  have cy : Cylindrical (fun z : TimeGroup K => u z.2) :=
    ⟨l,fun _ _ h => funext fun i => congrArg (fun m => m i.1 i.2) (hl _ _ (congrArg Prod.snd h))⟩
  obtain ⟨a,ann,bd,pos,inside⟩ := tent u uc cy v t hε
  obtain ⟨q,hq⟩ := bins hδ u (fun x i => bh x i.1 i.2)
  have wb : ε ≤ (grid M δ : ℝ)^N * Anchor.width a := by
    apply le_trans (width_bound u v t hε a ann inside (fun k => v/q k) ?_)
    · simp [N]
    · intro x
      obtain ⟨k,hk⟩ := hq x
      exact ⟨k,fun i => (bn δ hδ.le (q k) v x (fun i j => hk (i,j)) i.1 i.2).trans
        (by simp [δ, mul_div_cancel₀ _ hL.ne'])⟩
  have posw : 0 < Anchor.width a :=
    pos_of_mul_pos_right (hε.trans_le wb) (by positivity)
  have cash : ε^(N+1) ≤ (4*M*L+1)^N * Anchor.width a := by
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_left wb (by positivity)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    gcongr
    have : ε * (2*M/δ) = 4*M*L := by unfold δ; field_simp; ring
    rw [← this, grid, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    gcongr
    exact Nat.floor_le (by positivity)
  refine ⟨(Anchor.width a)⁻¹ • a, ?_, ?_, ?_, ?_⟩
  · intro z
    exact mul_nonneg (by positivity) (ann z)
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ posw.ne']
  · intro z
    change _⁻¹ * a z ≤ _
    rw [inv_mul_le_iff₀ posw, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [mul_comm (Anchor.width a), mul_right_comm, mul_comm _ (2:ℝ)]
    exact mul_le_mul (bd _) cash (by positivity) (by positivity)
  · intro z h
    have hp := pos z (right_ne_zero_of_mul h)
    exact ⟨hp.1,fun i j => hp.2 (i,j)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Rotor
