module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# CK extension estimates with Cur

Package the classical CK extension bounds (`Sob.R.CK`) for symbols on a
wedge with `CKCones` geometry. See users
such as `Second.Tail.RepairAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EvRW

open Set

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [complete : CompleteSpace F]
variable {G : Gauge} {k : ℕ∞}
variable {s dirs : ℋ (Set (X d))} {x : ℋ (X d)}
variable {f : ℋ (X d → F)} {r a R B : ℋ ℝ}

omit complete in
/-- Uniform internal estimates on a set and through a finite order. -/
theorem uniformJet
    (hf : ∀ y : ℋ (X d), Ev (y ∈ s) → G.Sym k f y (fun _ ↦ R) B)
    (n : ℕ) (hn : n ≤ k) :
    Ev (COn n f s) ∧
    ∃ b : ℋ ℝ, G.Dom b B ∧ Ev (|B| ≤ b ∧
      ∀ w : List (Fin d), w.length ≤ n → ∀ y ∈ s,
        ‖pds w f y‖ ≤ b * |R| ^ w.length) := /-impl-/ by
  constructor
  · exact Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => (hf y hy).uc n hn
  obtain ⟨c, hc, h⟩ := Dom.uniform (G := G) (I := List (Fin d) × X d)
    (x := fun z => pds z.1 f z.2) (a := fun z => B * R ^ z.1.length)
    (p := fun z => z.1.length ≤ n ∧ z.2 ∈ s)
    (by
      intro z hz
      obtain ⟨w, hw, eq⟩ := Ev.exists_mem_const (x := z.1) (List.finite_length_le _ n)
        (hz.mono (·.1))
      evrw [eq]
      simpa using (hf z.2 (hz.mono (·.2))).bound w
        (le_trans (by exact_mod_cast (show w.length ≤ n from hw)) hn))
  refine ⟨c * |B|, by dominance only [hc], ?_⟩
  evt [h]
  exact ⟨le_mul_of_one_le_left (abs_nonneg _) h.1,
    fun w hw y hy => by
      simpa only [abs_mul, abs_pow, mul_assoc] using h.2 (w, y) ⟨hw, hy⟩⟩

/-- Pointwise ckExtend estimate at any sequence x (inside or outside).
Assume CKAt if x belongs to the closure (e.g. `CAt.ckAt`) and
symbol bounds on all reads. -/
theorem sym_ckExtend
    (h : Ev (CKCones s dirs r a)) (hr : G.Dom r⁻¹ R) (ha : G.Dom a⁻¹ 1)
    (hx : Ev (x ∈ closure s) → ∀ k' : ℕ, k' ≤ k → Ev (CKAt k' f s x))
    (hf : ∀ y : ℋ (X d), Ev (y ∈ ckReads s dirs r x) →
      G.Sym k f y (fun _ ↦ R) B) :
    G.Sym k (ckExtend s dirs r a f) x (fun _ ↦ R) B := /-impl-/ by
  have hx' (n : ℕ) (hn : n ≤ k) :
      Ev (x ∈ closure s → CKAt n f s x) :=
    Ev.imp_iff.mpr fun h => hx h n hn
  constructor
  · intro n hn
    evt [h, hx' n hn, (uniformJet hf n hn).1] with h hx hf
    exact h.ckExtend_cAt hx (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
  intro w hw _
  obtain ⟨hc, b, hb, hf⟩ := uniformJet hf w.length hw
  let M : ℋ ℝ := max |R| r⁻¹
  have bd : Ev (‖pds w (ckExtend s dirs r a f) x‖ ≤
      ckC d w.length * a⁻¹ ^ (w.length + d) * b * M ^ w.length) := by
    evt [h, hx' w.length hw, hc, hf] with h hx hc hf
    have hb : 0 ≤ b := (abs_nonneg _).trans hf.1
    refine h.ckExtend_bound hx hc (le_max_right _ _) hb ?_ w le_rfl
    intro l hl y hy
    refine (hf.2 l hl y hy).trans (mul_le_mul_of_nonneg_left ?_ hb)
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  have rp : Ev (0 < r) := by evt [h]; exact h.rpos
  unfold M at bd
  simp only [List.map_const', List.prod_replicate]
  dominance only [bd, hb, hr, ha, rp]

include complete

/-- Obtain CKAt through the boundary using one more derivative in the interior.
Only continuity required on boundary. Local (u may shrink). -/
theorem uckAt_of_sym {u : ℋ (Set (X d))}
    (hs : Ev (LipDomain s)) (hu : Ev (IsOpen u)) (hx : Ev (x ∈ u))
    (hc : Ev (ContinuousOn f (closure s ∩ u)))
    (hf : ∀ y : ℋ (X d), Ev (y ∈ interior s ∩ u) →
      G.Sym (k+1) f y (fun _ ↦ R) B) :
    ∀ k' : ℕ, k' ≤ k → Ev (CKAt k' f s x) := /-impl-/ by
  intro n hn
  have hn' : ((n+1 : ℕ) : ℕ∞) ≤ k+1 := by
    simpa using add_le_add_left hn (1 : ℕ∞)
  obtain ⟨hd, b, _, hb⟩ := uniformJet hf (n+1) hn'
  evt [hs, hu, hx, hc, hd, hb]
  refine hs.ckAt_of_succ (r := b * max 1 |R| ^ (n+1)) hu hx
    (hc.mono (inter_subset_inter_left u (closure_mono interior_subset))) hd ?_
  intro l hl y hy
  refine (hb.2 l hl y hy).trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans hb.1))
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left ..) hl)

/-- Common use: `I` a left halfline, past cones, envelopes costing
at most gauge on past unit intervals.

Require continuity on closure there and **one more** interior derivative
(so no CKAt hypothesis). -/
theorem sym_ckExtend_past (i : Fin d) {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)}
    (h : Ev (CKCones s dirs r a)) (hr : G.Dom r⁻¹ R) (ha : G.Dom a⁻¹ 1)
    (hp : Ev (∀ v ∈ dirs, v i ≤ 0))
    (ho : Ev (IsOpen I)) (hl : Ev (IsLowerSet I))
    (hw : ∀ t u : ℋ ℝ, Ev (t ∈ I) → Ev (t-u ∈ Icc 0 1) → G.Dom (w u) (w t))
    (hc : Ev (ContinuousOn f (closure s ∩ {z | z i ∈ I})))
    (hf : ∀ y : ℋ (X d), Ev (y ∈ interior s ∧ y i ∈ I) →
      G.Sym (k+1) f y (fun _ ↦ R) (w (y i)))
    (hx : Ev (x i ∈ I)) :
    G.Sym k (ckExtend s dirs r a f) x (fun _ ↦ R) (w (x i)) := /-impl-/ by
  refine sym_ckExtend h hr ha ?_ ?_
  -- Local CKAt via one more derivative: on a small cylinder we may use
  -- the envelope at a slightly later time, allowing for two-sided continuity.
  · intro _
    obtain ⟨t, ht⟩ := Ev.exists_iff.mp (show Ev (∃ t ∈ I, x i ∈ Ioo (t-1) t) from by
      evt [ho, hx]
      obtain ⟨t, ht, a, b⟩ := Filter.nonempty_of_mem
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx))
          (Ioo_mem_nhdsGT (show x i < x i + 1 by linarith)))
      exact ⟨t, ht, by linarith, a⟩)
    refine uckAt_of_sym (u := {z | z i ∈ I ∩ Ioo (t-1) t}) (G := G) (R := R) (B := w t)
      (by evt [h]; exact h.lipDomain)
      (by evt [ho]; exact (ho.inter isOpen_Ioo).preimage (continuous_apply i))
      (by evt [ht, hx]; exact ⟨hx, ht.2⟩)
      (by evt [hc]; exact hc.mono (fun _ h => ⟨h.1, h.2.1⟩)) ?_
    intro y hy
    exact (hf y (by evt [hy]; exact ⟨hy.1, hy.2.1⟩)).mono
      (hw _ _ (by evt [ht]; exact ht.1) (by
        evt [hy]; constructor <;> linarith [hy.2.2.1, hy.2.2.2]))
  -- But to estimate the extension at x, only read into the past.
  intro y hy
  have hy' : Ev (y i ≤ x i) := by
    evt [hp, hy]
    obtain ⟨_, _, t, ht, v, hv, e⟩ := hy
    rw [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1.le (hp _ hv))
  refine ((hf y ?_).lower (by simp)).mono (hw _ _ hx ?_)
  · evt [hy, hx, hl, hy']
    exact ⟨hy.1, hl hy' hx⟩
  · evt [hy, h, hy']
    refine ⟨sub_nonneg.mpr hy', ?_⟩
    calc
      _ ≤ dist (x i) (y i) := by rw [Real.dist_eq]; exact le_abs_self _
      _ ≤ dist x y := dist_le_pi_dist ..
      _ ≤ 1 := by rw [dist_comm]; exact hy.2.1.trans h.rle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
