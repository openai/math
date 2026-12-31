module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zoom

/-!
# Squeezing lengths by integer grids
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

open Filter Topology

private theorem grid_eq {ι : Type} {p : ι → ℝ}
    (hp : 0 ≤ p) {f g : (ι → ℝ) → ℝ}
    (hf : Antitone f) (hg : ContinuousAt g p)
    {ok : (ι → ℝ) → Prop} (ho : ∀ᶠ t in 𝓝 p, ok t)
    (eq : ∀ n : ℕ, 0 < n → ∀ t : ι → ℝ, (∀ i, ∃ k : ℕ, n * t i = k) →
      ok t → f t = g t) :
    f p = g p := by
  have lo : Tendsto (fun (n : ℕ) i => (⌊p i * n⌋₊ : ℝ) / n) atTop (𝓝 p) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_nat_floor_mul_div_atTop (hp i)).comp
      tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun (n : ℕ) i => (⌈p i * n⌉₊ : ℝ) / n) atTop (𝓝 p) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_nat_ceil_mul_div_atTop (hp i)).comp
      tendsto_natCast_atTop_atTop
  apply le_antisymm
  · apply ge_of_tendsto (hg.tendsto.comp lo)
    filter_upwards [eventually_gt_atTop 0, lo.eventually ho] with n hn ok'
    have a : (0:ℝ) < n := Nat.cast_pos.mpr hn
    rw [Function.comp_apply, ← eq n hn _ (fun i => ⟨_,mul_div_cancel₀ _ a.ne'⟩) ok']
    exact hf (fun i => (div_le_iff₀ a).mpr (Nat.floor_le (mul_nonneg (hp i) a.le)))
  · apply le_of_tendsto (hg.tendsto.comp hi)
    filter_upwards [eventually_gt_atTop 0, hi.eventually ho] with n hn ok'
    have a : (0:ℝ) < n := Nat.cast_pos.mpr hn
    rw [Function.comp_apply, ← eq n hn _ (fun i => ⟨_,mul_div_cancel₀ _ a.ne'⟩) ok']
    exact hf (fun i => (le_div_iff₀ a).mpr (Nat.le_ceil _))

theorem Rim.continuous_retained (r : Rim) : Continuous r.retained := by
  unfold Rim.retained; fun_prop

theorem Rate.continuous_joint (ρ : Rate) (r : Rim) : Continuous (ρ.joint r) := by
  unfold Rate.joint
  refine r.continuous_retained.sub (continuous_const.sub ?_)
  unfold Rate.loss Rim.loss; fun_prop

theorem Rim.Admits.eventually {r : Rim} {τ t : ℝ} (h : r.Admits τ t) :
    ∀ᶠ u in 𝓝 t, r.Admits τ u := by
  filter_upwards [(continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds h.2)] with _ k using ⟨h.1,k⟩

open scoped NNReal

variable {D P Δ V L : Type} [CompleteLattice L]

/-- Integer-order prices. -/
structure Whole [SMul ℝ≥0 D] (c : Catalog D P) (m : Mix D V) (h : V → ℝ) (g : Turn V)
    (len : L → ℝ) (r : Rim)
    (Z : D → L) (wall : Δ → ℝ → L) : Prop where
  sectors {ι : Type} [Fintype ι] [Nonempty ι] {η : ι → Δ} :
    Function.Injective η → ∀ k : ι → ℕ,
    len (⨅ i, wall (η i) (k i)) = r.retained (∑ i, (k i : ℝ))
  joint {d ρ} : Ready c m h d g.u g.v ρ → ∀ η (k : ℕ), r.Admits ρ.τ k →
    len (wall η k ⊓ Z d) = ρ.joint r k

/-- Calibration relations on stretching. -/
structure Stretch [SMul ℝ≥0 D] (c : Catalog D P) (len : L → ℝ)
    (Z : D → L) (wall : Δ → ℝ → L)
    (n : ℕ)
    (Z' : D → L) (wall' : Δ → ℝ → L) : Prop where
  sectors {ι : Type} [Nonempty ι] (η : ι → Δ) (t : ι → ℝ) :
    len (⨅ i, wall (η i) (t i)) = len (⨅ i, wall' (η i) (n * t i))
  joint {d} : c.Good d → ∀ η t,
    len (wall η t ⊓ Z d) = len (wall' η (n*t) ⊓ Z' ((n : ℝ≥0) • d))

variable [AddCommMonoid D] [MulAction ℝ≥0 D] [AddCommGroup P] [Lattice P] [SMul ℝ≥0 P]
variable {c : Catalog D P} {m : Mix D V} {h : V → ℝ} {g : Turn V}
variable {len : L → ℝ} {r : Rim} {Z : D → L} {wall : Δ → ℝ → L}

/-- Recover prices at all orders from integer prices of all dilations. -/
theorem Prices.squeeze (ct : c.Triangular)
    (anti : ∀ {ι : Type} [Nonempty ι] (η : ι → Δ),
      Antitone (fun t : ι → ℝ => len (⨅ i, wall (η i) (t i))))
    (anti_joint : ∀ {d}, c.Good d → ∀ η,
      Antitone (fun t => len (wall η t ⊓ Z d)))
    (stretch : ∀ n : ℕ, 0 < n → ∃ r' Z' wall',
      r.Zoom r' n 1 ∧ Stretch c len Z wall n Z' wall' ∧
      Whole c m h g len r' Z' wall') :
    Prices c m h g len r Z wall where
  sectors {ι} _ _ {η t} he ht := by
    have co := r.continuous_retained.comp
      (show Continuous (fun t : ι → ℝ => ∑ i, t i) by fun_prop)
    refine grid_eq ht (anti η) co.continuousAt (ok := fun _ => True)
      (Eventually.of_forall (fun _ => trivial)) ?_
    intro n hn t ht _
    obtain ⟨_,_,_,z,s,w⟩ := stretch n hn
    choose k hk using ht
    rw [Function.comp_apply,s.sectors]
    simp_rw [hk]
    rw [w.sectors he]
    simp_rw [← hk, ← Finset.mul_sum,z.retained,mul_one]
  joint {d ρ} hr η {t} ht ho := by
    have ev : ContinuousAt (fun s : Unit → ℝ => s ()) (fun _ => t) :=
      (continuous_apply _).continuousAt
    have co := (ρ.continuous_joint r).continuousAt.comp ev
    refine grid_eq (fun _ => ht) ((anti_joint hr.good η).comp_monotone
      (show Monotone (fun s : Unit → ℝ => s ()) from fun _ _ le => le _))
      co (ok := fun s => r.Admits ρ.τ (s ())) (ev.eventually ho.eventually) ?_
    intro n hn s hs ok
    obtain ⟨k,hk⟩ := hs ()
    obtain ⟨_,_,_,z,u,w⟩ := stretch n hn
    have hr' := hr.scale ct n (Nat.cast_pos.mpr hn)
    rw [NNReal.coe_natCast] at hr'
    rw [Function.comp_apply,Function.comp_apply,u.joint hr.good,hk,w.joint hr']
    · rw [← hk,z.joint,mul_one]
    · rw [← hk]
      exact (z.admits ..).mpr ok

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
