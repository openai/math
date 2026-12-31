module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Linear

/-! # Passing joint reflection estimates to tangents -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)


variable {ι : Type} [Finite ι] (f : ι → X →ₗ[E.R] Y)
variable {K c : ℝ}

private lemma track_raw
    (h : ∀ u : ℝ, 1 ≤ u → E.h {x | ∀ i, f i x ∈ B.ball u} (A.ball (K*u)) ≤ .ofReal c)
    (hK : 0 < K) {r : ℝ} (hr : 0 < r) :
    T.target.h {x | ∀ i, T.extend (f i) x ∈ B.raw T r} (A.raw T (K*r)) ≤ .ofReal c := by
  let P (n : ℕ) := {x | ∀ i, f i x ∈ B.ball (r * scale n)}
  have hp : ∀ᶠ n in hyperfilter ℕ, E.Stable (P n) := by
    filter_upwards [B.raw_stable₀ hr] with n hn m x hx i
    rw [E.equivar_linearMap]
    exact hn m (hx i)
  have sub : {x | ∀ i, T.extend (f i) x ∈ B.raw T r} ⊆ T.set P := by
    intro x hx
    rw [T.mem_set]
    apply eventually_all.mpr
    intro i
    filter_upwards [T.rep_extend (f i) x, T.mem_set.mp (hx i)] with _ eq hm
    rwa [← eq]
  refine (T.target.h_mono sub Subset.rfl).trans
    (T.le_cost hp (A.raw_stable₀ (mul_pos hK hr)) ?_)
  filter_upwards [eventually_scale hr 1] with n hn
  rw [mul_assoc]
  exact h _ hn

theorem track
    (h : ∀ u : ℝ, 1 ≤ u → E.h {x | ∀ i, f i x ∈ B.ball u} (A.ball (K*u)) ≤ .ofReal c)
    (hK : 0 < K) (l : ∀ i, A.Lip B (f i))
    {L : ℝ} (big : (A.C:ℝ)^2 * K * (B.C:ℝ)^4 ≤ L) {r : ℝ} (hr : 0 ≤ r) :
    T.target.h {x | ∀ i, A.map B T (f i) x ∈ B.disk T r} (A.disk T (L*r)) ≤ .ofReal c := by
  have ha := A.C_one
  have hb := B.C_one
  have hp : 0 < L := lt_of_lt_of_le (by positivity) big
  let D (u : Ioi (L*r)) := A.disk T u
  have sub : ⋂ u, D u ⊆ A.disk T (L*r) :=
    fun _ hx => A.disk_tight T (fun u hu => mem_iInter.mp hx ⟨u,hu⟩)
  have hd : Directed (· ⊇ ·) D := fun u v =>
    ⟨⟨min u.1 v.1,mem_Ioi.mpr (lt_min u.2 v.2)⟩, A.disk_mono T (min_le_left ..), A.disk_mono T (min_le_right ..)⟩
  refine (T.target.h_mono Subset.rfl sub).trans ?_
  rw [(A.fiber_stone T).h_iInter hd (fun _ => A.disk_compact T _)]
  refine iSup_le ?_
  rintro ⟨u,(hu : L*r < _)⟩
  have hm : r < u/L := (lt_div_iff₀' hp).mpr hu
  have hp' := hr.trans_lt hm

  have e := T.target.equivar_linearMap (A.proj T)
  apply T.target.h_le.mpr
  intro z hz
  obtain ⟨x,rfl⟩ := A.proj_surjective T z
  have g := track_raw A B T f h hK (r := (B.C:ℝ)^4*(u/L)) (by positivity)
  have q i : T.extend (f i) x ∈ B.raw T ((B.C:ℝ)^4*(u/L)) := by
    refine B.tight_raw T hp' ?_
    rw [← B.proj_mem_disk,← (l i).map_proj]
    exact B.disk_mono T hm.le (hz i)
  refine le_trans (T.target.valid.anti ?_) (T.target.h_le.mp g _ q)
  intro m h
  change m • x ∈ A.raw T _ at h
  change m • A.proj T x ∈ A.disk T u
  rw [← e]
  refine A.disk_mono T ?_ ((A.proj_mem_disk T).mpr (A.raw_tight T (by positivity) h))
  simpa only [mul_assoc,mul_div_cancel₀ _ hp.ne'] using mul_le_mul_of_nonneg_right big hp'.le

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
