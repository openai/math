module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Packets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell

/-!
# Collect profiles over one period

Use an actual lift `z` to the time axis, and its integer powers, to keep
the jump arithmetic simple. After decomposition over one representative
period, the off-diagonal sum is an explicit sum over all strictly ordered
sheet pairs (rank the sheets by period).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set

namespace BSD.P2

namespace Profile

/-- Pointwise product. -/
def pair (p q : Profile) : Profile where
  toFun z := p z * q z
  level' := by
    obtain ⟨F,hp,hq⟩ := p.common_level q
    exact ⟨F, fun _ _ e => congrArg₂ (· * ·) (hp e) (hq e)⟩
  meas g := (p.meas g).mul (q.meas g)
  tail := by
    obtain ⟨C,hC⟩ := p.bounded
    apply (q.tail.smul C).mono
    intro z
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC z).trans (le_abs_self _)) (abs_nonneg _)

@[simp] lemma pair_apply (p q : Profile) (z) : p.pair q z = p z * q z := rfl

lemma AtLevel.pair {p q : Profile} {F} (hp : p.AtLevel F) (hq : q.AtLevel F) :
    (p.pair q).AtLevel F := fun _ _ e => congrArg₂ (· * ·) (hp e) (hq e)

lemma Rises.pair {p q f g} (hp : Rises p f) (hq : Rises q g) :
    Rises (p.pair q) (fun n => (f n).pair (g n)) where
  nn n z := mul_nonneg (hp.nn n z) (hq.nn n z)
  le n z := mul_le_mul (hp.le n z) (hq.le n z) (hq.nn n z) ((hp.nn n z).trans (hp.le n z))
  lim z := (hp.lim z).mul (hq.lim z)

lemma pair_double {ι : Type} [Fintype ι] (p q : ι → Profile) :
    (∑ i, p i).pair (∑ j, q j) = ∑ i, ∑ j, (p i).pair (q j) := by
  ext
  simp only [sum_apply, pair_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

end Profile

namespace Tape.Pack

open Amplification

variable {ι : Type} {F : Level}

/-- Integrate overlap with the `j`-th right translate. -/
def overlap (z : TimeAxis) (j : ℕ+) (p q : Profile) : ℝ :=
  (p.pair (q.right (z ^ (j : ℤ))⁻¹)).nu

lemma sheet_injective {L x s : ℝ} (pos : 0 < L)
    {k k' : ℤ}
    (h : s - k * L ∈ Ico x (x + L)) (h' : s - k' * L ∈ Ico x (x + L)) :
    k = k' := by
  rw [← zsmul_eq_mul] at h h'
  exact (existsUnique_sub_zsmul_mem_Ico pos s x).unique h h'

private lemma matchSheets {p q : Profile} {x : ℝ} (k k' : ℤ) (z : TimeAxis) (pos : 0 < z.t)
    (hp : On p (Ico x (x + z.t))) (hq : On q (Ico x (x + z.t))) :
    HasSum (fun j => overlap z j (p.right (z ^ k)) (q.right (z ^ k')))
      (if k < k' then (z ^ k).R * (p.pair q).nu else 0) := by
  have van (j : ℕ+) (ne : k + j ≠ k') :
      overlap z j (p.right (z ^ k)) (q.right (z ^ k')) = 0 := by
    rw [overlap, Profile.right_right]
    refine Eq.trans (congrArg Profile.nu ?_) Profile.nu_zero
    ext s
    rw [Profile.zero_apply, Profile.pair_apply, Profile.right_apply, Profile.right_apply]
    by_contra nzero
    obtain ⟨h,h'⟩ := mul_ne_zero_iff.mp nzero
    apply ne
    rw [← eq_sub_iff_add_eq]
    exact sheet_injective pos (s := s.t) (x := x)
      (by simpa [sub_eq_add_neg] using hp _ h)
      (by simpa [sub_eq_add_neg, add_mul] using hq _ h')
  split
  · rename_i lt
    obtain ⟨j, hj⟩ : ∃ j : ℕ+, k + j = k' := by
      refine ⟨⟨(k'-k).toNat, by omega⟩, ?_⟩
      change k + ((k'-k).toNat : ℤ) = k'
      omega
    have val : overlap z j (p.right (z ^ k)) (q.right (z ^ k')) =
        (z ^ k).R * (p.pair q).nu := by
      rw [overlap, Profile.right_right, ← hj, zpow_add, mul_inv_cancel_right]
      exact Profile.nu_right (p.pair q) _
    rw [← val]
    refine hasSum_single j fun i ne => van _ (fun e => ne ?_)
    have := add_left_cancel (e.trans hj.symm)
    exact_mod_cast this
  · rename_i ge
    exact hasSum_zero.congr_fun fun j => van j (fun e => ge (e ▸ lt_add_of_pos_right _ (by positivity)))

/-- Slots of fixed height-index fibers; `snd` is sheet displacement in periods.
All bands are viewed on (translated back to) a period to the right. -/
structure Sheets (F : Level) (z : TimeAxis) (p : ι → Profile) where
  x : ℝ
  s : Finset ℤ
  le (k : s) : (k : ℤ) ≤ 0
  f : ι × (s : Type) → Profile
  phase (j) : (f j).Phase F
  window (j) : On (f j) (Ico x (x + z.t))
  eq (i) : p i = ∑ k : s, (f (i,k)).right (z ^ (k : ℤ))

namespace Sheets
variable {p : ι → Profile} {z : TimeAxis} (S : Sheets F z p)
abbrev Index := ι × (S.s : Type)
def k (j : S.Index) : ℤ := j.2

lemma mu (i) : (p i).mu = ∑ k : S.s, (S.f (i,k)).mu := by
  rw [S.eq]
  simp

lemma le_right (i) (k : S.s) : (S.f (i,k)).right (z ^ (k : ℤ)) ≤ p i :=
  (S.eq i).symm ▸ Finset.single_le_sum (f := fun k : S.s =>
    (S.f (i,k)).right (z ^ (k : ℤ))) (fun _ _ => ((S.phase _).right _).nonneg)
    (Finset.mem_univ k)

variable [Fintype ι]

lemma score (pos : 0 < z.t) :
    HasSum (fun j => overlap z j (∑ i, p i) (∑ i, p i)) (∑ a, ∑ b,
      if S.k a < S.k b then (z ^ S.k a).R * ((S.f a).pair (S.f b)).nu else 0) := by
  have h : ∑ i, p i = ∑ a, (S.f a).right (z ^ S.k a) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => S.eq i)
  rw [h]
  simp only [overlap, Profile.right_sum, Profile.pair_double, Profile.nu_sum]
  exact hasSum_sum fun a _ => hasSum_sum fun b _ =>
    matchSheets (S.k a) (S.k b) z pos (S.window a) (S.window b)

end Sheets

private lemma clip {p : Profile} (hp : p.Phase F) {x y : ℝ} (xy : x < y) :
    ∃ q : Profile, q.Phase F ∧ ∀ u, q u = if u.t ∈ Ico x y then p u else 0 := by
  let c (g : F.G) : TimeCell := ⟨F,g,x,y,xy⟩
  let B := ∑ g, (c g).profile
  have hg (g) : (c g).profile.Phase F :=
    ⟨(c g).profile_nonneg, (c g).compact_profile, (c g).atLevel_profile, (c g).bv_profile⟩
  have hB : B.Phase F := .sum fun g _ => hg g
  obtain ⟨C,hC⟩ := p.bounded
  have hc := (abs_nonneg _).trans (hC 1)
  refine ⟨p ⊓ C • B, hp.inf (hB.smul hc), ?_⟩
  intro u
  rw [Profile.inf_apply, Profile.smul_apply]
  simp only [B, Profile.sum_apply]
  rw [Finset.sum_eq_single_of_mem (F.res u.g) (Finset.mem_univ _)]
  · split
    · rename_i h
      rw [TimeCell.profile_apply_of_mem _ ⟨h,rfl⟩, mul_one]
      exact inf_eq_left.mpr ((le_abs_self _).trans (hC u))
    · rename_i h
      rw [TimeCell.profile_apply_of_notMem _ (fun hm => h hm.1), mul_zero]
      exact inf_eq_right.mpr (hp.nonneg _)
  · exact fun g _ n => TimeCell.profile_apply_of_notMem _ (fun hm => n hm.2.symm)

variable [Fintype ι]

lemma sheets (z : TimeAxis) (pos : 0 < z.t)
    {p : ι → Profile} (hp : ∀ i, (p i).Phase F) : Nonempty (Sheets F z p) := by
  choose c hc using fun i => (hp i).compact
  obtain ⟨x,hx⟩ := Finite.exists_le c
  obtain ⟨n,hn⟩ := exists_int_lt ((-x - (x + z.t)) / z.t)
  let s := Finset.Icc n 0
  choose f hf he using fun j : ι × (s : Type) =>
    clip ((hp j.1).right (z ^ (j.2 : ℤ))⁻¹) (lt_add_of_pos_right x pos)
  refine ⟨x, s, fun k => (Finset.mem_Icc.mp k.2).2, f, hf, ?_, ?_⟩
  · intro j u hu
    by_contra no
    exact hu (by rw [he, _root_.ite_eq_right no])
  · intro i
    ext u
    have val (k : s) : (f (i,k)).right (z ^ (k : ℤ)) u =
        if u.t - (k : ℤ) * z.t ∈ Ico x (x + z.t) then p i u else 0 := by
      rw [Profile.right_apply, he, Profile.right_apply]
      simp [sub_eq_add_neg]
    rw [Profile.sum_apply]
    simp_rw [val]
    by_cases hu : p i u = 0
    · simp [hu]
    obtain ⟨k,hk⟩ := (existsUnique_sub_zsmul_mem_Ico pos u.t x).exists
    rw [zsmul_eq_mul] at hk
    have kt : k ∈ s := by
      obtain ⟨ux,xu⟩ := abs_le.mp ((hc i u hu).trans (hx i))
      have lo : (n : ℝ) ≤ k :=
        hn.le.trans ((div_le_iff₀ pos).mpr (by linarith only [hk.2, ux]))
      have hi : (k : ℝ) ≤ 0 :=
        le_of_mul_le_mul_right (by linarith only [hk.1, xu] : (k : ℝ) * z.t ≤ 0 * z.t) pos
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
    rw [Finset.sum_eq_single_of_mem (⟨k,kt⟩ : (s : Type)) (Finset.mem_univ _), _root_.ite_eq_left hk]
    exact fun m _ ne => _root_.ite_eq_right (fun hm => ne (Subtype.ext (sheet_injective pos hm hk)))

end Tape.Pack
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
