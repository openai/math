module
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Stairs
public import OAI.NumberTheory.BSD.C11.B.BoundedEnergy
import OAI.NumberTheory.BSD.C05.Energy.Grad.RefineFlag
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C11.Slope

variable {L : Type*} [RankLat L]

/-- A grading with vertices on optimizer cuts and fine price bins. -/
structure Bins (D : Degree L) (δ : ℝ) where
  pos : 0 < δ
  finite : D.Finite
  closed : D.Closed
  g : Grading L
  lo : g.I → ℝ
  hi : g.I → ℝ
  anti : Antitone lo
  width (j) : hi j - lo j ≤ δ
  low_cut (j) : cut D.probe (lo j) = g.hi j
  high_cut (j) : cut D.probe (hi j) = g.lo j

namespace Bins

variable {D : Degree L} {δ : ℝ} (B : Bins D δ)

lemma opt_lo (j : B.g.I) : D.Opt (B.lo j) (B.g.hi j) :=
  B.low_cut j ▸ B.closed.opt_cut B.finite _

lemma opt_hi (j : B.g.I) : D.Opt (B.hi j) (B.g.lo j) :=
  B.high_cut j ▸ B.closed.opt_cut B.finite _

lemma regular : D.GradingRegular B.g :=
  fun j => ⟨(B.opt_hi j).reg, (B.opt_lo j).reg⟩

def flag := B.g.flag B.lo

lemma simple : D.Simple B.flag := D.simple_flag B.regular B.anti

lemma le_probe : B.flag ≤ D.probe := by
  rw [le_iff_cut, flag]
  intro t
  rw [B.g.cut_flag]
  exact iSup₂_le (fun j hj => (B.low_cut j).symm.trans_le (antitone_cut _ hj))

lemma le_shift : D.probe ≤ shift B.flag δ := by
  rw [le_iff_cut]
  intro t
  rw [cut_shift]
  by_cases hv : cut D.probe t ≤ ⊥
  · exact hv.trans bot_le
  obtain ⟨j,hn,hy⟩ := B.g.exists_cross (cut D.probe t ≤ ·) hv le_top
  have ht : t ≤ B.hi j := le_of_not_ge fun he =>
    hn ((antitone_cut _ he).trans_eq (B.high_cut j))
  exact hy.trans (B.g.hi_le_cut_flag (by linarith only [ht, B.width j]))

lemma near : dist B.flag D.probe ≤ √(total L) * δ :=
  (dist_mono_left B.le_probe B.le_shift).trans_eq (by
    rw [dist_comm, dist_to_shift, rate_F, abs_of_pos B.pos])

lemma tight : D.spread B.flag = pair B.flag D.probe := by
  have h (t : ℝ) :
      D.d (cut D.probe t) = pair (indic (cut D.probe t)) D.probe :=
    (B.closed.tight_cut B.finite t).trans (pair_comm ..)
  have e : spread (fun y => pair (indic y) D.probe) B.flag = pair B.flag D.probe :=
    spread_pair ..
  rw [Degree.spread, ← e, flag, B.g.spread_flag D.d_bot B.anti]
  rw [B.g.spread_flag _ B.anti]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← B.low_cut, ← B.high_cut, h, h]
  · rw [indic, ind_bot, pair_zero_left]

lemma dual {A : F L} (hA : D.Simple A) (T : F L) :
    (D.spread A - pair A T) - (D.spread B.flag - pair B.flag T) ≤
      dist B.flag A * (dist A T + √(total L) * δ) - dist B.flag A ^ 2 := by
  rw [B.tight]
  have h := B.finite.supports _ hA
  rw [pair_comm] at h
  have e := (cross_le A B.flag D.probe B.flag).trans
    (mul_le_mul_of_nonneg_left ((dist_comm ..).trans_le B.near) dist_nonneg)
  have f := cross_le A B.flag A T
  rw [dist_comm A, cross_eq, pair_self] at e f
  rw [pair_comm A B.flag] at e
  cash only [h, e, f, dist_sq_eq B.flag A]

lemma obj_eq : D.obj B.flag = D.energy - dist B.flag D.probe ^ 2 / 2 := by
  rw [Degree.obj, B.tight, dist_sq_eq, B.finite.size_sq]
  ring

/-! Construction by subdivision -/

private lemma step (hδ : 0 < δ) {u v : ℝ} (h : v ≤ u) :
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ), Antitone t ∧ t 0 = u ∧ t (Fin.last n) = v ∧
      ∀ j : Fin n, t j.castSucc - t j.succ ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((u-v)/δ)
  have h0 := sub_nonneg.mpr h
  have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ (u-v)/δ) hn
  have hd : (u-v)/n ≤ δ := (div_le_iff₀ hn0).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hn).le)
  refine ⟨n, fun j => u - (u-v)/n * j.val, fun i j hij => ?_, by simp, ?_, ?_⟩
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by positivity)) _
  · simp [div_mul_cancel₀ _ hn0.ne']
  · intro j
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact le_trans (le_of_eq (by ring)) hd

private lemma split (P : F L) (hδ : 0 < δ) {a b : L} [Fact (a ≤ b)]
    {u v : ℝ} (hu : cut P u = a) (hv : cut P v = b) (h : v ≤ u) :
    ∃ (k : Grading (Set.Icc a b)) (lo hi : k.I → ℝ),
      Antitone lo ∧ (∀ j, lo j ∈ Set.Icc v u) ∧
      (∀ j, hi j - lo j ≤ δ) ∧
      (∀ j, cut P (lo j) = (k.hi j : L)) ∧
      (∀ j, cut P (hi j) = (k.lo j : L)) := by
  obtain ⟨n,t,ht,h0,hn,hd⟩ := step hδ h
  have hr (j) : t j ∈ Set.Icc v u :=
    ⟨hn.symm.trans_le (ht (Fin.le_last _)), (ht (Fin.zero_le _)).trans_eq h0⟩
  let c (j) : Set.Icc a b := ⟨cut P (t j), hu.symm.trans_le (antitone_cut _ (hr j).2),
    (antitone_cut _ (hr j).1).trans_eq hv⟩
  have c0 : c 0 = ⊥ := Subtype.ext (show cut P _ = a from by rwa [h0])
  have cn : c (Fin.last n) = ⊤ := Subtype.ext (show cut P _ = b from by rwa [hn])
  exact ⟨Grading.ofVertices c (fun _ _ h => antitone_cut P (ht h)) c0 cn,
    fun j => t (j : Fin n).succ, fun j => t (j : Fin n).castSucc,
    fun _ _ h => ht (Fin.succ_le_succ_iff.mpr h), fun _ => hr _, hd,
    fun _ => rfl, fun _ => rfl⟩

lemma exists_refining (cl : D.Closed) {C : ℝ} (bd : D.Bounded C) {g : Grading L}
    (hg : D.Supervised g) (hδ : 0 < δ) :
    ∃ B : Bins D δ, Nonempty (g.Refinement B.g) := by
  have opt := cl.opt_cut bd.finite
  have vertex (y) (hy : g.Vertex y) : ∃ t, cut D.probe t = y := by
    by_cases e : y = ⊤
    · exact ⟨-C-1, le_antisymm (e ▸ le_top)
        (e ▸ (bd.opt_top le_rfl).le (opt _) (by linarith))⟩
    rcases hy with rfl|⟨j,rfl⟩
    · exact ⟨C+1, le_antisymm ((opt _).le (bd.opt_bot le_rfl) (by linarith)) bot_le⟩
    · obtain ⟨t,hd,ho⟩ := hg j e
      exact ⟨t, (opt t).unique ho hd⟩
  choose! p hp using @vertex
  have anti {y z} (hy : g.Vertex y) (hz : g.Vertex z) (h : y ≤ z) : p z ≤ p y := by
    obtain h|rfl := h.lt_or_eq
    · exact le_of_not_ge fun he => h.not_ge (by simpa only [hp y hy, hp z hz] using antitone_cut D.probe he)
    · exact le_rfl
  choose k lo hi ha hr hd lv hv using fun j =>
    split D.probe hδ (hp _ (g.vertex_lo j)) (hp _ (g.vertex_hi j))
      (anti (g.vertex_lo j) (g.vertex_hi j) (g.le j))
  refine ⟨⟨hδ, bd.finite, cl, g.subdivide k, fun j => lo j.1 j.2,
    fun j => hi j.1 j.2, ?_, fun j => hd _ _, fun j => lv _ _, fun j => hv _ _⟩,
    ⟨g.refineSubdivide k⟩⟩
  intro x y h
  cases h with
  | @left i j a b h =>
    exact (hr j b).2.trans ((anti (g.vertex_hi i) (g.vertex_lo j)
      (g.before h)).trans (hr i a).1)
  | right _ _ h => exact ha _ h

lemma nonempty (cl : D.Closed) {C : ℝ} (bd : D.Bounded C) (hδ : 0 < δ) :
    Nonempty (Bins D δ) := by
  obtain ⟨B,-⟩ := exists_refining cl bd (g := Grading.single L)
    (fun _ h => False.elim (h rfl)) hδ
  exact ⟨B⟩

end Bins
end OAI.NumberTheory.BSD.C11.Slope
