module

public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Query
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Unary
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Contact
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter QMat
open scoped Classical

/-- Factor for wall splitting at outer scale `k`. -/
def spread (k : ℕ) : ℕ := 2 ^ (k + 1)

lemma spread_pos (k) : 0 < spread k := pow_pos (by decide) _

instance (k : ℕ) : NeZero (spread k) := ⟨(spread_pos k).ne'⟩

lemma spread_top : Tendsto spread atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide)).comp (tendsto_add_atTop_nat 1)

lemma spread_top_real : Tendsto (fun k => (spread k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp spread_top

abbrev Wall := QRow ℕ × ℤ

/-- Integer coefficient for a wall. -/
def stamp (l : Wall) : ℤ :=
  (if ∃ i, l.1 = unitRow i then 1 else 2) + 8 * l.2

lemma stamp_ne_zero (l : Wall) : stamp l ≠ 0 := by
  unfold stamp
  split <;> omega

lemma stamp_inj (v : QRow ℕ) : Function.Injective (fun j => stamp (v, j)) := by
  intro j k h
  dsimp [stamp] at h
  omega

lemma stamp_unit (i j) : stamp (unitRow i, j) = 1 + 8 * j := by
  rw [stamp, ite_eq_left (by exact ⟨i, rfl⟩)]

lemma stamp_add {i j : ℕ} (h : i ≠ j) (z) :
    stamp (unitRow i + unitRow j, z) = 2 + 8 * z := by
  unfold stamp
  rw [ite_eq_right]
  rintro ⟨k, he⟩
  have hi : i = k := by
    by_contra hn
    have := congrArg (fun v : QRow ℕ => v () i) he
    simp [unitRow_apply, h, hn] at this
  subst k
  have := congrArg (fun v : QRow ℕ => v () j) he
  simp [unitRow_apply, h.symm] at this

variable (E : Curve)

/-- Distinguished grid generator. -/
def post (k : ℕ) : E.grid (spread k) := (E.gridPair _).symm (1, 0)

lemma post_ne {z : ℤ} (hz : z ≠ 0) :
    ∀ᶠ k in atTop, z • (post E k : E.Point KB) ≠ 0 := by
  filter_upwards [spread_top.eventually (eventually_gt_atTop z.natAbs)] with k hk
  intro h
  have hm : z • post E k = 0 := Subtype.ext h
  have he := congrArg (E.gridPair _) hm
  rw [map_zsmul, map_zero, post, AddEquiv.apply_symm_apply] at he
  have hd : (spread k : ℤ) ∣ z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (by simpa [zsmul_eq_mul] using congrArg Prod.fst he)
  have hd' : spread k ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact hk.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd')

/-- Anchor label. -/
def badge (k : ℕ) (l : Wall) : E.Point KB := stamp l • (post E k : E.Point KB)

lemma badge_grid (k l) : badge E k l ∈ E.grid (spread k) :=
  (E.grid _).zsmul_mem (post E k).property _

lemma badge_field (k l) : badge E k l ∈ E.rational (E.packetField (k+1)) :=
  E.grid_le_packetField _ (badge_grid E k l)

lemma badge_add {i j : ℕ} (h : i ≠ j) (z k) :
    badge E k (unitRow i, z) + badge E k (unitRow j, -z) =
      badge E k (unitRow i + unitRow j, 0) := by
  unfold badge
  rw [← add_smul, stamp_unit, stamp_unit, stamp_add h]
  congr 1
  ring

lemma badge_ne (v : QRow ℕ) {i j} (h : i ≠ j) :
    ∀ᶠ k in atTop, badge E k (v, i) ≠ badge E k (v, j) := by
  filter_upwards [post_ne E (sub_ne_zero.mpr ((stamp_inj v).ne h))] with k hk
  rwa [badge, badge, ← sub_ne_zero, ← sub_smul]

lemma badge_nsmul_ne (l : Wall) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k in atTop, n • badge E k l ≠ 0 := by
  have hne : (n : ℤ) * stamp l ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (stamp_ne_zero l)
  simpa only [badge, ← smul_smul, natCast_zsmul] using post_ne E hne

private lemma cloud_exists (k : ℕ) (l : Wall) :
    ∃ s : Finset (E.Point KB),
      s.card = spread k ^ 2 ∧ ∀ P, P ∈ s ↔ spread k • P = badge E k l := by
  obtain ⟨B, hB⟩ := E.nsmul_surjective (spread_pos k) (badge E k l)
  let f : E.grid (spread k) ↪ E.Point KB :=
    ⟨fun t => (t : E.Point KB) + B, fun _ _ e => Subtype.ext (add_right_cancel e)⟩
  refine ⟨Finset.univ.map f, by simp [E.card_grid], fun P => ?_⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩
    change spread k • ((t : E.Point KB) + B) = _
    rw [smul_add, E.mem_grid.mp t.prop, zero_add, hB]
  · intro h
    have hm : P - B ∈ E.grid (spread k) := E.mem_grid.mpr (by rw [smul_sub, h, hB, sub_self])
    exact ⟨⟨P - B, hm⟩, Finset.mem_univ _, sub_add_cancel _ _⟩

/-- Labels in one wall cloud. -/
@[no_expose]
def cloud (k : ℕ) (l : Wall) := (cloud_exists E k l).choose

lemma cloud_card (k l) : (cloud E k l).card = spread k ^ 2 :=
  (cloud_exists E k l).choose_spec.1

variable {E} {k : ℕ} {l : Wall} {P : E.Point KB}

lemma mem_cloud : P ∈ cloud E k l ↔ spread k • P = badge E k l :=
  (cloud_exists E k l).choose_spec.2 P

lemma cloud_grid (h : P ∈ cloud E k l) : P ∈ E.grid (2 ^ ((k+1)+(k+1))) := by
  rw [pow_add, E.mem_grid, ← smul_smul]
  change spread k • spread k • P = 0
  rw [mem_cloud.mp h]
  exact E.mem_grid.mp (badge_grid E k l)

lemma cloud_dyadic (h : P ∈ cloud E k l) : P ∈ E.dyadic :=
  E.grid_le_dyadic _ (cloud_grid h)

lemma cloud_label (h : P ∈ cloud E k l) : P ∈ E.labels :=
  E.dyadic_labels (cloud_dyadic h)

lemma cloud_add {i j : ℕ} (h : i ≠ j) {z}
    (hP : P ∈ cloud E k (unitRow i, z)) {Q}
    (hQ : Q ∈ cloud E k (unitRow j, -z)) :
    P + Q ∈ cloud E k (unitRow i + unitRow j, 0) := by
  rw [mem_cloud, smul_add, mem_cloud.mp hP, mem_cloud.mp hQ, badge_add E h]

lemma cloud_through (g : ℕ) (w : WI) (v : QRow ℕ) (j : ℤ) :
    ∀ᶠ k in atTop, ∀ P ∈ cloud E k (v, j),
      through (g := g) (spread k) (badge E k) (.ray v P) w = w (v, j) := by
  have he : ∀ᶠ k in atTop, ∀ l ∈ w.support,
      badge E k (v, j) = badge E k (v, l.2) → j = l.2 := by
    apply (eventually_all_finite (Finset.finite_toSet _)).mpr
    intro l _
    by_cases h : j = l.2
    · exact Eventually.of_forall fun _ _ => h
    exact (badge_ne E v h).mono fun _ hk e => False.elim (hk e)
  exact he.mono fun _ hk P hP => through_ray (mem_cloud.mp hP) (fun i => hk (v, i))

lemma cloud_nsmul_ne (E : Curve) (l : Wall) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k in atTop, ∀ P ∈ cloud E k l, n • P ≠ 0 := by
  filter_upwards [badge_nsmul_ne E l hn] with k hk P hP
  rw [← mem_cloud.mp hP, smul_comm] at hk
  exact fun e => hk (by rw [e, smul_zero])

section Local

variable {p : Nat.Primes}

private lemma dyadic_contact (hp : E.Good p) (h : P ∈ E.dyadic) (v : Abs (some p)) :
    E.contact v P = 0 := by
  obtain ⟨k, hk⟩ := E.mem_dyadic.mp h
  by_contra he
  have hn : ¬ p.val ∣ 2 ^ k := fun e =>
    (show 2 < p.val from lt_of_lt_of_le (by decide : 2 < 5) hp.1).not_ge
      (Nat.le_of_dvd (by decide) (p.2.dvd_of_dvd_pow e))
  have := E.contact_nsmul v ((E.contact_nonneg v P).lt_of_ne (Ne.symm he)) hn
  rw [E.mem_grid.mp hk] at this
  exact he (this.symm.trans (by simp))

lemma dyadic_separate (hp : E.Good p) (hP : P ∈ E.dyadic)
    {Q} (hQ : Q ∈ E.dyadic) (hne : P ≠ Q) : FA.Separate E p P Q :=
  ⟨hne, dyadic_contact hp (E.dyadic.sub_mem hP hQ)⟩

private lemma cloud_far (hp : E.Good p) (l : Wall) {F : NF} (hP : P ∈ E.rational F)
    (s : Sector F (some p)) :
    ∀ᶠ k in atTop, ∀ Q ∈ cloud E k l, ∀ v : Abs (some p), v.restr F = s →
      Q - P ∉ E.closeGroup v := by
  by_cases h : ∃ (v : Abs (some p)) (n : ℕ), v.restr F = s ∧ 0 < n ∧ n • P ∈ E.closeGroup v
  · obtain ⟨w, n, hw, hn, hpw⟩ := h
    filter_upwards [cloud_nsmul_ne E l hn] with k hk Q hQ v hv e
    have hpv : n • P ∈ E.closeGroup v := by
      rw [E.mem_closeGroup, E.contact_congr ((E.rational F).nsmul_mem hP n)
        (hv.trans hw.symm)]
      exact (E.mem_closeGroup _).mp hpw
    have hqv : n • Q ∈ E.closeGroup v := by
      have := (E.closeGroup v).add_mem ((E.closeGroup v).nsmul_mem e n) hpv
      rwa [smul_sub, sub_add_cancel] at this
    have hc : E.contact v (n • Q) = 0 :=
      dyadic_contact hp (E.dyadic.nsmul_mem (cloud_dyadic hQ) _) v
    simp [E.mem_closeGroup, hk Q hQ, hc] at hqv
  · refine Eventually.of_forall fun k Q hQ v hv e => ?_
    obtain ⟨j, hj⟩ := E.mem_dyadic.mp (cloud_dyadic hQ)
    have := (E.closeGroup v).nsmul_mem e (2 ^ j)
    rw [smul_sub, E.mem_grid.mp hj, zero_sub] at this
    exact h ⟨v, 2 ^ j, hv, by positivity, (E.closeGroup v).neg_mem_iff.mp this⟩

private lemma cloud_separate_aux (hp : E.Good p) (l : Wall) {F : NF}
    (hP : P ∈ E.rational F) :
    ∀ᶠ k in atTop, ∀ Q ∈ cloud E k l, FA.Separate E p Q P := by
  filter_upwards [eventually_all.mpr (cloud_far hp l hP)] with k hk Q hQ
  have he (v : Abs (some p)) := (E.mem_closeGroup v).not.mp (hk _ Q hQ v rfl)
  exact ⟨sub_ne_zero.mp (not_or.mp (he (Classical.ofNonempty))).1,
    fun v => le_antisymm (not_lt.mp (not_or.mp (he v)).2) (E.contact_nonneg ..)⟩

/-- Cloud eventually separates from all conjugates of a fixed label. -/
lemma cloud_separate (hp : E.Good p) (l : Wall) (hP : P ∈ E.labels) :
    ∀ᶠ k in atTop, ∀ Q ∈ cloud E k l, ∀ g, FA.Separate E p Q (E.gal g P) := by
  obtain ⟨a, ha⟩ := E.mem_labels.mp hP
  have aux (σ : Gal((E.packetField a)/ℚ)) :
      ∀ᶠ k in atTop, ∀ Q ∈ cloud E k l, ∀ g : Gal(KB/ℚ),
        g.restrictNormal (E.packetField a) = σ → FA.Separate E p Q (E.gal g P) := by
    by_cases h : ∃ g : Gal(KB/ℚ), g.restrictNormal (E.packetField a) = σ
    · obtain ⟨g, hg⟩ := h
      filter_upwards [cloud_separate_aux hp l (E.gal_rational_normal g ha)] with k hk Q hQ g' hg'
      rw [E.gal_congr ha (hg'.trans hg.symm)]
      exact hk Q hQ
    · exact Eventually.of_forall fun _ _ _ g hg => False.elim (h ⟨g, hg⟩)
  exact (eventually_all.mpr aux).mono fun _ h Q hQ g => h _ Q hQ g rfl

end Local
end OAI.NumberTheory.BSD.RADCOM.C04.Raster
