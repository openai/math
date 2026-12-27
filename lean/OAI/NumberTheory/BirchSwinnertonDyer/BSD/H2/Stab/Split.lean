module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.BudRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.Cross

/-!
# Spectator splitting from the swap criterion

We use fresh spectator slots and move toward zero on a residual pair.
If the target with a centered residual splits across two slots, we double
the slots and average two placements of this solution; the squared norm
of the residual decreases by a factor of two. Parking permits doing all
the approximations in common slots, giving the exact solution by closedness.
The factors are independent so descend in the spectator extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device

open CAT Bud
variable {G : Rig} {S : Allows G} {X : Raw G} {A B Z W T R : G}
variable (a : X.pt (A ⊗ Z)) (b : X.pt (B ⊗ W)) (x : X.pt (A ⊗ B))

lemma shard_iso (e : Z ≅ T) (f : W ≅ R) :
    shard ((A ◁ᵢ e) ◃ a) ((B ◁ᵢ f) ◃ b) =
      ((A ⊗ B) ◁ᵢ (e ⊗ᵢ f)) ◃ shard a b := by
  gem_ext; intros
  simp [shard]

lemma shard_pad (T R : G) :
    shard (pad T a) (pad R b) =
      ((A ⊗ B) ◁ᵢ shuffle4 Z W T R) ◃ pad (T ⊗ R) (shard a b) := by
  gem_ext; intros
  simp [pad, shard]
  ac_rfl

lemma pad_cyl (r : X.pt (Z ⊗ W)) (T : G) :
    pad T (x ⊗ₛ r) = x ⊗ₛ r ⊗ₛ 0 := by simp [pad]


/-- Duplicate in the second slot, as opposed to `pad`. -/
def flipPad : X.pt (A ⊗ Z ⊗ Z) :=
  (A ◁ᵢ β_ Z Z) ◃ pad Z a

lemma agree_self_iff : Agree a a ↔ flipPad a = pad Z a := by
  simp only [Agree, slots, act_trans]
  rw [act_eq_iff]
  rfl

lemma shard_copies (r : X.pt (Z ⊗ W)) (h : shard a b = x ⊗ₛ r) :
    shard (pad Z a) (pad W b) = x ⊗ₛ shuffle4 Z W Z W ◃ (r ⊗ₛ 0) ∧
    shard (flipPad a) (flipPad b) = x ⊗ₛ shuffle4 Z W Z W ◃ (0 ⊗ₛ r) := by
  have e := shard_pad a b Z W
  rw [h, pad_cyl, act_whiskerLeft] at e
  refine ⟨e, ?_⟩
  rw [flipPad, flipPad, shard_iso, e, act_whiskerLeft]
  congr 1
  gem_ext; intros
  simp [mul_comm]

lemma shard_swap (h : Swap x) :
    shard x (β_ A B ◃ x) = x ⊗ₛ β_ A B ◃ x := by
  gem_ext
  intro i j j' i'
  simp [shard]
  exact (swap_iff_gem _).mp h ..

lemma pad_dist (a' : X.pt (A ⊗ Z)) (T : G) : dist (pad T a) (pad T a') = dist a a' := by
  simp [pad]

def mismatch (x : X.pt (A ⊗ B)) (a : X.pt (A ⊗ Z)) (b : X.pt (B ⊗ W)) : ℝ :=
  dist (x ⊗ₛ 0) (shard a b)

lemma mismatch_pad (T R : G) :
    mismatch x (pad T a) (pad R b) = mismatch x a b := by
  unfold mismatch
  rw [shard_pad, ← pad_dist (x ⊗ₛ 0) (shard a b) (T ⊗ R),
    ← dist_act _ ((A ⊗ B) ◁ᵢ shuffle4 Z W T R) (pad _ _) _]
  simp [pad_cyl]

lemma mismatch_iso (e : Z ≅ T) (f : W ≅ R) :
    mismatch x ((A ◁ᵢ e) ◃ a) ((B ◁ᵢ f) ◃ b) = mismatch x a b := by
  unfold mismatch
  rw [shard_iso, ← dist_act _ ((A ⊗ B) ◁ᵢ (e ⊗ᵢ f)) _ (shard a b)]
  simp

variable [X.Geo]

lemma cyl_centered (u : X.pt A) (T : G) :
    Centered (u ⊗ₛ (0 : X.pt T)) ↔ Centered u := by
  rw [Centered, ← Raw.ten_zero_zero, cross_ten_left, cross_ten_right]
  simp [Centered]

lemma pad_centered (T : G) : Centered (pad T a) ↔ Centered a := by
  rw [pad, centered_act, cyl_centered]

lemma dist_shard {a a' : X.pt (A ⊗ Z)} (ha : Centered a) (ha' : Centered a')
    (b b' : X.pt (B ⊗ W)) :
    dist (shard a b) (shard a' b') ^ 2 = dist a a' ^ 2 + dist b b' ^ 2 := by
  rw [shard, shard, dist_act, ha.dist_ten ha']


lemma agree_of_shard (ha : Centered a) (e : shard a b = x ⊗ₛ 0) :
    Agree a a ∧ Agree b b := by
  obtain ⟨h,k⟩ := shard_copies _ _ _ _ e
  have ha₁ : Centered (pad Z a) := (pad_centered ..).mpr ha
  have ha₂ : Centered (flipPad a) := ha₁.act _
  have d := dist_shard ha₂ ha₁ (flipPad b) (pad W b)
  rw [h,k,dist_self] at d
  rw [agree_self_iff, agree_self_iff]
  constructor <;> apply dist_eq_zero.mp <;> nlinarith only [d]

lemma park_one (ha : Centered a) (p : Parks X Z T) :
    ∃ a' : X.pt (A ⊗ T), Centered a' ∧ ∃ e : Z ⊗ T ≅ T ⊗ Z,
      (A ◁ᵢ e) ◃ pad T a = pad Z a' := by
  obtain ⟨e,k⟩ := p
  obtain ⟨a',h⟩ := k A a
  rw [slots, act_trans, act_trans, act_eq_iff] at h
  change _ ◃ pad T a = pad Z a' at h
  refine ⟨a', ?_, e, h⟩
  rw [← pad_centered a' Z, ← h, centered_act, pad_centered]
  exact ha

lemma park_both (ha : Centered a) (hb : Centered b)
    (p : Parks X Z T) (q : Parks X W R) :
    ∃ (a' : X.pt (A ⊗ T)) (b' : X.pt (B ⊗ R)),
      Centered a' ∧ Centered b' ∧ mismatch x a' b' = mismatch x a b := by
  obtain ⟨_, c, _, h⟩ := park_one a ha p
  obtain ⟨_, d, _, k⟩ := park_one b hb q
  refine ⟨_, _, c, d, ?_⟩
  rw [← mismatch_pad _ _ _ Z W, ← h, ← k, mismatch_iso, mismatch_pad]


lemma damp (r : X.pt T) (h : Centered r) :
    dist 0 (mid (r ⊗ₛ 0) (0 ⊗ₛ r)) ^ 2 ≤ dist 0 r ^ 2 / 2 := by
  refine (dist_mid_sq_le ..).trans ?_
  rw [h.dist_ten centered_zero, ← Raw.ten_zero_zero, dist_ten_left, dist_ten_right,
    dist_comm r]
  exact le_of_eq (by ring)

lemma approx (p : S.ok A) (q : S.ok B) (c : Centered x) (h : Swap x) (n : ℕ) :
    ∃ (Z W : G) (a : X.pt (A ⊗ Z)) (b : X.pt (B ⊗ W)) (r : X.pt (Z ⊗ W)),
      S.ok Z ∧ S.ok W ∧ Centered a ∧ Centered b ∧ Centered r ∧
      shard a b = x ⊗ₛ r ∧ dist 0 r ^ 2 ≤ (1/2)^n * dist 0 x ^ 2 := by
  induction n with
  | zero =>
      refine ⟨B,A,_,_,_,q,p,c,c.act _,c.act _,shard_swap _ h,?_⟩
      rw [← X.act_zero (β_ A B), dist_act]
      simp
  | succ n ih =>
      obtain ⟨Z,W,a,b,r,s,t,ca,cb,cr,k,d⟩ := ih
      obtain ⟨k₁,k₂⟩ := shard_copies _ _ _ _ k
      let e := shuffle4 Z W Z W
      refine ⟨_,_, mid (pad Z a) (flipPad a), mid (pad W b) (flipPad b),
        e ◃ mid (r ⊗ₛ 0) (0 ⊗ₛ r), S.ten s s, S.ten t t, ?_, ?_, ?_, ?_, ?_⟩
      · have z := (pad_centered a Z).mpr ca
        exact z.mix (z.act _) _
      · have z := (pad_centered b W).mpr cb
        exact z.mix (z.act _) _
      · exact ((cr.ten centered_zero).mix (centered_zero.ten cr) _).act _
      · rw [shard, Raw.ten_mid, Raw.act_mid, ← shard, ← shard, k₁, k₂, Raw.act_mid,
          ← Raw.ten_mid, mid_self]
      · rw [← X.act_zero e, dist_act, pow_succ _ n]
        exact (damp _ cr).trans (by linarith only [d])

open _root_.Filter Filter Topology

lemma closes (a : ℕ → X.pt (A ⊗ Z)) (b : ℕ → X.pt (B ⊗ W))
    (ha : ∀ n, Centered (a n)) (hb : ∀ n, Centered (b n))
    (d : ∀ n, mismatch x (a n) (b n) ^ 2 ≤ (1/2)^n * dist 0 x ^ 2) :
    ∃ (s : X.pt (A ⊗ Z)) (t : X.pt (B ⊗ W)), Centered s ∧ Centered t ∧ shard s t = x ⊗ₛ 0 := by
  have h : Tendsto (fun n => shard (a n) (b n)) atTop (𝓝 (x ⊗ₛ 0)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hp : 0 < dist 0 x ^ 2 + 1 := by nlinarith only
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos (pow_pos hε 2) hp)
      (show (1/2:ℝ) < 1 by norm_num)
    refine ⟨m, fun n hn => ?_⟩
    have hh := (lt_div_iff₀ hp).mp (lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn) hm)
    rw [dist_comm]
    change mismatch x (a n) (b n) < ε
    nlinarith only [hh, hε, d n, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
  have both (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (a m) (a n) < ε ∧ dist (b m) (b n) < ε := by
    obtain ⟨N,k⟩ := Metric.cauchySeq_iff.mp h.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have e := sq_lt_sq' (by
      exact lt_of_lt_of_le (neg_neg_of_pos hε) dist_nonneg) (k m hm n hn)
    rw [dist_shard (ha m) (ha n)] at e
    constructor <;> nlinarith only [e, hε]
  have ca : CauchySeq a := Metric.cauchySeq_iff.mpr fun ε hε =>
    (both ε hε).imp fun _ k m hm n hn => (k m hm n hn).1
  have cb : CauchySeq b := Metric.cauchySeq_iff.mpr fun ε hε =>
    (both ε hε).imp fun _ k m hm n hn => (k m hm n hn).2
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete ca
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete cb
  refine ⟨s,t,isClosed_centered.mem_of_tendsto hs (Eventually.of_forall ha),
    isClosed_centered.mem_of_tendsto ht (Eventually.of_forall hb),
    tendsto_nhds_unique ?_ h⟩
  exact (((X.continuous_act _).comp (X.continuous_ten ..)).tendsto (s,t)).comp
    (hs.prodMk_nhds ht)

lemma split_somewhere (ample : Ample S X) (p : S.ok A) (q : S.ok B)
    (c : Centered x) (h : Swap x) :
    ∃ (Z W : G) (a : X.pt (A ⊗ Z)) (b : X.pt (B ⊗ W)),
      S.ok Z ∧ S.ok W ∧ Centered a ∧ Centered b ∧ shard a b = x ⊗ₛ 0 := by
  choose Z W a b r s t ca cb cr k d using approx x p q c h
  obtain ⟨T,u,g⟩ := ample Z s
  obtain ⟨R,v,f⟩ := ample W t
  choose a' b' ca' cb' e using fun n => park_both _ _ x (ca n) (cb n) (g n) (f n)
  have l := closes x a' b' ca' cb' (fun n => by
    rw [e, mismatch, k, dist_ten_left]
    exact d n)
  obtain ⟨_,_,j⟩ := l
  exact ⟨_,_,_,_,u,v,j⟩


namespace Growth

variable {Y : Raw G} [Y.Geo]

omit [X.Geo] [Y.Geo] in
@[simp] lemma centered_map (g : Growth S X Y) (a : X.pt A) : Centered (g.map a) ↔ Centered a :=
  g.base.centered_map _

/-- Splitting from a fresh copy. -/
theorem split (g : Growth S X Y) (ample : Ample S X) (p : S.ok A) (q : S.ok B)
    {x : X.pt (A ⊗ B)} (c : Centered x) (h : Swap x) :
    ∃ (u : Y.pt A) (v : Y.pt B), Centered u ∧ Centered v ∧ g.map x = u ⊗ₛ v := by
  obtain ⟨Z,W,a,b,s,t,ca,cb,k⟩ := split_somewhere x ample p q c h
  obtain ⟨h₁,h₂⟩ := agree_of_shard a b x ca k
  obtain ⟨u,r⟩ := g.descends s h₁
  obtain ⟨v,e⟩ := g.descends t h₂
  refine ⟨u,v,?_,?_,?_⟩
  · rw [← cyl_centered u Z, r, centered_map]
    exact ca
  · rw [← cyl_centered v W, e, centered_map]
    exact cb
  · have z := congrArg g.map k.symm
    rw [map_ten, map_zero, shard, map_act, map_ten, ← r, ← e] at z
    apply (ten_right_inj _ _ (0 : Y.pt (Z ⊗ W))).mp
    simpa using z

end Growth
end Stab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
