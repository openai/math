module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Step
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mass

/-!
# Slices and length saturation
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

/-- Limit spectator coordinates and total. -/
structure Slice (e : Edge I) where
  a : ℝ
  b : ℝ
  lo : I → ℝ
  hi : I → ℝ

namespace Slice

variable {e : Edge I}

def spectators (e : Edge I) : Finset I := Finset.univ.filter e.Away

def side (S : Slice e) : Zone I :=
  (spectators e).inf fun k => slab (ax k) (S.lo k) (S.hi k)

def base (S : Slice e) : Zone I :=
  slab total S.a S.b ⊓ S.side

def piece (S : Slice e) (t w : ℝ) : Zone I :=
  S.base ⊓ slab (ax e.i) t (t+w)

@[simp] lemma mem_side {S : Slice e} {x} :
    x ∈ S.side ↔ ∀ k, e.Away k → x k ∈ Set.Ico (S.lo k) (S.hi k) := by
  simp [side, spectators]

@[simp] lemma mem_base {S : Slice e} {x} :
    x ∈ S.base ↔ total x ∈ Set.Ico S.a S.b ∧ x ∈ S.side := by simp [base]

@[simp] lemma mem_piece {S : Slice e} {x} {t w : ℝ} :
    x ∈ S.piece t w ↔ x ∈ S.base ∧ x e.i ∈ Set.Ico t (t+w) := by simp [piece]

lemma piece_mono (S : Slice e) (t : ℝ) {v w : ℝ} (h : v ≤ w) :
    S.piece t v ≤ S.piece t w := by
  rw [Zone.le_def]
  intro x hx
  rw [mem_piece] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.trans_le (by gcongr)⟩

lemma over (e : Edge I) {z : Zone I} (hz : z.Bdd) : ∃ S : Slice e, z ≤ S.base := by
  choose lo hi h using hz
  refine ⟨⟨∑ i, lo i, (∑ i, hi i)+1, lo, hi⟩, fun x hx =>
    mem_base.mpr ⟨?_, mem_side.mpr (fun k _ => h k x hx)⟩⟩
  rw [total_apply]
  exact ⟨Finset.sum_le_sum (fun i _ => (h i x hx).1),
    lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => (h i x hx).2.le))
      (lt_add_of_pos_right _ zero_lt_one)⟩

private def low (S : Slice e) (t : ℝ) (k : I) : ℝ :=
  if k = e.j then S.a else if k = e.i then t else S.lo k

private def high' (S : Slice e) (t : ℝ) (k : I) : ℝ :=
  if k = e.j then S.b else if k = e.i then t else S.hi k

private lemma as_window (S : Slice e) (t w : ℝ) :
    S.piece t w = window e.j (low S t) (high' S (t+w)) := by
  apply SetLike.ext
  intro x
  simp only [mem_piece, mem_base, mem_side, mem_window, low, high', ↓reduceIte]
  constructor
  · rintro ⟨⟨ha, hs⟩, hi⟩
    refine ⟨ha, fun k hj => ?_⟩
    by_cases h : k = e.i
    · simpa [h, e.ne]
    · simpa only [_root_.ite_eq_right hj, _root_.ite_eq_right h] using hs k ⟨h, hj⟩
  · rintro ⟨ha, hk⟩
    refine ⟨⟨ha, fun k h => ?_⟩, by simpa [e.ne] using hk e.i e.ne⟩
    simpa only [_root_.ite_eq_right h.2, _root_.ite_eq_right h.1] using hk k h.2

lemma bdd_piece (S : Slice e) (t w : ℝ) : (S.piece t w).Bdd := by
  rw [as_window]
  apply bdd_window

private def sidesFactor (S : Slice e) : ℝ :=
  ∏ i ∈ Finset.univ.erase e.i, max (high' S 0 i - low S 0 i) 0

private lemma product (S : Slice e) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ∏ i, max (high' S (t+w) i - low S t i) 0 = sidesFactor S * w := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e.i)]
  congr 1
  · unfold sidesFactor
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [low, high', (Finset.mem_erase.mp hi).1]
  · simp [low, high', e.ne, hw]

private def factor (S : Slice e) (D : Geometry I X) : ℝ :=
  D.density * sidesFactor S

private lemma rank (S : Slice e) (D : Geometry I X) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    RankEq (D.cut (S.piece t w)).act (S.factor D * w) := by
  rw [as_window, factor, mul_assoc, ← product S t hw]
  exact D.rank_window ..

private lemma clipped (D : Geometry I X) {s t : Zone I}
    (hs : s.Bdd) (ht : t.Bdd) (M : LM I (End X)) :
    ∃ d, RankEq (D.cut s * M * D.cut t).act d := by
  have e : (D.cut s * M * D.cut t).act =
      (D.cut s).act ∘ₗ M.act ∘ₗ (D.cut t).act :=
    LinearMap.ext fun _ => by simp
  rw [e]
  exact (D.rank_cut hs).sandwich_comp (D.rank_cut ht) M.act

open scoped Topology

/--
Mapping to a piece of width w. A first map injects even modulo a second,
on every thinner piece. Then (taking just the indicated input and output
blocks) the first map hits the target and the second vanishes.
-/
lemma fill (S : Slice e) (D : Geometry I X) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (A B : LM I (End X)) {z : Zone I} (hz : z.Bdd)
    (inj : ∀ v : ℝ, 0 < v → v < w → ∀ x y,
      (∀ᶠ t' in D.supp x, t' ∈ S.piece t v) →
      (∀ᶠ t' in D.supp y, t' ∈ z) →
      (D.cut (S.piece t w)).act (A.act x) = (D.cut (S.piece t w)).act (B.act y) →
      x = 0) :
    (∀ x, ∃ y, (∀ᶠ t' in D.supp y, t' ∈ S.piece t w) ∧
      (D.cut (S.piece t w)).act (A.act y) = (D.cut (S.piece t w)).act x) ∧
    ∀ y, (∀ᶠ t' in D.supp y, t' ∈ z) →
      (D.cut (S.piece t w)).act (B.act y) = 0 := by
  let P := D.cut (S.piece t w)
  let H := P * B * D.cut z
  let F := P * A * P
  have sb := S.bdd_piece t w
  obtain ⟨a, ha⟩ : ∃ a, RankEq F.act a := clipped D sb sb _
  obtain ⟨b, hb⟩ : ∃ b, RankEq H.act b := clipped D sb hz _
  let Q := (LinearMap.range H.act).mkQ
  have hp : RankEq P.act (S.factor D*w) := rank S D t hw.le
  have hr : LinearMap.range H.act ≤ LinearMap.range P.act := by
    rintro _ ⟨y, rfl⟩
    unfold H
    rw [LM.act_mul, LM.act_mul]
    exact ⟨_, rfl⟩
  have fr : LinearMap.range F.act ≤ LinearMap.range P.act := by
    rintro _ ⟨x, rfl⟩
    unfold F
    rw [LM.act_mul, LM.act_mul]
    exact ⟨_, rfl⟩
  have hq : RankEq (Q ∘ₗ P.act) (S.factor D*w - b) := hb.quot_range hp hr
  have bound : S.factor D*w ≤ min a (S.factor D*w-b) := by
    apply le_of_tendsto (tendsto_const_nhds.mul
      (tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio w))))
    filter_upwards [Ioo_mem_nhdsLT hw] with v hv
    let R := D.cut (S.piece t v)
    let G := F.act ∘ₗ R.act
    have ker : LinearMap.ker R.act = LinearMap.ker (Q ∘ₗ G) := by
      ext x
      change R.act x = 0 ↔ Q (F.act (R.act x)) = 0
      refine ⟨fun e => by rw [e, map_zero, map_zero], ?_⟩
      intro k
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp k
      have rx : P.act (R.act x) = R.act x := by
        rw [← LM.act_mul, D.mul_cut_of_le (S.piece_mono t hv.2.le)]
      unfold H F at hy
      rw [LM.act_mul, LM.act_mul, LM.act_mul, LM.act_mul, rx] at hy
      exact inj v hv.1 hv.2 _ _ (D.supp_cut ..) (D.supp_cut ..) hy.symm
    have kerg : LinearMap.ker R.act = LinearMap.ker G := by
      unfold G
      exact le_antisymm (LinearMap.ker_le_ker_comp ..)
        ((LinearMap.ker_le_ker_comp ..).trans ker.ge)
    have rr : RankEq R.act (S.factor D*v) := rank S D t hv.1.le
    refine le_min ((rr.of_ker_eq kerg).le_of_range_le ha (LinearMap.range_comp_le_range ..))
      ((rr.of_ker_eq ker).le_of_range_le hq ?_)
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ : G x ∈ LinearMap.range P.act := fr ⟨_, rfl⟩
    refine ⟨y, ?_⟩
    rw [LinearMap.comp_apply, hy]; rfl
  obtain ⟨hba, hbb⟩ := le_min_iff.mp bound
  constructor
  · intro x
    have : P.act x ∈ LinearMap.range F.act :=
      (ha.range_eq hp fr hba).ge ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := this
    unfold F at hy
    rw [LM.act_mul, LM.act_mul] at hy
    exact ⟨_, D.supp_cut .., hy⟩
  · intro y hy
    have z := hb.eq_zero.mp (by linarith only [hbb, hb.nonneg])
    have h : H.act y = 0 := by rw [z]; rfl
    unfold H at h
    rwa [LM.act_mul, LM.act_mul, D.zone.mp hy] at h

/-! ## Saturating a restriction kernel -/

variable {N : Net I X} {S : Slice e} {x y : Series I X} {A B : LM I (End X)} {t w : ℝ}

def Has (S : Slice e) (N : Net I X) (x : Series I X) : Prop :=
  ∀ᶠ v in N.supp x, v ∈ S.base

def Respects (N : Net I X) (e : Edge I) (A : LM I (End X)) : Prop :=
  ∀ ⦃S : Slice e⦄ ⦃x⦄, S.Has N x → S.Has N (A.act x)

lemma respects_of_level (ht : N.Level A total) (hs : ∀ k, e.Away k → N.Level A (ax k)) :
    Respects N e A := by
  intro S x hx
  simp only [Has, mem_base, mem_side, eventually_and, eventually_all] at hx ⊢
  exact ⟨ht.slab hx.1, fun k h => (hs k h).slab (hx.2 k h)⟩

lemma respects_wr (hG : N.Graded) (r a) : Respects N e (N.wr e r a) :=
  respects_of_level (hG e r a) (fun _ h => N.spec h _ _)

/-- The projection used to test the restriction kernel. -/
def observe (S : Slice e) (N : Net I X) (t w : ℝ) : LM I (End X) :=
  N.cut (S.piece t w) * N.wr e (t+w) 0

lemma detect (hG : N.Graded) (hw : 0 < w)
    (hx : S.Has N x) (hy : S.Has N y)
    (h : N.Same e t x y)
    (k : (S.observe N t w).act x = (S.observe N t w).act y) :
    N.Same e (t+w) x y := by
  rw [Net.same_iff_sub, Net.Same, map_zero]
  let z := (N.wr e (t+w) 0).act (x-y)
  have hz : N.Same e t z 0 :=
    ((N.same_wr ..).down (by linarith)).trans (Net.same_iff_sub.mp h)
  apply hz.eq_zero (a := 0)
  have hs : S.Has N z := respects_wr hG _ _ (N.ev_sub hx hy)
  have hr : N.Ribbon (ax e.i) 0 (t+w) z := N.ribbon_wr ..
  have hp : (N.cut (S.piece t w)).act z = 0 := by
    unfold z
    rw [← LM.act_mul, ← observe, map_sub, k, sub_self]
  filter_upwards [hs, hr, N.outside.mpr hp] with v hv hr' hp'
  rw [ax_apply] at hr'
  exact ⟨hr'.1, lt_of_not_ge fun le =>
    hp' (mem_piece.mpr ⟨hv, by simpa using le, by simpa using hr'.2⟩)⟩

structure Fills (N : Net I X) (e : Edge I) (t w : ℝ) (A B : LM I (End X)) : Prop where
  van : N.wr e (t+w) 0 * B = 0
  onto : ∀ (S : Slice e) ⦃x⦄, S.Has N x → N.Same e t x 0 →
    ∃ y, (∀ᶠ v in N.supp y, v ∈ S.piece t w) ∧ N.Same e (t+w) (A.act y) x

lemma Fills.onto_bdd (h : Fills N e t w A B) (hx : N.Bdd x) (h0 : N.Same e t x 0) :
    ∃ y, N.Bdd y ∧ N.Same e (t+w) (A.act y) x := by
  obtain ⟨z, hz, hx⟩ := hx
  obtain ⟨S, hs⟩ := over e hz
  obtain ⟨y, hy, k⟩ := h.onto S (hx.mono (fun _ hv => hs hv)) h0
  exact ⟨y, ⟨_, S.bdd_piece t w, hy⟩, k⟩

lemma saturate (hG : N.Graded) (hw : 0 < w)
    (ra : Respects N e A) (rb : Respects N e B)
    (ka : N.wr e t 0 * A = 0) (kb : N.wr e t 0 * B = 0)
    (inj : ∀ v : ℝ, 0 < v → v < w → ∀ x y, N.Ribbon (ax e.i) t v x →
      N.Same e (t+w) (A.act x) (B.act y) → x = 0) :
    Fills N e t w A B := by
  let W := N.wr e (t+w) 0
  have both (S : Slice e) (z : Zone I) (hz : z.Bdd) (hs : z ≤ S.base) :=
    S.fill N.toGeometry t hw (W*A) (W*B) hz (by
      intro v hv vw x y hx hy h
      have cx : S.Has N x := hx.mono (fun _ k => (mem_piece.mp k).1)
      have cy : S.Has N y := hy.mono (fun _ k => hs k)
      apply inj v hv vw x y (hx.mono (fun _ k => (mem_piece.mp k).2))
      apply detect hG hw (ra cx) (rb cy)
      · rw [Net.Same, ← LM.act_mul, ← LM.act_mul, ka, kb, LM.act_zero, LM.act_zero]
      · simpa only [observe, LM.act_mul] using h)
  constructor
  · apply N.ext_on_bounded
    rintro x ⟨z, hz, hx⟩
    obtain ⟨S, hs⟩ := over e hz
    have cx : S.Has N x := hx.mono (fun _ k => hs k)
    suffices N.Same e (t+w) (B.act x) 0 by simpa [Net.Same, LM.act_mul]
    apply detect hG hw (rb cx) N.ev_zero
    · rw [Net.Same, ← LM.act_mul, kb, LM.act_zero, map_zero]
    · simpa only [observe, LM.act_mul, map_zero] using (both S z hz hs).2 x hx
  · intro S x hx h
    obtain ⟨y, hy, k⟩ := (both S ⊥ Zone.bdd_bot bot_le).1 (W.act x)
    refine ⟨y, hy, ?_⟩
    have cy : S.Has N y := hy.mono (fun _ l => (mem_piece.mp l).1)
    apply detect hG hw (ra cy) hx
    · refine Net.Same.trans ?_ h.symm
      rw [Net.Same, ← LM.act_mul, ka, LM.act_zero, map_zero]
    · simpa only [observe, LM.act_mul] using k

end Slice
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
