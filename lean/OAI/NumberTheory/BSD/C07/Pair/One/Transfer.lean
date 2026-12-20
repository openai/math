module

public import OAI.NumberTheory.BSD.C07.Pair.One.Triangle
public import OAI.NumberTheory.HeckeWeil.AR.GapSum
import OAI.NumberTheory.BSD.C07.Pair.Stable
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Transfer of directness: local estimate

Three panels V (vertical), X,Y (horizontal), widths A,W,C. W is
chosen close to A. A thin diagonal D of V,X provides an approximate
matching of rectangles in X,Y to rectangles in V,Y, after passing
modulo sums of anchor packets (of V resp. X). This lets us transfer
directness from X,Y to V,Y in the limit as thinness h → 0.

In this file we give the quantitative estimate in an abstract setting
(`Stripe`, axiomatizing the geometry of D), for rectangles on good
labels. We'll apply this estimate separately on many tiny age intervals,
and allow losing finitely many labels at first; eventually the same
estimate will be available for arbitrary label choices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.PairOne

open HeckeWeil.AR Set Filter

universe u

variable {G : Type*} {L : Type u} [RankLat L]

/-- Fresh labels. -/
theorem fresh [Infinite G] {s : Set G} (h : s ∈ cofinite) (n : ℕ) :
    ∃ t : Finset G, (∀ i ∈ t, i ∈ s) ∧ t.card = n := by
  have hi := (mem_cofinite.mp h).infinite_compl
  rw [compl_compl] at hi
  obtain ⟨t,ht,rfl⟩ := hi.exists_subset_card_eq n
  exact ⟨t, fun _ hi => ht hi, rfl⟩

section Bridge

/-!
Pure lattice lemmas for transfer. Inside a stripe D, two moduli B,C
approximately agree with a common core K. Given families x,y and
witnesses in both roughly exhausting x modulo B (using disjointness
from K), we can compare their spans mod B and mod C respectively.
-/

structure Core (D B K : L) (δ : ℝ) : Prop where
  le : K ≤ D ⊓ B
  len_le : len (D ⊓ B) ≤ len K + δ

variable {D B C K : L} {δ : ℝ}

theorem Core.gap_le (h : Core D B K δ) {w : L} (hw : w ≤ D) :
    gap w K ≤ gap w B + δ := by
  apply (gap_triangle w (D ⊓ B) K).trans
  rw [gap_of_ge h.le, gap_eq, ← inf_assoc, inf_of_le_left hw]
  exact add_le_add le_rfl (by cash only [h.len_le])

theorem bridge {η : ℝ} {s : Finset G} {x y : G → L}
    (hb : Core D B K δ) (hc : Core D C K δ)
    (hw : ∀ i ∈ s, ∃ w, w ≤ D ∧ w ≤ x i ∧ w ≤ y i ∧ Disjoint w K ∧
      gap (x i) B ≤ len w + η) :
    gap (s.sup x) B ≤ gap (s.sup y) C + (δ + s.card * (η + δ)) := by
  let z := D ⊓ s.sup y
  have hz : gap z B ≤ gap (s.sup y) C + δ :=
    calc gap z B ≤ gap z K := gap_anti_right _ (hb.le.trans inf_le_right)
      _ ≤ gap z C + δ := hc.gap_le inf_le_left
      _ ≤ _ := add_le_add (gap_mono_left inf_le_right _) le_rfl
  have hx : gap (s.sup x) (z ⊔ B) ≤ s.card * (η + δ) := by
    apply (gap_sup_sum ..).trans
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨w,hd,hx,hy,hdj,hw⟩ := hw i hi
    have hwz : w ≤ z := le_inf hd (hy.trans (Finset.le_sup hi))
    apply (gap_anti_right _ (sup_le_sup_right hwz B)).trans
    rw [gap_eq_sup, ← sup_assoc, sup_of_le_left hx]
    have h₁ := hb.gap_le hd
    rw [gap_eq, hdj.eq_bot, len_bot, gap_eq_sup] at h₁
    rw [gap_eq_sup] at hw
    cash only [hw,h₁]
  apply (gap_triangle _ (z ⊔ B) _).trans
  rw [gap_sup]
  cash only [hx,hz]

end Bridge

section Anchor

def chain (P : Panel L G) (s : Finset G) (d : ℝ) : L :=
  s.sup fun i => P.pkt i d

/-- Expenditure leaving residual width `h`. -/
structure Anchors (P : Panel L G) (s : Finset G) (d h : ℝ) : Prop where
  pos : 0 < h
  sum : (∑ _i ∈ s, max d 0) = P.width - h

namespace Anchors

variable {P : Panel L G} {s : Finset G} {d h : ℝ} (a : Anchors P s d h)
include a

theorem sum_le : (∑ _i ∈ s, max d 0) ≤ P.width :=
  a.sum.le.trans (sub_le_self _ a.pos.le)

theorem direct {x : G → L} (hx : ∀ i ∈ s, x i ≤ P.pkt i d) :
    len (s.sup x) = ∑ i ∈ s, len (x i) :=
  P.len_sup_of_le a.sum_le hx

theorem direct_disj {x y : G → L}
    (hx : ∀ i ∈ s, x i ≤ P.pkt i d)
    (hy : ∀ i ∈ s, y i ≤ P.pkt i d)
    (hd : ∀ i ∈ s, Disjoint (x i) (y i)) :
    Disjoint (s.sup x) (s.sup y) := by
  rw [disjoint_iff, ← len_eq_zero, ← add_left_inj (len (s.sup x ⊔ s.sup y)), len_val,
    zero_add, ← Finset.sup_sup,
    a.direct (x := x ⊔ y) (fun i hi => sup_le (hx i hi) (hy i hi)),
    a.direct hx, a.direct hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← len_val, (hd i hi).eq_bot, len_bot, zero_add]
  rfl

variable [Infinite G]

theorem chain_gap {z : L} (hz : P.Stable z) :
    gap z (chain P s d) = len z * (h / P.width) := by
  rw [gap_eq, chain, hz.len_inf_span, min_eq_right ((div_le_one P.pos).mpr a.sum_le), a.sum]
  cash only [P.pos]

theorem disj {x : G → L} (hx : ∀ i ∈ s, x i ≤ P.pkt i d) {z : L}
    (hz : P.Stable z) (hd : ∀ i ∈ s, Disjoint z (x i)) :
    Disjoint z (s.sup x) := by
  rw [disjoint_iff]
  have le : s.sup x ≤ chain P s d := Finset.sup_mono_fun hx
  rw [← inf_of_le_right le, ← inf_assoc, chain, hz.inf_span]
  exact (a.direct_disj (fun _ _ => inf_le_right) hx
    (fun i hi => (hd i hi).mono_left inf_le_left)).eq_bot

/-- The stripe surjects onto the residual width. -/
theorem spans {Q : Panel L G} (hc : Q.Comm P) {D : L}
    (hD : ∀ i, Q.pkt i (h ^ 2) ⊓ P.pkt i h ≤ D) :
    D ⊔ chain P s d = ⊤ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Q.width / h ^ 2)
  obtain ⟨t,ht,rfl⟩ := fresh (s := (s : Set G)ᶜ)
    (mem_cofinite.mpr (by rw [compl_compl]; exact s.finite_toSet)) n
  have hw : Q.width ≤ (∑ _i ∈ t, max (h ^ 2) 0) := by
    rw [max_eq_left (sq_nonneg _), Finset.sum_const, nsmul_eq_mul]
    exact ((div_lt_iff₀ (pow_pos a.pos _)).mp hn).le
  rw [← top_le_iff, ← Q.span hw]
  refine Finset.sup_le fun i hi => ?_
  have hv : P.pkt i h ⊔ chain P s d = ⊤ := by
    have hh := P.isCompl_span (s := s) (fun _ => d) (g := i) (ht i hi)
    rw [a.sum, sub_sub_cancel] at hh
    exact hh.symm.sup_eq_top
  have hs : Q.Stable (chain P s d) := Panel.Stable.finset_sup fun j _ => hc j d
  rw [← inf_top_eq (Q.pkt i _), ← hv, (hc i h).pkt_inf_sup hs]
  exact sup_le_sup (hD i) inf_le_right

theorem len_inf {Q : Panel L G} (hc : Q.Comm P) {D : L}
    (hD : ∀ i, Q.pkt i (h ^ 2) ⊓ P.pkt i h ≤ D) :
    len (D ⊓ chain P s d) = len D - total L * (h / P.width) := by
  rw [← len_top, ← a.chain_gap P.stable_top, ← a.spans hc hD, gap_sup, gap_eq, sub_sub_cancel]

end Anchors

theorem anchors_of_card (P : Panel L G) {s : Finset G} {J : ℕ} (hs : s.card = J)
    (hJ : 1 ≤ (J : ℝ)) {h : ℝ} (hh : 0 < h) (hw : h ≤ P.width) :
    Anchors P s ((P.width - h) / J) h := by
  have hj : 0 < (J : ℝ) := zero_lt_one.trans_le hJ
  refine ⟨hh, ?_⟩
  rw [max_eq_left (div_nonneg (sub_nonneg.mpr hw) hj.le),
    Finset.sum_const, nsmul_eq_mul, hs, mul_div_cancel₀ _ hj.ne']

end Anchor

/-- Stripe hypotheses. Length measured with unit `U`; stripe
thickness `h`. -/
structure Stripe (V X Y : Panel L G) (h U : ℝ) (D : L) (good : ℝ → Set G) : Prop where
  pos : 0 < h
  small : h ≤ V.width
  cmp : V.width ≤ X.width
  vx : V.Comm X
  vy : V.Comm Y
  xy : X.Comm Y
  stable : Y.Stable D
  nonneg : 0 ≤ U
  scale : total L = U * (V.width * X.width)
  cover_v (i) : X.pkt i (h ^ 2) ⊓ V.pkt i h ≤ D
  cover_x (i) : V.pkt i (h ^ 2) ⊓ X.pkt i h ≤ D
  large {b : ℝ} : b < V.width → good b ∈ cofinite
  upper : len D ≤ U * (2 * V.width * h + (4 * V.width + 3) * h ^ 2)
  lower {b : ℝ} {i : G} (hb : b < V.width) (hi : i ∈ good b) :
    U * (h * b - 3 * h ^ 2) ≤ len (D ⊓ (V.pkt i b ⊓ X.pkt i b))

/-- Cost of the bridge. -/
def toll (A : ℝ) (J : ℕ) : ℝ := 4 * A + 4 + 3 * J

def fee (A : ℝ) (J n : ℕ) : ℝ := toll A J + n * (3 + toll A J)

def cuts (V Y : Panel L G) (b c : G → ℝ) (i : G) : L :=
  V.pkt i (b i) ⊓ Y.pkt i (c i)

theorem len_cuts [Infinite G] {V Y : Panel L G} (hm : V.Comm Y)
    {b c : G → ℝ} {i : G} (hb : b i ∈ Icc 0 V.width) (hc : c i ∈ Icc 0 Y.width) :
    len (cuts V Y b c i) = total L * (b i / V.width) * (c i / Y.width) :=
  Coupling.len_rect_of_mem ⟨V,Y⟩ hm i hb hc

namespace Stripe

variable [Infinite G] {V X Y : Panel L G} {h U : ℝ} {D : L} {good : ℝ → Set G}
  (H : Stripe V X Y h U D good) {J : ℕ}
include H

/-- Choose J fresh anchor labels. The sum of V-anchor
packets, and similarly X, spans with D because the anchors
leave residual width h. Thus D has small intersection with
either anchor sum (by length estimate).

Our core K in both intersections almost exhausts that length
by the tangent estimate at each anchor label. This uses directness
along V. Yet K is disjoint from a large class of X packets: use
the same V-decomposition, reducing to each anchor separately. -/
private theorem cores (s : Finset G) (hJ : 1 ≤ (J : ℝ)) :
    ∃ t d d' K, Anchors V t d h ∧ Anchors X t d' h ∧
      Core D (chain V t d) K (U * h ^ 2 * toll V.width J) ∧
      Core D (chain X t d') K (U * h ^ 2 * toll V.width J) ∧
      ∀ i ∈ s, ∀ b ≤ V.width - V.width / J, Disjoint (X.pkt i b) K := by
  let d := (V.width - h) / J
  let d' := (X.width - h) / J
  have hd : d < V.width := by cash only [H.pos,V.pos,hJ]
  have hdd : d ≤ d' := by cash only [H.cmp,hJ]
  obtain ⟨t,ht,htc⟩ := fresh (inter_mem (H.large hd)
    (show (s : Set G)ᶜ ∈ cofinite from
      mem_cofinite.mpr (by rw [compl_compl]; exact s.finite_toSet))) J
  have av : Anchors V t d h := anchors_of_card V htc hJ H.pos H.small
  have ax : Anchors X t d' h := anchors_of_card X htc hJ H.pos (H.small.trans H.cmp)
  let r j := D ⊓ (V.pkt j d ⊓ X.pkt j d)
  let K := t.sup r
  have rv : ∀ j ∈ t, r j ≤ V.pkt j d := fun _ _ => inf_le_right.trans inf_le_left
  have rx (j : G) : r j ≤ X.pkt j d := inf_le_right.trans inf_le_right
  have kd : K ≤ D := Finset.sup_le fun _ _ => inf_le_left
  have kl : U * (h * V.width - (1 + 3 * J) * h ^ 2) ≤ len K := by
    rw [av.direct rv]
    apply le_trans _ (Finset.sum_le_sum fun j hj => H.lower hd (ht j hj).1)
    rw [Finset.sum_const, nsmul_eq_mul, htc, mul_left_comm _ U, mul_sub (J : ℝ),
      mul_left_comm _ h d,
      mul_div_cancel₀ _ (zero_lt_one.trans_le hJ).ne']
    exact le_of_eq (by ring)
  have dk : len D - U * (h * V.width) ≤ len K + U * h ^ 2 * toll V.width J := by
    unfold toll; cash only [kl,H.upper]
  refine ⟨t,d,d',K,av,ax, ⟨le_inf kd (Finset.sup_mono_fun rv), ?_⟩,
    ⟨le_inf kd (Finset.sup_mono_fun fun j _ => (rx j).trans (X.mono j hdd)), ?_⟩, ?_⟩
  · rw [av.len_inf H.vx.symm H.cover_v, H.scale]
    apply le_trans _ dk
    rw [sub_le_sub_iff_left, mul_assoc]
    rw [show V.width * X.width * (h / V.width) = h * X.width by cash only [V.pos]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H.cmp H.pos.le) H.nonneg
  · rw [ax.len_inf H.vx H.cover_x, H.scale, mul_assoc,
      show V.width * X.width * (h / X.width) = h * V.width by cash only [X.pos]]
    exact dk
  · intro i hi b hb
    apply av.disj rv (H.vx _ _)
    intro j hj
    have hij : i ≠ j := fun he => (ht j hj).2 (he ▸ hi)
    apply (X.isCompl_pkt hij b).disjoint.mono_right
    exact (rx j).trans (X.mono j (by cash only [hb,hJ,H.pos,H.cmp]))

variable {b c : G → ℝ}

/-- Tangent length at a test label, after meeting with test Y-packet.
This gives our witness in both test rectangles. -/
private theorem witness {i : G} (hb : b i ∈ Ico 0 V.width) (hc : c i ∈ Icc 0 Y.width)
    (hi : i ∈ good (b i)) :
    ∃ w, w ≤ D ∧ w ≤ cuts X Y b c i ∧ w ≤ cuts V Y b c i ∧
      len (cuts X Y b c i) * (h / V.width) ≤ len w + U * h ^ 2 * 3 := by
  let r := D ⊓ (V.pkt i (b i) ⊓ X.pkt i (b i))
  have hs : Y.Stable r := H.stable.inf ((H.vy.symm _ _).inf (H.xy.symm _ _))
  refine ⟨r ⊓ Y.pkt i (c i), inf_le_left.trans inf_le_left,
    inf_le_inf (inf_le_right.trans inf_le_right) le_rfl,
    inf_le_inf (inf_le_right.trans inf_le_left) le_rfl, ?_⟩
  rw [len_cuts H.xy ⟨hb.1, hb.2.le.trans H.cmp⟩ hc, H.scale,
    mul_right_comm _ _ (h / V.width), hs.len_inf_pkt,
    max_eq_left hc.1, min_eq_right ((div_le_one Y.pos).mpr hc.2)]
  have hr : U * (V.width * X.width) * (b i / X.width) * (h / V.width) ≤
      len r + U * h ^ 2 * 3 := by
    rw [mul_assoc _ (b i / X.width), mul_assoc U,
      show V.width * X.width * (b i / X.width * (h / V.width)) = h * b i by
        field_simp [V.pos.ne', X.pos.ne']]
    cash only [H.lower hb.2 hi]
  apply (mul_le_mul_of_nonneg_right hr (div_nonneg hc.1 Y.pos.le)).trans
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg H.nonneg (sq_nonneg _)) (by norm_num))
    ((div_le_one Y.pos).mpr hc.2))

/-- Directness estimate in V,Y from directness in X,Y. -/
theorem estimate {s : Finset G} (hJ : 1 ≤ (J : ℝ))
    (hb : ∀ i ∈ s, b i ∈ Icc 0 (V.width - V.width / J))
    (hc : ∀ i ∈ s, c i ∈ Icc 0 Y.width)
    (hg : ∀ i ∈ s, i ∈ good (b i))
    (hd : redundancy s (cuts X Y b c) = 0) :
    redundancy s (cuts V Y b c) ≤ total L * (h / V.width * fee V.width J s.card) := by
  let x := cuts X Y b c
  let y := cuts V Y b c
  have xs (i : G) : V.Stable (x i) := (H.vx _ _).inf (H.vy _ _)
  have ys (i : G) : X.Stable (y i) := (H.vx.symm _ _).inf (H.xy _ _)
  have hb' (i) (hi : i ∈ s) : b i < V.width := (hb i hi).2.trans_lt (by cash only [V.pos,hJ])
  have scale : len (s.sup x) * (h / V.width) = (∑ i ∈ s, len (y i)) * (h / X.width) := by
    have lenx : len (s.sup x) = ∑ i ∈ s, len (x i) := (sub_eq_zero.mp hd).symm
    rw [lenx, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [len_cuts H.xy ⟨(hb i hi).1, (hb' i hi).le.trans H.cmp⟩ (hc i hi),
      len_cuts H.vy ⟨(hb i hi).1, (hb' i hi).le⟩ (hc i hi)]
    ring
  obtain ⟨t,d,d',K,av,ax,cv,cx,disj⟩ := H.cores s hJ
  apply le_of_mul_le_mul_right _ (div_pos H.pos X.pos)
  have cost (r : ℝ) : total L * (h / V.width * r) * (h / X.width) = U * h ^ 2 * r := by
    rw [H.scale]
    field_simp [V.pos.ne', X.pos.ne']
  change redundancy s y * _ ≤ _
  rw [cost, fee, mul_add, mul_left_comm _ (s.card : ℝ), mul_add _ 3,
    redundancy, sub_mul, ← scale,
    ← av.chain_gap (Panel.Stable.finset_sup fun i _ => xs i),
    ← ax.chain_gap (Panel.Stable.finset_sup fun i _ => ys i),
    sub_le_iff_le_add']
  apply bridge cv cx
  intro i hi
  obtain ⟨w,hw,hx,hy,hl⟩ := H.witness ⟨(hb i hi).1,hb' i hi⟩ (hc i hi) (hg i hi)
  rw [av.chain_gap (xs i)]
  exact ⟨w,hw,hx,hy,(disj i hi _ (hb i hi).2).mono_left (hx.trans inf_le_left),hl⟩

end Stripe

/-- A test list that will be direct in X,Y.
`J` here is a parameter controlling how close to full V-width
we are allowed to test. -/
structure Admissible (A C : ℝ) (J : ℕ) (s : Finset G) (b c : G → ℝ) : Prop where
  one_le : 1 ≤ (J : ℝ)
  fst : ∀ i ∈ s, b i ∈ Icc 0 (A - A / J)
  snd : ∀ i ∈ s, c i ∈ Icc 0 C
  direct {L : Type u} [RankLat L] (p : Coupling L G)
    (hv : A ≤ p.v.width) (hh : C = p.h.width)
    (h : p.v.Comm p.h) (hd : p.DirectAt ⊥ ⊤) :
    redundancy s (cuts p.v p.h b c) = 0

structure Frequent (F : Filter G) (good : ℝ → Set G) : Prop where
  large (b : ℝ) : good b ∈ F
  zero (i : G) : i ∈ good 0

/-- Approximate directness: on good labels, redundancy
of test rectangles at most the indicated function of
h (small), J and number of rectangles. -/
def TestBound (p : Coupling L G) (F : Filter G) (h : ℝ) : Prop :=
  ∃ good, Frequent F good ∧
    ∀ {J : ℕ} {s : Finset G} {b c : G → ℝ},
      Admissible.{u} p.v.width p.h.width J s b c →
      (∀ i ∈ s, i ∈ good (b i)) →
      redundancy s (cuts p.v p.h b c) ≤
        total L * (h / p.v.width * fee p.v.width J s.card)

variable [Infinite G] {p : Coupling L G} {F : Filter G} {h : ℝ}

theorem TestBound.of_append {L' : Type u} [RankLat L'] {q : Coupling L' G} {w : ℝ} {f : L → L'}
    (t : p.Appends q w f) (hw : 0 < w) (hq : TestBound q F h) :
    TestBound p F h := by
  obtain ⟨good,hg,hq⟩ := hq
  refine ⟨good,hg, ?_⟩
  rw [t.vwidth, t.hwidth]
  intro J s b c ha hb
  apply le_of_mul_le_mul_left _ hw
  rw [← mul_assoc, ← t.total_appends]
  have cuts_eq : cuts q.v q.h b c = fun i => f (cuts p.v p.h b c i) :=
    funext (fun i => (t.rect i _ _).symm)
  apply le_trans _ (hq ha hb)
  rw [cuts_eq, redundancy, redundancy, ← t.map_finset_sup]
  simp_rw [t.len_map]
  rw [mul_sub, Finset.mul_sum]

variable {ν : ℝ} {a : Age L} {S : DiagSystem.{u} G ν}

/-- Construct a stripe. -/
private theorem make_stripe
    (hc : S.Control ν F) (hf : cofinite ≤ F) (hp : S.valid p a)
    (Y : Panel L G) (hv : p.v.Comm Y) (hx : p.h.Comm Y) (ha : ∀ t, Y.Stable (a.boxlet t))
    (hh : 0 < h) (hh' : 2 * h ≤ min p.v.width 1) (ht : ν * a.height ≤ h ^ 2)
    (hw : p.v.width ≤ p.h.width) (hw' : p.h.width ≤ p.v.width + h) :
    ∃ U D good, Frequent F good ∧ Stripe p.v p.h Y h U D good := by
  let e := h + 2 * h ^ 2
  have he : 0 ≤ e := by positivity
  have he' : e ≤ 2 * h := by cash only [hh,hh']
  have heb : e ≤ min p.v.width p.h.width := by cash only [he',hh',hw]
  let D := p.diag a a.height ν e
  let U := p.density a * a.height
  have hU : 0 ≤ U := mul_nonneg (p.density_nonneg a) a.pos.le
  have scale : total L = U * (p.v.width * p.h.width) := by
    unfold U; rw [p.total_eq a, mul_assoc]
  let good b := {i : G | b < p.v.width → U * (h * b - 3 * h ^ 2) ≤ len (D ⊓ p.rect i b b)}
  have easy (b : ℝ) (hb : b ≤ e) (i : G) : i ∈ good b :=
    fun _ => (mul_nonpos_of_nonneg_of_nonpos hU
      (by cash only [hb,he',hh])).trans (len_nonneg _)
  have cap : a.height ∈ Icc 0 a.height := ⟨a.pos.le, le_rfl⟩
  obtain ⟨plo,phi⟩ := primitive_bounds (e := e) S.pos a.pos.le
  have large (b : ℝ) : good b ∈ F := by
    by_cases hb : b < p.v.width
    swap; · exact mem_of_superset univ_mem (fun _ _ hb' => (hb hb').elim)
    rcases le_total b e with hbe|heb
    · exact mem_of_superset univ_mem (fun _ _ => easy b hbe _)
    rcases hU.eq_or_lt with hU|hU
    · refine mem_of_superset univ_mem (fun i _ _ => ?_)
      rw [← hU, zero_mul]; exact len_nonneg _
    have lo : a.height * (h * b - 2 * h ^ 2) ≤ tangent ν b e a.height := by
      unfold tangent
      have lo' : a.height * h ≤ primitive ν e a.height :=
        le_trans (mul_le_mul_of_nonneg_left (by cash only [ht]) a.pos.le) plo
      calc
        _ ≤ (b - e) * (a.height * h) := by cash only [he',hh,a.pos]
        _ ≤ (b - e) * primitive ν e a.height :=
          mul_le_mul_of_nonneg_left lo' (sub_nonneg.mpr heb)
        _ ≤ _ := le_add_of_nonneg_left (area_nonneg S.pos a.pos.le)
    refine mem_of_superset (hc.tangent_bound hp cap hb (hb.le.trans hw) heb
      (mul_pos hU (pow_pos hh 2))) (fun i hi _ => ?_)
    apply le_trans _ (hi.trans (len_mono (inf_le_inf le_rfl (Coupling.tri_le_rect S.pos.le i))))
    cash only [mul_le_mul_of_nonneg_left lo (p.density_nonneg a)]
  have cover (i : G) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c = h + h ^ 2) :
      p.rect i b c ≤ D := by
    rw [← top_inf_eq (p.rect ..), ← a.boxlet_height]
    exact p.rect_le_diag a i a.pos.le le_rfl hb hc (by cash only [hbc,ht])
  refine ⟨U,D,good,⟨large,easy 0 he⟩, ?_⟩
  refine ⟨hh, by cash only [hh,hh'], hw, (S.fits hp).vh, hv, hx, ?_, hU, scale,
    fun i => (inf_comm ..).le.trans (cover i hh.le (sq_nonneg _) rfl),
    fun i => cover i (sq_nonneg _) hh.le (add_comm ..), fun _ => hf (large _), ?_,
    fun hb hi => hi hb⟩
  · unfold D Coupling.diag Coupling.tri
    repeat' refine Panel.Stable.iSup fun _ => ?_
    exact (ha _).inf ((hv.symm _ _).inf (hx.symm _ _))
  · apply ((S.upper hp).bound cap heb).trans
    rw [max_eq_left he] at phi
    apply (mul_le_mul_of_nonneg_left phi
      (mul_nonneg (p.density_nonneg _) (add_nonneg p.v.pos.le p.h.pos.le))).trans
    rw [mul_mul_mul_comm]
    apply mul_le_mul_of_nonneg_left _ hU
    apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl hw') he).trans
    cash only [hh']

/-- Transfer over a tiny interval. -/
theorem tiny
    (hc : S.Control ν F) (hf : cofinite ≤ F) (hp : S.valid p a)
    (hh : 0 < h) (hh' : 2 * h ≤ min p.v.width 1) (ht : ν * a.height ≤ h ^ 2) :
    TestBound p F h := by
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn (lt_add_of_pos_right p.v.width hh)
  obtain ⟨L',inst,q,a',Y,f,hq,t⟩ := S.trial hp w hw
  apply TestBound.of_append t.toAppends (p.v.pos.trans hw)
  have hA : p.v.width = q.v.width := t.vwidth
  rw [hA, ← t.width] at hw hw'
  rw [hA] at hh'
  rw [t.height] at ht
  obtain ⟨U,D,good,hg,H⟩ := make_stripe hc hf hq Y t.vy t.xy t.stable hh hh' ht hw.le hw'.le
  refine ⟨good,hg, ?_⟩
  intro J s b c ha hg
  apply H.estimate ha.one_le ha.fst ha.snd hg
  apply ha.direct ⟨q.h,Y⟩ hw.le rfl t.xy
  simpa only [a'.boxlet_zero, a'.boxlet_height] using t.direct 0 a'.height le_rfl a'.pos.le le_rfl

end OAI.NumberTheory.BSD.C07.PairOne
