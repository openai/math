module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Penny

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

open scoped Slices
variable {I : ℕ → Type}

local notation "t" => P.hbar I b
local notation "t'" => P.bar b

local notation "ω" => Bed.w (P.bed b)

namespace Raw

private lemma corner (hb : ∀ j, 0 < b j) (d : Paint K) (L : Finset ℕ)
    (rest : ∀ j ∉ L, ω d j = b j) (r : Pair) (e : Paint K)
    (he : (t').High e) (same : ∀ k ∉ r.ends, ω d k = ω e k) :
    vol P b e = (ω e r.i / b r.i) * ((ω e r.j / b r.j) * box P b d (L \ r.ends)) := by
  have hi : r.i ∉ insert r.j (L \ r.ends) := by simp [r.ne]
  have hj : r.j ∉ L \ r.ends := by simp
  have lo (k) : 0 ≤ ω e k := he.2 k
  rw [vol_eq_box P b hb e (insert r.i (insert r.j (L \ r.ends))),
    box_insert _ _ _ hi,box_insert _ _ _ hj,max_eq_left (lo _),max_eq_left (lo _)]
  · congr 2
    exact Finset.prod_congr rfl fun k hk => by rw [same k (Finset.mem_sdiff.mp hk).2]
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_sdiff,not_or] at hk
    have ne : k ∉ r.ends := by simp [hk.1,hk.2.1]
    rw [← same k ne, rest k (fun l => hk.2.2 ⟨l,ne⟩)]

private def price (d : Paint K) (a : Pole K) (L : Finset ℕ) (r : Pair)
    (P : Packets K) (b : ℕ → ℝ) :=
  (P.bed b).pole a * box P b d (L \ r.ends) * (b r.i)⁻¹ * (b r.j)⁻¹

variable {U : Raw P b T}

private lemma corner_cost (hb : ∀ j, 0 < b j) (ok : (t').OK) (d : Paint K) (L : Finset ℕ)
    (rest : ∀ j ∉ L, ω d j = b j) (r : Pair) (e : Paint K)
    (he : (t').High e) (same : ∀ k ∉ r.ends, ω d k = ω e k)
    {a : Pole K} {p : Seam K} (ha : 0 ≤ a) (hp : 0 ≤ p) (np : p ∈ (t').null)
    {ε} (hε : (P.bed b).mass (turn p) ≤ ε) :
    vol P b (e + mark r.i a + stitch r p) + vol P b e -
      (vol P b (e + mark r.i a) + vol P b (e + stitch r p)) ≤ price d a L r P b * ε := by
  have nonneg : 0 ≤ price d a L r P b := mul_nonneg (mul_nonneg
    (mul_nonneg (by simpa using ok.bed.pole_mono ha)
      (box_nonneg P b (fun k => (hb k).le) _ _))
    (inv_nonneg.mpr (hb _).le)) (inv_nonneg.mpr (hb _).le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hε nonneg)
  have c := corner hb d L rest r
  rw [c _ ((he.mark ok ha).stitch ok hp np), c _ he same,
    c _ (he.mark ok ha), c _ (he.stitch ok hp np)]
  · simp [price,Bed.w_add,r.ne,r.ne.symm,div_eq_mul_inv]
    ring
  all_goals
    intro k hk
    rw [same k hk]
    simp only [Pair.mem_ends,not_or] at hk
    simp [Bed.w_add,Ne.symm hk.1,Ne.symm hk.2]

private lemma spectators {d e : HD I K} (L : Finset ℕ)
    (h : ∀ k ∉ L, (P.hbed I b).w d k = (P.hbed I b).w e k) :
    ∀ᶠ n in uf.f, ∀ i k, k ∉ L → ω (reps d n i) k = ω (reps e n i) k := by
  let A := ((P.hbed I b).shift d).support ∪ ((P.hbed I b).shift e).support
  have c : ∀ᶠ n in uf.f, ∀ k ∈ A \ L, ∀ i, ω (reps d n i) k = ω (reps e n i) k := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    ultra [h k (Finset.mem_sdiff.mp hk).2] with n hn
    exact hn
  filter_upwards [c,(draw d).rest P b,(draw e).rest P b] with n hn hd he i k hk
  by_cases ha : k ∈ A
  · exact hn k (Finset.mem_sdiff.mpr ⟨ha,hk⟩) i
  simp only [A, Finset.mem_union,not_or] at ha
  rw [hd i k ha.1, he i k ha.2]

lemma OK.pad (h : U.OK) (hI : QBatch I)
    (r : Pair) {a : HP I K} (ha : 0 ≤ a) (d : HD I K) :
    ∀ᶠ ε in HB.tiny I, ∀ e, (t).High e →
      (∀ k ∉ r.ends, (P.hbed I b).w d k = (P.hbed I b).w e k) →
      ∀ p, 0 ≤ p → p ∈ (t).null → HS.mass (turn p) ≤ ε →
        Bar.Cover U.w (mark r.i a) (stitch r p) e := by
  let L := ((P.hbed I b).shift d).support
  have q := (HB.qp _).congr (draw a).width.eventually
  have cheap : RowQP (fun n i => price (reps d n i) (reps a n i) L r P b) :=
    ((q.mul ((draw d).qp_box P b (L \ r.ends))).mul (.const _)).mul (.const _)
  filter_upwards [h.penny hI cheap] with ε pay e he same p hp np hε
  have m := (draw a).mark r.i
  have z := (draw p).stitch r
  have y := (draw e).add m
  rw [Bar.Cover,U.w_eq (y.add z),U.w_eq y,U.w_eq ((draw e).add z)]
  unfold take
  rw [← T.lane_sup]
  refine pay.2.2 _ _ ?_
  rw [Packets.hbar_mem_null] at np
  ultra [ha,he,spectators _ same,hp,np,hε,(draw d).rest P b] with n ha he same hp np hε rest i
  exact h.penny_cross n (he i)
    (mark_nonneg.mpr (ha i)) ((t').null_mark _ _)
    (stitch_nonneg.mpr (hp i)) (((t').null_stitch ..).mpr (np i))
    ((h.source n).cross r (ha i) (hp i) (np i))
    (corner_cost h.pos (h.source n).ok _ _ (rest i) r _ (he i) (same i)
      (ha i) (hp i) (np i) (hε i))

end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
