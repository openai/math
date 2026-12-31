module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Snip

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


lemma HB.recip_bisect (x : HB I) : ∃ y : HB I, y.recip + y.recip = x.recip := by
  refine ⟨2 * (x ⊔ 1),?_⟩
  ultra with n i
  set z := max (reps x n i) 1
  have hz : 1 ≤ z := le_max_right ..
  change (max (2*z) 1)⁻¹ + _ = z⁻¹
  rw [max_eq_left (by linarith : 1 ≤ 2*z),mul_inv_rev]
  ring

namespace Bar

variable {L : Finset ℕ} {x y : HB I} {v w : HD I K}

lemma SmallPad.up (h : (t).SmallPad L x v) (k : x ≤ y) :
    (t).SmallPad L y v where
  nonneg := h.nonneg
  null := h.null
  le j := (h.le j).trans (by split <;> [assumption; exact le_rfl])

lemma SmallPad.add (h : (t).SmallPad L x v) (k : (t).SmallPad L y w) :
    (t).SmallPad L (x + y) (v + w) where
  nonneg := add_nonneg h.nonneg k.nonneg
  null := h.null.add k.null
  le j := by
    rw [map_add,Finsupp.add_apply]
    exact (add_le_add (h.le j) (k.le j)).trans (by split <;> simp)

lemma SmallPad.down (h : (t).SmallPad L x v) {d} (hd : (t).High d)
    (hw : ∀ j ∈ L, x ≤ (t).bed.w d j) : (t).High (d-v) := by
  refine ⟨hd.1.sub h.null,fun j => ?_⟩
  rw [Bed.w_sub]
  exact sub_nonneg.mpr ((h.le j).trans (by split <;> [apply hw; exact hd.2 j]; assumption))

lemma smallPad_mark (j : ℕ) {a : HP I K} (ha : 0 ≤ a) (hx : (t).bed.pole a ≤ x) :
    (t).SmallPad {j} x (mark j a) := by
  refine ⟨mark_nonneg.mpr ha,(t).null_mark _ _, fun k => ?_⟩
  by_cases e : k = j
  · simpa [e]
  · simp [e]

end Bar

namespace Packets

lemma approx_stitch (P : Packets K) (b : ℕ → ℝ) (x : HB I)
    (L : Finset ℕ) (r : Pair) (hl : r.ends ⊆ L) (p : HS I K) :
    ∃ v q, (P.hbar I b).SmallPad L x.recip v ∧
      stitch r p - v ≤ stitch r q ∧ stitch r q ≤ stitch r p + v ∧
      q.Short ∧ (0 ≤ p → 0 ≤ q ∧ q ≤ p) := by
  obtain ⟨v,hv,q,lv,h₁,h₂,hq,ll,lu,h⟩ := P.snip p x
  refine ⟨stitch r v,q,⟨stitch_nonneg.mpr lv,((P.hbar I b).null_stitch ..).mpr hv,
    fun j => ?_⟩,?_,?_,hq,h⟩
  · rw [Bed.shift_stitch]
    by_cases e : j = r.i
    · simpa [e,r.ne,hl (show r.i ∈ r.ends by simp)] using h₁
    by_cases f : j = r.j
    · subst j; simpa [e,hl (show r.j ∈ r.ends by simp)] using h₂
    split
    · simpa [e,f] using x.recip_nonneg
    · simp [e,f]
  · rw [← map_sub,stitch_le_stitch]; exact ll
  · rw [← map_add,stitch_le_stitch]; exact lu

lemma approx_twist (P : Packets K) (b : ℕ → ℝ) (d : HD I K) :
    ∀ x : HB I, ∃ v c, (P.hbar I b).SmallPad d.axes x.recip v ∧
      c.AllShort ∧ d - v ≤ c ∧ c ≤ d + v := by
  let f (s : Finset Pair) : HD I K := (∑ r ∈ s, stitch r (d.2 r)) + rect d.1
  have e : f d.2.support = d := by
    simp only [f, ← web_single, ← map_sum]
    rw [← Finsupp.sum,Finsupp.sum_single]
    rw [add_comm,d.split]
  suffices H : ∀ s ⊆ d.2.support, ∀ x : HB I,
      ∃ v c, (P.hbar I b).SmallPad d.axes x.recip v ∧
        c.AllShort ∧ f s - v ≤ c ∧ c ≤ f s + v by
    simpa only [e] using H _ (fun _ h => h)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ x
    simp only [f,Finset.sum_empty,zero_add]
    refine ⟨0,_,⟨le_rfl,(P.hbar I b).null_zero,fun j => ?_⟩,Twist.allShort_rect d.1,?_,?_⟩
    · simp; split; exact x.recip_nonneg; exact le_rfl
    · rw [sub_zero]
    · rw [add_zero]
  | @insert r s hrs ih =>
    intro hs x
    obtain ⟨y,hy⟩ := x.recip_bisect
    obtain ⟨v,c,hv,hc,h₁,h₂⟩ := ih (fun _ h => hs (Finset.mem_insert_of_mem h)) y
    have nz := Finsupp.mem_support_iff.mp (hs (Finset.mem_insert_self ..))
    have ax : r.ends ⊆ d.axes :=
      fun _ h => Twist.mem_axes.mpr (Or.inr ⟨_,nz,h⟩)
    obtain ⟨w,q,hw,l,u,hq,_⟩ := P.approx_stitch b y _ r ax (d.2 r)
    have fs : f (insert r s) = stitch r (d.2 r) + f s := by
      simp only [f,Finset.sum_insert hrs,add_assoc]
    rw [← hy, fs]
    refine ⟨w+v,_,hw.add hv,(Twist.allShort_stitch r hq).add hc,?_,?_⟩
    · simpa only [sub_add_sub_comm] using add_le_add l h₁
    · rw [add_add_add_comm _ (f s)]
      exact add_le_add u h₂

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
