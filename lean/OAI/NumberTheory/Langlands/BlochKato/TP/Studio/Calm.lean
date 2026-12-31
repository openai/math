module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Penny
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer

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


namespace Raw

private lemma prod_diff (x y u : ℕ → ℝ) (L : Finset ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : ∀ j, y j ≤ u j) (hl : ∀ j, x j ≤ u j) (hd : ∀ j, y j - x j ≤ ε) :
    (∏ j ∈ L, y j) - (∏ j ∈ L, x j) ≤ (∏ j ∈ L, (u j + 1)) * ε := by
  induction L using Finset.induction_on with
  | empty => simpa
  | @insert j L hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj,Finset.prod_insert hj]
    calc
      _ = y j * ((∏ k ∈ L, y k) - (∏ k ∈ L, x k)) + (∏ k ∈ L, x k) * (y j - x j) := by ring
      _ ≤ u j * ((∏ k ∈ L, (u k + 1)) * ε) + (∏ k ∈ L, (u k + 1)) * ε := by
        have xp := Finset.prod_nonneg (s := L) (fun j _ => hx j)
        have xu := Finset.prod_le_prod₀ (s := L) (fun j _ => hx j)
          (fun j _ => le_trans (hl j) (le_add_of_nonneg_right zero_le_one))
        exact add_le_add
          ((mul_le_mul_of_nonneg_left ih (hy j)).trans
            (mul_le_mul_of_nonneg_right (hu j) (mul_nonneg (le_trans xp xu) hε)))
          ((mul_le_mul_of_nonneg_left (hd j) xp).trans (mul_le_mul_of_nonneg_right xu hε))
      _ = _ := by ring

variable (P b)

private def lip (d : Paint K) (L : Finset ℕ) (b : ℕ → ℝ) :=
  ∏ j ∈ L, (((P.bed b).w d j + 1 + 1) / b j)

private lemma lip_qp (d : HD I K) (L) :
    RowQP (fun n i => lip P (reps d n i) L b) := by
  unfold lip
  induction L using Finset.induction_on with
  | empty => simpa using (RowQP.one (I := I))
  | @insert j L hj ih =>
    simp_rw [Finset.prod_insert hj]
    have q := (HB.qp _).congr ((draw d).w P b j).eventually
    exact (((((q.add .one).add .one).mul (.const (b j)⁻¹)).congr
      (Eventually.of_forall fun _ _ => (div_eq_mul_inv ..).symm))).mul ih

variable {P b}

private lemma lip_cost (hb : ∀ j, 0 < b j) (d : Paint K) {x y : Paint K} (L : Finset ℕ)
    (hx : (t').High x) (hy : (t').High y)
    (hu : ∀ j, (P.bed b).w y j ≤ (P.bed b).w d j + 1)
    (hl : ∀ j, (P.bed b).w x j ≤ (P.bed b).w d j + 1)
    (xx : ∀ j ∉ L, (P.bed b).w x j = b j)
    (yy : ∀ j ∉ L, (P.bed b).w y j = b j)
    {ε} (hε : 0 ≤ ε) (hd : ∀ j, (P.bed b).w y j - (P.bed b).w x j ≤ ε) :
    vol P b y - vol P b x ≤ lip P d L b * ε := by
  have x0 (j) : 0 ≤ (P.bed b).w x j := hx.2 j
  have y0 (j) : 0 ≤ (P.bed b).w y j := hy.2 j
  rw [vol_eq_box P b hb _ _ yy,vol_eq_box P b hb _ _ xx]
  simp only [box,lip,max_eq_left (x0 _),max_eq_left (y0 _),Finset.prod_div_distrib]
  rw [← sub_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (prod_diff _ _ _ _ _ hε x0 y0 hu hl hd)
    (Finset.prod_nonneg fun j _ => (hb j).le)

private lemma pad_reps {L} {v : HD I K} {ε} (ok : (t).OK) (h : (t).SmallPad L ε v) (hε : 0 ≤ ε) :
    ∀ᶠ n in uf.f, ∀ i j,
      (P.bed b).shift (reps v n i) j ≤ reps ε n i ∧
      0 ≤ (P.bed b).shift (reps v n i) j ∧ (j ∉ L → (P.bed b).shift (reps v n i) j = 0) := by
  set s := (P.hbed I b).shift v
  have lo : 0 ≤ s := by simpa using ok.bed.shift_mono h.nonneg
  have supp : s.support ⊆ L := by
    intro j hj
    by_contra l
    exact Finsupp.mem_support_iff.mp hj (le_antisymm (by simpa [l] using h.le j) (lo j))
  have a := (draw v).shift P b
  have low : 0 ≤ reel a := lo
  have high (j) (hj : j ∈ L) := ((a.get j).le (draw ε)).mp (by simpa [hj] using h.le j)
  ultra [low, (eventually_all_finset L).mpr high, a.support,hε] with n lo hi hs hε i j
  by_cases hj : j ∈ L
  · exact ⟨hi j hj i, lo i j, fun l => (l hj).elim⟩
  rw [Finsupp.notMem_support_iff.mp (fun e => hj (supp (hs i e)))]
  exact ⟨hε i, le_rfl, fun _ => rfl⟩

lemma OK.still {U : Raw P b T} (h : U.OK) (hI : QBatch I) : (t).Calm U.w := by
  intro d hd L
  have s := (h.w_source (I := I)).toSeed
  let A := ((P.hbed I b).shift d).support
  filter_upwards [h.penny hI (lip_qp P b d (A ∪ L))] with ε k v hv
  obtain ⟨hl,hu,pay⟩ := k
  have pad := pad_reps s.ok hv hl
  have rest := (draw d).rest P b
  constructor
  · have he := hd.add s.ok hv.nonneg hv.null
    have l : d ≤ d+v := le_add_of_nonneg_right hv.nonneg
    refine le_antisymm ?_ (s.mono hd he l)
    rw [U.w_eq ((draw d).add (draw v))]
    refine pay _ _ ?_
    ultra [hd,he,l,pad,rest,hl,hu] with n hd he l pad rest hl hu i
    have xx (j) (hj : j ∉ A ∪ L) := rest i j (fun e => hj (Finset.mem_union_left _ e))
    refine h.penny_step n (hd i) (he i) (l i)
      (lip_cost h.pos _ _ (hd i) (he i) ?_ (fun _ => le_add_of_nonneg_right zero_le_one)
        xx ?_ (hl i) ?_)
    · intro j; rw [Bed.w_add]; gcongr; exact (pad i j).1.trans (hu i)
    · intro j hj
      rw [Bed.w_add, xx j hj, (pad i j).2.2 (fun e => hj (Finset.mem_union_right _ e)), add_zero]
    · intro j; simpa [Bed.w_add] using (pad i j).1
  · intro he
    have l : d-v ≤ d := sub_le_self _ hv.nonneg
    refine le_antisymm (s.mono he hd l) ?_
    rw [U.w_eq ((draw d).sub (draw v))]
    refine pay _ _ ?_
    ultra [hd,he,l,pad,rest,hl] with n hd he l pad rest hl i
    have yy (j) (hj : j ∉ A ∪ L) := rest i j (fun e => hj (Finset.mem_union_left _ e))
    refine h.penny_step n (he i) (hd i) (l i)
      (lip_cost h.pos _ _ (he i) (hd i) (fun _ => le_add_of_nonneg_right zero_le_one) ?_
        ?_ yy (hl i) ?_)
    · intro j
      rw [Bed.w_sub]
      exact (sub_le_self _ (pad i j).2.1).trans (le_add_of_nonneg_right zero_le_one)
    · intro j hj
      rw [Bed.w_sub, yy j hj, (pad i j).2.2 (fun e => hj (Finset.mem_union_right _ e)), sub_zero]
    · intro j; simpa [Bed.w_sub] using (pad i j).1

end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
