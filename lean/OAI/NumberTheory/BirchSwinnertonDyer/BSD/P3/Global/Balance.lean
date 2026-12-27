module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Flash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.RTests.Axes
public import Mathlib.Data.Rat.Encodable


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

/-- Uniform absolute continuity for invariant cuts. -/
structure AC (m ν : Mass C) (A : Act σ X) (B : Act σ Y) (f : X ⟶ Y) : Prop where
  eqv : A.Eqv B ∅ f
  epi : Epi f
  fin : ν.Finite Y
  bd (ε) : 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a : Tray C) (U), (A.array a).Inv ∅ U →
      ν.size (U.push (a.map f)) ≤ ε * m (a.obj X) + K * m.size U

variable {m ν : Mass C} {f : X ⟶ Y}

lemma AC.array (h : AC m ν A B f) (a : Tray C) :
    AC m ν (A.array a) (B.array a) (a.map f) where
  eqv := h.eqv.array a
  epi := by have := h.epi; exact (a.uniform _).epi
  fin := h.fin.tray a
  bd ε he := by
    obtain ⟨K,hK,b⟩ := h.bd ε he
    exact ⟨K,hK,fun c => b (a.comp c)⟩

lemma AC.self (hx : m.Finite X) (A : Act σ X) :
    AC m m A A (𝟙 X) where
  eqv := A.eqv_id _
  epi := inferInstance
  fin := hx
  bd ε he := by
    refine ⟨1,zero_le_one,fun a _ _ => ?_⟩
    rw [a.toFunctor.map_id, Subobject.push_id, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg he.le (m.nonneg _))

namespace RTests

variable {T : RTests σ} {q : RCell T.d}

private lemma spread {p : T.L → Prop} (hp : ∃ᶠ l in T.labels, p l) (n : ℕ) :
    ∃ l : Fin n → T.L, Function.Injective l ∧ ∀ i, p (l i) := by
  let L := {l | p l}
  have inf : L.Infinite := by
    intro hf
    have := hf.fintype
    have e : ∀ᶠ l in T.labels, ∀ k : L, k.val ≠ l :=
      eventually_countable_forall.mpr (fun _ => T.avoid _)
    obtain ⟨l,h,k⟩ := (hp.and_eventually e).exists
    exact k ⟨l,h⟩ rfl
  let e := inf.natEmbedding L
  exact ⟨fun i => e i, Subtype.val_injective.comp (e.injective.comp Fin.val_injective),
    fun i => (e i).prop⟩

private lemma gap {g : T.L → ℝ} {w : T.L → ℕ}
    (h : ∃ᶠ l in T.labels, g l ≠ 0)
    (hw : ∀ l, g l ≠ 0 → 0 < (w l : ℝ)) :
    ∃ (d : ℕ) (s δ : ℝ), 0 < (d : ℝ) ∧ |s| = 1 ∧ 0 < δ ∧
      ∃ᶠ l in T.labels, w l = d ∧ d * δ ≤ s * g l := by
  obtain ⟨s,hs,hh⟩ : ∃ s : ℝ, |s| = 1 ∧ ∃ᶠ l in T.labels, 0 < s * g l := by
    rcases frequently_or_distrib.mp (h.mono (fun _ hl => lt_or_gt_of_ne hl)) with h|h
    · exact ⟨-1, by simp, by simpa using h⟩
    · exact ⟨1, by simp, by simpa using h⟩
  have ex : ∃ᶠ l in T.labels, ∃ (d : ℕ) (δ : ℚ), 0 < (d : ℝ) ∧ 0 < (δ : ℝ) ∧
      w l = d ∧ (d : ℝ) * δ ≤ s * g l := by
    refine hh.mono (fun l hl => ?_)
    have hwl := hw l (right_ne_zero_of_mul hl.ne')
    obtain ⟨δ,hδ,k⟩ := exists_rat_btwn (div_pos hl hwl)
    exact ⟨_, δ, hwl, hδ, rfl, (lt_div_iff₀' hwl).mp k |>.le⟩
  obtain ⟨d,h⟩ := frequently_countable ex
  obtain ⟨δ,h⟩ := frequently_countable h
  obtain ⟨_,hd,hδ,-⟩ := h.exists
  exact ⟨d,s,δ, hd, hs, hδ, h.mono (fun _ k => k.2.2)⟩

private lemma large {δ H L : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, 0 ≤ K → ∃ k : ℕ, 0 < (k : ℝ) ∧
      H * k^3 + ε * L * k^4 + K * (L/4) * k^2 < k^4 * δ := by
  let ε := δ / (L+1)
  have he : 0 < ε := by unfold ε; positivity
  have e : ε * (L+1) = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε, he, fun K hK => ?_⟩
  obtain ⟨k,h⟩ := exists_nat_gt (1 + (H + K * (L/4))/ε)
  have hk : 1 < (k : ℝ) := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h
  have b := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_add_of_nonneg_left zero_le_one) h)
  refine ⟨k, zero_lt_one.trans hk, ?_⟩
  rw [← e]
  linarith only [mul_lt_mul_of_pos_right b (pow_pos (zero_lt_one.trans hk) 3),
    mul_le_mul_of_nonneg_left hk.le (show 0 ≤ K * (L/4) * k^2 by positivity)]

/-- Exact restriction balance in the cocountable filter. -/
lemma PairLaw.balance (h : T.PairLaw m q A) (ac : AC m ν A B f)
    {U : Subobject Y} (hu : B.Inv ∅ U) :
    ∀ᶠ l in T.labels, T.read ν l q B U = ν.size U * T.rate l q := by
  by_contra ne
  have hw (l) (bad : T.read ν l q B U - ν.size U * T.rate l q ≠ 0) :
      0 < (T.width l q : ℝ) := by
    by_contra! he
    have b : T.read ν l q B U ≤ T.width l q * ν Y :=
      ((ac.fin.rows (std ..)).size_le _).trans_eq (ν.rows (std ..))
    have z : T.read ν l q B U = 0 := le_antisymm
      (b.trans (mul_nonpos_of_nonpos_of_nonneg he (ν.nonneg _))) (ν.size_nonneg _)
    exact bad (by rw [z, le_antisymm ((h.bound l).trans he) (h.nonneg l), mul_zero, sub_zero])
  obtain ⟨d,s,δ,hd,hs,hδ,bad⟩ := gap
    ((not_eventually.mp ne).mono (fun _ g => sub_ne_zero.mpr g)) hw
  obtain ⟨ε,he,g⟩ := large hδ (ν.size_nonneg U) (m.nonneg X)
  obtain ⟨K,hK,b⟩ := ac.bd ε he
  obtain ⟨k,hk,small⟩ := g K hK
  obtain ⟨l,inj,bad⟩ := spread (bad.and_eventually
    (T.tendsto.eventually (hu.often.and ac.eqv.often))) (k^4)
  have w (i) := (bad i).1.1
  let p i := T.rate (l i) q / d
  have e (i) : T.rate (l i) q = T.width (l i) q * p i := by
    rw [w]
    exact (mul_div_cancel₀ _ hd.ne').symm
  obtain ⟨a,ha,r,pairs⟩ := h.repeatAxes l inj w p e
  have pl (i) : 0 ≤ p i := div_nonneg (h.nonneg _) hd.le
  have ph (i) : p i ≤ 1 := (div_le_one hd).mpr ((w i) ▸ h.bound _)
  have := (ac.array a).epi
  have comm (i j) : (r i).bit A ≫ (r j).bit A = (r j).bit A ≫ (r i).bit A :=
    if e : i = j then by rw [e] else (pairs e).1
  have bound := Split.compare (U := (a.rows Y).cut U) (h.fin.tray _) (ac.fin.tray _) (a.map f)
    hk hK (b a) (Nat.cast_pow k 4)
    (fun i => ((r i).bit A, (r i).bit B))
    (fun i => ⟨(r i).eqv (h.valid _) (by simp), (r i).preserves (bad i).2.1,
      (r i).square (bad i).2.2⟩)
    (fun i => (r i).idem (h.valid _)) comm p pl ph
    (fun i => (r i).mean h (e i))
    (fun i j ne => ((pairs ne.symm).2).trans (by ring))
  simp only [Axis.read_eq, Mass.size_cut, Mass.tray] at bound
  have ha' : 0 < (a.n : ℝ) := by rw [ha, Nat.cast_pow]; exact pow_pos hd _
  refine (mul_lt_mul_of_pos_left small ha').not_ge ?_
  refine le_trans ?_ (bound.trans_eq (by unfold Tray.n; ring))
  have join : (a.n : ℝ) * (k^4 * δ) = ∑ _i : Fin (k^4), (a.n : ℝ) * δ := by
    simp; ring
  rw [join]
  have sign (x : ℝ) : s*x ≤ |x| := (le_abs_self _).trans_eq (by rw [abs_mul, hs, one_mul])
  refine le_trans ?_ (sign _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hi := (bad i).1.2
  rw [e i, w i] at hi
  rw [← (r i).card_eq, w i]
  linarith only [mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ Fintype.card (r i).ι by positivity)]

end RTests
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
