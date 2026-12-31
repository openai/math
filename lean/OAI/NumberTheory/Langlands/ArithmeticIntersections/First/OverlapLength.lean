module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WordLength
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
import OAI.NumberTheory.Langlands.RollIntegral

/-! # Colength of a horizontal-vertical overlap -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter _root_.MeasureTheory
open scoped Topology

variable [BoxBranchAPI] {p : Nat.Primes} {F : GField} (ι : F →+* Cp p)
local notation "S" => AinfOrder p F
local notation "P" => (p.val : S)

variable {X : Profile F.G}

theorem depth_word (C : Cover p X) (u : ℝ) (m n : ℕ) {d : ℚ}
    (hd : (m + C.N * (⌈n*C.h⌉₊:ℝ)) * Real.exp C.y ≤ Real.exp u * d) :
    boxScale p S d ∈ boxPair (word ι (rollN X p u n)) (P^m) := by
  apply boxPair_mono (word_dvd ι (rollN_mono _ _ _ C.cover)) (dvd_refl _)
  change _ ∈ boxPair (word ι (rollN (.colored _ _ Set.univ _) _ _ _)) _
  rw [word_bar _ _ _ _ _ C.nonneg]
  let s := hits p u C.x C.y
  by_cases hs : ¬ s.Nonempty
  · rw [show hits _ _ _ _ = ∅ from Finset.not_nonempty_iff_eq_empty.mp hs,
      Finset.prod_empty,boxPair_one_left]
    trivial
  obtain ⟨k,hk,hmax⟩ := s.exists_max_image (fun k => (p.val : ℚ)^k) (not_not.mp hs)
  let b := ⌈n*C.h⌉₊
  let xs := s.val.map (fun j => bud ι j Set.univ)
  rw [Finset.prod_pow]
  change _ ∈ boxPair (xs.prod ^ b) _
  rw [← Multiset.prod_nsmul, ← Multiset.prod_toList, ← List.prod_replicate]
  apply boxPair_upper _ _ (zpow_nonneg (show (0:ℚ) ≤ p.val by positivity) k)
  · intro a ha c hc
    rw [List.mem_replicate] at hc
    rw [hc.2]
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul (Multiset.mem_toList.mp ha))
    apply Ideal.mem_of_dvd _ (boxScale_dvd _ _ (hmax j hj))
    exact boxPair_mono (bud_univ ι j).dvd (dvd_refl _) (mem_boxPair.mpr ⟨-1,1,by ring⟩)
  · rw [Multiset.length_toList,List.length_replicate]
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    apply le_of_mul_le_mul_left _ (Real.exp_pos u)
    rw [mul_left_comm]
    refine (mul_le_mul ?_ (hits_pow hk).2 (by positivity) ?_).trans hd
    · have h : (b • xs).card ≤ C.N*b := by
        simpa [xs,mul_comm] using Nat.mul_le_mul_left b (hits_card_le (u:=u) C.width)
      rw [add_comm _ (↑m:ℝ)]
      apply le_trans (sub_le_self _ zero_le_one)
      exact add_le_add le_rfl (by exact_mod_cast h)
    · positivity

def weight (p : Nat.Primes) (m : ℤ × F.G →₀ ℕ) : ℝ :=
  m.sum fun z n => (p.val : ℝ)^z.1 * n

theorem vertical_contacts (m : ℤ × F.G →₀ ℕ) (n : ℕ) :
    BoxIntersection p (word ι m) (P ^ n) (n * logP p * weight p m) := by
  rw [mul_assoc]
  apply BoxIntersection.pow_right
  rw [weight,Finsupp.sum,Finset.mul_sum]
  refine BoxIntersection.prod_left _ fun z _ => ?_
  have a := BoxBranchAPI.branch (readColor ι z.2) (-z.1)
  have h := a.match_p.intersection a.letter
  rw [neg_neg] at h
  push_cast at h
  rw [mul_comm _ (↑(m z):ℝ), mul_left_comm, mul_comm (logP _)]
  exact h.pow_left _

variable {o : OrdFrame} {v : ℕ → ℕ} {t : ℝ}

theorem overlap_length (C : Cover p X) (hv : o.Trend p (fun i => v i) t)
    {H : ℝ} (h : (t + C.charge) * Real.exp C.y < H) :
    ∀ᶠ i in o.U.f, ∀ u,
      boxReal p (S ⧸ (slotIdeal ι X 0 H i u ⊔ slotIdeal ι 0 v H i u)) =
        v i * logP p * weight p (rollN X p u i.factorial) := by
  filter_upwards [((hv.add ((o.trend_ceil p C.nonneg).left C.N)).right _).lt_depth h]
    with i hi u
  have hd := depth_word ι C u (v i) i.factorial (hi u).le
  convert (vertical_contacts ι (rollN X p u i.factorial) (v i)).length using 1
  apply congrArg (fun I : Ideal S => boxReal p (S ⧸ I))
  simp only [slotIdeal, Pi.zero_apply,pow_zero,one_mul,rollN_zero,word_zero,mul_one]
  apply le_antisymm
  · exact sup_le ((boxPair_le _).mpr ⟨boxPair_left _ _,hd⟩)
      ((boxPair_le _).mpr ⟨boxPair_right _ _,hd⟩)
  · exact (boxPair_le _).mpr
      ⟨Submodule.mem_sup_left (boxSlice_left _ _ _),Submodule.mem_sup_right (boxSlice_left _ _ _)⟩

private def w (p : Nat.Primes) (m : ℤ × F.G →₀ ℝ) : ℝ :=
  m.sum fun z x => (p.val : ℝ)^z.1 * x

omit [BoxBranchAPI] in
private lemma tends_weight (o : OrdFrame) (u : ℝ) :
    Tendsto (fun i => weight p (rollN X p u i.factorial) / i.factorial)
      o.U.f (𝓝 (w p (X.roll p u))) := by
  have ht (z) := (tends_age o (show 0 ≤ X.roll p u z from X.roll_nonneg _ _ _)).const_mul
    ((p.val : ℝ)^z.1)
  refine (tendsto_finsetSum (X.roll p u).support (fun z _ => ht z)).congr fun i => ?_
  rw [weight,Finsupp.sum_of_support_subset _ (rollN_support ..) _ (by simp),Finset.sum_div]
  simp_rw [rollN_apply,mul_div_assoc]

omit [BoxBranchAPI] in
private lemma limit (hx : X.Step) (hv : o.Trend p (fun i => v i) t) :
    SlitLimit o p
      (fun i u => v i * logP p * weight p (rollN X p u i.factorial))
      (fun u => Real.exp u * w p (X.roll p u) * t) where
  step := .of_forall fun i => (rollN_step p i.factorial hx).map (fun m => _ * weight p m)
  integrable := (slit_integrable ((hx.roll p).map (w p))).integrable.mul_const _
  shared u hu := by
    obtain ⟨z,-,hz⟩ := slit_tends hu
    obtain ⟨a,-,ha⟩ := slit_freeze hu (hx.roll p)
    have he : Tendsto (fun i => Real.exp (u i)) o.U.f (𝓝 (Real.exp z)) :=
      Real.continuous_exp.continuousAt.tendsto.comp hz
    refine ⟨Real.exp z * w p (X.roll p a) * t, ?_, ?_⟩
    · have h := ((he).mul (tends_weight o (p:=p) (X:=X) a)).mul hv
      refine h.congr' ?_
      filter_upwards [ha] with i hi
      unfold rollN
      rw [hi]
      ring
    · exact (he.mul (tendsto_const_nhds.congr' (ha.mono fun _ hi =>
        congrArg (w p) hi.symm))).mul_const _

theorem tends_overlapped (hx : X.Step) (C : Cover p X)
    (hv : o.Trend p (fun i => v i) t) {H : ℝ} (h : (t + C.charge) * Real.exp C.y < H) :
    Tendsto (fun i => ∫ u in slit p, Real.exp u *
      (boxReal p (S ⧸ (slotIdeal ι X 0 H i u ⊔ slotIdeal ι 0 v H i u)) / (i.factorial:ℝ)^2))
      o.U.f (𝓝 (F.d * X.moment * t)) := by
  have a := (limit hx hv).tendsto
  unfold w at a
  have card : Nat.card F.G = Module.finrank ℚ F := IsGalois.card_aut_eq_finrank ℚ F
  rw [integral_mul_const, X.roll_moment,card] at a
  refine a.congr' ?_
  filter_upwards [overlap_length ι C hv h] with i hi
  simp_rw [hi,mul_div_assoc',integral_div]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
