module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Thin
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sweeping a long band by thin testers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {R : Roller M.toEngine} {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}


section
variable (P : Profile F.G → Prop)
    (joint : ∀ {f g}, f.Step → g.Step → f ⊓ g = 0 → P f → P g → P (f ⊔ g))
    (zero : P 0)
include joint zero

omit zero in
private lemma attach_bar {a b x y i j h : ℝ} {s t u : Set F.G}
    (pu : ∀ z, z ∈ TimeGroup.rect i j u ↔ z ∈ TimeGroup.rect a b s ∨ z ∈ TimeGroup.rect x y t)
    (pd : ∀ z, z ∈ TimeGroup.rect a b s → z ∉ TimeGroup.rect x y t)
    (ha : P (.colored a b s h)) (hb : P (.colored x y t h)) :
    P (.colored i j u h) := by
  have h0 : 0 ≤ max h 0 := le_max_right ..
  have e : Profile.colored i j u h =
      Profile.colored a b s h ⊔ Profile.colored x y t h := by
    ext z
    simp only [Profile.sup_apply, Profile.colored, Profile.coe_bar, Set.indicator]
    by_cases h1 : z ∈ TimeGroup.rect a b s
    · rw [ite_eq_left ((pu z).mpr (.inl h1)),ite_eq_left h1,ite_eq_right (pd z h1),max_eq_left h0]
    rw [ite_eq_right h1]
    by_cases h2 : z ∈ TimeGroup.rect x y t
    · rw [ite_eq_left h2,ite_eq_left ((pu z).mpr (.inr h2)),max_eq_right h0]
    rw [ite_eq_right h2,ite_eq_right ((pu z).not.mpr (not_or.mpr ⟨h1,h2⟩)),max_self]
  rw [e]
  refine joint (Profile.step_bar ..) (Profile.step_bar ..) ?_ ha hb
  ext z
  simp only [Profile.inf_apply, Profile.colored, Profile.coe_bar, Set.indicator]
  change _ = 0
  by_cases h1 : z ∈ TimeGroup.rect a b s
  · rw [ite_eq_left h1,ite_eq_right (pd z h1),min_eq_right h0]
  rw [ite_eq_right h1]
  split <;> simp

lemma slab_of_cells (h : ℝ) {d x y : ℝ} (hd : 0 < d) (hy : d ≤ y-x)
    (cell : ∀ a b, x ≤ a → b ≤ y → d ≤ b-a → b-a ≤ 2*d → ∀ g,
      P (.colored a b {g} h)) :
    P (.slab x y h) := by
  have short (a b) (ax : x ≤ a) (by' : b ≤ y) (ab : d ≤ b-a) (l : b-a ≤ 2*d) :
      P (.slab a b h) := by
    suffices ∀ s : Set F.G, s.Finite → P (.colored a b s h) from
      this _ (Set.toFinite _)
    intro s hs
    induction s,hs using Set.Finite.induction_on with
    | empty =>
      have e : Profile.colored a b (∅ : Set F.G) h = 0 := by
        ext; simp [Profile.colored,Profile.coe_bar,Set.indicator]
      rw [e]
      exact zero
    | @insert g s hg _ ih =>
      refine attach_bar P joint ?_ ?_ (cell a b ax by' ab l g) ih
      · simp [and_or_left]
      · intro z h1 h2
        exact hg ((Set.mem_singleton_iff.mp h1.2) ▸ h2.2)
  suffices ∀ n : ℕ, ∀ a, x ≤ a → d ≤ y-a → y-a < n*d → P (.slab a y h) by
    obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/d)
    exact this n x le_rfl hy ((div_lt_iff₀ hd).mp hn)
  intro n
  induction n with
  | zero => intro a _ hab hb; push_cast at hb; linarith
  | succ n ih =>
    intro a ax ab hb
    rcases le_or_gt (y-a) (2*d) with l|l
    · exact short a y ax le_rfl ab l
    push_cast at hb
    refine attach_bar P joint ?_ ?_
      (short a (a+d) ax (by linarith) (by linarith) (by linarith))
      (ih (a+d) (by linarith) (by linarith) (by linarith))
    · intro z
      simp only [TimeGroup.mem_rect,Set.mem_univ,and_true]
      rw [← Set.mem_union,Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
    · exact fun z h1 h2 => h2.1.1.not_ge h1.1.2

omit joint zero in
private lemma long_length {w k s d ε : ℝ} (hw : 0 < w) (hk : 0 < k)
    (hs : 0 < s) (hd : 0 < d) (he : 0 < ε) :
    ∃ p : Nat.Primes, let L := Digit.logP p
      d ≤ k*L ∧ 1/ε ≤ s*L ∧ w/L ≤ ε*d^2 ∧ 1/ε ≤ Real.exp (s*L) * (w/L*d) := by
  have ht : Tendsto (fun L => s*L) atTop atTop := tendsto_id.const_mul_atTop hs
  have h1 : Tendsto (fun L => Real.exp (s*L)*(w/L*d)) atTop atTop := by
    refine (((Real.tendsto_exp_div_pow_atTop 1).comp ht).atTop_mul_const
      (show 0 < s*w*d by positivity)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L h
    dsimp
    field_simp
  obtain ⟨x,h⟩ := eventually_atTop.mp <|
    (((tendsto_id.const_mul_atTop hk).eventually (eventually_ge_atTop d)).and <|
      (ht.eventually (eventually_ge_atTop (1/ε))).and <|
      ((tendsto_id.const_div_atTop w).eventually
        (ge_mem_nhds (show 0 < ε*d^2 by positivity))).and
          (h1.eventually (eventually_ge_atTop (1/ε))))
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp x)
  obtain ⟨p,hp,p'⟩ := Nat.exists_infinite_primes n
  refine ⟨⟨p,p'⟩, h _ ((Real.le_log_iff_exp_le (by exact_mod_cast p'.pos)).mpr ?_)⟩
  exact hn.le.trans (by exact_mod_cast hp)

lemma long_slab {w : ℝ} (hw : 0 < w)
    (cells : ∀ᶠ b in thin F w, P b.profile)
    {r : ℝ} (hr : 0 < r) (hrw : r < w) :
    ∃ p f, P f ∧ f.Step ∧ Active p f w ∧ f.mass = r := by
  let k := r/w
  have hk : 0 < k := div_pos hr hw
  have hk' : k < 1 := (div_lt_one hw).mpr hrw
  let s := (1-k)/2
  have hs : 0 < s := by unfold s; linarith
  obtain ⟨ε,hε,h⟩ := (eventually_thin ..).mp cells
  let d := min (ε/2) 0.2
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨p,hL⟩ := long_length hw hk hs hd hε
  let L := Digit.logP p
  have l : 0 < L := Digit.logP_pos p
  have hgt : 0 < w / L := div_pos hw l
  let x := s*L
  let y := L-s*L
  have span : y - x = k*L := by dsimp [x,y,s]; ring
  have wd : y-x ≤ Digit.logP p := span.trans_le (mul_le_of_le_one_left l.le hk'.le)
  refine ⟨p,.slab x y (w/L),?_,Profile.step_bar ..,
    ⟨Cover.short x y hgt.le wd le_rfl,?_⟩,?_⟩
  · refine slab_of_cells P joint zero _ hd (hL.1.trans_eq span.symm) ?_
    intro a b ha hb h1 h2 g
    have h3 : 0 < b-a := hd.trans_le h1
    have h4 : b-a ≤ 0.54 := by
      linarith only [h2,show d ≤ 0.2 from min_le_right ..]
    refine h ⟨a,b,g,w/L,sub_pos.mp h3,h4,hgt⟩ ⟨?_,?_,?_,hL.2.1.trans ha,?_⟩
    · change b-a ≤ _
      linarith only [h2,show d ≤ ε/2 from min_le_left ..]
    · change w/L / (b-a)^2 ≤ _
      rw [div_le_iff₀ (by positivity)]
      exact hL.2.2.1.trans (by gcongr)
    · change 1 / (Real.exp a * (w/L * (b-a))) ≤ _
      rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hε]
      exact hL.2.2.2.trans (by gcongr)
    · change 1/ε ≤ w / (w/L) - a
      rw [show w/(w/L) = L by field_simp]
      linarith only [hb,h3,show 1/ε ≤ s*L from hL.2.1]
  · change ((1:ℕ):ℝ) * (w/L * L) ≤ _
    rw [div_mul_cancel₀ _ l.ne', Nat.cast_one, one_mul]
  rw [Profile.mass_slab,span,max_eq_left hgt.le,max_eq_left (mul_nonneg hk.le l.le)]
  unfold k
  field_simp

end

namespace Machine.Calibrated

variable (cal : M.Calibrated R) (ps : M.Probes)
include cal ps

private lemma probe_rank (hw : 0 < W.w) (hf : f.Step) (over : W.w < f.mass)
    {r δ : ℝ} (hr : 0 < r) (hrw : r < W.w) (hδ : 0 < δ) :
    m.r F * r - rk (M.slot F m W f) ≤ δ * r := by
  let P (g : Profile F.G) :=
    gap (M.slot F m W g) (M.slot F m W f) ≤ δ * g.mass
  suffices ∃ p g, P g ∧ g.Step ∧ Active p g W.w ∧ g.mass = r by
    obtain ⟨_,g,h,hs,a,rfl⟩ := this
    refine le_trans ?_ h
    rw [gap,cal.rank hs a]
    exact sub_le_sub_left (rk_mono inf_le_right) _
  refine long_slab P ?_ ?_ hw (cal.thin_gap ps hw hf over hδ) hr hrw
  · intro g k hg hk h0 p q
    have hm := g.mass_sup_add_mass_inf k
    rw [h0,Profile.mass_zero,add_zero] at hm
    unfold P
    rw [cal.sup hg hk,hm,mul_add]
    refine le_trans ?_ (add_le_add p q)
    refine (le_add_of_nonneg_right (gap_nonneg (M.slot F m W g ⊓ M.slot F m W k)
      (M.slot F m W f))).trans ?_
    simpa only [sup_idem, inf_idem] using
      gap_sup_add_gap_inf (M.slot F m W g) (M.slot F m W k) (M.slot F m W f) (M.slot F m W f)
  unfold P gap
  rw [Profile.mass_zero, mul_zero, sub_nonpos]
  exact (cal.rank_le .zero).trans (by simpa using rk_nonneg _)

open scoped _root_.Topology

lemma overfull (hw : 0 < W.w) (hf : f.Step) (over : W.w < f.mass) :
    m.r F * W.w ≤ rk (M.slot F m W f) := by
  let l := 𝓝[<] W.w
  have lt : Tendsto (fun x => x) l (𝓝 W.w) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h : m.r F * W.w - rk (M.slot F m W f) ≤ (W.w-W.w)*W.w := by
    refine le_of_tendsto_of_tendsto ((lt.const_mul _).sub_const _)
      ((tendsto_const_nhds.sub lt).mul lt) ?_
    filter_upwards [lt.eventually (lt_mem_nhds hw), self_mem_nhdsWithin] with x hp hx
    exact cal.probe_rank ps hw hf over hp hx (sub_pos.mpr hx)
  simpa using h

lemma mds : M.MDS := by
  intro F m W f hf
  apply le_antisymm
  · rcases le_total f.mass W.w with h|h
    · rw [min_eq_right h]; exact cal.rank_le hf
    rw [min_eq_left h, ← M.mass]
    exact rk_mono le_top
  rcases le_or_gt (min W.w f.mass) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (m.r_nonneg F) h).trans (rk_nonneg _)
  have lt := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (min W.w f.mass))
    (a := min W.w f.mass) tendsto_id
  refine le_of_tendsto (lt.const_mul _) ?_
  filter_upwards [lt.eventually (lt_mem_nhds h), self_mem_nhdsWithin] with x hp hx
  obtain ⟨hw,hf'⟩ := lt_min_iff.mp (Set.mem_Iio.mp hx)
  let V := o.width x
  have hv : V.w = x := width_w hp.le
  change m.r F * x ≤ _
  rw [← hv]
  refine (cal.overfull ps (hp.trans_eq hv.symm) hf (hv.trans_lt hf')).trans ?_
  rw [← (cal.route hf).zoom ((hv.trans_lt hw).le)]
  exact (len _).sb_push_le _ _

end Machine.Calibrated
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
