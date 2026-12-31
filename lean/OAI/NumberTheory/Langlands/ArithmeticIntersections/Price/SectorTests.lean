module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BudUpper

import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Leg
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# The first tape sector tests

Use the slit word comparison then the Tests laws. Thin windows
are activated by fitting the worst-case slab at the fixed prime;
the tests themselves contain no slab factor.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open ArithmeticGeometry.Langlands

open First Digit

variable {o : OrdFrame} {T : PlaceTower}
  {n : ℕ} {F : GField} {p : Nat.Primes} {M : Machine o T}
  {m : o.Axes} {W : o.Width}

lemma through_norm (h : F ≤ T.K n) (v : AbovePrime (T.K n) p) :
    PlaceNorm (v.1.restrict (GField.incl h)) (through T h v) := by
  have t : PlaceNorm v.1 ((algebraMap (QpBar p) (Cp p)).comp (T.emb p n v).toRingHom) := by
    intro x
    rw [RingHom.comp_apply, norm_algebraMap']
    exact T.norm_cast _ v x
  exact t.restrict (GField.incl h)

open Filter _root_.Topology

/-- Approaching the last window from below suffices. -/
lemma endpoint {I : Type} {s : I → ℝ} {R : AR s} (S : R.Stationary)
    (v : I) {X : R.C} (U V : Sb (R.gen X)) {a b : ℝ}
    (h : ∀ t, 0 ≤ t → t < b-a → R.sp v U 0 t ≤ R.sp v V 0 t) :
    R.sp v U a b ≤ R.sp v V a b := by
  rw [← inf_eq_left]
  refine eq_of_le_of_rk_ge inf_le_left ?_
  rw [R.rk_sp]
  rcases le_or_gt (b-a) 0 with he|he
  · rw [max_eq_right he,zero_mul]
    exact rk_bot.symm.trans_le (rk_mono bot_le)
  rw [max_eq_left he.le]
  have ht : Tendsto (fun t => t * rk U) (𝓝[<] (b-a)) (𝓝 ((b-a) * rk U)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  apply le_of_tendsto ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds he), self_mem_nhdsWithin] with t ht hte
  have ht : 0 ≤ t := le_of_lt ht
  have hte : t < b-a := hte
  simpa only [inf_eq_left.mpr (h t ht hte), R.rk_sp, sub_zero, max_eq_left ht] using
    S.sp_inf_len_mono v U V (show t - 0 ≤ b-a by simpa using hte.le)


variable {h : F ≤ T.K n} {v : AbovePrime (T.K n) p}
  {fit : ℝ → Profile F.G → Prop} {ok : Profile F.G → Prop}
  {w : FinPlace F}

/-- Sees at shorter durations yields crossing. -/
lemma sees_end (tt : M.Tests h v fit) {f e : Profile F.G}
    (hf : f.Step) (he : e.Step) (hu : fit W.w f) (hv : fit W.w e)
    {a b : ℝ}
    (hs : ∀ t, 0 ≤ t → t < b-a → Sees o (through T h v) f e t) :
    M.sp n v.1 (M.slot F m W f) a b ≤ M.sp n v.1 (M.slot F m W e) a b :=
  endpoint (M.shift n) v.1 _ _ fun t ht hd =>
    tt.cross hf he hu hv ht (by simpa using hs t ht hd)

private lemma face (ms : M.Slots)
    {f : Profile F.G} (hf : f.Step) (hm : f.mass ≤ W.w) {H : ℝ} (hH : 0 ≤ H) :
    rk (M.sp n v.1 (M.slot F m W f) 0 H) = H * (m.r F * f.mass) :=
  ((M.ar n).rk_sp v.1 (M.slot F m W f) 0 H).trans <| by
    rw [sub_zero, max_eq_left hH, ms.slot_rank hf, min_eq_right hm]

section

variable (ms : M.Slots) (tt : M.Tests h v fit)
  (good : ∀ {f e}, ok f → e ≤ f → fit W.w e ∧ e.mass ≤ W.w)

include ms tt good

private lemma to_match {c d : Profile F.G} {B : ℝ}
    (hc : c.Step) (hd : d.Step)
    (matchable : ∀ f t, 0 ≤ t → t < B →
      Sees o (through T h v) (f + c) (f + d) t) :
    MatchTest (m.r F) ok (sector1 M F m W v.1) c d B := by
  intro f hf u z H hH hle
  have hf' := hf.add hc
  obtain ⟨hu,hm⟩ := good u le_rfl
  have e := sees_end (m := m) tt hf' (hf.add hd) hu (good z le_rfl).1
    (a := 0) (b := H) fun t ht hd => matchable f t ht (hd.trans_le (by simpa using hle))
  rw [sector1, inf_eq_left.mpr e, face ms hf' hm hH]

private lemma to_bound {c d : Profile F.G} {B : ℝ}
    (hc : c.Step) (hd : d.Step)
    (cheap : ∀ f : Profile F.G, f.Step → ∀ H, 0 ≤ H →
      printLimit (through T h v) o (f + c) (f + d) H ≤
        printLimit (through T h v) o f f H + F.d * B) :
    BoundTest (m.r F) ok (sector1 M F m W v.1) c d B := by
  intro f hf u H hH
  have h1 : f ≤ f+c := le_add_of_nonneg_right (fun _ => Profile.nonneg ..)
  have h2 : f+c ≤ f+c+d := le_add_of_nonneg_right (fun _ => Profile.nonneg ..)
  obtain ⟨hu,hm⟩ := good u (h1.trans h2)
  have hj := (good u (sup_le h2 (add_le_add h1 (le_refl d)))).1
  have e := tt.meet (m := m) hf hf (W := W) (by simpa using hu) hH
  rw [inf_idem,face ms hf hm hH,sub_zero] at e
  rw [sector1, tt.meet (hf.add hc) (hf.add hd) hj hH, sub_zero,e]
  refine (mul_le_mul_of_nonneg_left (cheap f hf H hH) m.nonneg).trans ?_
  rw [mul_add,← mul_assoc m.ρ]
  exact le_rfl

variable [BoxBranchAPI]

lemma sector_tests (hp : PlaceNorm w (through T h v)) :
    PairApex (m.r F) (logP p) (coeff w) ok (sector1 M F m W v.1) ∧
    BlocksMatch (m.r F) (logP p) (coeff w) ok (sector1 M F m W v.1) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x ℓ g g' j a b hl hw hne ha hb
    refine to_bound ms tt good (step_leg ..) (step_leg ..) (fun f hf H hH => ?_)
    refine (print_aligned tt.printValid hp hl.le hw hne ha hb hf hH).trans ?_
    rw [← F.card_G]
    have hcard : 0 < (Nat.card F.G : ℝ) := by exact_mod_cast Nat.card_pos
    exact le_of_eq (by field_simp)
  · intro x ℓ y ℓ' g g' a b _ _ _ _ hs ha hb
    refine to_bound ms tt good (step_leg ..) (step_leg ..) (fun f hf H hH => ?_)
    rw [print_separated _ _ hs ha hb,mul_zero,add_zero]
  · intro x ℓ g g' j a b _ hw _ ha hb
    refine to_match ms tt good (step_leg ..) (step_leg ..) (fun f t ht hd => ?_)
    rw [leg, leg, add_right_comm x]
    exact sees_single hp o f ha (ha.trans hb) (by simpa using hw) hd
  · intro S x ℓ A B j a b k _ hw hA hB hc ha hb hw'
    refine to_match ms tt good (Profile.step_bar ..) (Profile.step_bar ..) (fun f t ht hd => ?_)
    rw [add_right_comm x (↑j * _)]
    have hk : 0 ≤ k := (pos_of_mul_pos_right (pos_of_mul_pos_right
      (ht.trans_lt hd) (sub_nonneg.mpr hw')) (Real.exp_pos _).le).le
    exact sees_blocks hp o f hA hB hc hk ha hb (by simpa using hw) hd

end

theorem first_tests [BoxBranchAPI] : FirstTests where
  thin {o T M} n {m W} hm _ hw := by
    intro v _ d hd
    have hl := logP_pos v.p
    obtain ⟨N,hN⟩ := exists_nat_gt (d / logP v.p)
    let B := W.w / (N * logP v.p)
    have hN' : 0 < (N:ℝ) := (div_pos hd hl).trans hN
    have hB : 0 < B := by unfold B; positivity
    refine ⟨B,hB,fun x => ?_⟩
    let z : AbovePrime (T.K n) v.p := ⟨v,rfl⟩
    have hp : PlaceNorm v (through T le_rfl z) := by
      simpa [GField.incl,FinPlace.restrict_id,z] using through_norm le_rfl z
    refine (sector_tests hm.toSlots (hm.activated le_rfl z) ?_ hp).1
    intro f e hf he
    have hs : f ≤ .slab x (x+d) B := by
      intro t
      by_cases hz : f t = 0
      · rw [hz]
        exact Profile.nonneg ..
      rw [Profile.slab,Profile.bar_mem .univ _ (show t ∈ _ from
        ⟨(hf.2 t).2 hz,trivial⟩)]
      exact (hf.2 t).1.trans (le_max_left ..)
    have hw : x + d - x ≤ N * logP v.p := by simpa using (div_le_iff₀ hl).mp hN.le
    refine ⟨⟨⟨x,x+d,B,N,hB.le,hw,he.trans hs⟩,?_⟩,
      (Profile.mass_le_mass he).trans hf.1.le⟩
    change ↑N * (B * logP v.p) ≤ W.w
    unfold B
    exact le_of_eq (by field_simp)
  thick h _ _ hm _ _ := by
    intro v
    dsimp only
    rw [FinPlace.p_restrict]
    refine sector_tests hm.toSlots (hm.tests h ⟨v,rfl⟩) ?_ (through_norm h ⟨v,rfl⟩)
    intro f e hf he
    exact and_self_iff.mpr ((Profile.mass_le_mass he).trans hf)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
