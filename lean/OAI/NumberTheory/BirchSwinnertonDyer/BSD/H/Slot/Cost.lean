module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Pane.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Cost and sharp savings
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open H2 SharedCat _root_.CategoryTheory CategoryTheory Limits Real
open scoped Classical ENNReal

variable {σ : Scale} {F : Level}

section
variable (A : Plan σ F) {X Y : CountCat σ}

abbrev weight (v : FPlace F) := F.mass (.finite v)
abbrev cost (x : A.gen.Cut X) := (A.ht x).toReal

lemma paid_pair {x y : A.gen.Cut X} (hx : A.ht x ≠ ⊤) (hy : A.ht y ≠ ⊤)
    (S : Finset (FPlace F)) (d : FPlace F → ℝ)
    (h : ∀ v ∈ S, 0 ≤ d v ∧ A.red v (d v) x ≤ A.red v (d v) y) :
    cost A (x ⊔ y) + (∑ v ∈ S, weight v * d v) * dirDist x y ≤ cost A x + cost A y := by
  have e := A.excess_real (𝟙 X) hx hy S (fun v => max (d v) 0) (fun _ => le_max_right ..)
  simp only [Atlas.loss,Cabinet.pull,Cabinet.push, CategoryTheory.Functor.map_id,
    Subobject.pull_id,Subobject.push_id] at e
  rw [Finset.sum_mul]
  refine le_trans (add_le_add (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    (le_of_eq (Finset.sum_congr rfl ?_))) e
  intro v hv
  obtain ⟨hn,hv⟩ := h v hv
  rw [max_eq_left hn,inf_of_le_left hv,A.size_red v hn,dirDist,mul_assoc,mul_sub (d v)]

@[expose] def Saved (f : X ⟶ Y) (y : A.gen.Cut Y) (v : FPlace F) (b : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ b ≤ D * codim (A.gen.pull f y) -
    codim ((A.loc v D).pull f (A.red v D y))

lemma total_saved (f : X ⟶ Y) {y : A.gen.Cut Y} (hy : A.ht y ≠ ⊤)
    (S : Finset (FPlace F)) (b : FPlace F → ℝ) (hb : ∀ v ∈ S, Saved A f y v (b v)) :
    cost A (A.gen.pull f y) + ∑ v ∈ S, weight v * b v ≤ cost A y := by
  have h (v) : ∃ D : ℝ, 0 ≤ D ∧ (v ∈ S → b v ≤ A.loss v D f ⊤ y) := by
    by_cases hv : v ∈ S
    · obtain ⟨D,hD,h⟩ := hb v hv
      refine ⟨D,hD,fun _ => h.trans_eq ?_⟩
      rw [Atlas.loss,A.red_top v hD,top_inf_eq,top_inf_eq,codim,codim,A.len_loc v hD]
      ring
    · exact ⟨0,le_rfl,fun h => (hv h).elim⟩
  choose d hd hd' using h
  have e := A.excess_real f (Harbor.height_top X) hy S d hd
  rw [top_inf_eq,A.ht_top,ENNReal.toReal_zero,zero_add] at e
  exact le_trans (add_le_add (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hd' v hv) (A.wt_nonneg v))) e

lemma total_weight (F : Level) (p : Nat.Primes) :
    ∃ S : Finset (FPlace F), (∀ v ∈ S, v.p = p) ∧ ∑ v ∈ S, weight v = 1 := by
  refine ⟨Finset.univ.map (Function.Embedding.subtype (fun v => v.below ℚ = ratPlace p)),?_,?_⟩
  · intro v hv
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hv
    change v.1.p = p
    rw [← v.1.p_below ℚ,v.2]
    rfl
  · rw [Finset.sum_map]
    change ∑ v : {v : FPlace F // v.below ℚ = ratPlace p},
      (v.1.localDegree : ℝ) / F.degree = 1
    rw [← Finset.sum_div,← Nat.cast_sum,FPlace.sum_localDegree,FPlace.localDegree_rat,one_mul]
    exact div_self (Nat.cast_ne_zero.mpr F.degree_pos.ne')

lemma total_saved_one (f : X ⟶ Y) {y : A.gen.Cut Y} (hy : A.ht y ≠ ⊤)
    (p : Nat.Primes) (b : ℝ) (hb : ∀ v, v.p = p → Saved A f y v b) :
    cost A (A.gen.pull f y) + b ≤ cost A y := by
  obtain ⟨S,hS,he⟩ := total_weight F p
  simpa only [← Finset.sum_mul,he,one_mul] using
    total_saved A f hy S (fun _ => b) (fun v hv => hb v (hS v hv))

lemma total_saved_plus (f : X ⟶ Y) {y : A.gen.Cut Y} (hy : A.ht y ≠ ⊤)
    (p : Nat.Primes) (b : ℝ) (hb : ∀ v, v.p = p → Saved A f y v b)
    (T : Finset (FPlace F)) (hv : ∀ v ∈ T, p ≠ v.p)
    (e : FPlace F → ℝ) (he : ∀ v ∈ T, Saved A f y v (e v)) :
    cost A (A.gen.pull f y) + ((∑ v ∈ T, weight v * e v) + b) ≤ cost A y := by
  obtain ⟨S,hS,hs⟩ := total_weight F p
  have dj : Disjoint T S :=
    Finset.disjoint_left.mpr fun v h h' => hv v h (hS v h').symm
  have h := total_saved A f hy (T ∪ S) (fun w => if w ∈ T then e w else b)
    (fun w hw => by
      split
      · exact he w ‹_›
      · exact hb w (hS w ((Finset.mem_union.mp hw).resolve_left ‹_›)))
  rw [Finset.sum_union dj,
    Finset.sum_congr (g := fun w => weight w * e w) rfl (fun w hw => by rw [_root_.ite_eq_left hw]),
    Finset.sum_congr (s₁ := S) (g := fun w => weight w * b) rfl (fun w hw => by
      rw [_root_.ite_eq_right (Finset.disjoint_left.mp dj.symm hw)]),
    ← Finset.sum_mul,hs,one_mul] at h
  exact h
end

namespace Harbor

variable {A : Plan σ F} {t : Tariff} (H : Harbor A t)
  (c : Coords σ) {u w : ℝ}

lemma sharp (hu : 0 ≤ u) (B s)
    (hr : codim (H.ker c u B s) = s.units c * B.μ) {h} (hh : Generators s.K h)
    (T : Finset (FPlace F)) (D : FPlace F → ℝ) (hD : 0 ≤ D) :
    cost A (H.ker c u B s) + ∑ v ∈ T, weight v *
      (D v * (s.units c * B.μ) - codim (H.eval v (D v) c u B s)) ≤
        t.price s h B (s.units c) u := by
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset (T.image (·.p))
  have hp' (v) (hv : v ∈ T) : p ≠ v.p := fun e => hp (e ▸ Finset.mem_image_of_mem _ hv)
  obtain ⟨x,hx⟩ := (T.finite_toSet.image (fun v => B.h * logPeriod v.p)).bddAbove
  obtain ⟨w,hw,hwide,ha⟩ := wide_exists (max u x) B p
  obtain ⟨hw',hxw⟩ := max_lt_iff.mp hw
  obtain ⟨_,_,hcost⟩ := H.wide c B hwide s hh
  rw [t.price_diff s h B (s.units c) u w] at hcost
  apply le_of_add_le_add_right
  refine le_trans ?_ hcost
  rw [← H.pull_radix c hu hw'.le p B s,add_assoc]
  refine total_saved_plus A _ (H.finite c (hu.trans hw'.le) B s) p _ ?_ T hp' _ ?_
  · rintro z rfl
    obtain ⟨E,hE,he⟩ := H.savings z c B s u w hu hw'
    exact ⟨E,hE,by rw [H.pull_radix c hu hw'.le,hr,H.red_eq z hE c B ha]; exact le_sub_comm.mp he⟩
  · intro v hv
    have hav : B.Active v.p w := (hx (Set.mem_image_of_mem _ hv)).trans hxw.le
    exact ⟨_,hD v,by rw [H.pull_radix c hu hw'.le,hr,H.red_eq v (hD v) c B hav,
      H.reflects v _ (hD v) c B s u w hu hw'.le p (hp' v hv)]⟩

lemma cost_le (hu : 0 ≤ u) (B s)
    (hr : codim (H.ker c u B s) = s.units c * B.μ) {h} (hh : Generators s.K h) :
    cost A (H.ker c u B s) ≤ t.price s h B (s.units c) u := by
  simpa only [Finset.sum_empty, add_zero] using H.sharp c hu B s hr hh ∅ 0 le_rfl

/-- Height lower test for any cut containing an active box kernel.
The two log-2 setbacks are to fit the smaller tape in the active
range and to compare the digit redirection with the box condition. -/
lemma lower (B : FreqBox) (ha : B.Active two w) (g)
    (X : A.gen.Cut (wire F c w)) (hx : A.ht X ≠ ⊤)
    (h : H.ker c w B (.single F g) ≤ X) :
    exp B.x * (w - 2 * B.h * logPeriod two) * codim X ≤ cost A X := by
  let u := B.h * logPeriod two
  have hau : B.Active two u := le_rfl
  have hu := active_width_nonneg hau
  let D := exp B.x * (w - 2 * B.h * logPeriod two)
  change D * codim X ≤ _
  rcases le_total D 0 with hD|hD
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hD (codim_nonneg _)) ENNReal.toReal_nonneg
  have hr : codim (A.gen.pull (radix F c two u w) X) = codim X := by
    apply full_enlarge _ h
    change codim (A.gen.pull _ _) = _
    rw [H.pull_radix c hu ha,H.codim_active c B ha,H.codim_active c B hau]
  have he (v : FPlace F) (hv : v.p = two) :
      Saved A (radix F c two u w) X v (D * codim X) := by
    have ha' : B.Active v.p w := hv ▸ ha
    have hd : D ≤ B.digitDur v.p (w-u) := by
      apply le_of_eq
      unfold D FreqBox.digitDur u
      rw [hv]
      ring
    refine ⟨D,hD,?_⟩
    have e := H.digit_radix hD c hu ha B ha' hd g
    rw [← H.red_eq v hD c B ha',hv] at e
    have hz : (A.loc v D).pull (radix F c two u w) (A.red v D X) = ⊤ :=
      top_le_iff.mp (Subobject.push_le_iff_le_pull.mp (e.trans (A.red_mono v hD h)))
    rw [hr,hz,codim_top,sub_zero]
  exact le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) (total_saved_one A _ hx two _ he)

/-! ## The high-frequency single test -/

@[expose] def remainder (t : Tariff) (F : Level) (w h l : ℝ) :=
  exp l * (w + h * (t.r (some F) / l)) - (w - 2 * h * logPeriod two)

private lemma single_calc {R z w b P k C L X J Y : ℝ} (hR : 0 ≤ R) (hz : 0 < z) (hb : 0 ≤ b)
    (price : X ≤ k * (z * P)) (low : z * (w-b) * (k-R) ≤ J)
    (match_sum : z * (w + C) ≤ L) (pay : J + L * R ≤ Y + X) :
    C * R ≤ Y / z + k * (P - (w-b)) := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hz]
  linarith only [price,low,pay,mul_le_mul_of_nonneg_right match_sum hR,
    mul_nonneg (mul_nonneg hz.le hb) hR]

lemma single_test (Y : A.gen.Cut (wire F c w)) (hy : A.ht Y ≠ ⊤)
    (B : FreqBox) (ha : B.Active two w) (g)
    (S : Finset (FPlace F)) (d : FPlace F → ℝ)
    {C : ℝ} (hm : exp B.x * (w + C) ≤ ∑ v ∈ S, weight v * d v) :
    let X := H.ker c w B (.single F g)
    (∀ v ∈ S, 0 ≤ d v ∧ A.red v (d v) Y ≤ A.red v (d v) X) →
    C * dirDist Y X ≤ cost A Y / exp B.x +
      c.volume * B.μ * remainder t F w B.h B.len := by
  intro X hd
  let s := Shade.single F g
  have hw := active_width_nonneg ha
  have hx := H.finite c hw B s
  have hu := Shade.units_single c g
  have hr := H.codim_active c B ha s
  have he := Tariff.gens_spec s.K
  refine single_calc (dirDist_nonneg ..) (exp_pos _)
    (mul_nonneg (mul_nonneg (by norm_num) B.pos.le) (logPeriod_pos _).le)
    ?_ ?_ hm (paid_pair A hy hx S d hd)
  · refine (H.cost_le c hw B s hr he).trans ?_
    unfold Tariff.price
    change s.units c = c.volume at hu
    rw [hu]
    have en := add_nonneg hw (mul_nonneg B.pos.le (t.error_pos B he).le)
    have em := B.ν_le_μ_mul_exp
    rw [show exp B.y = exp B.x * exp B.len by rw [← exp_add,FreqBox.len,add_sub_cancel]] at em
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left em c.volume_nonneg) en).trans_eq ?_
    change _ * (w + B.h * (t.r (some F) / B.len)) = _
    ring
  · have hk : codim X = c.volume * B.μ := hr.trans (congrArg (· * _) hu)
    change _ * (_ - dirDist Y X) ≤ _
    rw [← hk,dirDist_eq_codim_sub,sub_sub_cancel]
    exact H.lower c B ha g _ (A.ht_sup_ne_top hy hx) le_sup_right

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor
