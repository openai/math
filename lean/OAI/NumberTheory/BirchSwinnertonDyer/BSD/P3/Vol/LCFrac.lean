module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CompactLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]


open Filter
open scoped Topology
variable {X Y : P.RAb}

private lemma growth (ε : ℝ) (hε : 0 < ε) (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    ∀ᶠ t in atTop, ENNReal.ofReal (Real.sqrt t) + C ≤ ENNReal.ofReal (ε*t) := by
  filter_upwards [eventually_ge_atTop (C.toReal / (ε/2)),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (1/(ε/2))),
    eventually_ge_atTop 0] with t ht ht' ht0
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have a := mul_le_mul_of_nonneg_right ((div_le_iff₀' (half_pos hε)).mp ht') (Real.sqrt_nonneg t)
  rw [mul_assoc, Real.mul_self_sqrt ht0] at a
  linarith [(div_le_iff₀' (half_pos hε)).mp ht]

/-- Extend along a mono, using an exhaustion by slowly growing
subgroups for the large balls. -/
lemma Gauge.IsLC.extend_gauge {B : Gauge X} (hB : B.IsLC)
    (hX : LCCompact X) (i : X ⟶ Y) [Mono i]
    (L : ℝ → Y.Part) (hm : Monotone L) (hg : ∀ t, (L t).IsGroup)
    (hi : ∀ t, Part.image ⊤ i ≤ L t) (he : (⨆ t, L t) = ⊤)
    (hc : ∀ t, h (L t) (Part.image ⊤ i) ≤ ENNReal.ofReal (Real.sqrt t)) :
    ∃ C : Gauge Y, C.IsLC ∧ ∀ r, C.ball r =
        if r < 1 then (B.ball r).image i else L r := by
  let ball (r : ℝ) := if r < 1 then (B.ball r).image i else L r
  have hb r : ball r ≤ L r := by
    unfold ball
    split_ifs
    · exact (Part.image_mono _ le_top).trans (hi r)
    · exact le_rfl
  let b : Balls Y := {
    ball
    ball_nonpos hr := by simp [ball,hr.trans_lt zero_lt_one,B.ball_nonpos hr]
    neg_ball r := by
      unfold ball
      split_ifs
      · rw [← Part.image_neg, B.neg_ball]
      · exact (hg r).neg_eq
    add_ball {r s} hr hs := by
      by_cases h : r+s < 1
      · have hr' : r < 1 := by linarith
        have hs' : s < 1 := by linarith
        simpa [ball,h,hr',hs',Part.image_add] using Part.image_mono i (B.add_ball hr hs)
      · refine (add_le_add ((hb r).trans (hm (le_add_of_nonneg_right hs)))
          ((hb s).trans (hm (le_add_of_nonneg_left hr)))).trans ?_
        rw [(hg _).add_self]
        simp [ball,h]
    sep := by
      apply bot_unique
      intro U y hy
      simp only [Part.iInf_apply] at hy
      have hv := hy (1/2) (by norm_num)
      unfold ball at hv
      rw [_root_.ite_eq_left (by norm_num), Part.image_apply_of_mono] at hv
      obtain ⟨x,_,rfl⟩ := hv
      suffices x = 0 by simp [this]
      apply B.eq_zero
      intro r hr
      obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hr zero_lt_one)
      apply B.mono_mem (lt_min_iff.mp ht').1.le
      rw [← Part.preimage_image_of_mono (B.ball t) i, Part.preimage_apply]
      simpa [ball,(lt_min_iff.mp ht').2] using hy t ht
    exhaust := top_unique (he.ge.trans (iSup_le fun t =>
      le_iSup_of_le (max t 1) (by simpa [ball] using hm (le_max_left t 1)))) }
  have c : b.Complete := b.complete_of_small B i zero_lt_one (by intro r hr; exact _root_.ite_eq_left hr)
  let C : Gauge Y := ⟨b,c⟩
  refine ⟨C,?_,fun _ => rfl⟩
  intro s hs ε hε
  obtain ⟨r,hr,h⟩ := exists_between (lt_min hs zero_lt_one)
  filter_upwards [growth ε hε _ ((hB.compact_iff hr).mp hX)] with t ht
  have eq : C.ball r = (B.ball r).image i := _root_.ite_eq_left (lt_min_iff.mp h).2
  refine (h_mono (hb t) (C.ball_mono (lt_min_iff.mp h).1.le)).trans ?_
  rw [eq]
  refine (h_triangle _ (Part.image ⊤ i) _).trans ((add_le_add (hc _) ?_).trans ht)
  exact h_image_le ..

lemma LCCompact.extend (hX : LCCompact X) (i : X ⟶ Y) [Mono i]
    (S : ℕ → Y.Part) (hm : Monotone S) (hg : ∀ n, (S n).IsGroup)
    (hi : S 0 = Part.image ⊤ i) (he : (⨆ n, S n) = ⊤)
    (hc : ∀ n, h (S n) (S 0) ≠ ⊤) :
    LC Y ∧ LCDiscrete (cokernel i) := by
  let w n := h (S n) (S 0)
  let R (t : ℝ) := ENNReal.ofReal (Real.sqrt t)
  let L (t : ℝ) := ⨆ n : {n // w n ≤ R t}, S n
  obtain ⟨B,hB⟩ := hX.lc
  have lm : Monotone L := by
    intro t t' h
    have h' : R t ≤ R t' := ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h)
    exact iSup_le fun n => le_iSup (fun n : {n // w n ≤ R t'} => S n)
      ⟨_, n.2.trans h'⟩
  have lg t : (L t).IsGroup :=
    Part.IsGroup.iSup (fun _ => hg _) (fun a b => (le_total a.1 b.1).elim
      (fun h => ⟨b,hm h,le_rfl⟩) (fun h => ⟨a,le_rfl,hm h⟩))
  have li t : Part.image ⊤ i ≤ L t := by
    rw [← hi]; exact le_iSup (fun n : {n // w n ≤ R t} => S n) ⟨0, by simp [w]⟩
  have le : (⨆ t, L t) = ⊤ := by
    refine top_unique (he.ge.trans (iSup_le fun n => le_iSup_of_le ((w n).toReal^2) ?_))
    have hh : w n ≤ R ((w n).toReal^2) := by
      rw [show R _ = ENNReal.ofReal (Real.sqrt ((w n).toReal ^ 2)) from rfl,
        Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hc n)]
    exact le_iSup_of_le ⟨_,hh⟩ le_rfl
  have lc t : h (L t) (Part.image ⊤ i) ≤ R t := by
    unfold L; rw [← hi, h_iSup]
    exact iSup_le fun n => n.2
  obtain ⟨C,hC,h⟩ := hB.extend_gauge hX i L lm lg li le lc
  have hq := (hC.lc.closed_image_iff i).mp (hX.closed_image hC.lc i)
  refine ⟨hC.lc,hq.discrete_iff.mpr ?_⟩
  have hv := hC.finiteVol_image_ball hq (cokernel.π i) (by norm_num : (0:ℝ)<1/2)
  rw [h, _root_.ite_eq_left (by norm_num), ← Part.image_comp, cokernel.condition] at hv
  have ez : ∀ (A : X.Part), A.image (0 : X ⟶ Limits.cokernel i) = ⊥ := fun _ =>
    bot_unique (Part.image_le_iff.mpr (by intro U x hx; simp))
  rw [ez] at hv; exact hv.1

omit [P.Saturated] in
lemma h_top_image_nsmul (X : P.RAb) (n : ℕ) :
    h ⊤ (Part.image ⊤ (n • 𝟙 X)) = (Adic.Red n X).entropy := by
  have ex : ExactPair (n • 𝟙 X) (Adic.mk n X) := ExactPair.cokernel _
  have he : imageSubobject (n • 𝟙 X) = kernelSubobject (Adic.mk n X) :=
    (ShortComplex.exact_iff_image_eq_kernel _).mp ex.exact
  rw [← Subobject.part_image, he, Subobject.part_kernel, ← h_image, Part.image_top]
  rfl

omit [P.Saturated] in
lemma exhaust_frac (X : P.RAb) (p : Option ℕ) :
    (⨆ n, Part.image ⊤ (Frac.ι_n p X n)) = ⊤ := by
  refine top_unique ?_
  intro U x _
  rw [Part.iSup_apply]
  apply ((isFilteredColimit (colimit.isColimit (Frac.tower p X))).surj x).mono
  rintro V f ⟨n,y,hy⟩
  change Frac.ι_n p X n y = _ at hy
  exact ⟨n, hy ▸ Part.mem_image _ (Part.top_apply y)⟩

lemma LCCompact.extend_frac (hX : LCCompact X) {p : Option ℕ}
    (hfin : ∀ n, LCFinite (Adic.Red (Frac.mult p n) X))
    (hm : ∀ n, Mono (Frac.mult p n • 𝟙 X)) :
    LC (Frac.obj p X) ∧ LCDiscrete (cokernel (Frac.ι p X)) := by
  let S (n : ℕ) := Part.image ⊤ (Frac.ι_n p X n)
  have succ n : S n =
      (Part.image ⊤ (Frac.mult p n • 𝟙 X)).image (Frac.ι_n p X (n+1)) := by
    rw [← Part.image_comp, Preadditive.nsmul_comp, Category.id_comp, Frac.ι_n_succ]
  have : Mono (Frac.ι p X) := Frac.mono_ι hm
  refine hX.extend _ S (monotone_nat_of_le_succ fun n => ?_) (fun n => ?_) rfl
    (exhaust_frac X p) ?_
  · rw [succ]
    exact Part.image_mono _ le_top
  · exact Part.IsGroup.image Part.IsGroup.top _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨?_,ih⟩) (h_triangle _ (S n) _)
    rw [succ n]
    apply ne_top_of_le_ne_top _ (h_image_le ..)
    rw [h_top_image_nsmul]
    exact hfin n

lemma LCCompact.lc_frac {p : ℕ} (hX : LCCompact X)
    (hfin : LCFinite (Adic.Red p X)) [hm : Mono (p • 𝟙 X)] :
    LC (Frac.obj (some p) X) :=
  (hX.extend_frac (p := some p) (fun _ => hfin) (fun _ => hm)).1

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
