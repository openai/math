module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeriesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RadicalArithImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecificLimits.Normed


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed

open BSD.Common BSD.P2 AlgebraicGeometry PowerSeries

private lemma tamed {A : Type} [CommRing A] [Algebra Qbar A]
    (ht : Algebra.trdeg Qbar A = 1)
    (i : A →ₐ[Qbar] Qbar⟦X⟧) {d : ℕ} (hd : 0 < d) (w : A) (hw : i w = X ^ d) (a : A) :
    Eisenstein.Tame (i a) := by
  suffices alg : IsAlgebraic Eisenstein.poly (i a) from Eisenstein.of_algebraic alg
  by_contra ha
  have : AlgebraicIndependent Qbar (fun o : Option Unit => o.elim a (fun _ => w)) := by
    apply AlgebraicIndependent.of_comp i
    rw [show i ∘ _ = (fun o : Option Unit => o.elim (i a) (fun _ => i w))
      from funext fun | none | some _ => rfl, hw]
    rw [AlgebraicIndependent.option_iff, algebraicIndependent_unique_type_iff]
    refine ⟨Transcendental.pow ?_ hd, fun h =>
      ha (h.tower_top_of_subalgebra_le (Algebra.adjoin_le ?_))⟩
    · rintro ⟨p,hp,h⟩
      apply hp
      rw [show Polynomial.aeval (R := Qbar) X = Polynomial.coeToPowerSeries.algHom Qbar from
        Polynomial.algHom_ext (by simp)] at h
      simpa using h
    · rintro _ ⟨_,rfl⟩
      exact pow_mem Eisenstein.X_mem _
  have := this.cardinalMk_le_trdeg
  simp [ht] at this

variable {K : Type} [NormedField K]

def Cap (f : K⟦X⟧) (b : ℝ) : Prop :=
  ∀ n : ℕ, ‖coeff n f‖ ≤ b ^ (n + 1)

lemma Cap.mono {f : K⟦X⟧} {a b : ℝ} (h : Cap f a) (hab : a ≤ b) :
    Cap f b := by
  have ha : 0 ≤ a := by simpa using (norm_nonneg _).trans (h 0)
  intro n
  exact (h _).trans (by gcongr)

lemma Cap.converges {f : K⟦X⟧} {b : ℝ} (h : Cap f b) (hb : 0 < b) :
    DiskSeries.Converges f b⁻¹ := by
  intro t ht ht'
  have hm : b*t < 1 := by rwa [mul_comm, ← lt_div_iff₀ hb, one_div]
  refine ((summable_geometric_of_lt_one (mul_nonneg hb.le ht) hm).mul_left b)
    |>.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg ht n)) ?_
  intro n
  rw [mul_pow, ← mul_assoc, ← pow_succ']
  gcongr
  apply h

def chip (p : Pole) (v : AbsPlace) := Real.exp (p (.inl v))

lemma one_le_chip {p : Pole} (hp : 0 ≤ p) (v : AbsPlace) :
    1 ≤ chip p v := Real.one_le_exp (hp _)

private lemma union {ι : Type*} [Fintype ι] (f : ι → Qbar⟦X⟧)
    (hf : ∀ i, SeriesGrowth (f i)) :
    ∃ p : Pole, 0 ≤ p ∧ ∀ i v n,
      AbsPlace.abs v (coeff n (f i)) ≤ (chip p v) ^ (n+1) := by
  choose p _ h0 h using hf
  refine ⟨∑ i, p i, Finset.sum_nonneg fun i _ => h0 i, fun i v n => (h i v n).trans ?_⟩
  rw [chip, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  have hle := Finset.single_le_sum (f := p) (fun i _ => h0 i) (Finset.mem_univ i)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle _) (by positivity))

variable {Y : Sch Qbar}

/-- Partial scalar observable (regular function on U). -/
structure Pitch (U : Y.OpenSub) where
  val : ∀ {A : Type} [CommRing A] {f : Qbar →+* A} (x : Y.pt f), U.contains x → A
  transfer : ∀ {A B : Type} [CommRing A] [CommRing B] {f : Qbar →+* A} {g : Qbar →+* B}
    {x : Y.pt f} {y : Y.pt g} (hx : U.contains x) (hy : U.contains y)
    (i : A →+* B) (hi : i.comp f = g),
    Y.map i hi x = y → i (val x hx) = val y hy

variable {U : Y.OpenSub}

/-- An arc realization on the analytic disk (at the scheme level). -/
structure Sound (U : Y.OpenSub) (α : Y.pt (C : Qbar →+* Qbar⟦X⟧))
    (e : Qbar →+* K) (r : ℝ) where
  pt : Y.pt ((algebraMap K (DiskSeries K r)).comp e)
  inside : U.contains pt
  agrees :
    Y.map DiskSeries.val.toRingHom
      (show _ = C.comp e from RingHom.ext fun x => (DiskSeries.val (r := r)).commutes (e x)) pt =
      Y.map (map e) (show (map e).comp C = C.comp e from RingHom.ext fun x => map_C e x) α

variable {α : Y.pt (C : Qbar →+* Qbar⟦X⟧)} {e : Qbar →+* K} {r : ℝ}

lemma Sound.val (s : Sound U α e r) (hα : U.contains α) (w : Pitch U) :
    (w.val s.pt s.inside).val = map e (w.val α hα) := by
  have hmap : (map e).comp C = C.comp e := RingHom.ext fun x => map_C e x
  have hm := U.contains_map hα _ hmap
  exact (w.transfer s.inside hm _ _ s.agrees).trans (w.transfer hα hm _ hmap rfl).symm

private lemma lift_sound {c : Y.AffChart}
    (hc : c.contains α) (hu : U.contains c.pt)
    (h : ∀ x, DiskSeries.Converges (map e (c.lift hc x)) r) :
    Nonempty (Sound U α e r) := by
  let j : c.S →+* DiskSeries K r :=
    ((map e).comp (c.lift hc)).codRestrict (DiskSeries.algebra K r) h
  have hj : j.comp c.a = (algebraMap _ _).comp e := by
    refine RingHom.ext fun x => DiskSeries.val_injective ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.commutes]
    exact (congrArg (map e) (DFunLike.congr_fun (c.lift_a hc) x)).trans (map_C e x)
  refine ⟨⟨_, U.contains_map hu j hj, ?_⟩⟩
  nth_rw 1 [← c.map_lift hc]
  rw [Y.map_map, Y.map_map]
  rfl

variable [AlgebraicGeometry.IsIntegral Y.scheme.left] [LocallyOfFiniteType Y.scheme.hom]

private lemma chart_growth (hdim : Y.dim = 1) {c : Y.AffChart}
    (hc : c.contains α) (hu : U.contains c.pt) (hα : U.contains α)
    {d : ℕ} (hd : 0 < d) (w : Pitch U) (hw : w.val α hα = X ^ d)
    (x : c.S) :
    Eisenstein.Tame (c.lift hc x) := by
  let := c.a.toAlgebra
  have : Nontrivial c.S := (c.lift hc).domain_nontrivial
  have : Algebra.FiniteType Qbar c.S := c.finiteType
  have ht : Algebra.trdeg Qbar c.S = 1 := by
    obtain ⟨n,hn,hm⟩ := Dimension.trdeg_dim_exists Qbar c.S
    rw [c.dim, hdim] at hm
    have : 1 = n := by exact_mod_cast hm
    rw [hn, ← this, Nat.cast_one]
  let i : c.S →ₐ[Qbar] Qbar⟦X⟧ :=
    { c.lift hc with commutes' := DFunLike.congr_fun (c.lift_a hc) }
  apply tamed ht i hd (w.val c.pt hu) _ x
  exact (w.transfer hu hα _ _ (c.map_lift hc)).trans hw

open Filter

/-- A single adelic cost for the arc and any specified finite list. -/
theorem vibrato (hdim : Y.dim = 1) (hα : U.contains α)
    {d : ℕ} (hd : 0 < d) (w : Pitch U) (hw : w.val α hα = X ^ d)
    (list : Finset (Pitch U)) :
    (∀ f : Pitch U, ∀ᶠ F in atTop, SeriesAtLevel (f.val α hα) F) ∧
    ∃ p : Pole, 0 ≤ p ∧
      ∀ {F : Type} [NormedField F] (i : Qbar →+* F) (v : AbsPlace),
        (∀ x, ‖i x‖ = v.abs x) →
        (∀ f ∈ list, Cap (map i (f.val α hα)) (chip p v)) ∧
        (∀ r ≤ (chip p v)⁻¹, Nonempty (Sound U α i r)) := by
  classical
  obtain ⟨c,hc,hle⟩ := Sch.exists_affChart_le ((U.contains_local _).mp hα)
  have hc := (c.contains_iff _).mpr hc
  have hu : U.contains c.pt := (U.contains_iff _).mpr hle
  let := c.a.toAlgebra
  have : Algebra.FiniteType Qbar c.S := c.finiteType
  obtain ⟨s,hs⟩ := this.out
  let select : ↥s ⊕ ↥list → c.S := Sum.elim (·.val) (fun f => f.val.val c.pt hu)
  obtain ⟨p,hp,h⟩ := union (fun a => c.lift hc (select a))
    (fun _ => (chart_growth hdim hc hu hα hd w hw _).1)
  constructor
  · intro f
    rw [← f.transfer hu hα _ _ (c.map_lift hc)]
    exact (chart_growth hdim hc hu hα hd w hw _).2
  refine ⟨p, hp, ?_⟩
  intro F _ i v hi
  have cap (a) : Cap (map i (c.lift hc (select a))) (chip p v) := by
    intro n
    rw [coeff_map, hi]
    exact h a v n
  constructor
  · intro f hf
    rw [← f.transfer hu hα _ _ (c.map_lift hc)]
    exact cap (.inr ⟨f,hf⟩)
  · intro r hr
    apply lift_sound hc hu
    intro x
    have hx : x ∈ Algebra.adjoin Qbar (s : Set c.S) := hs.symm ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact ((cap (.inl ⟨x,hx⟩)).converges (zero_lt_one.trans_le (one_le_chip hp v))).mono hr
    | algebraMap x =>
      rw [show c.lift hc (algebraMap Qbar c.S x) = C x from
        DFunLike.congr_fun (c.lift_a hc) x, map_C]
      exact DiskSeries.converges_C _
    | add _ _ _ _ ih ih' =>
      rw [map_add,map_add]
      exact ih.add ih'
    | mul _ _ _ _ ih ih' =>
      rw [map_mul,map_mul]
      exact ih.mul ih'

/-! Two shrinking lemmas over ultrametric fields. We can use the radius
`(b^5)⁻¹` if at least `1/b` is detected in a leading coefficient of
order ≤ 2. This allows `b=1` (`x` runs over the *open* disk). -/

open Filter IsUltrametricDist

variable {b : ℝ}

private lemma tail {m n : ℕ} {z t : ℝ}
    (hb : 1 ≤ b) (ht : 0 ≤ t) (hs : t < (b ^ 5)⁻¹)
    (hz : b⁻¹ ≤ z) (hm : m ≤ 2) (hmn : m < n) :
    b ^ (n + 1) * t ^ (n - m) < z := by
  have pb := zero_lt_one.trans_le hb
  calc
    _ < b ^ (n + 1) * (b ^ 5)⁻¹ ^ (n - m) := by
      gcongr; omega
    _ ≤ b⁻¹ := by
      rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) pb,
        ← pow_succ, one_mul]
      gcongr; omega
    _ ≤ _ := hz

variable [IsUltrametricDist K]

private lemma dominant {f : ℕ → K} {x : K} (h : HasSum f x)
    (i : ℕ) (hi : 0 < ‖f i‖) (hf : ∀ j ≠ i, ‖f j‖ < ‖f i‖) :
    ‖x‖ = ‖f i‖ := by
  apply tendsto_nhds_unique_of_eventuallyEq (h.norm) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop {i}] with s hs
  have aux : ‖∑ j ∈ s.erase i, f j‖ < ‖f i‖ := by
    refine Finset.sum_induction _ (fun x => ‖x‖ < ‖f i‖) (fun _ _ a b =>
      (norm_add_le_max ..).trans_lt (max_lt a b)) (by simpa using hi) ?_
    intro j hj
    exact hf j (Finset.mem_erase.mp hj).1
  rw [← Finset.add_sum_erase s _ (hs (Finset.mem_singleton_self i))]
  generalize ∑ j ∈ s.erase i, f j = a at aux ⊢
  apply le_antisymm ((norm_add_le_max ..).trans (max_le le_rfl aux.le))
  have := norm_add_le_max (f i + a) (-a)
  rw [add_neg_cancel_right, norm_neg] at this
  exact (le_max_iff.mp this).resolve_right aux.not_ge

variable [CompleteSpace K]

lemma Cap.ultra {f : DiskSeries K r} (h : Cap f.val b) (hb : 1 ≤ b)
    {m : ℕ} (hm : m ≤ 2)
    (low : ∀ i < m, coeff i f.val = 0)
    (lead : b⁻¹ ≤ ‖coeff m f.val‖)
    {x : K} (hx : ‖x‖ < r) (hs : ‖x‖ < (b ^ 5)⁻¹) :
    ‖DiskSeries.eval x hx f‖ = ‖coeff m f.val‖ * ‖x‖ ^ m := by
  by_cases hx' : x = 0
  · subst x
    cases m with
    | zero => simp
    | succ m =>
      have := low 0 (by omega)
      simp at this
      simp [this]
  have hp := (inv_pos.mpr (zero_lt_one.trans_le hb)).trans_le lead
  have hx0 := norm_pos_iff.mpr hx'
  rw [← norm_pow, ← norm_mul]
  refine dominant (f.hasSum_eval x hx) m (by rw [norm_mul,norm_pow]; positivity) ?_
  intro n hn
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  rcases lt_or_gt_of_ne hn with hn|hn
  · rw [low n hn, norm_zero,zero_mul]
    positivity
  · calc
      _ ≤ b ^ (n+1) * ‖x‖ ^ n := by gcongr; apply h
      _ = (b ^ (n+1) * ‖x‖ ^ (n-m)) * ‖x‖ ^ m := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le]
      _ < _ := by
        gcongr
        exact tail hb (norm_nonneg x) hs lead hm hn

lemma Cap.ultra_inj {f : DiskSeries K r} (h : Cap f.val b) (hb : 1 ≤ b)
    (lead : b⁻¹ ≤ ‖coeff 1 f.val‖)
    {x y : K} {hx : ‖x‖ < r} {hy : ‖y‖ < r}
    (hs : ‖x‖ < (b ^ 5)⁻¹) (hs' : ‖y‖ < (b ^ 5)⁻¹)
    (he : DiskSeries.eval x hx f = DiskSeries.eval y hy f) :
    x = y := by
  by_contra hn
  have hp := (inv_pos.mpr (zero_lt_one.trans_le hb)).trans_le lead
  have pd := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let t := max ‖x‖ ‖y‖
  have tx : ‖x‖ ≤ t := le_max_left ..
  have ty : ‖y‖ ≤ t := le_max_right ..
  have pt := (norm_nonneg _).trans tx
  have powers (i : ℕ) : ‖x ^ (i+1) - y ^ (i+1)‖ ≤ t ^ i * ‖x - y‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show x^(i+2)-y^(i+2) = y*(x^(i+1)-y^(i+1)) + x^(i+1)*(x-y) by ring]
      apply (norm_add_le_max ..).trans
      apply max_le
      · rw [norm_mul,pow_succ' t,mul_assoc]
        gcongr
      · rw [norm_mul, norm_pow]
        gcongr
  have hsum := (f.hasSum_eval x hx).sub (f.hasSum_eval y hy)
  simp only [he,sub_self, ← mul_sub] at hsum
  have pos : 0 < ‖coeff 1 f.val * (x^1 - y^1)‖ := by
    rw [pow_one,pow_one,norm_mul]
    positivity
  refine pos.ne ((norm_zero (E := K)).symm.trans (dominant hsum 1 pos ?_))
  rintro (_ | i) hi
  · rw [pow_zero,pow_zero,sub_self,mul_zero,norm_zero]
    exact pos
  rw [norm_mul,norm_mul,pow_one,pow_one]
  calc
    _ ≤ b ^ (i+1+1) * (t^i * ‖x-y‖) := by
      gcongr
      · apply h
      · apply powers
    _ < _ := by
      rw [← mul_assoc]
      gcongr
      exact tail (m := 1) hb pt (max_lt hs hs') lead (by decide) (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed
