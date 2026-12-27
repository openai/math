module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Flow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Honda functional equation: integrality criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Honda

open Common Sch Topology PowerSeries

variable (p : Nat.Primes)

abbrev stride {R : Type*} [CommRing R] : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  expand p p.prop.ne_zero

/-- `p - a σ + σ²` on series, where `σ` takes the variable to the p-th power. -/
def defect (a : ℤ) (s : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  p.val • s - a • stride p s + stride p (stride p s)

/-- Honda condition. -/
def Pass (a : ℤ) (s : ℂ⟦X⟧) : Prop :=
  ∀ k, coeff k (defect p a s) ∈ small p

variable {p} {a : ℤ}

lemma Pass.sub {s t} (h : Pass p a s) (k : Pass p a t) : Pass p a (s-t) := by
  intro i
  have e : defect p a (s-t) = defect p a s - defect p a t := by
    unfold defect; rw [map_sub,map_sub,smul_sub,smul_sub]; abel
  rw [e,map_sub]; exact sub_mem (h i) (k i)

lemma Pass.leading {s} (h : Pass p a s) {n : ℕ} (hn : 0 < n)
    (hl : ∀ i < n, coeff i s = 0) : coeff n s ∈ loc p := by
  have lt : n / p.val < n := Nat.div_lt_self hn p.prop.one_lt
  specialize h n
  rw [defect,map_add,map_sub,map_nsmul,map_zsmul] at h
  simp [stride,coeff_expand,hl _ lt,
    hl _ (lt_of_le_of_lt (Nat.div_le_self (n/p.val) p.val) lt), mem_small,
    mul_div_cancel_left₀ _ (cne p)] at h
  exact h

/-- Comparing to integral test paths suffices for detection. -/
private lemma recover (h : ℂ⟦X⟧) (hne : coeff 1 h ≠ 0)
    (hi : (coeff 1 h)⁻¹ ∈ loc p)
    (test : ∀ t : ℂ → ℂ, AnalyticAt ℂ t 0 → t 0 = 0 →
      jet t ∈ swarm (loc p) → Pass p a (chain h (jet t)))
    {x} (hx : constantCoeff x = 0) (pass : Pass p a (chain h x)) :
    x ∈ swarm (loc p) := by
  apply mem_swarm.mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,hx]
    let s : ℂ⟦X⟧ := mk fun i => if i < n then coeff i x else 0
    have cs : constantCoeff s = 0 := by
      rw [← coeff_zero_eq_constantCoeff,coeff_mk]; simp [hx]
    obtain ⟨t,ht,eq⟩ := jet_exists_of_convergent (s := s) one_ne_zero (by
      apply summable_of_ne_finset_zero (s := Finset.range n)
      intro i hi
      simp only [Finset.mem_range] at hi
      simp [s,hi])
    have hm : jet t ∈ swarm (loc p) := by
      rw [eq,mem_swarm]
      intro i; rw [coeff_mk]; split
      · exact ih i ‹_›
      · exact zero_mem _
    have hd := pass.sub (test t ht (by rw [← constant_jet t,eq,cs]) hm)
    rw [eq] at hd
    have diff (i) (hi : i ≤ n) :
        coeff i (chain h x - chain h s) = coeff 1 h * (coeff i x - coeff i s) := by
      rw [map_sub]
      rcases Nat.eq_zero_or_pos i with rfl|pos
      · rw [coeff_chain hx,coeff_chain cs]; simp [hx,cs]
      · exact coeff_chain_diff _ hx cs i pos (fun j hj => by simp [s,hj.trans_le hi])
    have e := hd.leading (n := n) (by omega) (fun i hi => by
      rw [diff i hi.le]; simp [s,hi])
    rw [diff n le_rfl, coeff_mk,_root_.ite_eq_right (lt_irrefl n), sub_zero] at e
    simpa [inv_mul_cancel_left₀ hne] using mul_mem hi e

/-! ### Frobenius on arcs -/

variable {R A : Type} [CommRing R] [CommRing A] {G : GS ℚ}

def shift (M : GS R) (r : R →+* A) (p : Nat.Primes) :
    M.pt (C.comp r) →+ M.pt (C.comp r) :=
  M.map (stride p).toRingHom (RingHom.ext fun _ => expand_C _ p.prop.ne_zero _)

def checkOp (M : GS R) (r : R →+* A) (p : Nat.Primes) (a : ℤ)
    (t : M.pt (C.comp r)) : M.pt (C.comp r) :=
  let f := shift M r p
  p.val • t - a • f t + f (f t)

local notation "iℂ" => algebraMap ℚ ℂ

namespace Palette

variable (P : Palette G)

/-- What we need from good reduction:
applying the operator to any coordinatewise p-integral arc in the chart
gives an arc with coordinate expansions zero mod p. -/
def Good (p : Nat.Primes) (a : ℤ) : Prop :=
  ∀ t : G.pt (C.comp iℂ), P.c.contains t →
    (∀ i, P.c.coord (P.w i) t ∈ swarm (loc p)) →
    ∀ i n, coeff n (P.c.coord (P.w i) (checkOp G iℂ p a t)) ∈ small p

variable (v : G.Lie)

/-- Integral coordinate expansions. -/
def Whole (p : Nat.Primes) (s : ℂ⟦X⟧) : Prop :=
  ∀ i, chain (P.wave v i) s ∈ swarm (loc p)

lemma Tuned.whole_small {P : Palette G} {v : G.Lie} (hv : P.Tuned v)
    {s : ℂ⟦X⟧} (hc : constantCoeff s = 0) (hs : ∀ i, coeff i s ∈ small p) :
    P.Whole v p s :=
  fun i => mem_swarm.mpr fun n => small_loc p
    (chain_small p (P.wave_zero v i) (fun j => ints_le _ (hv.factorial i j)) hc hs n)

/-- The local integrality criterion attached to v. -/
def Criterion (p : Nat.Primes) (a : ℤ) : Prop :=
  ∀ H : ℂ → ℂ, AnalyticAt ℂ H 0 → H 0 = 0 →
    (P.Whole v p (jet H) ↔ Pass p a (jet H))

variable [G.IsSmooth] {H : ℂ → ℂ}

lemma stamped (ha : AnalyticAt ℂ H 0) (h0 : H 0 = 0) {t}
    (ht : Stamp G (fun z => sail v (H z)) t) :
    P.c.contains t ∧ ∀ i, P.c.coord (P.w i) t = chain (P.wave v i) (jet H) := by
  obtain ⟨hc,k⟩ := ht.chart P.c (by simpa [h0] using P.origin' iℂ)
  exact ⟨hc,fun i => (k _).trans (jet_comp (P.track_analytic ..) ha h0)⟩

lemma check_stamped (ha : AnalyticAt ℂ H 0) (h0 : H 0 = 0) {t}
    (ht : Stamp G (fun z => sail v (H z)) t) (p : Nat.Primes) (a : ℤ) (i) :
    P.c.coord (P.w i) (checkOp G iℂ p a t) =
      chain (P.wave v i) (defect p a (jet H)) := by
  let V (f : ℂ → ℂ) (z : ℂ) := f (z ^ p.val)
  let K (z : ℂ) := p.val • H z - a • V H z + V (V H) z
  have step {f} {t} (h : Stamp G (fun z => sail v (f z)) t) :
      Stamp G (fun z => sail v (V f z)) (shift G iℂ p t) :=
    h.expand p p.prop.ne_zero _
  have hk : Stamp G (fun z => sail v (K z)) (checkOp G iℂ p a t) :=
    (((ht.nsmul p).sub ((step ht).zsmul a)).add (step (step ht))).congr
      (.of_forall fun z => by dsimp [K]; rw [map_add,map_sub,map_nsmul,map_zsmul])
  have u {f} (h : AnalyticAt ℂ f 0) : AnalyticAt ℂ (V f) 0 :=
    AnalyticAt.comp (by simpa [p.prop.ne_zero]) (by fun_prop)
  let k : Desk := p.val • (⟨_,ha⟩ : Desk) - a • (⟨_,u ha⟩ : Desk) + (⟨_,u (u ha)⟩ : Desk)
  have e : jet K = defect p a (jet H) := by
    change inks k = _
    unfold k
    rw [map_add,map_sub,map_nsmul,map_zsmul]
    change p.val • jet H - a • jet (V H) + jet (V (V H)) = _
    rw [show jet (V (V H)) = stride p (jet (V H)) from jet_pulled (u ha) _ p.prop.ne_zero,
      show jet (V H) = stride p (jet H) from jet_pulled ha _ p.prop.ne_zero]; rfl
  rw [← e]
  exact (P.stamped v (H := K) k.prop (by simp [K,V,h0,p.prop.ne_zero]) hk).2 i

variable {P v}

lemma Good.pass (good : P.Good p a) (hv : P.Tuned v)
    (i : Fin P.n) (hne : coeff 1 (P.wave v i) ≠ 0)
    (hi : (coeff 1 (P.wave v i))⁻¹ ∈ loc p)
    (ha : AnalyticAt ℂ H 0) (h0 : H 0 = 0)
    (hw : P.Whole v p (jet H)) : Pass p a (jet H) := by
  obtain ⟨t,ht⟩ := exists_stamp ((analytic_sail v _).comp ha)
  obtain ⟨hc,he⟩ := P.stamped v ha h0 ht
  have hm := good _ hc (fun j => by rw [he]; exact hw j) i
  rw [P.check_stamped v ha h0 ht] at hm
  refine chain_recover _ (P.wave v i) (fun z hz => ?_) (fun u =>
    chain_small p (P.wave_zero v i) (fun n => ints_le _ (hv.factorial i n))) ?_ hm
  · rw [← inv_mul_cancel_left₀ hne z]
    exact mul_small p hi hz
  · rw [defect,map_add,map_sub,map_nsmul,map_zsmul]
    simp [stride,h0]

/-- Traversing a local inverse. -/
lemma inverse [Algebra ℚ P.c.S]
    (hd : Algebra.trdeg ℚ P.c.S ≤ 1)
    (i : Fin P.n) (hne : coeff 1 (P.wave v i) ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, u (P.track v i z) = z) ∧
      coeff 1 (jet u) ≠ 0 ∧ jet u ∈ swarm rats ∧
      ∀ᶠ p in cofinite, P.Whole v p (jet u) := by
  have hf := P.track_analytic v i
  have hn : deriv (P.track v i) 0 ≠ 0 := by rw [← coeff_one_jet]; exact hne
  let u := hf.hasStrictDerivAt.localInverse _ _ _ hn
  have ha : AnalyticAt ℂ u 0 := by simpa [P.track_zero] using hf.analyticAt_localInverse hn
  have hl : ∀ᶠ z in 𝓝 0, u (P.track v i z) = z :=
    hf.hasStrictDerivAt.eventually_left_inverse hn
  have hr : ∀ᶠ z in 𝓝 0, P.track v i (u z) = z := by
    simpa [P.track_zero] using hf.hasStrictDerivAt.eventually_right_inverse hn
  have hz : u 0 = 0 := by simpa [P.track_zero] using hl.self_of_nhds
  have hc : constantCoeff (jet u) = 0 := by simp [hz]
  have e : chain (P.wave v i) (jet u) = X := (jet_comp hf ha hz).symm.trans
    ((jet_congr (g := fun z => z) hr).trans jet_id)
  have rat := swarm_of_chain hc (P.wave_rational v i) hne
    (rats_inv (mem_swarm.mp (P.wave_rational v i) 1)) (e.symm ▸ X_swarm _)
  refine ⟨u,ha,hz,hl,?_,rat,?_⟩
  · apply_fun coeff 1 at e
    rw [coeff_chain hc] at e
    intro h
    simp [Finset.sum_range_succ,h] at e
  obtain ⟨t,ht⟩ := exists_stamp ((analytic_sail v _).comp ha)
  obtain ⟨ht0,k⟩ := P.stamped v ha hz ht
  simp only [P.c.coord_of_contains ht0] at k
  unfold Whole
  refine eventually_all.mpr fun j => ?_
  suffices Guarded (chain (P.wave v j) (jet u)) from this
  rw [← k]
  refine guarded_of_parameter hd _ ⟨P.w i, (k i).trans e⟩ _ ?_
  rw [k]
  exact chain_swarm hc (P.wave_rational v j) rat

lemma Whole.compose {f g : ℂ → ℂ} (hw : P.Whole v p (jet f))
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hm : jet g ∈ swarm (loc p)) :
    P.Whole v p (jet (fun z => f (g z))) := by
  intro i
  have hi := P.track_analytic v i
  unfold wave
  rw [← jet_comp (g := fun z => f (g z)) hi (AnalyticAt.comp (by rwa [hg0]) hg) (by simp [hg0,hf0])]
  rw [jet_comp (f := fun z => P.track v i (f z)) (AnalyticAt.comp (by rwa [hf0]) hf) hg hg0,
    jet_comp hi hf hf0]
  exact chain_swarm (by simp [hg0]) (hw i) hm

lemma Tuned.criterion [Algebra ℚ P.c.S] (hv : P.Tuned v) (hd : Algebra.trdeg ℚ P.c.S ≤ 1) :
    ∀ᶠ p in cofinite, ∀ a, P.Good p a → P.Criterion v p a := by
  obtain ⟨i,hne⟩ := P.wave_nonzero v hv.nonzero
  obtain ⟨u,hu,hu0,left,hu1,hr,hwu⟩ := inverse hd i hne
  filter_upwards [hwu,loc_eventually (rats_inv (mem_swarm.mp hr 1)),
    loc_eventually (rats_inv (mem_swarm.mp (P.wave_rational v i) 1))]
    with p hwu hui hi a good
  have fw := fun H => good.pass (H := H) hv i hne hi
  intro H ha h0
  refine ⟨fw H ha h0,fun pass => ?_⟩
  let x := P.track v i ∘ H
  have hx : AnalyticAt ℂ x 0 := AnalyticAt.comp (by rw [h0]; exact P.track_analytic ..) ha
  have hx0 : x 0 = 0 := by simp [x,h0,P.track_zero]
  have eq : jet (fun z => u (x z)) = jet H :=
    jet_congr ((show Tendsto H (𝓝 0) (𝓝 0) by simpa [ContinuousAt,h0] using ha.continuousAt).eventually left)
  rw [← eq]
  apply hwu.compose hu hu0 hx hx0
  rw [jet_comp hu hx hx0] at eq
  refine recover (jet u) hu1 hui (fun t ht ht0 hm => ?_) (by simp [hx0]) (eq.symm ▸ pass)
  rw [← jet_comp hu ht ht0]
  exact fw _ (AnalyticAt.comp (by rwa [ht0]) ht) (by simp [ht0,hu0]) (hwu.compose hu hu0 ht ht0 hm)

end Palette

/-! ### Translating the condition to Hecke recursions -/

variable {s : ℂ⟦X⟧} {b : ℕ → ℂ}

lemma defect_coeff (p : Nat.Primes) (a : ℤ)
    (e : ∀ n, coeff n s * n = b n) (n : ℕ) :
    coeff (p.val*n) (defect p a s) * n =
    b (p.val*n) - a * b n + (if p.val ∣ n then p.val * b (n/p.val) else 0) := by
  have step (t : ℂ⟦X⟧) : coeff (p.val*n) (stride p t) = coeff n t := by
    rw [stride,coeff_expand,_root_.ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ p.prop.pos]
  rw [defect,map_add,map_sub,map_nsmul,map_zsmul,nsmul_eq_mul,zsmul_eq_mul,
    step,step,← e,← e,Nat.cast_mul,stride,coeff_expand]
  split
  · rw [← e]
    have hh : (p.val : ℂ) * ((n / p.val : ℕ) : ℂ) = n := by
      rw [← Nat.cast_mul,Nat.mul_div_cancel' ‹_›]
    rw [mul_left_comm (p.val : ℂ) _ ((n / p.val : ℕ) : ℂ),hh]
    ring
  · ring


lemma pass_of_hecke (e : ∀ n, coeff n s * n = b n) (hc : constantCoeff s = 0)
    (hb : ∀ n, b n ∈ loc p)
    (recurrence : ∀ n, b (p.val * n) = a * b n - if p.val ∣ n then p.val * b (n/p.val) else 0) :
    Pass p a s := by
  intro k
  by_cases hd : p.val ∣ k
  · obtain ⟨n,rfl⟩ := hd
    by_cases hn : n = 0
    · rw [hn,mul_zero,coeff_zero_eq_constantCoeff,defect,map_add,map_sub,map_nsmul,map_zsmul]
      simp [stride,hc]
    have he := defect_coeff p a e n
    rw [recurrence] at he
    rw [show coeff (p.val*n) (defect p a s) = 0 from mul_right_cancel₀
      (Nat.cast_ne_zero.mpr hn) (he.trans (by ring))]
    exact zero_mem _
  · rw [defect,map_add,map_sub,map_nsmul,map_zsmul]
    simp only [stride, coeff_expand,_root_.ite_eq_right hd, smul_zero, sub_zero,add_zero]
    rw [mem_small,nsmul_eq_mul,mul_div_cancel_left₀ _ (cne p)]
    have hne : (k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rintro rfl; exact hd (dvd_zero _))
    rw [← mul_inv_cancel_right₀ hne (coeff k s),e]
    exact mul_mem (hb k) (loc_inv_nat p hd)

lemma Pass.upgrade (h : Pass p a s) (e : ∀ n, coeff n s * n = b n)
    (r n : ℕ) :
    let j := p.val^r*n
    (b (p.val*j) - a*b j + (if p.val ∣ j then p.val * b (j/p.val) else 0)) / (p.val:ℂ)^r ∈ loc p := by
  intro j
  rw [← defect_coeff _ _ e]
  rw [mul_div_assoc,show (j : ℂ) = (p.val:ℂ)^r * n by simp [j],
    mul_div_cancel_left₀ _ (pow_ne_zero _ (cne p))]
  exact mul_mem (small_loc p (h _)) (natCast_mem ..)

end BSD.Modular.Honda

end OAI.NumberTheory.BirchSwinnertonDyer
