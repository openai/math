module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Time
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.TimeAux

-- internal

/-!
# Rules for time-dependent symbols

The API is rectangular: independent counts of time and phase derivatives. We use a
`C^0`-in-time base case and a single-derivative recursion, to reduce boilerplate involving
larger numbers of derivatives. For symbols through arbitrarily many phase derivatives,
the joint continuity requirements of `Plan.TS` can be deduced (`TS.base`, `TS.of_time`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan

set_option autoImplicit false

public section
noncomputable section

open TimeAux RuleAux -- internal

open Torus
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

variable {P : Plan d} {T : Clock} {q q' : ℕ∞} {k k' : ℕ∞} {m n : ℝ} {s t : ℋ ℝ}
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b : ℋ (ℝ → Symb d E)}

lemma TS.congr (ha : P.TS T q m s a k) (h : Ev (Set.EqOn a b T.dom)) :
    P.TS T q m s b k := /-impl-/ by
  have hb (j : ℕ) (hj : j ≤ q) :
      Base P T (m + j * T.cost) (s * T.scale ^ j) (dts j b) k :=
    (base_dts ha j hj).congr (by
      evt [T.isOpen, h] with ho h
      exact eqOn_dts ho h j)
  refine ⟨?_, fun j hj => (hb j hj).joint, fun j hj => (hb j hj).eval⟩
  intro j hj
  evt [ha.time j hj, T.isOpen, h] with ha ho h
  exact fun z t ht => (ha z t ht).congr
    ((ho.eventually_mem ht).mono fun t ht => congrFun (h ht).symm z)

lemma TS.lower (ha : P.TS T q m s a k) (h : q' ≤ q) :
    P.TS T q' m s a k := /-impl-/
  ⟨fun j hj => ha.time j (hj.trans h),
    fun j hj => ha.joint j (hj.trans h), fun j hj => ha.symbol j (hj.trans h)⟩

lemma TS.lower_phase (ha : P.TS T q m s a k) (h : k' ≤ k) :
    P.TS T q m s a k' := /-impl-/
  ⟨ha.time, fun j hj w hw => ha.joint j hj w (hw.trans h),
    fun j hj t ht => (ha.symbol j hj t ht).lower h⟩

lemma TS.of_lower (ha : ∀ j : ℕ, j ≤ q → P.TS T j m s a k) : P.TS T q m s a k := /-impl-/
  ⟨fun j hj => (ha j hj).time j le_rfl,
    fun j hj => (ha j hj).joint j le_rfl, fun j hj => (ha j hj).symbol j le_rfl⟩

lemma TS.of_lower_phase (ha : ∀ n : ℕ, n ≤ k → P.TS T q m s a n) : P.TS T q m s a k := /-impl-/
  ⟨(ha 0 (by simp)).time,
    fun j hj w hw => (ha _ hw).joint j hj w le_rfl,
    fun j hj t ht => S.of_lower fun n hn => (ha n hn).symbol j hj t ht⟩

lemma TS.eval (ha : P.TS T q m s a k) (t : ℋ ℝ) (ht : Ev (t ∈ T.dom)) :
    P.S m s (a t) k := /-impl-/ by
  simpa only [dts, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] using
    ha.symbol 0 (by simp) t ht

lemma TS.hasDeriv (ha : P.TS T q m s a k) (h : 1 ≤ q) :
    Ev (∀ t ∈ T.dom, ∀ z, HasDerivAt (a · z) (dt a t z) t) := /-impl-/
  step_dts ha 0 (by simpa using h)

lemma TS.base' (h : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → P.S m s (a t) k)
    (hc : ∀ w : List (Letter d), w.length ≤ k →
      Ev (∀ t ∈ T.dom, ∀ z, ContinuousAt
        (fun p : ℝ × (X d × X d) => pds w (a p.1) p.2) (t, z))) :
    P.TS T 0 m s a k := /-impl-/ by
  apply tower (fun _ => a)
  · intro j hj
    have : j = 0 := by simpa using hj
    subst j
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
    exact ⟨h, hc⟩
  · simp

/-- Pointwise time regularity and full symbol bounds for each time derivative
already imply `TS`, including the joint continuity requirements. -/
lemma TS.of_time (htime : ∀ j : ℕ, j ≤ q → Ev (∀ z, COn j (a · z) T.dom))
    (h : ∀ j : ℕ, j ≤ q → ∀ t : ℋ ℝ, Ev (t ∈ T.dom) →
      P.S (m + j * T.cost) (s * T.scale ^ j) (dts j a t)) :
    P.TS T q m s a := /-impl-/ by
  refine ⟨htime, fun j hj => (base_of_time (h j hj) ?_).joint, h⟩
  evt [T.isOpen, htime j hj] with ho hc
  exact fun z => (cOn_dts ho j (k := 0) (by simpa only [zero_add] using hc z)).continuousOn

/-- Time continuity version of `TS.of_time`. -/
lemma TS.base (h : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → P.S m s (a t))
    (hc : Ev (∀ z, ContinuousOn (a · z) T.dom)) :
    P.TS T 0 m s a := /-impl-/
  TS.base' h (base_of_time h hc).joint

/-- Time continuity and one estimate (through `q` derivatives) on `dt`
give the estimate through `q+1` derivatives. -/
lemma TS.succ (ha : P.TS T 0 m s a k)
    (hb : P.TS T q (m + T.cost) (s * T.scale) b k)
    (h : Ev (∀ t ∈ T.dom, ∀ z, HasDerivAt (a · z) (b t z) t)) :
    P.TS T (q + 1) m s a k := /-impl-/ by
  let A : ℕ → ℋ (ℝ → Symb d E)
    | 0 => a
    | j + 1 => dts j b
  apply tower A
  · intro j hj
    cases j with
    | zero => exact base_dts ha 0 (by simp)
    | succ j =>
      rw [Nat.cast_succ, ENat.add_le_add_iff_right (by simp)] at hj
      rw [Nat.cast_succ, add_comm _ (1 : ℝ), add_mul, one_mul, ← add_assoc]
      simpa only [pow_succ', ← mul_assoc] using base_dts hb j hj
  · intro j hj
    cases j with
    | zero => exact h
    | succ j =>
      rw [Nat.cast_succ, ENat.add_le_add_iff_right (by simp)] at hj
      exact step_dts hb j hj

lemma TS.dts (ha : P.TS T q m s a k) (j : ℕ) (h : q' + j ≤ q) :
    P.TS T q' (m + j * T.cost) (s * T.scale ^ j) (dts j a) k := /-impl-/ by
  have hh (i : ℕ) (hi : i ≤ q') : ((j + i : ℕ) : ℕ∞) ≤ q := by
    rw [Nat.cast_add, add_comm]
    exact (add_le_add_left hi _).trans h
  apply tower (fun i => PDO.dts (j + i) a)
  · intro i hi
    simpa only [Nat.cast_add, add_mul, pow_add, ← add_assoc, ← mul_assoc] using
      base_dts ha _ (hh i hi)
  · exact fun i hi => step_dts ha (j + i) (hh _ hi)

lemma TS.dt (ha : P.TS T q m s a k) (h : q' + 1 ≤ q) :
    P.TS T q' (m + T.cost) (s * T.scale) (dt a) k := /-impl-/ by
  simpa only [Nat.cast_one, one_mul, pow_one, PDO.dts] using
    ha.dts 1 (q' := q') (by simpa using h)

lemma TS.mono_size (ha : P.TS T q m s a k)
    (h : ∀ ξ : ℋ (X d), P.g.Dom (s * P.L ξ ^ m) (t * P.L ξ ^ n)) :
    P.TS T q n t a k := /-impl-/
  ⟨ha.time, ha.joint, fun j hj t ht => (ha.symbol j hj t ht).mono_size
    (fun ξ => time_dom (h ξ) .refl j)⟩

lemma TS.mono (ha : P.TS T q m s a k) (hm : m ≤ n) (hs : P.g.Dom s t) :
    P.TS T q n t a k := /-impl-/
  ⟨ha.time, ha.joint, fun j hj t ht =>
    (ha.symbol j hj t ht).mono (add_le_add_left hm _) (hs.mul_right _)⟩

lemma TS.order (ha : P.TS T q m s a k) (hm : m ≤ n) : P.TS T q n s a k := /-impl-/
  ha.mono hm .refl

lemma TS.amp (ha : P.TS T q m s a k) (hs : P.g.Dom s t) : P.TS T q m t a k := /-impl-/
  ha.mono le_rfl hs

lemma TS.shift (ha : P.TS T q m s a k) (hm : m ≤ n) :
    P.TS T q n (s * P.R ^ (m - n)) a k := /-impl-/ by
  refine ⟨ha.time, ha.joint, fun j hj t ht => ?_⟩
  simpa only [add_sub_add_right_eq_sub, mul_right_comm] using
    (ha.symbol j hj t ht).shift (add_le_add_left hm _)

lemma TS.atRates (ha : P.TS T q m s a k) {r : Rates d} (h : ∀ i, P.cost i ≤ r.cost i) :
    (P.atRates r).TS T q m s a k := /-impl-/
  ⟨ha.time, ha.joint, fun j hj t ht => (ha.symbol j hj t ht).atRates h⟩

/-- Transfer from a compatible ordinary calculus. It suffices that if the source gauge is
not ordinary then gauges are identical. -/
lemma TS.transfer (ha : P.TS T q m s a k) {Q : Plan d}
    (hg : P.g = ordinary ∨ P.g = Q.g)
    (hR : Q.g.Dom P.R Q.R) (hR' : Q.g.Dom Q.R P.R)
    (h : ∀ i, P.cost i ≤ Q.cost i) : Q.TS T q m s a k := /-impl-/
  ⟨ha.time, ha.joint,
    fun j hj t ht => (ha.symbol j hj t ht).transfer hg hR hR' h⟩

/-- Restrict time domain or relax time costs. -/
lemma TS.clock (ha : P.TS T q m s a k) {U : Clock}
    (hd : Ev (U.dom ⊆ T.dom))
    (h : ∀ ξ : ℋ (X d), P.g.Dom (T.scale * P.L ξ ^ T.cost) (U.scale * P.L ξ ^ U.cost)) :
    P.TS U q m s a k := /-impl-/ by
  refine ⟨fun j hj => ?_, fun j hj w hw => ?_, fun j hj t ht => ?_⟩
  · evt [ha.time j hj, hd] with h hd
    exact fun z t ht => h z t (hd ht)
  · evt [ha.joint j hj w hw, hd] with h hd
    exact fun t ht => h t (hd ht)
  · have ht' : Ev (t ∈ T.dom) := by evt [hd, ht]; exact hd ht
    exact (ha.symbol j hj t ht').mono_size (fun ξ => time_dom .refl (h ξ) j)

lemma S.ts {a : ℋ (Symb d E)} (ha : P.S m s a k) :
    P.TS T q m s (fun _ => a) k := /-impl-/ by
  let A : ℕ → ℋ (ℝ → Symb d E)
    | 0 => fun _ => a
    | _ + 1 => 0
  apply tower A
  · intro j hj
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
      exact base_const ha
    | succ j => exact base_const S.zero
  · intro j hj
    cases j <;> exact Ev.all fun t _ z => hasDerivAt_const _ _

/-! ## Mixed derivatives -/

lemma TS.dt_pds (ha : P.TS T q m s a k) (ht : 1 ≤ q)
    (w : List (Letter d)) (hw : w.length ≤ k) :
    Ev (Set.EqOn (PDO.dt fun t => pds w (a t)) (fun t => pds w (PDO.dt a t)) T.dom) := /-impl-/ by
  have h : (↑(0 + 1 : ℕ) : ℕ∞) ≤ q := by simpa using ht
  exact (step_pds ha w hw 0 h).eq

/-- Commute phase-space and time derivatives through the whole rectangle.
See `TS.pds'` for regularity in time after phase differentiation. -/
lemma TS.dts_pds (ha : P.TS T q m s a k) (j : ℕ) (hj : j ≤ q)
    (w : List (Letter d)) (hw : w.length ≤ k) :
    Ev (Set.EqOn (PDO.dts j fun t => pds w (a t)) (fun t => pds w (PDO.dts j a t)) T.dom) := /-impl-/
  chain_dts (fun j => fun t => pds w (PDO.dts j a t)) (step_pds ha w hw) j hj

lemma TS.pds' (ha : P.TS T q m s a k) (w : List (Letter d))
    (h : k' + w.length ≤ k) :
    P.TS T q (m + P.deg w) s (fun t => pds w (a t)) k' := /-impl-/ by
  apply tower (fun j => fun t => pds w (PDO.dts j a t))
  · intro j hj
    rw [add_right_comm]
    exact (base_dts ha j hj).pds w h
  · exact step_pds ha w (le_trans le_add_self h)

lemma TS.pd' (ha : P.TS T q m s a k) (i : Letter d) (h : k' + 1 ≤ k) :
    P.TS T q (m + P.cost i) s (fun t => pd i (a t)) k' := /-impl-/ by
  simpa only [Rates.deg_cons, Rates.deg_nil, add_zero, pds_cons, pds_nil] using
    ha.pds' [i] (k' := k') (by simpa using h)

lemma TS.pds (ha : P.TS T q m s a) (w : List (Letter d)) :
    P.TS T q (m + P.deg w) s (fun t => pds w (a t)) := /-impl-/
  ha.pds' w le_top

lemma TS.pd (ha : P.TS T q m s a) (i : Letter d) :
    P.TS T q (m + P.cost i) s (fun t => pd i (a t)) := /-impl-/
  ha.pd' i le_top

lemma TS.dx (ha : P.TS T q m s a) (i : Fin d) :
    P.TS T q (m + P.δ i) s (fun t => dx i (a t)) := /-impl-/
  ha.pd (.inl i)

lemma TS.dv (ha : P.TS T q m s a) (i : Fin d) :
    P.TS T q (m - P.ρ i) s (fun t => dv i (a t)) := /-impl-/
  ha.pd (.inr i)

/-! ## Algebra -/

lemma TS.zero : P.TS T q m s (0 : ℋ (ℝ → Symb d E)) k := /-impl-/
  S.zero.ts

lemma TS.const' {v : ℋ E} (h : P.g.Dom v s) : P.TS T q 0 s (fun _ _ => v) k := /-impl-/
  (S.const' h).ts

lemma TS.const (v : E) : P.TS T q 0 1 (fun _ _ => v) k := /-impl-/
  (S.const v).ts

lemma TS.one [One E] : P.TS T q 0 1 (1 : ℋ (ℝ → Symb d E)) k := /-impl-/
  S.one.ts

lemma TS.map (ha : P.TS T q m s a k) (L : E →L[ℝ] F) :
    P.TS T q m s (fun t z => L (a t z)) k := /-impl-/
  tower (fun j => fun t z => L (PDO.dts j a t z))
    (fun j hj => (base_dts ha j hj).map L)
    (fun j hj => (step_dts ha j hj).map L)

lemma TS.neg (ha : P.TS T q m s a k) : P.TS T q m s (-a) k := /-impl-/
  ha.map (-ContinuousLinearMap.id ℝ E)

lemma TS.add (ha : P.TS T q m s a k) (hb : P.TS T q m s b k) : P.TS T q m s (a + b) k := /-impl-/
  tower (fun j => PDO.dts j a + PDO.dts j b)
    (fun j hj => (base_dts ha j hj).add (base_dts hb j hj))
    (fun j hj => (step_dts ha j hj).add (step_dts hb j hj))

lemma TS.sub (ha : P.TS T q m s a k) (hb : P.TS T q m s b k) : P.TS T q m s (a - b) k := /-impl-/ by
  simp only [sub_eq_add_neg]
  exact ha.add hb.neg

lemma TS.sum {ι : Type} {u : Finset ι} {a : ℋ (ι → ℝ → Symb d E)}
    (h : ∀ i ∈ u, P.TS T q m s (a i) k) : P.TS T q m s (∑ i ∈ u, a i) k := /-impl-/
  seq_sum_induction (fun x => P.TS T q m s x k) TS.add TS.zero h

lemma TS.bilin (ha : P.TS T q m s a k) {b : ℋ (ℝ → Symb d F)} (hb : P.TS T q n t b k)
    (L : E →L[ℝ] F →L[ℝ] G) :
    P.TS T q (m + n) (s * t) (fun t z => L (a t z) (b t z)) k := /-impl-/ by
  apply TS.of_lower
  intro j hj
  induction j generalizing m n s t a b q with
  | zero =>
    have : Base P T m s a k := ⟨ha.eval, ha.joint 0 (by simp)⟩
    have h := this.bilin ⟨hb.eval, hb.joint 0 (by simp)⟩ L
    rw [Nat.cast_zero]
    exact TS.base' h.eval h.joint
  | succ j ih =>
    rw [Nat.cast_succ] at hj ⊢
    have hj' := le_trans le_self_add hj
    have h1 : 1 ≤ q := le_trans le_add_self hj
    have hd := Step.bilin (ha.hasDeriv h1) (hb.hasDeriv h1) L
    apply TS.succ ((ih ha hb hj').lower bot_le) _ hd
    apply TS.add
    · simpa only [add_right_comm, mul_right_comm] using
        ih (ha.dt hj) (hb.lower hj') le_rfl
    · simpa only [add_assoc, mul_assoc] using
        ih (ha.lower hj') (hb.dt hj) le_rfl

section
variable {𝕜 : Type} [RCLike 𝕜]

lemma TS.smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {c : ℋ (ℝ → Symb d 𝕜)} (hc : P.TS T q n t c k) (ha : P.TS T q m s a k) :
    P.TS T q (n + m) (t * s) (fun t z => c t z • a t z) k := /-impl-/
  hc.bilin ha (ContinuousLinearMap.lsmul ℝ 𝕜)

lemma TS.const_smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (ha : P.TS T q m s a k) (c : 𝕜) : P.TS T q m s (c • a) k := /-impl-/
  ha.map (ContinuousLinearMap.lsmul ℝ 𝕜 c)

lemma TS.const_smul' [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (ha : P.TS T q m s a k) {c : ℋ 𝕜} (h : P.g.Dom c t) :
    P.TS T q m (t * s) (c • a) k := /-impl-/ by
  simpa only [zero_add] using! (TS.const' h).smul ha

variable {a b : ℋ (ℝ → Symb d 𝕜)}

lemma TS.mul (ha : P.TS T q m s a k) (hb : P.TS T q n t b k) :
    P.TS T q (m + n) (s * t) (a * b) k := /-impl-/
  ha.bilin hb (ContinuousLinearMap.mul ℝ 𝕜)

lemma TS.conj (ha : P.TS T q m s a k) : P.TS T q m s (fun t z => conj (a t z)) k := /-impl-/
  ha.map RCLike.conjCLE.toContinuousLinearMap

end

lemma TS.ofReal {a : ℋ (ℝ → Symb d ℝ)} (ha : P.TS T q m s a k) :
    P.TS T q m s (fun t z => (a t z : ℂ)) k := /-impl-/
  ha.map Complex.ofRealCLM

lemma TS.re {a : ℋ (ℝ → Symb d)} (ha : P.TS T q m s a k) :
    P.TS T q m s (fun t z => (a t z).re) k := /-impl-/
  ha.map Complex.reCLM

lemma TS.im {a : ℋ (ℝ → Symb d)} (ha : P.TS T q m s a k) :
    P.TS T q m s (fun t z => (a t z).im) k := /-impl-/
  ha.map Complex.imCLM

section matrix

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a : ℋ (ℝ → Symb d (Matrix ι κ ℂ))} {b : ℋ (ℝ → Symb d (Matrix κ ν ℂ))}

lemma TS.dts_entry (ha : P.TS T q m s a k) (n : ℕ) (hn : n ≤ q) :
    Ev (∀ t ∈ T.dom, ∀ i j,
      PDO.dts n (fun v => entry (a v) i j) t = entry (PDO.dts n a t) i j) := /-impl-/ by
  have h : Ev (∀ i j, Set.EqOn (PDO.dts n (fun v => entry (a v) i j))
      (fun v => entry (PDO.dts n a v) i j) T.dom) :=
    ev_all.mpr fun i => ev_all.mpr fun j =>
      chain_dts (fun l => fun v => entry (PDO.dts l a v) i j)
        (fun l hl => (step_dts ha l hl).map (getM i j)) n hn
  evt [h]
  exact fun _ ht i j => h i j ht

lemma TS.entry (ha : P.TS T q m s a k) (i : ι) (j : κ) :
    P.TS T q m s (fun t => entry (a t) i j) k := /-impl-/
  ha.map (getM i j)

lemma TS.of_entry (h : ∀ i j, P.TS T q m s (fun t => PDO.entry (a t) i j) k) :
    P.TS T q m s a k := /-impl-/ by
  have hs : P.TS T q m s (∑ i, ∑ j, (fun t z => putM i j (a t z i j))) k :=
    TS.sum fun i _ => TS.sum fun j _ => (h i j).map (putM i j)
  refine hs.congr ?_
  evt []
  intro t _
  funext z
  simp only [Finset.sum_apply]
  exact sum_putM _

lemma TS.conjTranspose (ha : P.TS T q m s a k) :
    P.TS T q m s (fun t z => (a t z).conjTranspose) k := /-impl-/
  TS.of_entry fun i j => (ha.entry j i).conj

lemma TS.mat_mul (ha : P.TS T q m s a k) (hb : P.TS T q n t b k) :
    P.TS T q (m + n) (s * t) (fun t z => a t z * b t z) k := /-impl-/
  ha.bilin hb mulM

end matrix

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
