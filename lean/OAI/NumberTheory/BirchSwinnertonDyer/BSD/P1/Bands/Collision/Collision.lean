module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Prefix.Prefix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CalEcho

/-!
# Arithmetic inequality: Witting the collision

Via Frobenius powers, previous tags can echo at a new frequency
band. The spectral congruences on incoming signals, in the unramified
tone component, are divisibility by

* A = ξ₀^m (new),
* B = ∏ ξ₋ⱼ^{nⱼ} (old).

This file converts the resulting (A, B) condition on the difference
to an old pressure-test budget of exact weight

`m (∑ nⱼ) log p.`

This triggers a saving on the local cost of copying digits of the
difference. We also verify the mod-p depth input to the saving.

Algebra step: (A, B) contains panel ideal (c, d). A change-of-generators
determinant y witnesses (A, B) = ((c, d):y), so the ideal condition
becomes a panel-depth row condition exactly.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Collision

open H Ink

variable {p : Nat.Primes}

lemma det {a b c d : Ink p} (hd : d ≠ 0) (reg : ∀ x, d ∣ c*x → d ∣ x)
    (h : pair p c d ≤ pair p a b) :
    ∃ y : Ink p, ∀ x, y*x ∈ pair p c d ↔ x ∈ pair p a b := by
  obtain ⟨s, t, hc⟩ := mem_pair.mp (h (left_mem_pair dvd_rfl))
  obtain ⟨u, v, he⟩ := mem_pair.mp (h (right_mem_pair dvd_rfl))
  let y := s*v-u*t
  have ya : y*a = c*v-d*t := by
    unfold y; linear_combination -v*hc+t*he
  have yb : y*b = d*s-c*u := by
    unfold y; linear_combination u*hc-s*he
  refine ⟨y, fun x => ?_⟩
  rw [mem_pair, mem_pair]
  constructor
  · rintro ⟨f, g, m⟩
    -- v*x = a*f + d*z ; u*x = -b*f + d*w
    obtain ⟨z, hz⟩ : d ∣ v*x - a*f := by
      refine reg _ ⟨t*x + a*g, ?_⟩
      linear_combination a*m-x*ya
    obtain ⟨w, hw⟩ : d ∣ u*x + b*f := by
      refine reg _ ⟨s*x - b*g, ?_⟩
      linear_combination x*yb-b*m
    refine ⟨w, z, mul_left_cancel₀ hd ?_⟩
    linear_combination x*he+a*hw+b*hz
  · rintro ⟨w, z, m⟩
    refine ⟨v*w-u*z, s*z-t*w, ?_⟩
    linear_combination y*m+w*ya+z*yb

lemma shade_pow (k : ℕ) (b : ℝ) (x : Ink p) (h : shade p b ∣ p.val ^ k * x) :
    shade p b ∣ x := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc] at h; exact ih (shade_dvd_of_p _ h)

lemma det_panel {k : ℕ} {t : ℝ} {a b : Ink p}
    (h : panel p k t ≤ pair p a b) :
    ∃ y, ∀ x, y*x ∈ panel p k t ↔ x ∈ pair p a b := by
  rw [panel_pair] at h ⊢
  exact det (shade_ne_zero p t) (shade_pow k t) h

variable {A : BandAlg (CPlus p)}

lemma depth {a y : Ink p} {k : ℕ} {t : ℝ} {x : Font p A}
    (h : y*a ∈ panel p k t) (dvd : algebraMap _ _ a ∣ x) :
    Font.Depth k t (y • x) := by
  obtain ⟨x, rfl⟩ := dvd
  rw [Font.Depth.iff_panel, ← Algebra.smul_def a, smul_smul]
  rw [← panelOn_self] at h
  exact panelOn_map p (LinearMap.toSpanSingleton (Ink p) _ x) h

open NumberField Twist

variable {K : Type} [Field K] [NumberField K] {σ : K →+* CPlus p} (h : Unram σ)
  {L : Type} (l : Listener L A)

lemma listen (x : L → Twist (Ink p) K) :
    unscrew h (l.twist x) = l.font (fun i => unscrew h (x i)) := by
  induction x using Twist.family_induction with
  | zero =>
    simp only [map_zero, Pi.zero_apply]
    exact (map_zero l.font).symm
  | add x y hx hy =>
    simp only [map_add, hx, hy, Pi.add_apply]
    exact (map_add _ _ _).symm
  | simple r x =>
    rw [Listener.twist_simple, unscrew_smul, unscrew_inc, ← Listener.font_const,
      ← map_mul]
    simp only [unscrew_smul, unscrew_inc, Algebra.algebraMap_self_apply]
    rfl

def row (k : ℕ) (y : Ink p) : DRow p (𝓞 K) :=
  DRow.linear k (y • (unscrewLinear h (A := CPlus p)))

variable {k : ℕ} {y : Ink p}

lemma ker {t : ℝ} {a b : Ink p}
    (det : ∀ x, y*x ∈ panel p k t ↔ x ∈ pair p a b) :
    (row h k y).ker t = Submodule.comap (unscrewLinear h (A := CPlus p)) (pair p a b) := by
  rw [row, DRow.ker_linear]
  ext x
  exact det _

lemma read (P : Page) (U : Cell) (x : L → 𝓞 K) :
    A.fontProj P U ((l.comp x).font (row h k y).read) =
      y • unscrew h (A.twistProj P U (l.readK x)) := by
  rw [BandAlg.twistProj, unscrew_linear, Listener.readK_eq, listen, ← map_smul,
    ← map_smul, Listener.comp_font]
  rfl

lemma neg (j : ℕ+) : -(j : ℤ) < 0 := neg_neg_of_pos (Int.natCast_pos.mpr j.2)

variable {m : ℕ} {s : Finset ℕ+} {n : ℕ+ → ℕ}

/-- Factors that echo from the old tags. -/
def other (p : Nat.Primes) (s : Finset ℕ+) (n : ℕ+ → ℕ) : Ink p :=
  ∏ j ∈ s, xi p (-j) ^ n j

lemma ghost :
    ‖Font.ghost 0 (other p s n)‖ =
      Real.exp (-((∑ j ∈ s, n j : ℕ) * Real.log p)) := by
  simp only [other, map_prod, norm_prod, map_pow, norm_pow, norm_ghost_xi p (neg _)]
  rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul, mul_neg]

lemma layers :
    pair p (xi p 0) (other p s n) = pair p (xi p 0) ((p:Ink p) ^ ∑ j ∈ s, n j) := by
  ext
  rw [(xi_die p 0).mem, (xi_die p 0).mem, ghost, map_pow, map_natCast, norm_pow,
    CPlus.norm_p, ← mul_neg, Real.exp_nat_mul, exp_neg_logp]

lemma single :
    pair p (p:Ink p) (xi p 0) = panel p 1 (Real.log p) := by
  rw [panel_pair, pow_one, xi, zpow_zero, div_one]
  apply le_antisymm <;> refine pair_le (left_mem_pair dvd_rfl) ?_
  · exact sub_mem (left_mem_pair dvd_rfl) (right_mem_pair dvd_rfl)
  nth_rw 2 [← sub_sub_cancel (p:Ink p) (shade p (Real.log p))]
  exact sub_mem (left_mem_pair dvd_rfl) (right_mem_pair dvd_rfl)

lemma length :
    len ⊤ (pair p (xi p 0^m) (other p s n)) =
      Real.log p * (m * ((∑ j ∈ s, n j : ℕ) : ℝ)) := by
  have go : Font.ghost 0 (other p s n) ≠ 0 :=
    norm_pos_iff.mp (by rw [ghost]; positivity)
  have gp : Font.ghost 0 (p:Ink p) ≠ 0 := by
    rw [map_natCast]; exact_mod_cast p.prop.ne_zero
  -- Filter by m upper factors, then ∑ n lower ones (all associate to p mod ξ₀).
  rw [len, col_pair_pow _ _ _ ((xi_die p 0).regular_r go), layers, pair_comm,
    col_pair_pow _ _ _ ((xi_die p 0).regular_l gp), single, col_panel_one,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (logp_pos p).le]
  ring

lemma joint {x : Font p A} (dvd : ∀ j ∈ s, algebraMap _ _ (xi p (-j)) ^ n j ∣ x) :
    algebraMap _ _ (other p s n) ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp [other]
  | @insert j s m ih =>
    obtain ⟨z, rfl⟩ := ih (fun i hi => dvd i (Finset.mem_insert_of_mem hi))
    rw [other, Finset.prod_insert m, map_mul, map_pow, mul_comm]
    refine mul_dvd_mul_left _ (xi_pow_dvd_of_mul _ ?_ (dvd j (Finset.mem_insert_self ..)))
    rw [other, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [map_pow]
    exact pow_ne_zero _ (ghost_xi_ne p fun eq =>
      m ((Subtype.ext <| Int.ofNat_inj.mp (neg_injective eq)) ▸ hi))

lemma panel_inside (hk : m * (∑ j ∈ s, n j) ≤ k) :
    panel p k (k * Real.log p) ≤ pair p (xi p 0 ^ m) (other p s n) :=
  panel_le_xi m _ ghost.ge hk

/-- The collision condition, on basis coordinates. -/
public def J (m : ℕ) (s : Finset ℕ+) (n : ℕ+ → ℕ) :
    Submodule (Ink p) (Twist (Ink p) K) :=
  Submodule.comap (unscrewLinear h (A := CPlus p)) (pair p (xi p 0 ^ m) (other p s n))

public lemma contains (hk : m * (∑ j ∈ s, n j) ≤ k) {T : ℝ} (hT : k * Real.log p ≤ T) :
    twPanel p K k T ≤ J h m s n := by
  intro x hx
  apply panel_inside hk
  rw [← panelOn_self]
  exact panelOn_map _ _ (twPanel_anti hT hx)

public lemma thin : Thin (J h m s n) :=
  (thin_twPanel p K _ _).mono (contains h le_rfl le_rfl)

public lemma colength :
    len ⊤ (J h m s n) = Real.log p * (m * ((∑ j ∈ s, n j : ℕ) : ℝ)) := by
  have surj : Function.Surjective (unscrewLinear h (A := CPlus p)) :=
    fun x => ⟨_, unscrew_left h x⟩
  rw [J, len_top_comap_surj surj, length]

public lemma covers {z : ℝ} (hz : m * Real.log p ≤ z) : Prefix.Covers (J h m s n) z := by
  have hlow : panel p 1 z ≤ pair p (xi p 0 ^ m) (p:Ink p) := by
    apply (panel_mono le_rfl hz).trans
    rw [panel_pair, pow_one, shade_nat_mul]
    refine pair_le (right_mem_pair dvd_rfl) (pow_mem_pair ?_ m)
    rw [pair_comm, single]
    exact shade_mem_panel
  intro x hx
  obtain ⟨a, ha⟩ := mem_pair.mp (hlow hx)
  refine ⟨_, ha, fun w => ?_⟩
  rw [J, Submodule.mem_comap, map_smul, smul_eq_mul]
  exact left_mem_pair (by rw [mul_assoc]; apply dvd_mul_right)

/-- At a collision, the observed difference already passes
a test of exactly the collision colength. -/
public lemma test
    {P : Page} {U : Cell} {q : Plane} (mem : q ∈ U)
    {new old : L → 𝓞 K}
    (dn : algebraMap _ _ (xi p 0) ^ m ∣
      unscrew h (A.twistProj P U (l.readK new)))
    (ds : ∀ j ∈ s, algebraMap _ _ (xi p (-j)) ^ n j ∣
      unscrew h (A.twistProj P U (l.readK old))) :
    ∃ o : Etch p (𝓞 K), o.Pass P q (l.comp (old - new)) ∧
      o.kernel q = J h m s n := by
  let k := m * (∑ j ∈ s, n j)
  obtain ⟨y, det⟩ := det_panel (panel_inside (p := p) (m := m) (s := s) (n := n) le_rfl)
  refine ⟨.single (row h k y) (fun _ => k * Real.log p), ?_, ?_⟩
  · rw [Tests.pass_single]
    apply BandAlg.GDepth.of mem
    rw [read, map_sub, map_sub, map_sub, smul_sub]
    rw [← map_pow] at dn
    apply Font.Depth.sub
    · exact depth ((det _).mpr (right_mem_pair dvd_rfl)) (joint ds)
    · exact depth ((det _).mpr (left_mem_pair dvd_rfl)) dn
  rw [Tests.kernel_single, J]
  exact ker h det

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Collision
