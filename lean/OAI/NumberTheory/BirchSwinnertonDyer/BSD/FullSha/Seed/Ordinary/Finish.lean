module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Ordinary.Campaign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Interface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.PoolAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.GeoAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.CRT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Arithmetic

/-!
# Packaging the ordinary seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Seed.Ordinary

open Filter
open Common P2

open MeasureTheory
variable {X : Surface} {P : X.Pool}

def Ready (P : X.Pool) (q : Nat.Primes) : Prop :=
  Division X q ∧ 3 < q.val ∧ ¬ q.val ∣ P.N ∧ X.Good q ∧ P.Valid q

variable {p ℓ : Nat.Primes} {S : Finset Nat.Primes} {k : Knob} {s : Stage k}
  {w : ℕ} {d : Atlas X p ℓ}

section

variable (rs : ∀ q ∉ S, Ready P q) (h : Params X S s p ℓ) (r : Core d S s w P.N) (a : ℤ)

/-- Target centers. -/
def aim (s : Stage k) (d : Atlas X p ℓ) (a : ℤ) (q) (u : Above q) : X.Pt :=
  s.D • (a • (if e : q = p then d.cp (e ▸ u)
    else if e : q = ℓ then d.cℓ (e ▸ u) else 0))

def radius (p ℓ : Nat.Primes) (s : Stage k) (q : Nat.Primes) : ℝ :=
  if q = p then (p : ℝ)⁻¹ else ((ℓ : ℝ)^s.pow 1000)⁻¹

lemma abs_q {q : Nat.Primes} (u : Above q) : u.abs q = (q : ℝ)⁻¹ := by
  have e := u.val.abs_base q
  rw [u.property, Rat.cast_natCast] at e
  exact e.trans (ratPlace q).abs_p

lemma radius_bounds (p ℓ : Nat.Primes) (s : Stage k) (q) :
    0 < radius p ℓ s q ∧ radius p ℓ s q < 1 := by
  have hp : 1 < (p:ℝ) := Nat.one_lt_cast.mpr p.property.one_lt
  have hl : 1 < (ℓ:ℝ) := Nat.one_lt_cast.mpr ℓ.property.one_lt
  unfold radius
  split
  · exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hp⟩
  · have e := one_lt_pow₀ hl (s.pow_pos 1000).ne'
    exact ⟨inv_pos.mpr (zero_lt_one.trans e), inv_lt_one_of_one_lt₀ e⟩

def plan : Plan P where
  F := r.F
  W := {p, ℓ}
  tame := {q | q ∉ S ∧ q ≠ ℓ}
  KF := r.KE.trans r.EF
  ok {q} hh := (rs q (hh.elim (by
    simp; rintro (rfl|rfl)
    · exact h.out_p
    · exact h.out_ℓ) (fun h => h.1))).2
  roots := r.roots
  z := aim s d a
  eqv {q} hq u σ hσ := by
    simp at hq
    rcases hq with rfl | rfl <;> simp [aim, h.ne.symm, d.cp_eq, d.cℓ_eq, r.trivial hσ]
  r := radius p ℓ s
  m := p.val * ℓ.val ^ s.pow 1000
  mpos := Nat.mul_pos p.property.pos (Nat.pow_pos ℓ.property.pos)
  lt _ := radius_bounds ..
  err {q} hw u := by
    rw [Nat.cast_mul, map_mul]
    simp at hw
    unfold radius
    rcases hw with rfl|rfl
    · rw [_root_.ite_eq_left rfl, abs_q]
      exact mul_le_of_le_one_right (by positivity) ((House.natCast _).above _)
    · rw [_root_.ite_eq_right h.ne.symm, Nat.cast_pow, map_pow, abs_q, inv_pow]
      exact mul_le_of_le_one_left (by positivity) ((House.natCast _).above _)

lemma finish {B : ℕ} {b : X.Pt} (held : Held (plan rs h r a) (s.P^B) b)
    (hs : score (plan rs h r a) b ≤ (s.P^1000)⁻¹) :
    ∃ x : X.Pt, Often d s a x ∧ X.ht x ≤ s.P ^ B / (s.D : ℝ)^2 ∧
      Nonempty (License X S p ℓ s r.F x B) := by
  obtain ⟨ht, E, L, over⟩ := held
  obtain ⟨x, hx⟩ := X.A.surjective_nsmul (algebraMap X.K Qbar) s.D b
  change s.D • x = b at hx
  have aux {q : Nat.Primes} (hw : q ∈ (plan rs h r a).W) (hq : q ∉ S)
      (c : Above q → X.Pt) (ρ : ℝ)
      (he : ∀ u, aim s d a q u = s.D • (a • c u)) (hr : radius p ℓ s q = ρ) :
      (Above.μ q).real {u | ¬ Hit s a x u ρ (c u)} ≤ s.P ^ (-1000:ℝ) := by
    rw [Real.rpow_neg s.P_pos.le, Real.rpow_ofNat]
    refine (measureReal_mono ?_).trans ((prob_le_score b hw).trans hs)
    intro u hn hh
    apply hn
    change X.Close u (radius p ℓ s q) b (aim s d a q u) at hh
    subst ρ
    rw [he, ←hx] at hh
    have ⟨i, hi⟩ : ∃ i : ℕ, s.D = 2^i := ⟨_, s.pow_two_eq _⟩
    unfold Hit
    rw [hi] at hh ⊢
    exact (rs q hq).1 u _ (radius_bounds ..).2 i _ _ hh
  have hp : p ∈ (plan rs h r a).W := by simp [plan]
  have hl : ℓ ∈ (plan rs h r a).W := by simp [plan]
  refine ⟨x, ⟨aux hp h.out_p _ _ (by simp [aim]) (by simp [radius]),
    aux hl h.out_ℓ _ _ (by simp [aim, h.ne.symm]) (by simp [radius, h.ne.symm])⟩, ?_, ?_⟩
  · rw [le_div_iff₀' (by positivity), ← X.ht_nsmul, hx]
    exact ht
  · obtain ⟨m, hm, ne, house, mark⟩ := L.mark
    refine ⟨⟨E, L.FE, L.finite, ?_, hx.symm ▸ over, L.watch ⟨h.out_p, h.ne⟩ hp,
      fun hout ne => L.square ⟨hout, ne⟩,
      ⟨m, hm, ne, house, fun q hq ne => mark q ⟨hq, ne⟩⟩⟩⟩
    rw [← Nat.cast_le (α:=ℝ), Nat.cast_mul, s.cast_pow, Real.rpow_natCast]
    exact L.degree

def BaseCost (C : ℝ) : Prop :=
  ∀ F : Level, Spans F.toIntermediateField
    (C * (1 + Real.log (Module.finrank ℚ F) + F.logRootDisc))

lemma initial {C : ℝ} (cost : BaseCost C)
    (hC : 3 * C ≤ s.P) (hl : 2 + Real.log ℓ ≤ s.P) :
    Held (plan rs h r a) (s.P^1001) 0 := by
  have h1 : 1 ≤ s.P ^ 1000 := one_le_pow₀ s.one_lt_P.le
  have h2 : s.P ^ 1000 ≤ s.P ^ 1001 := pow_le_pow_right₀ s.one_lt_P.le (by decide)
  have h3 : s.P ^ 110 ≤ s.P ^ 1000 := pow_le_pow_right₀ s.one_lt_P.le (by decide)
  refine ⟨by rw [X.ht_zero]; positivity, r.F.toIntermediateField,
    ⟨inferInstance, h1.trans h2, le_rfl, ?_, r.degree.trans (h3.trans h2), ?_, (cost r.F).mono ?_,
      ?_, fun hq _ => r.unram hq.1 hq.2, fun hq u σ hσ => r.unram hq.1 hq.2 u (pow_mem hσ _)⟩, .zero⟩
  · exact le_mul_of_one_le_right (by positivity) (h1.trans h2)
  · change Real.log ((p.val * ℓ.val ^ s.pow 1000 : ℕ) : ℝ) ≤ _
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
    have hl' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.property.ne_zero
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hp (pow_ne_zero _ hl'), Real.log_pow,
      s.cast_pow, Real.rpow_natCast]
    have g : s.P ≤ s.P ^ 1000 := le_self_pow₀ s.one_lt_P.le (by decide)
    linarith only [mul_le_mul_of_nonneg_right hl (zero_le_one.trans h1), h.hi, g]
  · have a := Real.log_nonneg (Nat.one_le_cast.mpr
      (Module.finrank_pos (R:=ℚ) (M:=r.F)))
    have pos := r.F.logRootDisc_nonneg
    calc
      _ ≤ s.P/3 * (s.P^1000 + s.P^1000 + s.P^1000) := by
        gcongr
        · linarith only [hC]
        · exact r.degree.trans h3
        · exact r.discr.trans h3
      _ = _ := by ring
  · exact ⟨1, one_mem _, one_ne_zero, House.one.mono (by positivity),
      fun q hq u h => (h (r.unram hq.1 hq.2 u)).elim⟩

end

lemma start (X : Surface) :
    ∃ P : X.Pool, ∀ᶠ S : Finset Nat.Primes in atTop, ∀ q ∉ S, Ready P q := by
  obtain ⟨P, valid⟩ := X.exists_pool
  have large : ∀ᶠ q : Nat.Primes in cofinite, max 3 P.N < q.val := by
    rw [eventually_cofinite]
    simp only [not_lt]
    exact (Set.finite_Iic (max 3 P.N)).preimage
      (Subtype.val_injective (p:=Nat.Prime)).injOn
  have h : ∀ᶠ q in cofinite, Ready P q := by
    filter_upwards [division X, large, good X, valid] with q hd hl hg hv
    obtain ⟨h3, hn⟩ := max_lt_iff.mp hl
    exact ⟨hd, h3, fun e => hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero P.ne) e), hg, hv⟩
  rw [eventually_cofinite] at h
  refine ⟨P, (eventually_ge_atTop h.toFinset).mono ?_⟩
  intro S le q hq
  by_contra ne
  exact hq (le (h.mem_toFinset.mpr ne))

theorem finale (step : ∀ (X : Surface) (P : X.Pool), ∃ A δ, Step P A δ)
    (cost : ∃ C, BaseCost C)
    (X : Surface) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ᶠ S in atTop, ∀ ℓ ∉ S, ∃ B : ℕ, ∀ (w : ℕ) (k : Knob),
      ∀ᶠ s in k.life, ∀ p, Params X S s p ℓ → ∀ (d : Atlas X p ℓ) (r : Core d S s w N),
        Ordinary d S s r.F B := by
  obtain ⟨P, hP⟩ := start X
  obtain ⟨A, δ, t⟩ := step X P
  obtain ⟨B, hB⟩ := t.amplify 1001 1000
  obtain ⟨C, cost⟩ := cost
  refine ⟨P.N, P.ne, hP.mono ?_⟩
  intro S rs ℓ _
  refine ⟨B, fun w k => ?_⟩
  filter_upwards [k.tendsto_P.eventually (eventually_ge_atTop (3*C)),
    k.tendsto_P.eventually (eventually_ge_atTop (2 + Real.log ℓ)),
    k.tendsto_P.eventually (eventually_ge_atTop 2)] with s hC hl h2
  intro p h d r a
  have hw : (plan rs h r a).W.card ≤ s.P := by
    simpa [plan, h.ne] using h2
  have hp : ∃ n : ℕ, s.P = 2^n :=
    ⟨_, by rw [Stage.P, s.base_two, Nat.cast_pow, Nat.cast_ofNat]⟩
  obtain ⟨b, held, hs⟩ := hB _ _ hp hw (initial rs h r a cost hC hl)
  exact finish rs h r a held hs

end BSD.FullSha.Seed.Ordinary

/-!
## Preparing a shot by CRT
-/

namespace BSD.FullSha.Seed.Ordinary

open Filter
open Common P2

variable {X : Surface} {P : X.Pool} {p : Plan P} {E : Region} {c : ℝ}

lemma Ledger.crt (L : Ledger p E c) {ι : Type}
    (wish : ∀ q, Above q → (ι → Qbar) → Prop)
    (hw : ∀ q ∈ p.W, ∀ u : Above q, ∃ a : ι → Qbar,
      (∀ σ ∈ E.fixingSubgroup, wish q (σ • u) (fun i => σ (a i))) ∧
      (∀ i, u.abs (a i) ≤ 1) ∧
      ∀ σ ∈ E.fixingSubgroup, σ ∈ u.decomp → ∀ i, σ (a i) = a i) :
    ∃ w : ι → Qbar, (∀ i, w i ∈ E) ∧ (∀ i, House (5*c) (w i)) ∧
      (∀ q ∈ p.W, ∀ u, ∃ a : ι → Qbar, wish q u a ∧ ∀ i, u.abs (w i - a i) ≤ p.r q) ∧
      (∀ q ∈ p.tame, ∀ u : Above q, Ram E u → ∀ i, u.abs (w i) < 1) := by
  classical
  have := L.finite
  obtain ⟨K, hK⟩ := exists_ge_level E
  have fin := Above.eventually_inertia K
  rw [eventually_cofinite] at fin
  obtain ⟨x, xe, xi, xp⟩ := crt_orbit E (p.W ∪ fin.toFinset)
    (fun q => if q ∈ p.W then p.r q else 1)
    (fun q _ => by split; exact (p.lt ‹_›).1; exact zero_lt_one)
    (fun q u a => if q ∈ p.W then wish q u a else ∀ i, a i = 0) (by
      intro q _ u
      by_cases h : q ∈ p.W
      · simpa [h] using hw q h u
      · exact ⟨0, by simp [h]⟩)
  obtain ⟨r, re, rne, rh, rm⟩ := L.mark
  let t : E := ⟨p.m * r, mul_mem (natCast_mem ..) re⟩
  have tn : t ≠ 0 := fun h =>
    mul_ne_zero (Nat.cast_ne_zero.mpr p.mpos.ne') rne (congrArg Subtype.val h)
  have th : House (c+c) t.val := ((House.natCast _).mono L.log).mul rh
  choose y yh yr using fun i => round_scalar L.spans t tn th ⟨_, xe i⟩ (fun q u => xi q u i)
  refine ⟨fun i => y i, fun i => (y i).property,
    fun i => (yh i).mono (by linarith [L.log_degree]), ?_, ?_⟩
  · intro q h u
    obtain ⟨a, ha, hx⟩ := xp q (Finset.mem_union_left _ h) u
    simp only [_root_.ite_eq_left h] at ha hx
    refine ⟨a, ha, fun i => ?_⟩
    rw [← sub_add_sub_cancel _ (x i)]
    exact u.add_le ((yr i q u).trans (u.mul_le (p.err h _) (rh.above _))) (hx i).le
  · intro q ht u ram i
    have h : q ∉ p.W := fun h => ram (L.watch ht h u)
    obtain ⟨a, ha, hx⟩ := xp q (Finset.mem_union_right _ (fin.mem_toFinset.mpr
      (fun g => ram ((g u).trans (fixing_le.mpr hK))))) u
    simp only [_root_.ite_eq_right h] at ha hx
    dsimp only
    rw [← sub_add_cancel (y i).val (x i)]
    refine u.add_lt ((yr i q u).trans_lt ?_) (by simpa [ha i] using hx i)
    change u.abs (_ * _) < _
    rw [map_mul]
    exact (mul_le_of_le_one_left (u.abs.nonneg _) ((House.natCast _).above _)).trans_lt (rm q ht u ram)

/-- Adequate residue enrichment. -/
def Thick (p : Plan P) (E M : Region) : Prop :=
  ∀ q ∈ p.W, ∀ u : Above q, ∀ σ ∈ M.fixingSubgroup, σ ∈ u.decomp →
    ∃ τ ∈ E.fixingSubgroup, τ ∈ u.decomp ∧ σ * (τ^P.N)⁻¹ ∈ u.inertia

def Aim (p : Plan P) (b : X.Pt) (q : Nat.Primes) (u : Above q) (v : Fin P.count → Qbar) : Prop :=
  (X.Close u (p.r q) b (p.z q u) → ∀ i, v i = 0) ∧
  (u ∈ Fail p b q → P.Target u (p.z q u - b) v)

lemma aim_act {b : X.Pt} (L : Ledger p E c) (o : X.Over E b)
    {q} (hw : q ∈ p.W) {u : Above q} {v} (h : Aim p b q u v)
    (σ : GQ) (hf : σ ∈ E.fixingSubgroup) :
    Aim p b q (σ • u) (fun i => σ (v i)) := by
  let g : Gal X.K := ⟨σ, L.fixK hf⟩
  simp only [Aim, Fail, _root_.Set.mem_ofPred_eq]
  rw [show σ = g.val from rfl, p.eqv hw u g (L.fixF hf), ← o g hf, ← map_sub]
  constructor
  · intro ok i
    simp only [h.1 ((Surface.close_act g).mp ok), map_zero]
  · intro fail
    exact (h.2 (fun ok => fail ((Surface.close_act g).mpr ok))).act g

lemma prepare {M : Region} {d : ℝ} {b : X.Pt} (L : Ledger p E c) (o : X.Over E b)
    (LM : Ledger p M d) (le : E ≤ M) (thick : Thick p E M) (ht : X.ht b ≤ d) :
    ∃ w, Shot p M (5*d) b w := by
  refine (LM.crt (Aim p b) ?_).imp ?_
  swap
  · rintro w ⟨mem, house, near, ram⟩
    have h : d ≤ 5*d := by linarith [LM.one]
    refine ⟨LM.mono h, ht.trans h, o.mono le, house, mem, ?_, fun h => ram _ h⟩
    intro q hw u
    obtain ⟨a, t, h⟩ := near q hw u
    exact ⟨fun ok i => by simpa [t.1 ok i] using h i, fun no => ⟨a, t.2 no, h⟩⟩
  intro q hw u
  obtain ⟨a, t, sm⟩ : ∃ a, Aim p b q u a ∧ (∀ i, u.abs (a i) ≤ 1) := by
    by_cases ok : X.Close u (p.r q) b (p.z q u)
    · exact ⟨fun _ => 0, ⟨fun _ _ => rfl, fun n => (n ok).elim⟩, by simp⟩
    obtain ⟨a, t⟩ := (p.ok (.inl hw)).2.2.2.target u (p.z q u - b)
    exact ⟨a, ⟨fun h => (ok h).elim, fun _ => t⟩, t.integral⟩
  refine ⟨a, aim_act LM (o.mono le) hw t, sm, ?_⟩
  intro σ hf hd i
  by_cases ok : X.Close u (p.r q) b (p.z q u)
  · simp [t.1 ok]
  have v := t.2 ok
  have fix (g : Gal X.K) (f : g.val ∈ E.fixingSubgroup) (d : g.val ∈ u.decomp) :
      X.act g (p.z q u - b) = p.z q u - b := by
    rw [map_sub, o g f, ← p.eqv hw u g (L.fixF f), show g.val • u = u from d]
  obtain ⟨τ, tf, td, h⟩ := thick q hw u σ hf hd
  have f := mul_mem (fixing_le.mpr le hf) (inv_mem (pow_mem tf P.N))
  have pow := v.power ⟨τ, L.fixK tf⟩ td (fix _ tf td) i
  have inv := v.inertia ⟨_, L.fixK f⟩ h (fix _ f (u.inertia_le h)) i
  rw [← inv_mul_cancel_right σ (τ^P.N)]
  change (σ * _) ((τ^P.N) (a i)) = _
  exact (congrArg _ pow).trans inv

lemma embrace_house {α t : Qbar} {n : ℕ} (hn : n ≠ 0)
    (e : α^(2*n) - t*α^n + 1 = 0) (ht : House c t) (hc : 0 ≤ c) :
    House (c + 1) α := by
  have eq : (α^n)^2 = t*α^n - 1 := by
    rw [←pow_mul']
    linear_combination e
  apply House.mk
  · intro u hu
    have h := u.abs.add_le (t*α^n) (-1)
    rw [←sub_eq_add_neg, ← eq, map_pow, map_pow, map_mul, map_pow, AbsoluteValue.map_neg, map_one] at h
    rw [Real.exp_add]
    have he : 1 ≤ Real.exp c := Real.one_le_exp hc
    have he' := Real.add_one_le_exp 1
    by_contra! gt
    have gt' : Real.exp c + 1 < u.abs α := by nlinarith
    have le : u.abs α ≤ u.abs α ^ n := le_self_pow₀ (by linarith) hn
    nlinarith [ht.arch hu]
  · intro q u
    have h := u.nonarch (t*α^n) (-1)
    rw [←sub_eq_add_neg, ← eq, map_pow, map_pow, map_mul, map_pow, AbsoluteValue.map_neg, map_one] at h
    by_contra! gt
    have gt' := one_lt_pow₀ gt hn
    rcases le_max_iff.mp h with h|h <;> nlinarith [ht.above u]



lemma Ledger.trace (L : Ledger p E c) :
    ∃ t ∈ E, House (5*c) t ∧ (∀ q ∈ p.W, ∀ u : Above q, Deep u E P.N t) ∧
      (∀ q ∈ p.tame, ∀ u : Above q, Ram E u → u.abs t < 1) := by
  have := L.finite
  have : NumberField E := NumberField.of_module_finite ℚ _
  obtain ⟨w, me, hh, hw, ram⟩ := L.crt (ι := Unit)
    (fun _ u a => ∀ t, u.abs (t-a ()) < 1 → Deep u E P.N t) (by
      intro q hw u
      have h := p.ok (.inl hw)
      obtain ⟨x, hx, f, d⟩ := exists_deep u h.2.1 h.1 (fun x hx => L.FE (p.roots hx))
      exact ⟨fun _ => x, d, fun _ => hx, fun σ hf hd _ => f σ hf hd⟩)
  refine ⟨_, me (), hh (), ?_, fun q ht u r => ram q ht u r ()⟩
  intro q h u
  obtain ⟨a, d, le⟩ := hw q h u
  exact d _ ((le ()).trans_lt (p.lt h).2)

lemma Ledger.enrich (L : Ledger p E c) :
    ∃ M, E ≤ M ∧ Ledger p M (fee (2*P.N) * (6*c)) ∧ Thick p E M := by
  obtain ⟨t, me, hh, deep, ram⟩ := L.trace
  let T := (Embrace.finite P.ne t).toFinset
  have mem {x} : x ∈ T ↔ Embrace P.N x t := Set.Finite.mem_toFinset _
  refine ⟨grow E T, adjoinTuple.le, (L.mono (by linarith [L.one])).adjoin ?_ ?_ ?_ ?_, ?_⟩
  · intro x hx
    exact (embrace_house P.ne (mem.mp hx) hh (by linarith [L.one])).mono (by linarith [L.one])
  · intro σ hf x hx
    have e := (mem.mp hx).map σ
    rw [mem_field_iff.mp me σ hf] at e
    exact mem.mpr e
  · intro q ht u σ hi hf x hx
    have h := mem.mp hx
    have f := mem_field_iff.mp me σ hf
    obtain ⟨q3, nd, _⟩ := p.ok (.inr ht)
    refine ⟨h.square nd (hh.above _) hi f, ?_⟩
    rintro (w|r)
    · exact h.fix nd (hh.above _) (deep q w u).1 hi f
    · exact h.fix_small nd (by omega) (ram q ht u r) hi f
  · simpa [T, Set.ncard_eq_toFinset_card _ (Embrace.finite P.ne t)] using Embrace.ncard P.ne t
  · intro q hw u σ hf hd
    obtain ⟨x, h⟩ := Embrace.exists_embrace P.ne t
    obtain ⟨ef, tf⟩ := adjoinTuple.fixing.mp hf
    exact (deep q hw u).2 x h σ ef hd (tf ⟨_, mem.mpr h⟩)

lemma step (X : Surface) (P : X.Pool) : ∃ A δ, Step P A δ := by
  apply has_step P (5 * (fee (2*P.N) * 6)) (by linarith [fee_one (2*P.N)])
  rintro p c b ⟨ht, E, L, o⟩
  obtain ⟨M, le, LM, thick⟩ := L.enrich
  rw [mul_assoc, mul_assoc]
  refine ⟨M, prepare L o LM le thick (ht.trans ?_)⟩
  have : c ≤ 6*c := by linarith [L.one]
  exact this.trans (le_mul_of_one_le_left (L.nonneg.trans this) (fee_one _))

theorem result (X : Surface) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ᶠ S in atTop, ∀ ℓ ∉ S, ∃ B : ℕ, ∀ (w : ℕ) (k : Knob),
      ∀ᶠ s in k.life, ∀ p, Params X S s p ℓ → ∀ (d : Atlas X p ℓ) (r : Core d S s w N),
        Ordinary d S s r.F B := by
  exact finale step small_basis X

end BSD.FullSha.Seed.Ordinary

end OAI.NumberTheory.BirchSwinnertonDyer
