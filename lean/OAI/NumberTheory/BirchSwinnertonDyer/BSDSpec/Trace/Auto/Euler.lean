module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Safe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI

/-!
# Euler products and reflection

Apply pole multiplicities to get control for mixed-weight Euler
products. Deduce Reflection. Prepare for Transfer: tensor-dual
calculus for pure models, irreducibility from a simple pole.
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

@[expose] public noncomputable section

open Abelian Filter
open scoped Topology

open BSD

variable {K : Type} [Field K] [NumberField K] [Places K]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {E : IntermediateField ℚ ℂ} {α : ℝ} {w x : ℕ}
  {V W : Rho (Galois K)} {a b : Params (standard K)}

local notation "F" => standard K

/-! ## Pole control -/

open Pole Transfer Log

/-- Input for a multiplicity N. -/
private def PoleAt (α : ℝ) (V : Rho (Galois K)) (N : ℕ) : Prop :=
  ∀ L : Params F, Valid (F).q L α →
    (∀ᶠ v in cofinite, (L v).sum = V.char ((F).frob v)) →
    HasPole (F).q L α N

private lemma poleAt_mixed (mix : IsMixed F ℓ E α V) :
    PoleAt α V (tate ℓ α V.ss) := by
  exact fun _ hv he => mix.hasPole hv he

private lemma poleAt_pure (pur : IsPure F ℓ E w V) :
    PoleAt w ((V.adj ℓ w).tprod V) (V.ss.homDim V.ss) := by
  exact fun _ hv he => pur.hasPole_adj pur hv he

/-- Pole input shifted and packaged to restore missing factors. -/
private lemma pole_shift {c r : ℝ} {N n : ℕ} {L : Params F}
    (hp : HasPole (F).q L α N)
    (hc : r + c/2 = α + 1/2) (hn : n = 0 ∨ (n = N ∧ r = m α)) :
    ∃ f, Safe c n f ∧
      ∀ᶠ s in far, HasProd (fun v => factor ((F).q v) (L v) (r+s)) (f s) := by
  obtain ⟨u, hu, prod⟩ := hp.2
  let z : ℂ := m α + 1 - r
  refine ⟨_, Safe.pole (fun s => u (r+s)) ?_ z N ?_, ?_⟩
  · intro s hs
    have h : α + 1/2 < ((r : ℂ)+s).re := by
      rw [Complex.add_re, Complex.ofReal_re, ← hc]
      exact add_lt_add_right hs _
    obtain ⟨an, nz⟩ := hu _ h
    exact ⟨an.comp (analyticAt_const.add analyticAt_id), nz⟩
  · refine hn.imp_right fun ⟨h, e⟩ => ⟨h, ?_⟩
    simp [z, e]
  · filter_upwards [far_gt (α + 1 - r)] with s hs
    rw [show s - z = r + s - m α - 1 by dsimp [z]; ring]
    apply prod
    rw [Complex.add_re, Complex.ofReal_re]
    linarith

private lemma local_shift (q : ℕ) (hq : 0 < q) (r : ℝ) (l : Multiset ℂ) (s : ℂ) :
    localL q (denom (l.map fun x => (((q : ℝ)^(-r) : ℝ) : ℂ) * x)) s =
      factor q l (r+s) := by
  rw [localL, denom, factor, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.map_map,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast,
    neg_add, Complex.cpow_add _ _ (by exact_mod_cast hq.ne')]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  simp only [mul_comm ((q : ℂ)^(-(r : ℂ))), mul_assoc]

private lemma cutoff (mix : IsMixed F ℓ E α V)
    (good : (F).V → Prop) (cof : ∀ᶠ v in cofinite, good v) :
    ∃ (S : Finset (F).V) (L : Params F),
      (∀ v ∈ S, L v = 0) ∧
      (∀ v ∉ S, good v ∧ L v = arithmetic F V v) ∧
      Valid (F).q L α ∧ ∀ᶠ v in cofinite, (L v).sum = V.char ((F).frob v) := by
  classical
  have fin := eventually_cofinite.mp (cof.and mix.mixedAt)
  let S := fin.toFinset
  have h (v) (hv : v ∉ S) := not_not.mp (mt fin.mem_toFinset.mpr hv)
  let L v := if v ∈ S then 0 else arithmetic F V v
  refine ⟨S, L, fun _ hv => _root_.ite_eq_left hv, fun v hv => ⟨(h v hv).1, _root_.ite_eq_right hv⟩,
    ⟨⟨V.dim, ?_⟩, ?_⟩, ?_⟩
  · intro v
    by_cases hv : v ∈ S <;> simp [L, hv, arithmetic]
  · intro v
    by_cases hv : v ∈ S
    · simp [L, hv]
    rw [show L v = _ from _root_.ite_eq_right hv]
    exact fun x hx => (h v hv).2.bound x hx (RingHom.id _)
  · filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
    rw [show L v = _ from _root_.ite_eq_right hv]
    exact V.sum_roots _

private lemma mixed_controls {N n : ℕ} {c r : ℝ}
    (mix : IsMixed F ℓ E α V)
    (ha : a =ᶠ[cofinite] twist (-r) (arithmetic F V))
    (pole : PoleAt α V N)
    (hc : r + c/2 = α + 1/2) (hn : n = 0 ∨ (n = N ∧ r = m α)) :
    Controls F c n a := by
  intro D fac
  obtain ⟨S, L, off, onS, valid, cof⟩ := cutoff mix _ (fac.2.and ha)
  obtain ⟨f, hf, prod⟩ := pole_shift (pole L valid cof) hc hn
  refine hf.restore S (fun v => localL ((F).q v) (D v))
    (fun v s => factor ((F).q v) (L v) (r+s)) ?_ ?_ ?_ prod
  · intro v
    have h : 1 < (F).q v := FPlace.one_lt_q v
    exact Extra.finite _ _ (by exact_mod_cast h) (fac.1 v)
  · intro v hv
    ext s
    simp [off v hv, factor]
  · intro v hv
    obtain ⟨⟨hd, hav⟩, hl⟩ := onS v hv
    ext s
    rw [hd, hav, hl]
    exact local_shift _ (FPlace.q_pos v) _ _ _

/-! ## Reflection theorem -/

private lemma arithmetic_controls {c : ℝ} (mix : IsMixed F ℓ E α V)
    (hc : c = 2*α + 1) :
    Controls F c 0 (arithmetic F V) := by
  refine mixed_controls (r := 0) mix ?_ (poleAt_mixed mix)
    (by rw [hc]; ring) (.inl rfl)
  exact Eventually.of_forall fun v => by simp [twist]

private lemma artin_controls (mix : IsMixed F ℓ E α V) (art : W.Artin) :
    Controls F (2*α + 1) 0 (arithmetic F (V.tprod W.dual)) := by
  have m₂ := (art.dual.isPure_adjoin (ℓ := ℓ)).isMixed
  exact arithmetic_controls (mix.tprod_sup m₂) (by simp)

private lemma Product.safe {f} (h : Product canonical f) : Safe 1 0 f := by
  induction h with
  | @euler L _ _ p _ E α V τ D mix art fac =>
    let := choices L
    exact Safe.translate α (artin_controls mix art D fac)
  | extra ex => exact ex.safe
  | mul _ _ ih jh => exact ih.mul jh

theorem reflection : Reflection canonical := by
  constructor
  · exact fun _ _ _ _ hf hg k k' fe =>
      fe.rh k.1 k'.1 (k.safe hf.safe) (k'.safe hg.safe)
  · intro L _ _ p _ E w V pur Λ hΛ fe
    let := choices L
    change IsPure (standard L) .. at pur
    have hc := arithmetic_controls (c := w+1) pur.isMixed (by ring)
    exact hΛ.rh hΛ fe hc hc

/-! ## Pure models -/

/-- Parameters exhibited by a pure model, with the normalization
shift half its weight. -/
structure Exhibits (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (V : Rho (Galois K)) (w : ℕ) (a : Params F) : Prop where
  pure : ∃ E, IsPure F ℓ E w V
  matches' : a =ᶠ[cofinite] twist (-(w/2 : ℝ)) (arithmetic F V)

lemma Exhibits.controls (h : Exhibits ℓ V w a) :
    Controls F 1 0 a := by
  obtain ⟨_, pur⟩ := h.pure
  exact mixed_controls pur.isMixed h.matches' (poleAt_mixed pur.isMixed)
    rfl (.inl rfl)

lemma away (p : Nat.Primes) : ∀ᶠ v in cofinite, (F).p v ≠ p :=
  FPlace.tendsto_p.eventually (eventually_cofinite_ne p)

private lemma dual_scalar (q : ℕ) (hq : 0 < q) (w : ℕ) :
    let t := (((q : ℝ)^(-(w/2 : ℝ)) : ℝ) : ℂ)
    t⁻¹ = t * (q : ℂ)^w := by
  have pos : 0 < (q : ℝ) := by exact_mod_cast hq
  have e : ((q : ℝ)^(-(w/2 : ℝ)))⁻¹ = (q : ℝ)^(-(w/2 : ℝ)) * (q : ℝ)^w := by
    rw [← Real.rpow_neg pos.le, ← Real.rpow_natCast, ← Real.rpow_add pos]
    ring_nf
  dsimp
  exact_mod_cast e

lemma Exhibits.dual (h : Exhibits ℓ V w a) :
    Exhibits ℓ (V.adj ℓ w) w (dual a) := by
  obtain ⟨_, pur⟩ := h.pure
  refine ⟨⟨_, pur.adj⟩, ?_⟩
  filter_upwards [h.matches', away ℓ] with v hav hv
  have roots :
      (V.adj ℓ w).roots ((F).frob v) =
        (V.roots ((F).frob v)).map (fun y => ((F).q v : ℂ)^w * y⁻¹) :=
    V.roots_adj w v hv
  rw [Auto.dual, hav]
  simp only [twist, arithmetic, roots, Multiset.map_map, Function.comp_def]
  have scalar := dual_scalar ((F).q v) (FPlace.q_pos v) w
  dsimp only at scalar
  simp only [mul_inv, scalar, mul_assoc]

lemma Exhibits.pair (h : Exhibits ℓ V w a) (h' : Exhibits ℓ W x b) :
    Exhibits ℓ (V.tprod W) (w+x) (pair a b) := by
  obtain ⟨_, pur⟩ := h.pure
  obtain ⟨_, pur'⟩ := h'.pure
  refine ⟨⟨_, pur.tprod_sup pur'⟩, ?_⟩
  filter_upwards [h.matches', h'.matches'] with v hav hbv
  rw [Auto.pair, hav, hbv]
  simp only [twist, arithmetic, Rho.roots_tprod, Multiset.map_bind,
    Multiset.bind_map, Multiset.map_map, Function.comp_def]
  have hp : 0 < (F).q v := FPlace.q_pos v
  rw [Nat.cast_add, add_div, neg_add, Real.rpow_add (by positivity), Complex.ofReal_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Use the full pole lower bound on self Rankin–Selberg. -/
private lemma Exhibits.self (h : Exhibits ℓ V w a) :
    Controls F 1 (V.ss.homDim V.ss) (Auto.pair a (Auto.dual a)) := by
  obtain ⟨_, pur⟩ := h.pure
  have pair := h.pair h.dual
  obtain ⟨_, both⟩ := pair.pure
  have m₁ := both.isMixed
  have matches₂ := pair.matches'
  rw [show (((w+w : ℕ) : ℝ)/2) = w by push_cast; ring] at m₁ matches₂
  refine mixed_controls m₁ matches₂ ?_ rfl (.inr ⟨rfl, ?_⟩)
  · intro L valid e
    rw [(V.tprod_comm _).char_eq] at e
    exact poleAt_pure pur L valid e
  · simp [m, Active]

lemma Exhibits.irred (h : Exhibits ℓ V w a) (pos : 0 < V.dim) {Λ}
    (c : Completion F (Auto.pair a (Auto.dual a)) Λ)
    (mild : -1 ≤ meromorphicOrderAt Λ 1) :
    V.Irred := by
  have le := (c.safe h.self).simple c.mer mild
  apply V.irred_iff.mpr
  rw [← V.dim_ss] at pos
  exact le.antisymm (V.ss.homDim_self_pos.mpr (Module.finrank_pos_iff.mp pos))

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto
