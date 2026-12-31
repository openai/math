module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.Screen
public import OAI.ArithmeticGeometry.Langlands.Pack.NF.NumberBox
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Local testing at a light letter
-/

public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Pack.NF
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands

open Real Finset Filter

variable {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K]
    {f : E →+* K} {s : Seq K} {b : PhaseBase K} {t : Seq E}

private def tryAt (t : Seq E) (T ε : ℝ) (i : Axis E) (q p : Nat.Primes) :=
    p ∈ ((ledger t).bill i q).support ∧ ε*T ≤ stamp p ∧
    mass (Tokens.hits (window T) ((ledger t).bill i) p) ≤ exp (-ε*T)

open Classical in
private def probes (t : Seq E) (T ε : ℝ) (i : Axis E) :=
  (band T (T+1/100)).filter fun q => ∃ p, tryAt t T ε i q p

open Classical in
private theorem mem_probes {T ε i q} :
    q ∈ probes t T ε i ↔ q ∈ band T (T+1/100) ∧ ∃ p, tryAt t T ε i q p := mem_filter

/-- Useful dichotomy for progression widths. -/
theorem Frame.narrow [Ground K] {C L : ℝ} (g : Frame f C L) :
    (∀ n : ℕ, ‖(n : K)‖ ≤ 1) ∨ ‖g.u‖ ≤ exp (-L) := by
  by_cases h : arch K
  · right
    have d := g.tiny
    rw [bump, ite_eq_left h] at d
    rwa [exp_neg, ← mul_one (exp L)⁻¹, le_inv_mul_iff₀ (exp_pos _)]
  · left
    intro n
    simpa using Ground.small h (n : ℤ)

private theorem trial [Ground K] [CharZero K] (r : Realizes f s t)
    {D : ℝ} (motor : Motor f b D)
    {C T ε k M S : ℝ} (i : Axis E) (g : Frame f C (10*(k*T)))
    (hc : C ≤ k*T) (hm : 2*k*T ≤ M)
    (d : D ≤ M) (bill : (ledger t).price (window T) ≤ M)
    (st : T+10 ≤ S) (fee : B t S ≤ M)
    (depth : D*M/2 ≤ exp (10*T)) (precision : exp (4*T) ≤ M) :
    ∃ ℓ, LocalTrial s b T k ε (B t S) S
      (rank E * (12+B t S+rank E * B t S)) (probes t T ε i) ℓ g.u g.box := by
  classical
  have cp := g.over.one
  have rp := rank_one E
  have r0 : (0:ℝ) ≤ rank E := zero_le_one.trans rp
  have gl : 0 ≤ 10*(k*T) := by linarith only [hc,cp]
  have normlo : exp (-8*M) ≤ ‖g.u‖ := by
    rw [neg_mul, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    refine g.lo.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (bump_bounds K (one_le_exp gl)).2 (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [hc,cp,hm])

  have height p (hp : p ∈ window T) : htE (t p 1) ≤ B t S :=
    (B_ge _ (band_range hp)).trans (B_mono _ st)
  let R := probes t T ε i
  choose! ℓ h using fun q (hq : q ∈ R) => (mem_probes.mp hq).2
  have slot : R ⊆ window T :=
    fun _ h => band_mono (by linarith) (by linarith) (mem_probes.mp h).1
  have rw p (hp : p ∈ window T) := ready hp ((height p hp).trans fee)
  have tight := exp_le_exp.mpr (show -8*M ≤ -exp (4*T) by
    linarith only [precision, exp_pos (4*T)])
  refine ⟨ℓ, ?_, (fun _ h => (mem_probes.mp h).1),
    (fun q hq => (h q hq).2.1), ?_, ?_, ?_, g.valid gl, ?_, ?_⟩
  · rcases g.narrow with h|h
    · exact Or.inr ⟨h,g.norm_le gl⟩
    · left; rwa [neg_mul, neg_mul, mul_assoc]
  · intro q hq
    exact (tariff.rate_le (h q hq).1).trans ((coord_cost _ _).trans (height q (slot hq)))
  · intro q hq
    obtain ⟨θ,size,here,there⟩ := motor.letter d normlo bill i _ (rw q (slot hq)) _ (h q hq).1
    rw [← r q 1 one_pos]
    refine ⟨θ,_, size.trans (exp_le_exp.mpr depth), here.trans tight, (h q hq).2.2, ?_, ?_⟩
    · intro p hp e
      exact Tokens.mem_hits.mpr ⟨slot hp, e ▸ (h p hp).1⟩
    · intro p hp pe
      rw [← r p 1 one_pos]
      exact (there _ (rw p hp) (fun u => pe (Tokens.mem_hits.mpr ⟨hp,u⟩))).trans tight
  · rw [g.size]
    exact (show k*T ≤ 10*(k*T)+4*C by linarith only [cp, hc]).trans
      (le_mul_of_one_le_left (by linarith only [cp, hc]) rp)
  · intro n hn
    exact g.box_nat (hn.trans (exp_le_exp.mpr (by linarith only [cp,hc])))
  · intro p hp prec
    rw [← r p 1 one_pos]
    have b := B_ge t (band_range hp)
    exact g.small_box gl _ (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl b) (mul_le_mul_of_nonneg_left b r0)) r0)

variable {I : Type} {U : UFrame I} {T : I → ℝ}

private theorem scant [Ground K] [CharZero K] (r : Realizes f s t)
    (poly : Poly (B t)) (rule : Rule (B t)) (hb : GoodPhase b)
    (localPack : LocalPack s b) {ε : ℝ} (εp : 0 < ε)
    (ht : Huge (U.cls T)) (j : I → Axis E) :
    Negligible (U.cls (fun i => slow (T i)))
      (U.cls (fun i => mass (probes t (T i) ε (j i)))) := by
  obtain ⟨D,motor⟩ := motor f hb
  obtain ⟨C,over⟩ := overhead f
  let k i := slow (T i)
  let S i := T i * √(k i)
  let g i := over.frame (10*(k i * T i))
  have kbig : Huge (U.cls k) := (slow_growth ht).1
  have sg : Huge (U.cls S) := by growth [ht,kbig]
  have ks := slow_same ht (X := S)
    (Eventually.and (by growth [ht,kbig]) (by growth [ht,slow_growth ht]))
  have fee : U.cls (fun i => B t (S i)) ≺ₙ U.cls (fun i => k i * T i) := by
    growth [soft rule sg, ht, kbig, ks]

  let cost i := rank E * (12+B t (S i)+rank E * B t (S i))
  have ready : ∀ᶠ i in U.f, ∃ ℓ, LocalTrial s b (T i) (k i) ε (B t (S i)) (S i) (cost i)
      (probes t (T i) ε (j i)) ℓ (g i).u (g i).box := by
    let M i := exp (5*T i)
    have hc : ∀ᶠ i in U.f, C ≤ k i*T i := by growth [ht, kbig]
    have h1 : ∀ᶠ i in U.f, 2*k i*T i ≤ M i := by growth [ht, slow_growth ht]
    have h2 : ∀ᶠ i in U.f, D ≤ M i := by growth [ht]
    have h3 : ∀ᶠ i in U.f, (ledger t).price (window (T i)) ≤ M i := by
      have ht' : Huge (U.cls (fun i => T i + 10)) := by growth [ht]
      have h := (at_large ht' (fit poly).crude).mono fun i hi => hi (T i-10)
      unfold window
      growth [ht, h]
    have h4 : ∀ᶠ i in U.f, T i+10 ≤ S i := by growth [ht,kbig]
    have h5 : ∀ᶠ i in U.f, B t (S i) ≤ M i := by growth [ht, fee, slow_growth ht]
    have h6 : ∀ᶠ i in U.f, D * M i / 2 ≤ exp (10*T i) := by growth [ht]
    have h7 : ∀ᶠ i in U.f, exp (4*T i) ≤ M i := by growth [ht]
    filter_upwards [hc,h1,h2,h3,h4,h5,h6,h7]
    exact fun i => trial r motor (j i) (g i)
  obtain ⟨ℓ,ok⟩ := witness ready
  refine localPack _ U T ε ht εp _ _ _ _ ℓ _ _ fee ?_ sg ?_ ?_ ?_ ?_ ok
  · growth [ht,kbig]
  · growth [ht,kbig]
  · growth [ht,kbig,fee]
  · simp only [Frame.size]
    growth [ht,kbig]
  · simp only [Frame.slack]
    growth

private theorem locate (t : Seq E) (T : ℝ) {ε : ℝ} (εp : 0 < ε) :
    ∃ x : ℝ, ∃ j : Axis E, T-10 ≤ x ∧ x ≤ T+10 ∧
      lossMass (dimmer t ε) (window T) ≤
        (2002 * Fintype.card (Axis E)) * mass (probes t x ε j) := by
  classical
  obtain ⟨g,count,bd,cover⟩ := band_grid (by norm_num : (0:ℝ)<1/100) (T-10) (T+10)
  let G := insert T g ×ˢ univ (α := Axis E)
  let v (z : ℝ × Axis E) := probes t z.1 ε z.2
  have covers : ∀ q ∈ masked (dimmer t ε)ᶜ (window T), ∃ z ∈ G, q ∈ v z := by
    intro q hq
    obtain ⟨qw,qb⟩ := mem_masked.mp hq
    obtain ⟨x,xg,hx⟩ := cover q qw
    obtain ⟨lo,hi⟩ := band_bounds hx
    rw [Set.mem_compl_iff, dimmer, Set.mem_ofPred_eq] at qb
    push Not at qb
    obtain ⟨i,p,hp,long,light⟩ := qb
    refine ⟨(x,i), mem_product.mpr ⟨mem_insert_of_mem xg, mem_univ _⟩, mem_probes.mpr
      ⟨hx,p,hp,(mul_le_mul_of_nonneg_left lo εp.le).trans long, ?_⟩⟩
    refine le_trans (mass_mono ?_) (light.trans
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left lo (neg_nonpos.mpr εp.le))))
    intro q hq
    obtain ⟨qw,qh⟩ := Tokens.mem_hits.mp hq
    exact Tokens.mem_hits.mpr ⟨band_mono (by linarith) (by linarith) qw,qh⟩
  obtain ⟨⟨x,j⟩,xj,best⟩ := exists_max_image G (fun z => mass (v z))
    ((insert_nonempty _ _).product univ_nonempty)
  have ib : T-10 ≤ x ∧ x ≤ T+10 :=
    (mem_insert.mp (mem_product.mp xj).1).elim (fun e => e.symm ▸ ⟨by linarith, by linarith⟩)
      (bd x)
  refine ⟨x,j,ib.1,ib.2,(mass_cover covers).trans ((sum_le_card_nsmul _ _ _ best).trans ?_)⟩
  rw [nsmul_eq_mul, show G.card = _ from card_product .., Nat.cast_mul, card_univ]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have := Nat.cast_le (α := ℝ) |>.mpr (card_insert_le T g)
  rw [max_eq_right (by linarith)] at count
  push_cast at this
  linarith

theorem Realizes.screen [Ground K] [CharZero K] (r : Realizes f s t)
    (poly : Poly (B t)) (rule : Rule (B t)) (hb : GoodPhase b)
    (localPack : LocalPack s b) :
    ∃ S, Broad S ∧ (ledger t).Cheap S := by
  refine NF.screen poly ?_
  intro ε εp I U T ht
  choose X j xl xu bound using fun i => locate t (T i) εp
  have xl := Eventually.of_forall (f := U.f) xl
  have xu := Eventually.of_forall (f := U.f) xu
  have hx : Huge (U.cls X) := by growth [ht,xl]
  have k := slow_same ht (X := X) (Eventually.and (by growth [ht,xl]) (by growth [ht,xu]))
  have pos : ∀ᶠ i in U.f, 0 ≤ lossMass (dimmer t ε) (window (T i)) :=
    Eventually.of_forall fun _ => mass_nonneg _
  growth [slow_growth ht, k, scant r poly rule hb localPack εp hx j,
    Eventually.of_forall (f := U.f) bound, pos]

end OAI.ArithmeticGeometry.Langlands.Pack.NF
