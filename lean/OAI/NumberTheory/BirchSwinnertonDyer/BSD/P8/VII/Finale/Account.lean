module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Tam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Taylor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Local

/-!
# The integer square and the packet
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law BSDSpec.P8.Law

variable {p q : Nat.Primes}
local notation "L" => K q p.val
local notation "i" => algebraMap ℚ L

@[expose] def income (A : Points ℚ) (p q : Nat.Primes) : ℕ :=
  let X := A.over (K q p.val)
  if X.rank = 1 then X.shaOrder / A.shaOrder else 0

section
variable (A : AV ℚ)
local notation "X" => A.bc i
local notation "I" => income A.spec p q

variable [Places (K q p.val)]

open GS in
private lemma inject (h : NoP A.Sha p) (deg : Module.finrank ℚ L = p.val) :
    A.spec.shaOrder ∣ (X).spec.shaOrder := by
  rw [A.spec_shaOrder,(X).spec_shaOrder]
  let T : End A.toGS →+ _ :=
    ⟨⟨GS.NatHom.onSha,onSha_zero⟩,onSha_add⟩
  have comp : (A.resTrace L).onSha.comp (A.resUnit L).onSha = p.val • AddMonoidHom.id _ := by
    rw [← onSha_comp, resUnit_resTrace, deg]
    change T _ = _
    refine (map_nsmul T _ _).trans ?_
    exact congrArg (p.val • ·) onSha_id
  refine AddSubgroup.card_dvd_of_injective
    (((X).resSha ℚ).toAddMonoidHom.comp (A.resUnit L).onSha)
    (((X).resSha ℚ).injective.comp (Injective.of_comp (f := (A.resTrace L).onSha) ?_))
  change Injective ((A.resTrace L).onSha.comp _)
  rw [comp]
  exact h.injective

private lemma div_square {a b : ℕ} (hne : a ≠ 0) (ha : IsSquare a) (hb : IsSquare b)
    (hd : a ∣ b) : IsSquare (b / a) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  rw [← sq, ← sq, Nat.pow_dvd_pow_iff two_ne_zero] at hd
  obtain ⟨z,rfl⟩ := hd
  exact ⟨z, by rw [mul_mul_mul_comm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hne)]⟩

private lemma unspent {G : Type} [AddCommGroup G] [Finite G] :
    NoP G p ↔ ¬ p.val ∣ Nat.card G := by
  rw [NoP.iff_ord,dvd_iff_padicValNat_ne_zero (Nat.card_pos (α := G)).ne',not_not]

variable (s : GramPol A)
include s

private lemma account (hp : Site A p) (hq : q ∈ eligible A.spec p) (rk : A.rank = 1) :
    ((X).rank = 1 → (X).spec.shaOrder = A.spec.shaOrder * I) ∧
    IsSquare I ∧ (¬ p.val ∣ I ↔ Minimal A.spec p q) := by
  obtain ⟨P,-,g⟩ := hp.negative s
  rw [g.stable hq, AV.Stable, rk]
  let ψ := power q p.val (double_dvd hp.odd hq)
  have hd := inject A hp.sha ψ.K_finrank
  by_cases hr : (X).rank = 1
  · have e : I = (X).spec.shaOrder / A.spec.shaOrder := ite_eq_left hr
    have mul : (X).spec.shaOrder = A.spec.shaOrder * I :=
      by rw [e, Nat.mul_div_cancel' hd]
    have u : ¬ p.val ∣ A.spec.shaOrder := A.spec_shaOrder.symm ▸ unspent.mp hp.sha
    refine ⟨fun _ => mul, ?_, ?_⟩
    · rw [e]
      apply div_square _ _ _ hd <;> rw [AV.spec_shaOrder]
      · exact Nat.card_pos.ne'
      · exact s.square
      · exact (s.bc i).square
    · rw [and_iff_right hr,unspent,← (X).spec_shaOrder,mul,p.prop.dvd_mul,or_iff_right u]
  · rw [show I = 0 from ite_eq_right hr]
    simp [hr]

private lemma reg (deg : Module.finrank ℚ L = p.val)
    (free : IsAddTorsionFree (A.pts ℚ)) (ra : A.rank = 1) (rx : (X).rank = 1)
    (sur : Surjective (A.extend ℚ L)) :
    IsAddTorsionFree ((X).pts L) ∧ (X).regulator = p.val * A.regulator := by
  let e : A.pts ℚ ≃+ (X).pts L := AddEquiv.ofBijective _ ⟨A.extend_injective .., sur⟩
  have hx : IsAddTorsionFree ((X).pts L) :=
    e.symm.injective.isAddTorsionFree e.symm.toAddMonoidHom
  refine ⟨hx,?_⟩
  obtain ⟨x,k⟩ := exists_leader ra
  have m : Leader (A := X) (e x) := by
    refine eq_top_iff.mpr ?_
    rintro z -
    obtain ⟨y,rfl⟩ := e.surjective z
    obtain ⟨n,rfl⟩ : y ∈ AddSubgroup.zmultiples x := k.symm ▸ AddSubgroup.mem_top _
    exact ⟨n,(map_zsmul ..).symm⟩
  rw [← s.reg_one ra k, ← (s.bc i).reg_one rx m, ← nsmul_eq_mul]
  have := (s.P.heightFacts (algebraMap ℚ ℚ)).map (j := i) rfl x x
  rw [deg] at this
  exact this

private lemma amount (ws : Stripe s.P.spec) (tam : Holds A p) (hp : Site A p)
    (hq : q ∈ eligible A.spec p) (hr : (X).rank = 1) :
    (X).B / (X).period / (A.B / A.period) = p.val * (I : ℝ) := by
  have rk : A.rank = 1 := ws.rank
  obtain ⟨P,-,g⟩ := hp.negative s
  let ψ := power q p.val (double_dvd hp.odd hq)
  have good := (g.cruise hq).good
  obtain ⟨free,re⟩ := reg A s ψ.K_finrank ws.torsion rk hr
    ((g.cruise hq).points ψ (hr.trans rk.symm))
  have t (v) : A.tamagawa v = 1 := (A.spec_tamagawa v).symm.trans (ws.tamagawa _)
  rw [s.B ws.torsion t,(s.bc i).B free (fun w => tam L ψ.K_finrank w (Packet.goodRam A ψ good w)),
    re,(account A s hp hq rk).1 hr,Nat.cast_mul]
  have := (sha_pos A).ne'
  have := A.period_pos.ne'
  have := (X).period_pos.ne'
  have := A.regulator_pos.ne'
  field_simp


omit s in
private lemma ratio (ψ : Character q p.val) (dim : A.dim = 2)
    (good : A.GoodAt (ratPlace q)) :
    q.val ^ (p.val-1) / A.period ^ (p.val-1) * ((X).B / A.B) =
    (X).B / (X).period / (A.B / A.period) := by
  have := ψ.totalReal
  have hp := A.period_bc_totallyReal _ (Packet.goodRam A ψ good)
  have hd : |(NumberField.discr L : ℝ)| = (q.val : ℝ)^(p.val-1) := by
    simpa using congrArg (Nat.cast : ℕ → ℝ) ψ.discr_natAbs
  rw [dim, Real.sq_sqrt (abs_nonneg _), hd, ψ.K_finrank,
    show A.period^p.val = A.period^(p.val-1) * A.period by
      rw [← pow_succ,Nat.sub_add_cancel p.prop.pos]] at hp
  have := A.period_pos.ne'
  have := (X).period_pos.ne'
  have := A.B_ne_zero
  field_simp
  linear_combination (X).B * hp

private lemma packet (ws : Stripe s.P.spec) (tam : Holds A p) (hp : Site A p)
    (hq : q ∈ eligible A.spec p) (ha : coeff A.spec = A.B)
    (hx : coeff (X).spec = (X).B) (ψ : Character q p.val) :
    ψ.Sound A.spec ∧ ψ.V A.spec = p.val * I := by
  have g := ((eligible_iff ..).mp hq).1
  have sound : ψ.Sound A.spec :=
    fun z _ => Packet.twistValues _ A.spec_isAV _ (ψ.twistLine_geo_open z)
  refine ⟨sound, ?_⟩
  have h := Packet.step A ψ (Packet.adjacent_one p)
    (Packet.layer_one A _ (ha ▸ lead A)) (Packet.layer_K A ψ g
      ((hx ▸ lead (X) : HasLead _ _ (X).B).congr (Packet.factorization ψ A))) sound (Packet.rank_le A L)
  rw [show A.rank = 1 from ws.rank] at h
  by_cases hr : (X).rank = 1
  · rw [h.2 (h.1.mpr hr)]
    unfold Packet.reduced
    exact_mod_cast amount A s ws tam hp hq hr
  · rw [show I = 0 from ite_eq_right hr,Nat.cast_zero,mul_zero]
    exact of_not_not (mt h.1.mp hr)

end

@[expose] def Receives (J : Points ℚ) {F : Type} [Field F] [NumberField F]
    (χ : Chars F ℚ) (A : Points ℚ) (p q : Nat.Primes) : Prop :=
  let X := A.over (K q p.val)
  let t := income A p q
  (¬ p.val ∣ t ↔ Minimal A p q) ∧
  1 ≤ X.rank ∧
  X.euler.HasLeading X.rank (coeff X) ∧
  normalized J F p A χ q = t ∧
  Nonempty (Character q p.val) ∧
  (∀ ψ : Character q p.val, ψ.Sound A ∧ ψ.V A = p.val * t) ∧
  (X.rank = 1 → X.shaOrder = A.shaOrder * t) ∧ IsSquare t

lemma receives (A : AV ℚ) (s : GramPol A) (ws : Stripe s.P.spec)
    (dim : A.dim = 2) (hp : Site A p) (tam : Holds A p) (hq : q ∈ eligible A.spec p)
    (J : Points ℚ) {F : Type} [Field F] [NumberField F] (χ : Chars F ℚ)
    (ex : Exact A.spec) (per : A.spec.period = J.period / disc χ) :
    Receives J χ A.spec p q := by
  let := Places.canonical L
  let X := A.bc i
  have r : A.rank = 1 := ws.rank
  obtain ⟨mul,sq,test⟩ := account A s hp hq r
  let ψ := power q p.val (double_dvd hp.odd hq)
  have ha : coeff A.spec = A.B := by
    rw [BSDSpec.P8.VII.Exact,A.spec_period,A.spec_regulator] at ex
    exact ex.trans (s.B ws.torsion (fun v => (A.spec_tamagawa v).symm.trans (ws.tamagawa _))).symm
  have one : defect A = 1 := mul_left_cancel₀ A.B_ne_zero (by rw [← coeff_eq,ha,mul_one])
  have hx : coeff X.spec = X.B := by
    have d : defect X = _ := defect_upper (A := A) (F := L)
    rw [coeff_eq,d,one,one_pow,mul_one]
  refine ⟨test,r ▸ Packet.rank_le A L,?_,?_,⟨ψ⟩,packet A s ws tam hp hq ha hx,mul,sq⟩
  · change X.spec.euler.HasLeading X.rank (coeff X.spec)
    rw [X.spec_euler, BSDSpec.P8.leading_iff]
    exact lead X
  change _ * (if X.rank = 1 then coeff X.spec / coeff A.spec else 0) = _
  rw [hx,ha, ← per,A.spec_period]
  by_cases hr : X.rank = 1
  · rw [ite_eq_left hr, mul_comm (p.val : ℝ), ← div_div, div_mul_eq_mul_div,
      ratio A ψ dim (((eligible_iff ..).mp hq).1), amount A s ws tam hp hq hr,
      mul_div_cancel_left₀ _ (by exact_mod_cast p.prop.ne_zero)]
  · rw [ite_eq_right hr,mul_zero,show income A.spec p q = 0 from ite_eq_right hr,Nat.cast_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
