module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SharpPays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WCuts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardImpl.FinImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SplitFee
open P2 Common SharedCat Filter
open Guard
@[expose] public section

def Covered (ℓ : Nat.Primes) (A : Coeff) (E : Seam) (P : Pole) : Place ℚ → Prop
  | .infinite _ => ArchPays E P
  | .finite w => ℓ ≠ w.p ∧ AwayPays ℓ w.p A E P

def Distinct (ℓ : Nat.Primes) (A : Coeff) (e f : Cut Seam) : Prop :=
  ∀ x y : TimeAxis, 0 < e.val x → 0 < f.val y → A.act ℓ x.g ≠ A.act ℓ y.g

inductive Reserve (V : Place ℚ → Prop) : Cut Pole → Prop
| zero : Reserve V 0
| step {v a} (t) : V v → Reserve V a → Reserve V (a + WKey.duration v t)

lemma Distinct.apart {ℓ : Nat.Primes} {A : Coeff} {e f : Cut Seam} (h : Distinct ℓ A e f) :
    apart e.val f.val := by
  intro x
  exact or_iff_not_imp_left.mpr fun hx =>
    by_contra fun hy => h _ _ (lt_of_le_of_ne (e.2 x) (Ne.symm hx))
      (lt_of_le_of_ne (f.2 x) (Ne.symm hy)) rfl

end

variable {F : Level}

open GuardImpl in
lemma base_winding (w : FPlace F) {E : Seam} {m : ℕ} {b : ℝ} (h : Winding E w.p m)
    (hb : ∀ x, x.R * E x ≤ b) (x) :
    base w x (yw E.toProfile) ≤ m * ENNReal.ofReal b := by
  obtain ⟨U,hc,hU⟩ := h x.t
  let f (k : U) (z : F.Time) := if z.t = x.t + (k.val:ℝ)*period w then ENNReal.ofReal b else 0
  have hpiece (k : U) : base w x (f k) ≤ ENNReal.ofReal b := by
    nth_rw 1 [← show (1:ℕ) * ENNReal.ofReal b = ENNReal.ofReal b from by simp]
    refine base_le w (fun z _ => by unfold f; split; exact le_rfl; exact zero_le) ?_
    intro y z hy hz
    unfold f at hy hz
    split at hy <;> try contradiction
    split at hz <;> try contradiction
    rename_i hy' hz'
    simpa [hy', hz'] using period_pos w
  calc
    _ ≤ base w x (fun z => ∑' k, f k z) := by
      apply base_mono
      intro z hz
      by_cases hp : yw E.toProfile z = 0
      · rw [hp]; exact zero_le
      obtain ⟨k,hk,_⟩ := (sameOrbit_iff w).mp hz
      have e : z.t = x.t + k * period w := by linarith
      have hm : k ∈ U := hU k (F.liftTime z).g (by
        change 0 < E ⟨x.t + k * period w,_⟩
        rw [← e]
        exact yw_ne.mp hp)
      refine le_trans ?_ (ENNReal.le_tsum (⟨k,hm⟩ : U))
      simpa [f, e] using yw_le (p := E.toProfile) hb z
    _ ≤ ∑' _ : U, ENNReal.ofReal b := by
      rw [base_tsum]
      exact ENNReal.tsum_le_tsum hpiece
    _ ≤ _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      gcongr

-- Compare the proof of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.upper_eq_bot`.
lemma quotient_res (F : Level) :
    (GalAbs.quotient F.toIntermediateField.val).toMonoidHom = F.res :=
  MonoidHom.ext fun g => AlgEquiv.ext fun x => Subtype.ext
    ((GalAbs.quotient_apply F.toIntermediateField.val g x).trans (Level.coe_res g x).symm)

lemma lift_conj (w : IPlace F) :
    ∃ g : GQ, F.res g = w.conjOver ℚ ∧ gaussChar g = -1 := by
  let a := F.toIntermediateField.val
  obtain ⟨σ,hσ⟩ := IPlace.exists_smul_eq
    (show (ratInf.over a).below ℚ = w.below ℚ from Subsingleton.elim ..)
  obtain ⟨g,rfl⟩ := F.surjective_res σ
  have he : F.res qbarConj = (ratInf.over a).conjOver ℚ := by
    rw [← IPlace.ratInf_conj, ← quotient_res]
    exact IPlace.quotient_conj ..
  refine ⟨g*qbarConj*g⁻¹,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,he,← hσ,IPlace.conjOver_smul]
  · rw [map_mul,map_mul,map_inv,gaussChar_qbarConj,mul_comm _ (-1),mul_inv_cancel_right]

variable {A : Coeff} {ℓ q : Nat.Primes} {r : ℝ}

def Still (A : Coeff) (ℓ q : Nat.Primes) (r : ℝ) : Prop :=
  ∀ g ∈ localUpper ℚ_[q] r, (A.atPrime q ℓ).act g = 1

lemma lift_still (hs : Still A ℓ q r) {w : FPlace F} (hw : w.p = q)
    {τ} (hτ : τ ∈ w.upper ℚ r) :
    ∃ h, F.res h = τ ∧ A.act ℓ h = 1 := by
  let a := F.toIntermediateField.val
  obtain ⟨σ,hσ⟩ := FPlace.exists_smul_eq
    (((ratPlace q).below_over a).trans (show w.below ℚ = ratPlace q by rw [w.below_rat,hw]).symm)
  obtain ⟨g,rfl⟩ := F.surjective_res σ
  erw [← hσ,FPlace.upper_smul,← FPlace.map_absUpper,quotient_res] at hτ
  obtain ⟨_,⟨_,⟨d,hd,rfl⟩,rfl⟩,rfl⟩ := hτ
  let u := (ratPlace q).loc d
  refine ⟨g*u*g⁻¹,?_,?_⟩
  · rw [map_mul,map_mul,map_inv]; rfl
  · have hu : A.act ℓ u = 1 := hs d hd
    rw [map_mul,map_mul,hu,mul_one,← map_mul,mul_inv_cancel,map_one]

lemma fee {P : Pole} {d : ℝ} {w : Place F} {v} (hw : w.below ℚ = v) (hp : d • Pole.atBase v ≤ P) :
    ENNReal.ofReal d ≤ ENNReal.ofReal (P.down F w) := by
  apply ENNReal.ofReal_le_ofReal
  simpa [Pole.down_atBase, hw] using Pole.down_mono _ _ F w hp

lemma height {E : Seam} {b : ℝ} (h : ∀ t, E.transpose t ≤ b) (x) : x.R * E x ≤ b := by
  simpa [Seam.toProfile_transpose,Profile.transpose_apply] using h x⁻¹

structure Split (A : Coeff) (ℓ : Nat.Primes) (F : Level) (e f : Cut Seam) : Prop where
  apart : Distinct ℓ A e f
  lev₁ : e.val.AtLevel F
  lev₂ : f.val.AtLevel F

variable {e f : Cut Seam}

noncomputable abbrev cst (e f : Cut Seam) (w : Place F) :=
  cost F w (Rx.ofSeam e.val.toProfile) (Rx.ofSeam f.val.toProfile)

namespace Split
variable (h : Split A ℓ F e f)
include h

lemma lift_pair {x y : F.Time} (hx : 0 < e.val.down F x) (hy : 0 < f.val.down F y)
    (g : GQ) (hg : F.res g = x.g⁻¹ * y.g) :
    A.act ℓ g ≠ 1 ∧
    ∃ d, 0 < (e.val+f.val) ⟨x.t,d⟩ ∧ 0 < (e.val+f.val) ⟨y.t,d*g⟩ := by
  obtain ⟨t,x⟩ := x
  obtain ⟨s,y⟩ := y
  change F.res g = x⁻¹ * y at hg
  obtain ⟨d,rfl⟩ := F.surjective_res x
  have he : y = F.res (d*g) := by rw [map_mul,hg,mul_inv_cancel_left]
  subst y
  have hx' : 0 < e.val ⟨t,d⟩ := by rw [← h.lev₁.down_resTime]; exact hx
  have hy' : 0 < f.val ⟨s,d*g⟩ := by rw [← h.lev₂.down_resTime]; exact hy
  refine ⟨fun eq => h.apart _ _ hx' hy' ?_, d, add_pos_of_pos_of_nonneg hx' (f.2 _),
    add_pos_of_nonneg_of_pos (e.2 _) hy'⟩
  change A.act ℓ d = A.act ℓ (d*g)
  rw [map_mul,eq,mul_one]

lemma no_upper {x y : F.Time} (hx : 0 < e.val.down F x) (hy : 0 < f.val.down F y)
    {w : FPlace F} (hs : Still A ℓ w.p r) :
    x.g⁻¹ * y.g ∉ w.upper ℚ r := by
  intro hw
  obtain ⟨g,hg,eq⟩ := lift_still hs rfl hw
  exact (h.lift_pair hx hy g hg).1 eq

lemma inv_mul_ne_one {x y : F.Time} (hx : 0 < e.val.down F x) (hy : 0 < f.val.down F y) :
    x.g⁻¹ * y.g ≠ 1 := fun eq =>
  (h.lift_pair hx hy 1 (by rw [eq,map_one])).1 (map_one _)

lemma arch_zero {w : IPlace F} (hc : GaussConstant (e.val+f.val)) :
    cst e f (.infinite w) = 0 := by
  refine cost_arch_zero (fun x y hx hy eq => ?_)
  have he : (x.g⁻¹ * y.g) • w = w := by rw [mul_smul,←eq,inv_smul_smul]
  have he' := (IPlace.smul_eq_iff.mp he).resolve_left (h.inv_mul_ne_one hx hy)
  obtain ⟨g,hg,hc'⟩ := lift_conj w
  obtain ⟨d,h₁,h₂⟩ := (h.lift_pair hx hy g (hg.trans he'.symm)).2
  have := hc _ _ h₁ h₂
  simp only at this
  rw [map_mul,hc',eq_comm,mul_eq_left] at this
  exact (by decide : (-1 : ℤˣ) ≠ 1) this

lemma arch (w : IPlace F) {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (span : HasSpan (e.val+f.val) s) (ht : ∀ t, (e.val+f.val).transpose t ≤ b) :
    cst e f (.infinite w) ≤ ENNReal.ofReal (b*s) := by
  let T := {t | ∃ x, 0 < (e.val+f.val) x ∧ t = TimeType.t x}
  let a := sInf T
  refine le_trans (cost_arch_color (w := w) (show a ≤ a+s from le_add_of_nonneg_right hs)
    e.2 f.2 hb ?_ (height ht) (fun x y hx hy eq => h.inv_mul_ne_one hx hy
      (by rw [eq,inv_mul_cancel]))) (by simp)
  · intro x hx
    have hm : x.t ∈ T := ⟨x,hx,rfl⟩
    have hl : x.t - s ∈ lowerBounds T :=
      fun _ ⟨y,hy,eq⟩ => eq.symm ▸ (sub_lt_comm.mp (span x y hx hy)).le
    exact ⟨csInf_le ⟨_,hl⟩ hm, sub_le_iff_le_add.mp (le_csInf ⟨_,hm⟩ hl)⟩

lemma fin_zero {w : FPlace F} (hs : Still A ℓ w.p 0)
    (hw : SingleWinding (e.val+f.val) w.p) :
    cst e f (.finite w) = 0 := by
  refine cost_fin_zero (fun x y hx hy he => ?_)
  obtain ⟨k,hk,hf⟩ := (sameOrbit_iff w).mp he
  obtain ⟨g,hg'⟩ := F.surjective_res (x.g⁻¹ * y.g)
  obtain ⟨d,h₁,h₂⟩ := (h.lift_pair hx hy g hg').2
  obtain rfl := hw _ _ h₂ h₁ _ hk
  exact h.no_upper (w := w) (r := 0) hx hy hs (by simpa [FPlace.upper_nonpos _ _ le_rfl] using hf)

lemma covered (w : Place F) (P : Pole)
    (hp : Covered ℓ A (e.val+f.val).transpose P (w.below ℚ)) :
    cst e f w ≤ ENNReal.ofReal (P.down F w) := by
  cases w with
  | finite w =>
    have hw : (Place.finite w).below ℚ = .finite (ratPlace w.p) :=
      congrArg Place.finite w.below_rat
    rw [hw, Covered, show (ratPlace w.p).p = w.p from rfl] at hp
    rcases hp.2 with ⟨hs,hg⟩|⟨m,b,C,hb,hm,ht,hC,hu,hp⟩
    · rw [h.fin_zero (fun g hg' => hg g (localUpper_le_inertia _ _ hg'))
        (by simpa using hs.transpose)]
      exact zero_le
    · exact (GuardImpl.cost_fin_of_base_upper hC hb (height ht)
        (base_winding w (by simpa using hm.transpose) (height ht))
        (fun _ _ hx hy _ _ e => le_of_not_gt fun gt =>
          h.no_upper hx hy (hu _ gt) e)).trans (fee hw hp)
  | infinite w =>
    have hw : (Place.infinite w).below ℚ = .infinite ratInf :=
      congrArg Place.infinite (Subsingleton.elim ..)
    rw [hw, Covered] at hp
    rcases hp with hc|⟨s,b,hs,hb,span,ht,hp⟩
    · rw [h.arch_zero (by simpa using hc.transpose)]
      exact zero_le
    · exact (h.arch w hs hb (by simpa using span.transpose) ht).trans (fee hw hp)

end Split

private lemma reserve (V : Place ℚ → Prop) (c : Place F → ENNReal)
    (ht : ∀ w, c w < ⊤) (hf : Set.Finite {w | c w ≠ 0}) :
    ∃ d, Reserve V d ∧ d.val.IsPin ∧ d.val.AtLevel F ∧
      ∀ w, V (w.below ℚ) → c w ≤ ENNReal.ofReal (d.val.down F w) := by
  suffices ∀ s : Set (Place F), s.Finite → (∀ w ∈ s, V (w.below ℚ)) →
      ∃ d, Reserve V d ∧ d.val.IsPin ∧ d.val.AtLevel F ∧
        ∀ w ∈ s, c w ≤ ENNReal.ofReal (d.val.down F w) by
    obtain ⟨d,h1,h2,h3,h⟩ := this {w | c w ≠ 0 ∧ V (w.below ℚ)}
      (hf.subset fun _ => And.left) (fun _ => And.right)
    exact ⟨d,h1,h2,h3,fun w hw => le_of_not_gt fun gt =>
      (h w ⟨ne_of_gt (zero_le.trans_lt gt),hw⟩).not_gt gt⟩
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0,.zero,.zero,.zero _,fun _ hw => hw.elim⟩
  | @insert w s _ _ ih =>
    intro hv
    obtain ⟨d,h1,h2,h3,h⟩ := ih (fun _ hw => hv _ (.inr hw))
    let t : Cut ℝ := ⟨(c w).toReal,ENNReal.toReal_nonneg⟩
    let d' := WKey.duration (w.below ℚ) t
    refine ⟨d+d',.step t (hv _ (.inl rfl)) h1, h2.add ((Pole.isPin_atBase _).smul _),
      h3.add ((Pole.atLevel_atBase _ _).smul _),?_⟩
    rintro w' (eq|hw)
    · subst w'
      exact le_trans (ENNReal.ofReal_toReal (ht w).ne).symm.le (fee rfl (show d'.val ≤ _ from
        le_add_of_nonneg_left d.2))
    · exact (h _ hw).trans (ENNReal.ofReal_le_ofReal (Pole.down_mono _ _ F w'
        (le_add_of_nonneg_right d'.2)))

public lemma reserve_guard (P : Cut Pole) (hP : P.val.IsPin)
    (he : edge e.val) (hf : edge f.val) (ha : Distinct ℓ A e f) :
    ∃ d, Reserve (fun v => ¬ Covered ℓ A (e.val+f.val).transpose P.val v) d ∧
      costEdges e.val f.val (P+d).val := by
  have hl (x : Seam) : ∀ᶠ F in atTop, x.AtLevel F :=
    let ⟨L,hL⟩ := x.level
    (eventually_ge_atTop L).mono fun _ => hL.mono
  obtain ⟨F,hl,hr,hp⟩ := ((hl e.val).and ((hl f.val).and P.val.eventually_atLevel)).exists
  let h : Split A ℓ F e f := ⟨ha,hl,hr⟩
  let V (v) := ¬ Covered ℓ A (e.val+f.val).transpose P.val v
  have hfin := finiteCosts_apart (F := F) e.2 f.2 ha.apart he hf
  obtain ⟨d,h1,h2,h3,hc⟩ := reserve V (cst e f) hfin.lt_top hfin.finite
  refine ⟨d,h1,(Seam.costEdges_pole ..).mpr ⟨F,(P+d).2,hP.add h2,⟨hl,.zero _,.zero _⟩,
    ⟨hr,.zero _,.zero _⟩, hp.add h3, fun w => ?_⟩⟩
  by_cases hw : V (w.below ℚ)
  · exact (hc w hw).trans (ENNReal.ofReal_le_ofReal (Pole.down_mono _ _ F w
      (le_add_of_nonneg_left P.2)))
  · exact (h.covered w P.val (not_not.mp hw)).trans (ENNReal.ofReal_le_ofReal (Pole.down_mono _ _ F w
      (le_add_of_nonneg_right d.2)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SplitFee
