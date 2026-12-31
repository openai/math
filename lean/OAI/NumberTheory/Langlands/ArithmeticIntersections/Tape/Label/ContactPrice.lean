module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ContactMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Paying for mixed contact

At a large width specializing through row-computed windows, the
excess identity on specialized kernels reads as a contact difference
on four profiles. After averaging on evaluation points it becomes
a contactLaw difference; the global price then gives the mixed
inequality.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open _root_.MeasureTheory Filter
open scoped ENNReal
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

variable [LengthComplete R.G]

public lemma Interpolates.kernel_inf (hl : l.Valid) (ht : t.Valid)
    (i : l.Interpolates) {f g : Profile G} {w : ℝ} (fit : (f ⊔ g).mass ≤ w) :
    l.kernel w (f ⊓ g) = l.kernel w f ⊔ l.kernel w g := by
  have hw := (mass_nonneg _).trans fit
  have k := hl.kernel_laws ht hw
  refine (eq_of_le_of_rk_ge (sup_le (k.anti inf_le_left) (k.anti inf_le_right)) ?_).symm
  have eq := rk_sup_add_rk_inf (l.kernel w f) (l.kernel w g)
  have rk (u : Profile G) (le : u ≤ f ⊔ g) :
      rk (l.kernel w u) = t.mult * (w - u.mass) :=
    (i hw _).trans (by rw [max_eq_left (sub_nonneg.mpr ((mass_le_mass le).trans fit))])
  rw [← k.sup,rk _ le_rfl,rk _ le_sup_left,rk _ le_sup_right] at eq
  rw [rk _ (inf_le_left.trans le_sup_left)]
  linarith only [eq,congrArg (t.mult * ·) (mass_sup_add_mass_inf f g)]

namespace Phase

variable [T2Space G] [SecondCountableTopology G] [HaveTapeRank]
variable (h : l.Phase m)
include h

omit [HaveTapeRank] [T2Space G] in
public lemma primal_fee
    {p} (hp : p ∈ m.retained) {f g : Profile G} {w a b : ℝ}
    (hw : 0 ≤ w) (read : ∀ e, l.HasContact p e (m.h p e) w a b f g) :
    let X := l.spKernel p w a b
    let B := contactLaw p (m.law p)
    X f ⊔ X g ≤ X (f ⊓ g) ∧
      rk (X (f ⊓ g)) - rk (X f ⊔ X g) =
        t.mult * (B (f ⊔ g) + B (f ⊓ g) - B f - B g) := by
  intro X B
  let v := h.motion.places
  have k := h.label.kernel_laws h.tape hw
  have sub : X f ⊔ X g ≤ X (f ⊓ g) := sup_le
    (v.sp_mono hp _ _ _ (k.anti inf_le_left))
    (v.sp_mono hp _ _ _ (k.anti inf_le_right))
  refine ⟨sub,?_⟩
  dsimp only [B]
  have len (T : Sb (P.reduce p a b (t.T w).obj)) :
      rk T = ∫ e : P.Eval p, e.len T.obj ∂P.law p := by
    have loc := (P.place p).isLocal_reduce a b (t.T w).obj
    rw [Place.integral_len _ (loc.of_monic T.incl_monic),Place.len,v.weight hp,div_one]
    rfl
  have int z := integrable_contact p (m.law p) z
  rw [m.law_eq_map p (h.motion.measurable p).aemeasurable] at int
  have comp z : Integrable (fun e => contact p (m.h p e) z) (P.law p) :=
    (int z).comp_measurable (h.motion.measurable p)
  have law z : contactLaw p (m.law p) z = ∫ e, contact p (m.h p e) z ∂P.law p := by
    rw [m.law_eq_map p (h.motion.measurable p).aemeasurable]
    exact integral_map (h.motion.measurable p).aemeasurable (int z).aestronglyMeasurable
  rw [len,len,← integral_sub (Place.integrable_len ..) (Place.integrable_len ..)]
  simp only [law]
  rw [← integral_add (comp _) (comp _), ← integral_sub _ (comp _),
    ← integral_sub _ (comp _),← integral_const_mul]
  · refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    have eq := (read e).excess
    rw [Place.Eval.gap,inf_eq_right.mpr sub] at eq
    exact eq
  · exact ((comp _).add (comp _)).sub (comp _)
  · exact (comp _).add (comp _)

lemma fee_eq {p} (hp : p ∈ m.retained) {f g : Profile G} {w a b : ℝ}
    (fit : (f ⊔ g).mass ≤ w)
    (read : ∀ e, l.HasContact p e (m.h p e) w a b f g) :
    rk (l.spKernel p w a b f ⊓ l.spKernel p w a b g) -
        rk (l.spKernel p w a b (f ⊔ g)) =
      t.mult * (contactLaw p (m.law p) (f ⊔ g) + contactLaw p (m.law p) (f ⊓ g)
        - contactLaw p (m.law p) f - contactLaw p (m.law p) g) := by
  let v := h.motion.places
  let X := l.spKernel p w a b
  have hw := (mass_nonneg _).trans fit
  have k := h.label.kernel_laws h.tape hw
  have id : rk (X (f ⊔ g)) + rk (X (f ⊓ g)) = rk (X f) + rk (X g) := by
    simp only [X,spKernel,v.rk_sp hp,← mul_add]
    rw [k.sup,h.interpolates.kernel_inf h.label h.tape fit,add_comm (rk (_ ⊓ _)),
      rk_sup_add_rk_inf]
  have diff : rk (X f ⊓ X g) - rk (X (f ⊔ g)) =
      rk (X (f ⊓ g)) - rk (X f ⊔ X g) := by linarith only [id,rk_sup_add_rk_inf (X f) (X g)]
  exact diff.trans (h.primal_fee hp hw read).2

variable [R.Excess] [HaveTapeRow]

public lemma eventually_addContacts_submod (f g : Profile G) (F : Finset Nat.Primes)
    (sub : ↑F ⊆ m.retained) :
    ∀ᶠ w in atTop,
      let c := addContacts m.law F (l.source.height w)
      c (f ⊔ g) + c (f ⊓ g) ≤ c f + c g := by
  have every : ∀ᶠ w in atTop, ∀ p ∈ F, ∃ d, ∀ e,
      l.HasContact p e (m.h p e) w 0 d f g := by
    refine (eventually_all_finite F.finite_toSet).mpr fun p hp => ?_
    have atp : l.ValidAt p (m.h p) :=
      ⟨h.tape,h.label,h.subset (sub hp), h.localAt (sub hp)⟩
    obtain ⟨d,dd,ev⟩ := atp.row.broad (f ⊔ g)
    filter_upwards [ev] with w hw
    exact ⟨d, fun e => hw e _ _ dd.le f g le_sup_left le_sup_right (.inl (by simp))⟩
  filter_upwards [every, eventually_ge_atTop (f ⊔ g).mass] with w hw fit
  intro c
  have pw := (mass_nonneg _).trans fit
  let S (f) := ∑ p ∈ F, contactLaw p (m.law p) f
  have top (u) : c u ≠ ∞ ↔ (t.T w).Rational (l.kernel w u) := by
    rw [←height_ne_top_iff h.tape pw]
    exact ENNReal.add_ne_top.trans (and_iff_left
      (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)))
  have form {u} (n : c u ≠ ∞) :
      t.mult * (c u).toReal = -((t.T w).d (l.kernel w u)).toReal + t.mult * S u := by
    obtain ⟨x,y⟩ := ENNReal.add_ne_top.mp n
    dsimp only [c,addContacts]
    rw [ENNReal.toReal_add x y, height_toReal h.tape pw, mul_add,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
      mul_div_cancel₀ _ h.tape.mult_pos.ne']
    simp only [ENNReal.toReal_ofReal (contactLaw_nonneg ..), S]
  by_cases nf : c f = ∞
  · simp [nf]
  by_cases ng : c g = ∞
  · simp [ng]
  have fr := (top f).mp nf
  have gr := (top g).mp ng
  have kjoin := (h.label.kernel_laws h.tape pw).sup f g
  have kmeet := h.interpolates.kernel_inf h.label h.tape fit
  have join : c (f ⊔ g) ≠ ∞ := by rw [top,kjoin]; exact fr.inf gr
  have meet : c (f ⊓ g) ≠ ∞ := by rw [top,kmeet]; exact fr.sup gr
  choose! b hb using hw
  have ex := h.motion.places.sum_excess sub (fun _ => 0) b fr gr
  rw [← kjoin, ← kmeet] at ex
  have sum : t.mult * (S (f ⊔ g) + S (f ⊓ g) - S f - S g) ≤ _ := le_trans (by
    simp only [S,← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl ?_)
    exact fun p hp => (h.fee_eq (sub hp) fit (hb p hp)).symm) ex
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨join,meet⟩)
    (ENNReal.add_ne_top.mpr ⟨nf,ng⟩), ENNReal.toReal_add join meet, ENNReal.toReal_add nf ng]
  apply le_of_mul_le_mul_left _ h.tape.mult_pos
  rw [mul_add,mul_add,form join,form meet,form nf,form ng]
  linarith only [sum]

public lemma mixed_of_energy {E} (he : IsEnergy E)
    (aff : HasAffineHeight l.source.height E) :
    HasMixed (TimeGroup.kappa G) E (rawCross m.retainedᶜ m.law) := by
  refine HasMixed.of_contacts he.congr_ae aff fun f g F sub => ?_
  rw [compl_compl] at sub
  exact ((eventually_gt_atTop (f ⊔ g).mass).and (h.eventually_addContacts_submod f g F sub)).exists

end Phase
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
