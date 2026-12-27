module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Attach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.First
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.End
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Finish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Quad

/-!
# Prescribed splitting

See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.prescribed`.

For j = 0 or 1, the positive leading term of the smoothed first
moment gives infinitely many quadratic twists with a nonzero central
value (j = 0) or derivative (j = 1). The root number and
`Spec.central_jet` then give vanishing order exactly j.
The argument adapts the first-moment method of Radziwiłł and
Soundararajan (arXiv:1403.7067v1).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open BSD.Common

private lemma signed_infinite (s : Setup) (hp : s.Panorama) (P : ℤ → Prop)
    (h : ∀ D : Core, 1 < D.1.val → s.Good D.1 → s.first D.1 ≠ 0 → P (disc D.1)) :
    {d : ℤ | 1 < d.natAbs ∧ Squarefree d.natAbs ∧ (d : ZMod s.M0) = 1 ∧
      d.sign = s.κ ∧ P d}.Infinite := by
  let o : Core := ⟨1, squarefree_one⟩
  have hp := hp.days.sdiff (Set.finite_singleton o)
  let val (D : Core) := s.κ * (D.1 : ℤ)
  have inj : Function.Injective val := by
    intro D D' e
    have hn : s.κ ≠ 0 := by rcases s.pm with p|p <;> simp [p]
    exact Subtype.ext (PNat.coe_inj.mp (Int.ofNat_inj.mp (mul_left_cancel₀ hn e)))
  refine (hp.image inj.injOn).mono ?_
  rintro _ ⟨D, ⟨⟨e, hv⟩, hne⟩, rfl⟩
  have hg : s.Good D.1 := split_eq e
  have hd : 1 < D.1.val := lt_of_le_of_ne D.1.pos (fun eq =>
    hne (Subtype.ext (PNat.coe_inj.mp eq.symm)))
  have de : val D = disc D.1 := by rw [disc, hg.shade_eq s.pm s.eight]
  simp only [_root_.Set.mem_ofPred_eq, de, disc_size (Setup.good_odd hg)]
  refine ⟨hd, D.2, ?_, ?_, h D hd hg hv⟩
  · rw [disc, hg.shade_eq s.pm s.eight, Int.cast_mul, Int.cast_natCast, e]
    rcases s.pm with p|p <;> simp [p]
  · have hpos : (0 : ℤ) < D.1 := by positivity
    rw [disc, hg.shade_eq s.pm s.eight, Int.sign_mul, Int.sign_eq_one_of_pos hpos]
    rcases s.pm with p|p <;> simp [p]

namespace Spec

variable {E T : EC ℚ} (P : Spec E) {q : ℕ+}

lemma globe_std :
    P.setup.globe.std = E.entireL ∘ (fun z => 1+z) := by
  have hf : Differentiable ℂ (fun z : ℂ => 1+z) := by fun_prop
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 3)
    (fun z _ => P.setup.globe.diff_std.analyticAt z)
    (fun z _ => (E.entireL_differentiable.comp hf).analyticAt z) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 1 < (3:ℂ).re))] with z hz
  have hz' : 3/2 < (1+z).re := by simp; linarith
  rw [Function.comp_apply,E.entireL_eq_L hz']
  refine (P.setup.globe.std_sum hz).unique ?_
  refine (drop_zero (E.hasSum_an hz') (by simp)).congr_fun fun n => ?_
  rw [Globe.term,Setup.globe_a]
  change coeff E n * _ = _
  have hl : Complex.log n = ht n := by
    rw [ht,Complex.ofReal_log (by positivity),Complex.ofReal_natCast]
  rw [coeff,Complex.cpow_def_of_ne_zero (by simp),hl,
    div_eq_mul_inv _ (cexp _),← Complex.exp_neg]
  simp only [fuse]; congr 1 <;> ring

lemma spins (Q : Spec T) (hs : Squarefree q.val) (hc : q.Coprime P.setup.M0)
    (h : E.GeometricTwist T (nchi q)) :
    P.setup.Spins q Q.setup := by
  have ho := cp_odd P.setup.eight hc
  obtain ⟨ht,hl,hr⟩ := h.tame_sign ho hs
    ((PNat.coprime_coe ..).mpr (hc.symm.coprime_dvd_left P.setup.level).symm)
  constructor
  · exact PNat.coe_inj.mp hl
  · intro n
    change coeff T n = coeff E n * _
    rw [coeff,coeff,ht.an,← zchi_nat,zchi_apply,Int.cast_mul]
    ring
  · rw [← zchi_cast,zchi_apply]
    push_cast
    exact_mod_cast hr

lemma panorama : P.setup.Panorama := by
  refine P.setup.panorama_of_spins (fun q hs hc => ?_)
  obtain ⟨T,h⟩ := E.exists_twist (nchi q)
  exact ⟨T,basic T 0 (Or.inl rfl),P.spins _ hs hc h⟩

/-- Exact identification of every desired moment input:
primitive central value/derivative = `first` (and in particular
`Setup.first_sum` gives the AFE). -/
theorem central_jet (hs : Squarefree q.val) (hg : P.setup.Good q) :
    (∃ T, E.DiscTwist T (disc q)) ∧
      ∀ T, E.DiscTwist T (disc q) →
        T.conductor = E.conductor * q.val^2 ∧
        T.rootNumber = (-1)^P.j ∧
        T.entireL 1 = (if P.j = 0 then P.setup.first q else 0) ∧
        (P.j = 1 → deriv T.entireL 1 = P.setup.first q) := by
  have ho := Setup.good_odd hg
  simp only [EC.discTwist_iff ho hs]
  refine ⟨E.exists_twist _,fun T h => ?_⟩
  let Q := basic T 0 (Or.inl rfl)
  have spin := P.spins Q hs (hg.cp P.setup.pm) h
  have jet := spin.jet hg
  rw [Q.globe_std,Function.comp_apply,add_zero,
    deriv_comp _ (T.entireL_differentiable _) (by fun_prop)] at jet
  refine ⟨congrArg PNat.val spin.level,?_,jet.1,fun hj => by simpa using jet.2 hj⟩
  exact_mod_cast spin.sign.trans (Setup.good_sign hg)

end Spec

end BSD.P6.TwistMoment

namespace BSD.Common.EC

open BSD.P6.TwistMoment

theorem prescribed (E : EC ℚ) (M : ℕ) (hM : 0 < M) (he : 8 ∣ M)
    (hl : E.conductor ∣ M) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    {d : ℤ |
      1 < d.natAbs ∧ Squarefree d.natAbs ∧ (d : ZMod M) = 1 ∧
      d.sign = E.rootNumber * (-1)^j ∧
      (∃ T, E.DiscTwist T d) ∧
      ∀ T, E.DiscTwist T d →
        analyticOrderAt T.entireL 1 = j ∧
        T.conductor = E.conductor * d.natAbs^2 ∧
        T.rootNumber = (-1)^j ∧
        E.GeomIsogenous T.toGS ∧
        ¬ E.Isogenous T.toGS}.Infinite := by
  let P : Spec E := ⟨⟨M, hM⟩, hl, he, j, hj⟩
  apply signed_infinite P.setup P.panorama
  intro D hd hg hv
  obtain ⟨exists_tw,day⟩ := P.central_jet D.2 hg
  refine ⟨exists_tw,fun T hdisc => ?_⟩
  obtain ⟨hl',hr,hval,hdiff⟩ := day T hdisc
  have ho := Setup.good_odd hg
  have ht := (discTwist_iff ho D.2 E T).mp hdisc
  have hp := nchi_primitive ho D.2
  have hc : D.1.val.Coprime E.conductor := (PNat.coprime_coe ..).mpr (Setup.good_cp hg)
  have good (q : Nat.Primes) (hq : q.val ∣ D.1.val) : E.degree q = 2 :=
    (E.degree_two q).mpr (q.prop.coprime_iff_not_dvd.mp (hc.of_dvd_left hq))
  rw [disc_size ho]
  refine ⟨?_,hl',hr,ht.geom,ht.not_isogenous hp good hd⟩
  change analyticOrderAt _ _ = (P.j : ℕ∞)
  have ha := T.entireL_differentiable.analyticAt 1
  rcases P.cases_j with h|h
  · rw [h,Nat.cast_zero,ha.analyticOrderAt_eq_zero,hval,_root_.ite_eq_left h]
    exact hv
  · rw [h,Nat.cast_one]
    refine ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ?_ ?_
    · rw [hval,h,_root_.ite_eq_right one_ne_zero]
    · rwa [hdiff h]

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
