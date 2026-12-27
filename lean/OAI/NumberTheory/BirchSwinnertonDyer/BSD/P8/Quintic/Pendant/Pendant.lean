module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Margins.Margins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Polar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Frob
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization

/-!
# Polarizations on the isogeny class
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Pendant

open Common Opening CategoryTheory
open P6.Three89 (F1)

attribute [local instance] field

local notation "p" => (5:ℕ)

private abbrev step := Λ.onPts O
private abbrev stable5 (T : AddSubgroup Opening.geo) :=
  ∀ σ : GalAbs ℚ, ∀ x ∈ T, σ • x ∈ T

open GS.NatHom

private lemma flood (T : AddSubgroup Opening.geo) (ht : stable5 T)
    (z) (tz : z ∈ T) (zz : step z = 0) (nz : z ≠ 0) : step.ker ≤ T := by
  obtain ⟨e,he⟩ := kernel_lam
  obtain ⟨x,hx⟩ := e.surjective ⟨z,zz⟩
  have xz : L.Δ.onPts O x = z.val := by rw [←he,hx]
  have nx : x ≠ 0 := by
    rintro rfl
    exact nz (Subtype.ext (xz.symm.trans (map_zero _)))
  obtain ⟨σ,hσ⟩ := Key.displace x nx
  let y := F1.ρₙ p σ x
  have hi : LinearIndependent (ZMod p) ![y,x] :=
    linearIndependent_fin2.mpr
      ⟨nx, fun a ha => hσ (Submodule.mem_span_singleton.mpr ⟨a,ha⟩)⟩
  have htop := hi.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_fin,F1.finrank_short,F1.dim_eq_one])
  intro w hw
  obtain ⟨t,h⟩ := e.surjective ⟨w,hw⟩
  rw [show Set.range ![y,x] = {y,x} by ext; simp [or_comm]] at htop
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp (htop.ge (Submodule.mem_top (x := t)))
  suffices w = a.val • (σ • z) + b.val • z by
    rw [this]; exact add_mem (nsmul_mem (ht σ z tz) _) (nsmul_mem tz _)
  have yy : L.Δ.onPts O y = (σ • z).val := (onPts_mapPts _ σ.toAlgHom _).trans
    (congrArg _ xz)
  apply Subtype.ext
  have ht' : L.Δ.onPts O t = w.val := by rw [←he,h]
  have it : a.val • y + b.val • x = t := by
    simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using hab
  change w.val = a.val • (σ • z).val + b.val • z.val
  rw [←ht',←it]
  change L.Δ.onPts O (a.val • y.val + b.val • x.val) = _
  rw [map_add,map_nsmul,map_nsmul,yy,xz]

open Polynomial in
private lemma fifth_step (x : Opening.geo) (hx : p • x = 0) :
    (Λ^5).onPts O x = 0 := by
  let R : ℤ[X] := -X+2*X^2-2*X^3+X^4
  have h : (1-X)^5 = (1-X^5)+R*5 := by unfold R; ring
  have hi := congrArg ev h
  rw [map_pow,map_sub,map_add,map_sub,map_one,map_pow,ev_X,s_pow5,sub_self,zero_add,
    map_mul,map_ofNat] at hi
  rw [show Λ^5 = _ from hi,run_mul]
  rw [show (5:End Opening.A.toGS) = p • (1:End Opening.A.toGS) by rw [nsmul_eq_mul,mul_one]; rfl]
  change (ev R).onPts O ((5:ℕ) • x) = _
  rw [hx,map_zero]

private lemma adv (T) (h : stable5 T) : stable5 (T.map step) := by
  rintro σ _ ⟨x,hx,rfl⟩
  exact ⟨_, h σ x hx, onPts_mapPts _ σ.toAlgHom _⟩

private lemma advance (T : AddSubgroup Opening.geo) (ht : stable5 T)
    (m : ℕ) (x) (hx : x ∈ T) (zero : (Λ^m).onPts O x = 0) (nx : x ≠ 0) :
    ∃ U, stable5 U ∧ Nat.card U = Nat.card T ∧ step.ker ≤ U := by
  induction m generalizing T x with
  | zero => exact (nx zero).elim
  | succ m ih =>
    by_cases h : ∃ z ∈ T, step z = 0 ∧ z ≠ 0
    · obtain ⟨z,hz,iz,nz⟩ := h
      exact ⟨_,ht,rfl,flood _ ht z hz iz nz⟩
    push Not at h
    have card : Nat.card T = Nat.card (T.map step) := by
      let f (y : T) : T.map step := ⟨_,y,y.2,rfl⟩
      refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
      · intro y z e
        exact Subtype.ext (sub_eq_zero.mp (h _ (T.sub_mem y.2 z.2)
          (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg (·.val) e))))
      · rintro ⟨_,w,hw,rfl⟩
        exact ⟨⟨w,hw⟩,rfl⟩
    rw [pow_succ,run_mul] at zero
    rw [card]
    apply ih _ (adv _ ht) _ ⟨_,hx,rfl⟩ zero
    exact fun he => nx (h _ hx he)

private lemma twos : Nat.factorization 25 p = 2 := by
  rw [show 25 = p^2 from rfl,(by decide : Nat.Prime p).factorization_pow]
  simp

private lemma even (T : AddSubgroup Opening.geo) (ht : stable5 T) (pos : 0 < Nat.card T) :
    Even ((Nat.card T).factorization p) := by
  induction n : Nat.card T using Nat.strong_induction_on generalizing T with
  | h n ih =>
    subst n
    by_cases d : p ∣ Nat.card T
    · have := Nat.finite_of_card_ne_zero pos.ne'
      obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' _ d
      have iz : p • x = 0 := by rw [←hx,addOrderOf_nsmul_eq_zero]
      have nx : x ≠ 0 := by rintro rfl; rw [addOrderOf_zero] at hx; cases hx
      obtain ⟨U,hu,card,hit⟩ := advance _ ht _ x x.2
        (fifth_step _ (congrArg Subtype.val iz)) (fun hz => nx (Subtype.ext hz))
      have cu : Nat.card T = 25 * Nat.card (U.map step) := card.symm.trans <|
        (divide _ _ hit).trans (congrArg (· * Nat.card (U.map step)) deg_lam)
      have pu : 0 < Nat.card (U.map step) := by omega
      rw [cu,Nat.factorization_mul (by decide) pu.ne',Finsupp.add_apply]
      apply Even.add _ (ih (Nat.card (U.map step)) (by omega) _ (adv _ hu) pu rfl)
      rw [twos]; decide
    rw [Nat.factorization_eq_zero_of_not_dvd d]
    exact ⟨0,rfl⟩

open AV

local notation "G" => Opening.A

private lemma obstacle {Y : AV ℚ} {f : (G).Hom Y} (hf : f.IsIsogeny)
    {g : Y.Hom Y.dual} (hg : IsPolarization g) :
    25 ∣ deg g := by
  have := small hf
  have := small hg.isIsogeny
  have p1 : 0 < deg f := Nat.card_pos
  have p2 : 0 < deg g := Nat.card_pos
  have stable : stable5 (f.onPts O).ker := by
    intro σ x hx
    change f.onPts O _ = 0
    exact (onPts_mapPts f σ.toAlgHom x).trans (by rw [show f.onPts O x = 0 from hx,map_zero])
  obtain ⟨k,hk⟩ : Even ((deg f).factorization p) := even _ stable p1
  have : IsIso PA.linear := (Biext.isDuality_iff ..).mp PA_dual
  obtain ⟨a,ha,h⟩ := degrees (up_polar _ induced)
    ((f ≫ g ≫ dualHom f) ≫ inv PA.linear)
    (by simpa using hg.pull f hf.isFiniteIsogeny.finite)
  rw [tail_iso,chain _ _ (rises hf),chain _ _ (rises hg.isIsogeny),flip_degree hf] at h
  have eq := congrArg (fun n => Nat.factorization n p) h
  simp only [Nat.factorization_mul p1.ne' (mul_ne_zero p2.ne' p1.ne'),
    Nat.factorization_mul p2.ne' p1.ne',
    Nat.factorization_mul (by decide : 25 ≠ 0) (pow_ne_zero 4 ha.ne'),
    Nat.factorization_pow,Finsupp.add_apply,hk,Finsupp.smul_apply,smul_eq_mul,twos] at eq
  apply ((by decide : Nat.Prime p).pow_dvd_iff_le_factorization (k := 2) p2.ne').mpr
  omega

open BSDSpec.Abelian

public theorem obstructs : BSDSpec.Quintic.Margins.Obstructs (G).spec := by
  intro C D vc vd h P hd g hg
  let X := vc.av
  let Y := vd.av
  obtain ⟨f,hf⟩ := (Points.spec_isogenous_iff (G).toGS X.toGS).mp h
  change BiLine X.spec Y.spec at P
  change X.spec ⟶ Y.spec at g
  obtain ⟨P,rfl⟩ := Biext.spec_surjective P
  obtain ⟨g,rfl⟩ := GS.spec_surjective g
  have : IsIso P.linear := (Biext.isDuality_iff ..).mp (P.spec_isDuality.mp hd)
  change 25 ∣ deg g
  rw [←tail_iso g P.linear]
  exact obstacle hf
    ((P.spec_isPolarization_linear g P.linear_isAdjoint).mp hg)

public theorem nonCM : BSDSpec.P8.Law.NonCM F1.spec := by
  intro f
  obtain ⟨f,rfl⟩ := GS.spec_surjective
    (X := F1.toGS.bc (algebraMap ℚ O)) (Y := F1.toGS.bc (algebraMap ℚ O)) f
  obtain ⟨m,rfl⟩ := noCM O f
  exact ⟨m,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Pendant
