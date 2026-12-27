module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Hints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Evaluate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilPerfect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer

/-!
# Five-descent: Sha has no five-torsion
-/

noncomputable section

/-! ## Testing cocycles by a torsion point -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Five

set_option autoImplicit false

open Common CRep CategoryTheory

attribute [local instance 2000] AlgebraicClosure.instAlgebra

abbrev M := A.torsGal 5
abbrev pts := A.pts Ω

namespace Octic

variable {L : Type} [Field L] [NumberField L] (o : Octic L)

def I := emb L o.i
def T := emb L o.t

lemma sqI : o.I ^ 2 = -1 := by rw [I, ← map_pow, o.sq, map_neg, map_one]

lemma fourthT : o.T ^ 4 = 5 + 10 * o.I := by
  rw [T, I, ← map_pow, o.fourth, map_add, map_mul, map_ofNat, map_ofNat]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

def P : pts := pt 5 (o.T ^ 2) ((1+o.I) * o.T ^ 3) (by push_cast; grind [o.sqI, o.fourthT])

lemma P_ne : o.P ≠ 0 := pt_ne _ _ _ _

lemma xP : x o.P = o.T ^ 2 := x_pt ..

lemma yP : y o.P = (1+o.I) * o.T ^ 3 := y_pt ..

lemma double : o.P + o.P ≠ 0 ∧ x (o.P+o.P) = -(o.T ^ 2) ∧
    y (o.P+o.P) = (1-o.I) * o.T ^ 3 := by
  have := o.sqI
  have := o.fourthT
  obtain ⟨n, h, e⟩ := tangentE (P:=o.P) o.T
    (by rw [yP];grind) (by rw [yP, xP];push_cast;grind)
  exact ⟨n, by rw [h, xP];ring, by rw [e, h, xP, yP];ring⟩

lemma five : (5:ℕ) • o.P = 0 := by
  let Q := o.P + o.P
  have := o.sqI
  have := o.fourthT
  obtain ⟨_, hx, hy⟩ : Q ≠ 0 ∧ x Q = _ ∧ y Q = _ := o.double
  obtain ⟨n, h, e⟩ := tangentE (P:=Q) (o.I * o.T)
    (by rw [hy];grind) (by rw [hy, hx];push_cast;grind)
  have : Q + Q = -o.P := by
    apply xy_ext n (neg_ne_zero.mpr o.P_ne)
    · rw [h, hx, x_neg, xP];grind
    · rw [e, h, hx, hy, y_neg_E, yP];grind
  unfold Q at this
  linear_combination (norm:=abel) this

private lemma pne (g : Gal) : A.mapPts g.toAlgHom o.P ≠ 0 :=
  (map_ne_zero_iff _ (A.mapPts_injective _)).mpr o.P_ne

lemma fixed {h : Gal} (hh : h ∈ sub L) : A.mapPts h.toAlgHom o.P = o.P := by
  have hb : ∀ x, h (emb L x) = emb L x := (GalAbs.mem_range_restrict ..).mp hh
  apply xy_ext (o.pne h) o.P_ne
  · rw [x_mapPts, xP, map_pow]
    exact congrArg (·^2) (hb o.t)
  · rw [y_mapPts, yP, map_mul, map_pow, map_add, map_one]
    change (1 + h o.I) * h o.T ^ 3 = _
    simp only [I, T, hb]

lemma turn {g : Gal} (hg : ∀ x, g (emb L x) = emb L (o.τ x)) :
    A.mapPts g.toAlgHom o.P = o.P + o.P := by
  obtain ⟨n, hx, hy⟩ := o.double
  have gi : g.toAlgHom o.I = o.I := (hg _).trans (by rw [o.map_i]; rfl)
  have gt : g.toAlgHom o.T = o.I * o.T := (hg _).trans (by rw [o.map_t, map_mul]; rfl)
  have := o.sqI
  apply xy_ext (o.pne g) n
  · rw [x_mapPts, xP, hx, map_pow, gt];grind
  · rw [y_mapPts, yP, hy, map_mul, map_pow, map_add, map_one, gi, gt];grind

private lemma invariant {n : ℤ} (hn : n • o.P ≠ 0) :
    x (n • o.P) ^ 2 = 5 + 10 * o.I := by
  rw [show n • o.P = (n%(5:ℕ)) • o.P from
    zpow_eq_zpow_emod' (x:=Multiplicative.ofAdd o.P) n o.five] at hn ⊢
  push_cast at hn ⊢
  have h3 : (3:ℤ) • o.P = -(o.P+o.P) := by linear_combination (norm:=abel) o.five
  have h4 : (4:ℤ) • o.P = -o.P := by linear_combination (norm:=abel) o.five
  have lo := Int.emod_nonneg n (by decide : (5:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 5)
  rw [← o.fourthT]
  interval_cases (n%5)
  · simp at hn
  · rw [one_smul, xP];ring
  · rw [two_smul, o.double.2.1];ring
  · rw [h3, x_neg, o.double.2.1];ring
  · rw [h4, x_neg, xP];ring

lemma independent {s : Gal} (hs : s (emb L o.i) ≠ emb L o.i) (n : ℤ) :
    n • o.P ≠ A.mapPts s.toAlgHom o.P := by
  intro e
  have hz := o.invariant (e.symm ▸ o.pne s)
  rw [e, x_mapPts, xP, ← map_pow, ← pow_mul, show 2 * 2=4 by decide, o.fourthT, map_add, map_mul,
    map_ofNat, map_ofNat] at hz
  exact hs (mul_left_cancel₀ (by norm_num : (10:Ω) ≠ 0) (add_left_cancel hz))

private lemma cardNT : Nat.card (ntors pts 5) = 25 := by
  rw [GS.card_ntors, A.dim_eq_one]
  rfl

lemma span (S : AddSubgroup (ntors pts 5))
    (hp : ⟨o.P, o.five⟩ ∈ S)
    {s : Gal} (hs : s (emb L o.i) ≠ emb L o.i) {h5}
    (hq : ⟨A.mapPts s.toAlgHom o.P, h5⟩ ∈ S) :
    S = ⊤ := by
  let p : ntors pts 5 := ⟨o.P, o.five⟩
  have lt : AddSubgroup.zmultiples p < S := by
    refine lt_of_le_not_ge ((AddSubgroup.zmultiples_le ..).mpr hp) fun he => ?_
    obtain ⟨n, e⟩ := he hq
    exact o.independent hs n (congrArg Subtype.val e)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ord : addOrderOf p = 5 :=
    addOrderOf_eq_prime (Subtype.ext o.five) (fun e => o.P_ne (congrArg Subtype.val e))
  have : Finite (ntors pts 5) := Nat.finite_of_card_ne_zero (by rw [cardNT]; decide)
  rw [← S.card_eq_iff_eq_top, cardNT]
  have high : 5 < Nat.card S := by
    conv_lhs => rw [← ord, ← Nat.card_zmultiples]
    exact lt_of_not_ge (fun h => lt.ne (AddSubgroup.eq_of_le_of_card_ge lt.le h))
  obtain ⟨n, hn, e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5) (m:=2)).mp
    (S.card_addSubgroup_dvd_card.trans cardNT.dvd)
  rw [e] at high ⊢
  interval_cases n <;> first | decide | contradiction

end Octic

namespace Polar

variable (f : A.Hom A.dual)

def map : M →+ A.dual.pts Ω :=
  (f.app (algebraMap ℚ Ω)).comp ((ntors pts 5).subtype.comp
    (A.torsGalEquiv 5).toAddMonoidHom)

lemma five (m : M) : (5:ℕ) • m = 0 := by
  apply (A.torsGalEquiv 5).injective
  rw [map_nsmul, map_zero]
  exact Subtype.ext (A.torsGalEquiv 5 m).property

lemma map_five (m : M) : (5:ℕ) • map f m = 0 := by rw [← map_nsmul, five, map_zero]

lemma map_act (g : Gal) (m : M) :
    map f (M.ρ g m) = A.dual.mapPts g.toAlgHom (map f m) :=
  f.naturality _ g.toAlgHom.comp_algebraMap (A.torsGalEquiv 5 m)

lemma map_injective [IsIso f] : Function.Injective (map f) := by
  have invf (x : pts) : (inv f).app _ (f.app _ x) = x := by
    change (f ≫ inv f).app _ x = _
    rw [IsIso.hom_inv_id]
    rfl
  exact (Function.LeftInverse.injective invf).comp
    (Subtype.val_injective.comp (A.torsGalEquiv 5).injective)

def pair (p : ntors pts 5) (m : M) : W :=
  muRep.mk (A.weil (algebraMap ℚ Ω) 5 p (map f m))
    (by
      let e := A.weil_pow (x:=p.val) (n:=5) p.property (map_five f m)
      exact congrArg Units.val e)

lemma pair_left (p q : ntors pts 5) (m : M) :
    pair f (p+q) m = pair f p m + pair f q m := by
  apply muRep.ext
  simp only [muRep.val_add, pair, muRep.val_mk]
  exact congrArg Units.val (A.weil_add_left (x:=p.val) (x':=q.val)
    p.property q.property (map_five f m))

lemma pair_right (p : ntors pts 5) (m n : M) :
    pair f p (m+n) = pair f p m + pair f p n := by
  apply muRep.ext
  simp only [muRep.val_add, pair, muRep.val_mk]
  rw [map_add, A.weil_add_right (x:=p.val) p.property (map_five f m) (map_five f n)]
  rfl

def ev (p : ntors pts 5) : M →ₗ[ℤ] W :=
  (AddMonoidHom.mk' (pair f p) (pair_right f p)).toIntLinearMap

lemma pair_act (p q : ntors pts 5) (g : Gal) (he : A.mapPts g.toAlgHom p = q) (m : M) :
    pair f q (M.ρ g m) = W.ρ g (pair f p m) := by
  apply muRep.ext
  simp only [muRep.val_ρ, pair, muRep.val_mk]
  rw [map_act, ← he]
  let e := A.weil_map _ g.toAlgHom.comp_algebraMap (x:=p.val) p.property (map_five f m)
  exact congrArg Units.val e

variable [IsIso f]

lemma perfect (m : M) (h : ∀ p, pair f p m = 0) : m = 0 := by
  apply map_injective f
  rw [map_zero]
  refine A.weil_nondeg_right (by norm_num) (map_five f m) ?_
  intro p hp
  have := congrArg muRep.val (h ⟨p, hp⟩)
  exact Units.ext this

variable {L : Type} [Field L] [NumberField L] (o : Octic L)

lemma sep {s : Gal} (hs : s (emb L o.i) ≠ emb L o.i) :
    let F := ev f ⟨o.P, o.five⟩
    Function.Bijective (fun m => (F m, F (M.ρ s m))) := by
  intro F
  let test := F.prod (F.comp (M.ρ s))
  change Function.Bijective test
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨(injective_iff_map_eq_zero test).mpr ?_, ?_⟩
  · intro m hm
    change (F m, F (M.ρ s m)) = (0, 0) at hm
    obtain ⟨he, ht⟩ := Prod.mk.inj hm
    have zero : M.ρ s m = 0 := by
      apply perfect f
      let k := AddMonoidHom.mk' (fun p => pair f p (M.ρ s m)) (fun p q => pair_left f p q _)
      have five : (5:ℕ) • A.mapPts s.toAlgHom o.P = 0 := by rw [← map_nsmul, o.five, map_zero]
      let p : ntors pts 5 := ⟨o.P, o.five⟩
      let q : ntors pts 5 := ⟨_, five⟩
      have hq : q ∈ k.ker := by
        change pair f q _ = 0
        change pair f p m = 0 at he
        rw [pair_act f p _ s rfl, he, map_zero]
      exact fun p => show p ∈ k.ker by rw [o.span _ ht hs hq];trivial
    rw [← Module.End.one_apply (R:=ℤ) m, ← M.ρ.map_one, ← inv_mul_cancel s,
      map_mul, Module.End.mul_apply, zero, map_zero]
  · rw [Nat.card_congr (A.torsGalEquiv 5).toEquiv, Octic.cardNT, Nat.card_prod, muRep.card]

def test : Test o M where
  f := ev f ⟨o.P, o.five⟩
  cont := continuous_of_discreteTopology
  equiv _ hh := pair_act f _ _ _ (o.fixed hh)
  scale g hg m :=
    let p : ntors pts 5 := ⟨o.P, o.five⟩
    (pair_act f p (p+p) g (o.turn hg) m).symm.trans (pair_left f p p _)
  sep _ hs := sep f o hs
  five := five

end Polar

theorem test {L : Type} [Field L] [NumberField L] (o : Octic L) :
    Nonempty (Test o M) := by
  obtain ⟨f, _, _⟩ := A.canonical_polar.2
  exact ⟨Polar.test f o⟩

end BSD.P6.Five

/-! ## Applying to the Selmer group -/

namespace BSD.P6.Five

set_option autoImplicit false

open Common CRep

abbrev p : Nat.Primes := ⟨5, by decide⟩
abbrev ref := Ref.canon ℚ
abbrev N := A.torsGalP p 1
abbrev Sel := A.selmerPowAbs p 1 ref

def forget : N.H1 ≃+ M.H1 := N.abH1.symm

def bad : Set Nat.Primes := {q | q.val ∣ 10}

lemma bad_p : p ∈ bad := show 5 ∣ 10 by decide

lemma outside : (A.TpRep p).UnramOutside bad := by
  intro v hv
  have ne : p ≠ v.p := by intro e; exact hv (e ▸ bad_p)
  refine A.unram_ρT v ?_ p ne
  exact Star.goodAt 5 v.p hv

lemma ker_le (c : N.H1) : c.ker ≤ (forget c).ker := by
  obtain ⟨c, rfl⟩ := N.abH1.surjective c
  change _ ≤ (N.abH1.symm (N.abH1 c)).ker
  obtain ⟨z, rfl⟩ := H1.mk_surjective c
  rw [AddEquiv.symm_apply_apply, abH1_mk, H1.ker_mk, H1.ker_mk]
  intro g hg
  obtain ⟨e, h⟩ := hg
  have hx := DFunLike.congr_fun e
  exact ⟨LinearMap.ext hx, h⟩

lemma unram (c : Sel) (v : FPlace ℚ) (hv : v.p ∉ bad) :
    v.inertia ≤ (forget c).ker :=
  ((locPowBounded_iff_of_notMem ref bad_p outside v hv c.val).mp
    (((A.mem_selmerPowAbs ..).mp c.property).1 v)).trans (ker_le c)

variable {L : Type} [Field L] [NumberField L]

lemma all_inertia [Places L] (c : Sel) (w : FPlace L) (hw : w.p ∉ bad)
    {h} (hh : h ∈ w.inertia) :
    res L h ∈ (forget c).ker := by
  let v := ratPlace w.p
  have ht := w.isCompletionTower_rat
  obtain ⟨s, hs⟩ := ht.exists_square_fin (j L) (GalAbs.lift _ _)
  have him := unram c v hw ((hs.mem_inertia_iff _).mpr hh)
  have hm := (inferInstance : (forget c).ker.Normal).conj_mem _ him s⁻¹
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using! hm

open NumberField

lemma upper_aux (o : Octic L) : ∃ k : Sel → Fin 5, Function.Injective k := by
  obtain ⟨T⟩ := test o
  obtain ⟨k, hk⟩ := T.line (fun c : Sel => forget c) (by
    let := Places.canonical L
    intro c x hx v hv
    obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
    have good : w.p ∉ bad := by
      intro d
      have e : (w.p.val:𝓞 L) ∣ 10 := by exact_mod_cast Nat.cast_dvd_cast (α:=𝓞 L) d
      exact hv (w.asIdeal.mem_of_dvd e w.p_mem)
    have nd : ¬ w.p.val ∣ 5 := fun d => good (dvd_trans d (by decide : 5 ∣ 10))
    have z := (muRep.inertia_kummer w nd (.ofMul x)).mp (by
      rw [hx]
      exact fun h hh => T.ker _ (all_inertia c w good hh))
    rw [globalOrd_def] at z
    exact z)
  exact ⟨k, fun _ _ e => Subtype.ext (forget.injective (hk _ _ e))⟩

lemma upper : ∃ k : Sel → Fin 5, Function.Injective k := by
  obtain ⟨L, _, _, ⟨o⟩⟩ := existsOctic
  exact upper_aux o

lemma lower : ∃ k : Fin 5 → ModPow p 1 (A.pts ℚ), Function.Injective k := by
  obtain ⟨P, b⟩ := A.exists_isMWBasis_of_rank Star.rank_five
  refine ⟨fun i => ModPow.mk p 1 (i.val • P 0), ?_⟩
  intro i j e
  obtain ⟨y, hy⟩ := (ModPow.mk_eq_zero p 1 (i.val • P 0 - j.val • P 0)).mp
    (by rw [map_sub, sub_eq_zero]; exact e)
  let π := (b.basis.coord 0).comp (Submodule.torsion ℤ (A.pts ℚ)).mkQ
  have one : π (P 0) = 1 := by
    rw [LinearMap.comp_apply, ← b.basis_apply]
    simp
  replace hy := congrArg π hy
  rw [map_sub, map_nsmul, map_nsmul, map_nsmul, one, show p.val ^ 1 = 5 by rfl] at hy
  simp at hy
  exact Fin.ext (by omega)

-- Endings like `finite_ModPow` (WeakMWImpl) and `finite_sha_ntors` (Exact).

/-- All Selmer classes come from points. -/
lemma points (c : N.H1) (hc : c ∈ Sel) : (A.galPts.ctorsObs p 1) c = 0 := by
  obtain ⟨k, hk⟩ := upper
  obtain ⟨u, hu⟩ := lower
  have mem x : A.kummerPow p 1 x ∈ Sel := by
    apply (A.mem_selmerPowAbs_av ..).mpr
    intro v
    rw [GS.kummerPow_rest]
    exact ⟨_, rfl⟩
  let i (n : Fin 5) : Sel := ⟨_, mem (u n)⟩
  have hi : Function.Injective i := fun _ _ e =>
    hu (A.kummerPow_injective p 1 (congrArg Subtype.val e))
  obtain ⟨n, hn⟩ := Finite.surjective_of_injective (hk.comp hi) (k ⟨c, hc⟩)
  exact (A.kummerPow_exact p 1 c).mpr ⟨u n, congrArg Subtype.val (hk hn)⟩

/-- Five-descent, independent of analytic hypotheses of the calibration. -/
public theorem sha_five (x : A.Sha) (hx : 5 • x = 0) : x = 0 := by
  obtain ⟨c, r⟩ := (A.kummerPow_obs_exact p 1 x.val).mp (congrArg Subtype.val hx)
  have hc : c ∈ Sel := by
    rw [Sel, A.mem_selmerPowAbs_av, ← A.mem_sha_obs_iff, r]
    exact x.property
  exact Subtype.ext (r.symm.trans (points c hc))

end BSD.P6.Five

end OAI.NumberTheory.BirchSwinnertonDyer
