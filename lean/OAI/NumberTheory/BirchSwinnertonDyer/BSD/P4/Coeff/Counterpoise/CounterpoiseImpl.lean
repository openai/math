module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Drops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StrictOrdinary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Gate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Clearing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp

/-!
# Reading a loop exponent: checking how the local and global scales balance

Global duality identifies the torsion lengths in degrees one and two
with the lengths for the dual compactly supported complex in degrees
three and two, respectively. In `conclusion` this gives the loop exponent
as the valuation of the local pairing.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Counterpoise
open Common Hodge ZWeight Function
open Module hiding Finite Injective
open Strict Ordinary

variable {p : Nat.Primes}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
local notation "r₀" => Ref.canon ℚ
local notation "v(" q ")" => Place.finite (ratPlace q)

/-! ## Scalar case of ZWeight.gram -/

section
variable {X Y E ι : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup E]
  [Module ℤ_[p] X] [Module ℤ_[p] Y] [Module ℚ_[p] E]
  [Module.Finite ℤ_[p] X] [Module.Finite ℤ_[p] Y]
  [Unique ι]

lemma some_basis (c : K) (hc : c ≠ 0) (ι : Type) [Unique ι] :
    ∃ b : Basis ι K K, ⇑b = fun _ => c :=
  ⟨(Basis.singleton ι K).unitsSMul (fun _ => Units.mk0 c hc),
   funext fun i => by simp [Basis.unitsSMul_apply, Units.smul_def]⟩

lemma paired {f : X →ₛₗ[toK] E} (hf : InvertsP f)
    (pair : X →ₗ[R] Y →ₗ[R] R)
    (surj : Surjective pair) (rk : finrank R Y = finrank R X)
    (b : Basis ι K E) (y : Y)
    (c : K) (hne : c ≠ 0)
    (hval : ∀ (a : K) (x : X), b default = a • f x → c = a * toK (pair x y)) :
    ∃ g : Y →ₛₗ[toK] K, g y = c ∧ InvertsP g ∧ c.valuation =
      weight p f b + weight p g (fun (_ : ι) => c) - tors p X - tors p Y := by
  classical
  let i : R →ₛₗ[toK] K := ⟨⟨toK, map_add _⟩, map_mul _⟩
  let i₂ : X →ₛₗ[toK] Y →ₛₗ[toK] K :=
    (LinearMap.llcomp K Y R K i).comp pair
  let g := hf.lift i₂ (b default)
  have hb := based hf b
  have hy : g y = c := by
    obtain ⟨a, ha, x, hx⟩ := hb.lifts
    have he : b default = a⁻¹ • f (x default) := by rw [hx, inv_smul_smul₀ ha]
    unfold g
    rw [hval _ _ he, he, map_smul, InvertsP.lift_eq]
    rfl
  obtain ⟨d, hd⟩ := some_basis c hne ι
  have bg : Based p g d :=
    ⟨inferInstance, hb.card.trans rk.symm, d.linearIndependent,
      fun _ => Submodule.subset_span ⟨y, by rw [hy, hd]⟩⟩
  have hg := bg.invertsP (bg.span.symm.trans d.span_eq)
  refine ⟨g, hy, hg, ?_⟩
  let Q : E →ₗ[K] K →ₗ[K] K :=
    (LinearMap.mul K K).comp (b.coord default)
  have pairQ (u v) : Q (f u) (g v) = toK (pair u v) := by
    have hex : (b.coord default (f u)) • b default = f u := by
      simpa only [Fintype.sum_unique, Basis.coord_apply] using b.sum_repr (f u)
    change ((b.coord default (f u)) • hf.lift i₂ (b default)) v = _
    rw [← map_smul, hex, InvertsP.lift_eq]
    rfl
  have hv := (gram hf hg pair Q pairQ surj b d).2
  have eq : Q (b default) (d default) = c := by
    simp [Q, hd, Basis.coord_apply]
  rw [Matrix.det_unique, LinearMap.toMatrix₂_apply, eq, hd] at hv
  exact hv

end

lemma tors_length (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    tors p M = alog p M :=
  alog_congr p ⟨Subtype.val, fun x => ⟨x, FGP.isTorsion p M (x := x)⟩, fun _ => rfl, fun _ => rfl⟩

variable {S : Finset Nat.Primes}

/-! ## Local coordinates -/

section
variable {V : Coeff} {N : CRep ℤ_[p] (GalS ℚ S)}

abbrev spot (N : CRep R (GalS ℚ S)) (q : Nat.Primes) : CRep R (GalAbs ℚ_[q]) := N.loc r₀ v(q)

local notation "B(" q ")" => spot N q
local notation "A(" q ")" => MatRep.toCRep (V.atPrime q p)

lemma fin_dp (w : N.Pr) (q : S) :
    fin N ((diagram N).dp 1 (N.prEquiv w)) q = N.locH1 r₀ v(q) (.mk (N.toZ w)) := by
  have hd : (diagram N).dg 1 (N.prEquiv w) = N.cls1 (N.toZ w) := N.prEquiv_fst w
  rw [← Plumb.gp_dg, fin_gp, hd]
  exact congrArg _ (N.h1Equiv_cls1 _)

variable (clean : V.Clean) {hs : V.Small S p} {T : CRep ℤ_[p] (GalS ℚ S)}
  [IsModuleTopology ℤ_[p] N] [Module.Finite ℤ_[p] N] [IsTorsionFree ℤ_[p] N]
  [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [IsTorsionFree ℤ_[p] T]
  (P : CRep.Pair (V.repS hs) N T) (ht : T.absGal.IsCyclP) (e : Bijective P.map)

lemma fg (q) : Module.Finite R B(q).H1 :=
  letI := B(q).fg_H_nonarch 1
  Module.Finite.equiv B(q).h1Equiv

include ht e

lemma link (q) :
    CRep.Link p (A(q).H 0) A(q).H1 (A(q).H 2) B(q).H1 (B(q).H 2) (P.loc r₀ v(q)).cup := by
  exact CRep.Pair.localPT (M := A(q)) (N := B(q)) (T := spot T q)
    (P.loc r₀ v(q)) (ht.loc ..) e

include clean

lemma two (q) : Finite (B(q).H 2) := by
  have := B(q).fg_H_nonarch 2
  have := (clean.rigid p).invts q
  rw [FGP.finite_iff p, (link P ht e q).rank_top, A(q).h0Equiv.finrank_eq,
    finrank_zero_of_subsingleton]

lemma tors_A (q) : tors p A(q).H1 = alog p (B(q).H 2) := by
  have := two clean P ht e q
  exact (link P ht e q).tors_top.symm.trans (tors_length _)

lemma tors_B (q) : tors p B(q).H1 = alog p (A(q).H 2) := by
  have := (clean.rigid p).finite_two q
  exact (link P ht e q).tors.trans (tors_length _)

lemma away {q} (ne : q ≠ p) :
    Finite B(q).H1 ∧ V.feeAway p q = (alog p (B(q).H 2) : ℤ) - alog p B(q).H1 := by
  have ha := (clean.rigid p).finite_away ne
  have hb : Finite B(q).H1 := by
    have := fg (N := N) q
    rw [FGP.finite_iff p, (link P ht e q).rank, ← FGP.finite_iff]
    exact ha
  refine ⟨hb, ?_⟩
  rw [feeAway, ← tors_A clean P ht e, ← tors_B clean P ht e,
    tors_length, tors_length]

lemma here [Unique V.ι] (y : B(p).H1)
    (inv : ((T.loc r₀ v(p)).H 2) ≃ₗ[R] R)
    (b : Basis V.ι K (DR (base p) (V.localRep p).V))
    (c : K) (hne : c ≠ 0)
    (hval : ∀ (a : K) (x : (V.localRep p).toCRep.H1),
      V.dropExp p (b default) = a • (V.localRep p).zInc.H1 x →
      c = a * inv ((P.loc r₀ v(p)).cup x y)) :
    ∃ g : B(p).H1 →ₛₗ[toK] K, g y = c ∧ InvertsP g ∧
      c.valuation = V.feeP p b + weight p g (fun (_ : V.ι) => c) - alog p (B(p).H 2) := by
  let cup : A(p).H1 →ₗ[R] B(p).H1 →ₗ[R] ((T.loc r₀ v(p)).H 2) :=
    (P.loc r₀ v(p)).cup
  let pair := cup.compr₂ inv.toLinearMap
  have surj : Surjective pair := by
    intro f
    obtain ⟨x, hx⟩ := (link P ht e p).surjective_left (inv.symm.toLinearMap.comp f)
    change cup _ = _ at hx
    refine ⟨x, LinearMap.ext fun z => ?_⟩
    change inv (cup x z) = _
    rw [hx]
    exact inv.apply_symm_apply _
  let b' := b.map (.ofBijective _ (clean.bijective_dropExp p))
  have := V.fg_latticeH1 p p
  have := fg (N := N) p
  obtain ⟨g, hy, hg, h⟩ := paired (V.atPrime p p).zLattice.invertsP_H1 pair surj
    (link P ht e p).rank b' y c hne hval
  refine ⟨g, hy, hg, ?_⟩
  rw [feeP]
  change _ = _ - (alog p (A(p).H 2) : ℤ) + _ - _
  rw [h, ← tors_A clean P ht e, ← tors_B clean P ht e, sub_right_comm, add_sub_right_comm]
  rfl

lemma two_aggregate :
    Finite ((diagram N).Ph 2) ∧ (alog p ((diagram N).Ph 2) : ℤ) = ∑ q ∈ S, (alog p (B(q).H 2) : ℤ) := by
  let E : Type := ∀ q : S, B(q).H 2
  let i : ((diagram N).Ph 2) ≃ E := ((diagram N).finitePi 2).toEquiv
  have : ∀ q : S, Finite (B(q).H 2) := fun q => two clean P ht e q
  have : Finite E := inferInstanceAs (Finite (∀ q : S, B(q).H 2))
  refine ⟨Finite.of_equiv E i.symm, ?_⟩
  rw [alog_congr p i, alog_pi p (fun q : S => B(q).H 2), Nat.cast_sum]
  exact Finset.sum_attach S (fun q => (alog p (B(q).H 2) : ℤ))

/-- A coordinate on finite-local H¹ for the dual module. Rationally it is
given by pairing with the exponential; its value on the specified column
is the given scalar. The valuation of this scalar is primal + dual fees. -/
lemma fees [Unique V.ι] (hp : p ∈ S) (w : N.Pr)
    (inv : ((T.loc r₀ v(p)).H 2) ≃ₗ[R] R)
    (b : Basis V.ι K (DR (base p) (V.localRep p).V))
    (c : K) (hne : c ≠ 0)
    (hval : ∀ (a : K) (x : (V.localRep p).toCRep.H1),
      V.dropExp p (b default) = a • (V.localRep p).zInc.H1 x →
      c = a * inv ((P.loc r₀ v(p)).cup x (N.locH1 r₀ v(p) (.mk (N.toZ w))))) :
    Finite ((diagram N).Ph 2) ∧
    ∃ f : (diagram N).Ph 1 →ₛₗ[toK] K, f ((diagram N).dp 1 (N.prEquiv w)) = c ∧
      Based p f (fun (_ : V.ι) => c) ∧
      c.valuation = V.feeP p b + ∑ q ∈ S.erase p, V.feeAway p q +
        weight p f (fun (_ : V.ι) => c) - alog p ((diagram N).Ph 2) := by
  obtain ⟨g, hy, hg, hv⟩ := here clean P ht e _ inv b c hne hval
  obtain ⟨fin₂, len⟩ := two_aggregate clean P ht e
  let d q := (alog p (B(q).H 2) : ℤ) - V.feeAway p q
  let pt : S := ⟨p, hp⟩
  have ar : Around p (fun q : S => (atFin N q).H1) pt (fun q => d q) := by
    constructor
    intro q ne
    obtain ⟨fq, lenq⟩ := away clean P ht e (show q.val ≠ p from fun h => ne (Subtype.ext h))
    refine ⟨fq, ?_⟩
    dsimp only [d]
    rw [lenq, sub_sub_cancel]
  let i : (atFin N pt).H1 ≃ₗ[R] B(p).H1 := .refl ..
  have hf := ar.inverts (fin N) i hg
  obtain ⟨b', hb'⟩ := some_basis c hne V.ι
  have : Module.Finite R ((diagram N).Ph 1) := (integral N hp).fgP 1
  rw [← hb']
  refine ⟨fin₂, _, ?_, based hf b', ?_⟩
  · change g (i (fin N _ pt)) = _
    rw [fin_dp]
    exact hy
  rw [ar.array (fin N) i hg, hb', hv, len]
  rw [show (∑ q : S, d q) = ∑ q ∈ S, d q from Finset.sum_attach S d]
  dsimp only [pt, d]
  rw [Finset.sum_sub_distrib, ← S.add_sum_erase (V.feeAway p) hp]
  abel

end

/-! ## Magnitude of dual column -/

section
variable {A B C D E F : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  [Module ℤ_[p] A] [Module ℤ_[p] B] [Module ℤ_[p] C] [Module ℤ_[p] D] [Module ℤ_[p] E] [Module ℤ_[p] F]

lemma tally [Finite D] [Finite E] {x : ℤ}
    {i : A →ₗ[R] B} {j : B →ₗ[R] C} {k : C →ₗ[R] D} {l : D →ₗ[R] E} {m : E →ₗ[R] F}
    (hi : Cost i x) (h₁ : Exact i j) (h₂ : Exact j k)
    (h₃ : Exact k l) (h₄ : Exact l m) (hm : Surjective m) :
    Finite C ∧ Finite F ∧ (alog p C : ℤ) - alog p F = x + alog p D - alog p E := by
  have hb : Exact i j.rangeRestrict := fun b => by rw [Subtype.ext_iff]; exact h₁ _
  let e := (hb.linearEquivOfSurjective j.surjective_rangeRestrict).toEquiv
  have hc : Exact j.range.subtype k := fun c => by
    rw [h₂ c]; change c ∈ j.range ↔ c ∈ j.range.subtype.range
    rw [Submodule.range_subtype]
  have := hi.fin
  have := Finite.of_equiv _ e
  have := finite_middle hc
  refine ⟨this, Finite.of_surjective m hm, ?_⟩
  rw [← hi.len, alog_congr p e]
  have := alog_five j.range.subtype_injective hc h₃ h₄ hm
  omega

end

section
variable {N : CRep ℤ_[p] (GalS ℚ S)}
  [IsModuleTopology ℤ_[p] N] [Module.Finite ℤ_[p] N] [IsTorsionFree ℤ_[p] N]

/-- For the dual module, pass its zero magnitude through the
compact-support sequence, using the local coordinate. -/
lemma dual {ι : Type} [Unique ι] (hp : p ∈ S)
    (rk : finrank R N = 1)
    (w : N.Pr)
    (hw : w ≠ 0 → N.PrOK ∧ alog p (N.Pr ⧸ Submodule.span R {w}) = N.shortfall)
    (fin : Finite ((diagram N).Ph 2))
    {c : K} {f : (diagram N).Ph 1 →ₛₗ[toK] K}
    (hy : f ((diagram N).dp 1 (N.prEquiv w)) = c)
    (hf : Based p f (fun (_ : ι) => c)) :
    Finite (N.Hc r₀ 2) ∧ Finite (N.Hc r₀ 3) ∧
    (alog p (N.Hc r₀ 2) : ℤ) - alog p (N.Hc r₀ 3) =
      weight p f (fun (_ : ι) => c) - alog p ((diagram N).Ph 2) := by
  have : Free R N := free_of_finite_type_torsion_free'
  let i : N.Pr →ₗ[R] (diagram N).Ph 1 := ((diagram N).dp 1).comp N.prEquiv.toLinearMap
  let g := f.comp i
  change g w = c at hy
  obtain ⟨ok, mag⟩ := hw (by
    intro he
    rw [he, map_zero] at hy
    exact hf.indep.ne_zero default hy.symm)
  have rank := N.prRank hp
  have : Finite ((diagram N).Dh 2) := rank.ok.mp ok
  let b (_ : ι) := c
  unfold CRep.PrOK at ok
  have hg : Based p g b :=
    ⟨rank.pr, by rw [ok, rk, Nat.card_unique],
      hf.indep, fun _ => Submodule.subset_span ⟨w, hy⟩⟩
  have wg : weight p g b = alog p ((diagram N).Dh 2) := by
    rw [hg.weight_of_lifts_one (x := fun _ => w) (fun _ => hy), Set.range_const, mag]
    rfl
  have inj : Injective i := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, hn⟩ := hg.p_tors (show g x = 0 from by rw [show g x = f (i x) from rfl, hx, map_zero])
    rw [← Nat.cast_smul_eq_nsmul R] at hn
    exact (smul_eq_zero.mp hn).resolve_left (by exact_mod_cast pow_ne_zero n p.prop.ne_zero)
  have ix : Index i (weight p f b - weight p g b) :=
    hg.index i LinearMap.id (fun _ => rfl) hf
  have cost : Cost i (weight p f b - weight p g b) :=
    ⟨inj, ix.coker, by
      rw [← ix.val, LinearMap.ker_eq_bot.mpr inj]
      simp only [alog_unique, Nat.cast_zero, sub_zero]⟩
  have ex : Exact i ((diagram N).pc 1) := by
    intro x
    change _ ↔ x ∈ i.range
    unfold i
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr N.prEquiv.surjective, Submodule.map_top]
    exact (diagram N).exact_dp_pc 1 x
  have last : Surjective ((diagram N).pc 2) :=
    fun z => ((diagram N).exact_pc_cd 2 z).mp
      ((rank.amp 3 (by decide) (by decide)).allEq ..)
  obtain ⟨fc₂, fc₃, len⟩ := tally (D := (diagram N).Dh 2) cost ex
    ((diagram N).exact_pc_cd 1) ((diagram N).exact_cd_dp 2) ((diagram N).exact_dp_pc 2) last
  rw [wg, sub_add_cancel] at len
  rw [show (1 : ℤ) + 1 = 2 by decide] at fc₂
  rw [show (2 : ℤ) + 1 = 3 by decide] at fc₃
  refine ⟨Finite.of_injective _ (hce N 2).injective, Finite.of_injective _ (hce N 3).injective, ?_⟩
  rw [alog_congr p (hce N 2).toEquiv, alog_congr p (hce N 3).toEquiv]
  exact len

end

/-! ## Magnitude from a loop -/

lemma arch_zero (ho : p.val ≠ 2)
    (M : CRep R (GalAbs ratInf.Completion))
    (i : ℤ) (hi : 0 < i) : Subsingleton (M.H i) := by
  have h : IsUnit ((Nat.card (GalAbs ratInf.Completion) : ℕ) : R) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
      ratInf.card_two ratInf.isReal_rat]
    exact (Nat.coprime_primes p.prop Nat.prime_two).mpr ho
  exact ⟨fun _ _ => sub_eq_zero.mp (h.smul_eq_zero.mp
    (by rw [Nat.cast_smul_eq_nsmul]; exact M.card_smul_H hi _))⟩

lemma two_equiv (ho : p.val ≠ 2)
    (M : CRep R (GalS ℚ S)) :
    Nonempty (M.plusH 2 ≃ₗ[R] M.H 2) := by
  refine ⟨.ofBijective ((diagram M).dg 2) ⟨?_, ?_⟩⟩
  · exact inj_of_exact ((diagram M).exact_bd_dg 1)
      (arch_zero ho (atArch M) 1 (by decide))
  · intro x
    exact ((diagram M).exact_dg_gb 2 x).mp
      ((arch_zero ho (atArch M) 2 (by decide)).allEq ..)

section
variable {V : Coeff}
local notation "σ" => GalS.proj ℚ S qbarConj
open scoped _root_.Matrix

lemma toZ_bijective (hc : V.conj = 1) (hs : V.Small S p) :
    Bijective (V.repS hs).toZ := by
  have sq : σ * σ = 1 := by
    rw [← map_mul, ← IPlace.ratInf_conj, ← pow_two, ratInf.conj_sq, map_one]
  have eig (x) : (V.repS hs).ρ σ x = x := by
    change V.act p qbarConj *ᵥ x = x
    rw [V.act_conj, hc, Matrix.castInt_one, Matrix.one_mulVec]
  constructor
  · intro x y h
    exact Subtype.ext (congrArg DFunLike.coe h)
  · intro z
    refine ⟨⟨z, z.prop, ?_⟩, rfl⟩
    change z σ = 0
    have e : (2 : R) • z σ = 0 := by
      simpa only [two_smul, sq, z.one, eig] using (z.mul σ σ).symm
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)

local notation "L" => Symbol.loop V (fun _ => 1)

lemma loop_exact (r : V.Rigid p) (hc : V.conj = 1) (hs : V.Small S p) :
    ∃ (i : V.repS hs →ₗ[R] (V.repS hs).Pr) (q : (V.repS hs).Pr →ₗ[R] (V.repS hs).H1),
      Injective i ∧ Exact i q ∧ Surjective q ∧
      V.prLift hs (i (fun _ => 1)) = (L).z p := by
  let e := LinearEquiv.ofBijective _ (toZ_bijective hc hs)
  let i := e.symm.toLinearMap.comp (V.repS hs).coboundary
  have he (x) : e (i x) = (V.repS hs).coboundary x := e.apply_symm_apply _
  refine ⟨i, CRep.H1.mk.comp e.toLinearMap, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hinv : x ∈ (V.repS hs).invariants := by
      rw [← (V.repS hs).coboundary_eq_zero_iff, ← he, hx]
      rfl
    let y : (V.atPrime p p).toCRep.invariants :=
      (V.repS hs).restInv (GalS.loc S r₀ (.finite (ratPlace p))) ⟨x, hinv⟩
    exact congrArg Subtype.val ((r.invts p).allEq y 0)
  · intro z
    change CRep.H1.mk (e z) = 0 ↔ ∃ x, i x = z
    rw [CRep.H1.mk_eq_zero_iff]
    simp_rw [← he, e.injective.eq_iff]
  · rw [LinearMap.coe_comp]
    exact CRep.H1.mk_surjective.comp (show Surjective e.toLinearMap from e.surjective)
  · funext g
    let x : (V.matRep p).toCRep := fun _ => 1
    change (V.matRep p).zInc (e (i x) (GalS.proj ℚ S g)) = _
    rw [he, Symbol.z_loop]
    change (V.matRep p).zInc ((V.matRep p).toCRep.ρ g x - x) = _
    have he' : (V.matRep p).zInc x = fun _ => ((1 : ℚ) : K) :=
      funext fun _ => (map_one toK).trans (Rat.cast_one (α := K)).symm
    rw [map_sub, (V.matRep p).zInc.comm, he']
    rfl

lemma li_unique {E ι : Type} [AddCommGroup E] [Module K E] [Unique ι]
    (x : ι → E) : LinearIndependent K x ↔ x default ≠ 0 :=
  linearIndependent_unique_iff

lemma primal [Unique V.ι]
    (hp : p ∈ S) (ho : p.val ≠ 2)
    (r : V.Rigid p) (hc : V.conj = 1) (hs : V.Small S p)
    (finite : Finite (V.repS hs).H1) :
    V.Full p ∧ Finite ((V.repS hs).H 2) ∧
    LinearIndependent K (fun _ : V.ι => (L).z p) ∧
    V.Mag S p (fun (_ : V.ι) => (L).z p) =
      (alog p (V.repS hs).H1 : ℤ) - alog p ((V.repS hs).H 2) := by
  obtain ⟨i, q, hi, seq, hq, eq⟩ := loop_exact r hc hs
  have rank := (V.repS hs).prRank hp
  have := rank.pr
  have ok : (V.repS hs).PrOK := by
    rw [CRep.PrOK, ← ZWeight.finrank_add hi seq hq,
      (FGP.finite_iff p _).mp finite, add_zero]
  have := rank.ok.mp ok
  obtain ⟨d⟩ := two_equiv ho (V.repS hs)
  refine ⟨(r.full_iff hp hs).mpr ok, Finite.of_equiv _ d.toEquiv, ?_⟩
  let one : V.repS hs := fun _ => 1
  have based : Based p (V.prLift hs) (fun (_ : V.ι) => (L).z p) := by
    unfold CRep.PrOK at ok
    refine ⟨rank.pr, by rw [ok, repS_rank], ?_, fun _ => Submodule.subset_span ⟨_, eq⟩⟩
    rw [li_unique, ← eq,
      Ne, map_eq_zero_iff _ (V.prLift_injective hs), map_eq_zero_iff _ hi]
    exact fun h => one_ne_zero (congrFun h default)
  refine ⟨based.indep, ?_⟩
  have span_one : Submodule.span R {i one} = i.range := by
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)) ?_
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨x default, ?_⟩
    rw [← map_smul]
    congr 1
    funext j
    rw [Unique.eq_default j]
    exact mul_one _
  rw [V.Mag_eq_weight S p _ hs,
    based.weight_of_lifts_one (x := fun _ => i one) (fun _ => eq),
    Set.range_const, span_one, alog_congr p (seq.linearEquivOfSurjective hq).toEquiv,
    CRep.shortfall, alog_congr p d.toEquiv]

end

/-! ## Poitou–Tate and assembly -/

public theorem conclusion {V : Coeff} [Unique V.ι]
    (hp : p ∈ S) (ho : p.val ≠ 2) (clean : V.Clean) (hc : V.conj = 1)
    (hs : V.Small S p)
    {N T : CRep R (GalS ℚ S)}
    [IsModuleTopology R N] [Module.Finite R N] [IsTorsionFree R N]
    [IsModuleTopology R T] [Module.Finite R T] [IsTorsionFree R T]
    (P : CRep.Pair (V.repS hs) N T)
    (ht : T.absGal.IsCyclP)
    (e : Bijective P.map)
    (rk : finrank R N = 1)
    (w : N.Pr)
    (hw : w ≠ 0 → N.PrOK ∧ alog p (N.Pr ⧸ Submodule.span R {w}) = N.shortfall)
    (inv : ((T.loc r₀ v(p)).H 2) ≃ₗ[R] R)
    (b : Basis V.ι K (DR (base p) (V.localRep p).V))
    (c : K) (hne : c ≠ 0)
    (hval : ∀ (a : K) (x : (V.localRep p).toCRep.H1),
      V.dropExp p (b default) = a • (V.localRep p).zInc.H1 x →
      c = a * inv ((P.loc r₀ v(p)).cup x (N.locH1 r₀ v(p) (.mk ⟨_, w.property.1⟩))))
    (d : Nat.Primes → ℚ) :
    V.Full p ∧ LinearIndependent K (fun _ : V.ι => (Symbol.loop V (fun _ => 1)).z p) ∧
    V.drop d S p (fun (_ : V.ι) => (Symbol.loop V (fun _ => 1)).z p) b = c.valuation := by
  obtain ⟨fin, f, hy, hf, val⟩ := fees clean P ht e hp w inv b c hne hval
  obtain ⟨fc₂, fc₃, we⟩ := dual hp rk w hw fin hy hf
  have link := P.globalPT ht hp e r₀
  have h₁ : Finite (V.repS hs).H1 := by
    have := (V.repS hs).fg_H_global hp 1
    have := Module.Finite.equiv (V.repS hs).h1Equiv
    rw [FGP.finite_iff p, ← link.rank, ← FGP.finite_iff]
    exact fc₂
  obtain ⟨full, h₂, hi, mag⟩ := primal hp ho (clean.rigid p) hc hs h₁
  have t₂ : alog p (N.Hc r₀ 2) = alog p ((V.repS hs).H 2) := by
    rw [← tors_length, ← tors_length ((V.repS hs).H 2)]
    exact link.tors
  have t₃ : alog p (N.Hc r₀ 3) = alog p (V.repS hs).H1 := by
    rw [← tors_length, ← tors_length (V.repS hs).H1]
    exact link.tors_top
  refine ⟨full, hi, ?_⟩
  rw [V.drop_eq_of_mem _ _ _ _ _ hp, mag, ← t₂, ← t₃, val]
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Counterpoise
