module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.IndexDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionIndex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Formal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.FormalImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.LatticeImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

/-!
# Local index for models

A smooth finite type separated model over ℤ_p, capturing the bounded subgroup,
gives the local-index property for an integral Lie basis with count parameter
the order of the special fiber point group divided by p to the dimension. We construct local probes by formal
exponentiation and compute the index via congruences. Applies to abelian varieties
and split tori.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl

open Congruence CategoryTheory Function Filter

variable {ι : Type} [Fintype ι] {p : Nat.Primes}

section Model

local notation "R" => LocalInt ℚ_[p]
local notation "k" => LocalRes ℚ_[p]
local notation "t" => (p.val : R)
local notation "d" => Fintype.card ι

lemma card_k : Nat.card k = p.val := by
  let e : k ≃+* ZMod p := PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

lemma mod_one : modulus t 1 = IsLocalRing.maximalIdeal R := by
  rw [modulus, pow_one]
  exact PadicInt.maximalIdeal_eq_span_p.symm

lemma card_mod (X : GS R) [X.IsSmooth] (b : Module.Basis ι R X.Lie)
    (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (X.pts (O t n)) = Nat.card (X.pts k) * p.val ^ ((n-1)*d) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [tsub_self, zero_mul,pow_zero,mul_one]
    change Nat.card (X.pts (R ⧸ modulus t 1)) = _
    rw [mod_one]
    rfl
  | succ n hn ih =>
    have hn' : n+1 ≤ 2*n := by omega
    let f := proj X t n.le_succ
    have ex : Exact f.ker.subtype f := fun x =>
      ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.prop⟩
    have ker : Nat.card f.ker = p.val ^ d := by
      have hO : Nat.card (O t (n+1-n)) = p.val := by
        rw [Nat.add_sub_cancel_left,O,mod_one]; exact card_k
      rw [Nat.card_congr (layer X t n.le_succ hn').toEquiv,
        Nat.card_congr ((genEquiv t FormalBase.regular n.le_succ).symm.rTensor X.Lie).toEquiv,
        Nat.card_congr (b.baseChange (O t (n+1-n))).equivFun.toEquiv, Nat.card_fun,
        hO, Nat.card_eq_fintype_card]
    rw [card_of_exact ex Subtype.val_injective (proj_surjective X t n.le_succ hn'),
      ker, ih, mul_comm (p.val ^ d), mul_assoc, ← pow_add,
      show (n-1)*d + d = (n+1-1)*d by rw [← add_one_mul]; congr 1; omega]

lemma exp_lattice [DecidableEq ι] {G : GS ℚ_[p]} [G.IsSemiAV] (M : GroupModel R G)
    [M.scheme.IsSmooth] [M.scheme.Separated]
    (b : Module.Basis ι R M.scheme.Lie)
    (hi : Injective M.points) (hs : M.points.range = G.bounded)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : (ι → ℤ_[p]) →+ G.bounded, Injective f ∧
      (∀ i, G.padicLog (f (Pi.single i 1)) = p.val ^ n • M.lie (b i)) ∧
      Nat.card (G.bounded ⧸ f.range) = Nat.card (M.scheme.pts k) * p.val ^ ((n-1)*d) := by
  let e₀ := M.points.codRestrict G.bounded (fun x => hs ▸ show M.points x ∈ M.points.range from ⟨_,rfl⟩)
  let e : M.scheme.pts R ≃+ G.bounded := AddEquiv.ofBijective e₀
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun y => by
      obtain ⟨x,hx⟩ := hs.ge y.prop
      exact ⟨x,Subtype.ext hx⟩⟩
  let u := b.equivFun.symm.toAddEquiv.trans (M.scheme.formalExpEquiv p hn)
  let f := e.toAddMonoidHom.comp ((M.scheme.reducePow p n).ker.subtype.comp u.toAddMonoidHom)
  refine ⟨f,e.injective.comp (Subtype.val_injective.comp u.injective), fun i => ?_, ?_⟩
  · let y : ι → R := Pi.single i 1
    change G.padicLog (e (M.scheme.formalExp p hn (b.equivFun.symm y))) = _
    rw [show b.equivFun.symm y = b i by simp [y]]
    obtain ⟨_,h⟩ := G.isPadicLog M inferInstance inferInstance p Padic.norm_p_lt_one n hn _
      (M.scheme.reducePow_formalExp p hn _) _ (M.scheme.isFormalLog_formalExp p hn (b i))
    exact h
  · have inst : IsAdicComplete (Ideal.span {t}) R := FormalBase.complete
    let g := (M.scheme.reducePow p n).comp e.symm.toAddMonoidHom
    have hg : Surjective g := (red_surjective M.scheme t (by omega : 0 < n)).comp e.symm.surjective
    have he : f.range = g.ker := by
      ext y
      change _ ↔ M.scheme.reducePow p n (e.symm y) = 0
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      change (∃ z, e (u z).val = e x) ↔ _
      simp_rw [e.injective.eq_iff]
      constructor
      · rintro ⟨z,rfl⟩; exact (u z).prop
      · intro h
        exact ⟨_, congrArg Subtype.val (u.apply_symm_apply ⟨x,h⟩)⟩
    change Nat.card (G.bounded ⧸ f.range) = _
    rw [he,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv]
    exact card_mod M.scheme b n (by omega)

open PadicCompletion

omit [Fintype ι] in
lemma off_diag {A : Type} [AddCommGroup A] (f : (ι → ℤ_[p]) →+ A)
    (hc : Finite (A ⧸ f.range)) (ℓ : Nat.Primes) (h : p.val.Coprime ℓ.val) :
    Finite (PadicCompletion ℓ A) ∧
    alog ℓ (PadicCompletion ℓ A) = alog ℓ (A ⧸ f.range) := by
  have hu : IsUnit (ℓ.val : ℤ_[p]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr h)
  have hz (x : PadicCompletion ℓ (ι → ℤ_[p])) : x = 0 := by
    ext n
    obtain ⟨y,hy⟩ := ModPow.mk_surjective ℓ n (eval n x)
    rw [map_zero, ← hy, ModPow.mk_eq_zero]
    obtain ⟨z,hz⟩ := (hu.pow n).smul_bijective.surjective y
    exact ⟨z, by rw [← Nat.cast_smul_eq_nsmul ℤ_[p],Nat.cast_pow]; exact hz⟩
  let g := QuotientAddGroup.mk' f.range
  have hg : Surjective g := QuotientAddGroup.mk'_surjective _
  have ex : Exact f g := fun _ => QuotientAddGroup.eq_zero_iff _
  have hi : Injective (PadicCompletion.map ℓ g) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (map_exact ℓ ex hg (boundedPTorsion_of_fg ..) x).mp hx
    rw [hz y,map_zero]
  exact ⟨Finite.of_injective _ hi, (alog_congr ℓ
    (Equiv.ofBijective _ ⟨hi,map_surjective ℓ g hg⟩)).trans (alog_of_finite ..)⟩

public theorem index_of_lattice [DecidableEq ι] {G : GS ℚ_[p]} [G.IsSemiAV]
    (b' : Module.Basis ι ℚ_[p] G.Lie) (n : ℕ)
    (f : (ι → ℤ_[p]) →+ G.bounded) (hf : Injective f)
    (hx : ∀ i, G.padicLog (f (Pi.single i 1)) = p.val ^ n • b' i)
    (hc : Finite (G.bounded ⧸ f.range)) :
    GS.HasLocalIndex p G b' (Nat.card (G.bounded ⧸ f.range) / (p : ℚ)^(n*d)) := by
  have hp := p.prop.pos
  have hcpos : 0 < Nat.card (G.bounded ⧸ f.range) := Nat.card_pos
  have v (ℓ : Nat.Primes) :
      padicValRat ℓ (Nat.card (G.bounded ⧸ f.range) / (p : ℚ)^(n*d)) =
        (alog ℓ (G.bounded ⧸ f.range) : ℤ) - ↑(n*d : ℕ)*padicValNat ℓ p := by
    rw [padicValRat.div (by positivity) (by positivity), padicValRat.pow,
      padicValRat.of_nat, padicValRat.of_nat, alog]
  refine ⟨by positivity, fun ℓ h => ?_, ?_⟩
  · have ne : ℓ.val ≠ p.val := mt Subtype.ext h
    have cop := (Nat.coprime_primes ℓ.property p.property).mpr ne
    rw [v, padicValNat_primes ne, Nat.cast_zero, mul_zero, sub_zero,
      (off_diag f hc ℓ cop.symm).2]
  · let e := LinearEquiv.ofBijective (ofₗ p) (of_pi_padicInt_bijective p ι)
    let g := (PadicCompletion.map p f).comp e.toLinearMap
    obtain ⟨-,-,hidx⟩ := index_congr p f hf hc e g (fun _ => rfl)
    let B := Pi.basisFun ℤ_[p] ι
    have he (i) : G.completionLog p ((g ∘ B) i) = (p : ℚ_[p])^n • b' i := by
      rw [comp_apply,Pi.basisFun_apply]
      change G.completionLog p (PadicCompletion.map p f (of p _)) = _
      rw [map_of,GS.completionLog_of,hx,← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
    rw [v,(ZWeight.based (G.completionLog_invertsP p) b').weight_of_lifts
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')) he,
      Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top, hidx,
      Padic.valuation_pow,Padic.valuation_p,Nat.card_eq_fintype_card,
      padicValNat_self, Nat.cast_one,Nat.cast_mul]
    ring

public lemma index_model {G : GS ℚ_[p]} [G.IsSemiAV] (M : GroupModel R G)
    [M.scheme.IsSmooth] [M.scheme.Separated] [M.scheme.FiniteType]
    (b : Module.Basis ι R M.scheme.Lie)
    (b' : Module.Basis ι ℚ_[p] G.Lie) (hb : ∀ i, M.lie (b i) = b' i)
    (hi : Injective M.points) (hs : M.points.range = G.bounded) :
    GS.HasLocalIndex p G b' (Nat.card (M.scheme.pts k) / (p : ℚ)^d) := by
  classical
  have : Finite k := (Nat.card_pos_iff.mp (by rw [card_k]; exact p.property.pos)).2
  have pos : 0 < Nat.card (M.scheme.pts k) := Nat.card_pos
  obtain ⟨n,hn⟩ : ∃ n : ℕ, 2 ≤ n := ⟨_,le_rfl⟩
  obtain ⟨f,hf,hx,hc⟩ := exp_lattice M b hi hs n hn
  have hp := p.prop.pos
  have hcpos : 0 < Nat.card (G.bounded ⧸ f.range) := by rw [hc]; positivity
  have : Finite (G.bounded ⧸ f.range) := (Nat.card_pos_iff.mp hcpos).2
  have e : Nat.card (M.scheme.pts k) / (p : ℚ)^d =
      Nat.card (G.bounded ⧸ f.range) / (p : ℚ)^(n*d) := by
    rw [hc, Nat.cast_mul, Nat.cast_pow,
      show n*d = d + (n-1)*d by rw [← one_add_mul, Nat.add_sub_of_le (by omega)],
      pow_add, mul_div_mul_right _ _ (by positivity)]
  rw [e]
  exact index_of_lattice b' n f hf (fun i => by rw [hx,hb]) this

end Model

public theorem index_av (A : AV ℚ)
    {b : Module.Basis ι ℚ A.Lie} (hb : A.IsNeronBasis b)
    (p : Nat.Primes) :
    GS.HasLocalIndex p (A.locAV p).toGS (A.lieBasisOver ℚ_[p] b)
      (A.countFactor p) := by
  let M := (A.locAV p).localNeron
  let v : ι → (A.locAV p).Lie := A.lieBasisOver ℚ_[p] b
  have hspan : Submodule.span (LocalInt ℚ_[p]) (Set.range v) = M.lie.range :=
    basis_spans p A hb
  have hli : LinearIndependent (LocalInt ℚ_[p]) v := by
    apply LinearIndependent.restrict_scalars (K:=ℚ_[p])
    · simp [Algebra.smul_def]
    · exact (A.lieBasisOver ℚ_[p] b).linearIndependent
  let B := (Module.Basis.span hli).map
    ((LinearEquiv.ofEq _ _ hspan).trans M.lieRangeEquiv.symm)
  have he : (fun i => M.lie (B i)) = v := by
    funext i
    simp [B,← GroupModel.lieRangeEquiv_coe, Module.Basis.span_apply]
  have hm := (A.locAV p).localNeron_spec.bijective_points
  rw [AV.countFactor, ← A.finrank_lie, Module.finrank_eq_card_basis b]
  apply index_model M B _ (congrFun he) hm.injective
  rw [GS.bounded_eq_top_of_isAV]
  exact top_unique (fun x _ => hm.surjective x)

open GS

public theorem index_splitTorus (p : Nat.Primes) (r : ℕ) :
    HasLocalIndex p (splitTorus ℚ_[p] (Fin r))
      (splitTorus.lieBasis ..) (torCountFactor r p) := by
  let M : GroupModel (LocalInt ℚ_[p]) (splitTorus ℚ_[p] (Fin r)) :=
    ⟨splitTorus _ (Fin r), 𝟙 _⟩
  have : M.scheme.IsSmooth := inferInstanceAs (splitTorus _ (Fin r)).IsSmooth
  have : M.scheme.FiniteType := inferInstanceAs (splitTorus _ (Fin r)).FiniteType
  have : M.scheme.Separated := inferInstanceAs (splitTorus _ (Fin r)).Separated
  let b : Module.Basis (Fin r) (LocalInt ℚ_[p]) M.scheme.Lie := splitTorus.lieBasis ..
  have hc : Nat.card (M.scheme.pts (LocalRes ℚ_[p])) = (p.val-1)^r := by
    change Nat.card (Fin r → (LocalRes ℚ_[p])ˣ) = _
    rw [Nat.card_fun,Nat.card_units, card_k,Nat.card_fin]
  have hd : torCountFactor r p =
      Nat.card (M.scheme.pts (LocalRes ℚ_[p])) / (p : ℚ)^(Fintype.card (Fin r)) := by
    rw [torCountFactor, hc, Nat.cast_pow, Fintype.card_fin, ← div_pow,
      Nat.cast_sub p.prop.one_le, sub_div,
      div_self (by exact_mod_cast p.prop.ne_zero), Nat.cast_one, one_div]
  rw [hd]
  apply index_model M b _ (fun _ => splitTorus.lieExtend_lieBasis _)
  · intro x y h
    exact funext fun i => Additive.toMul.injective (Units.ext (Subtype.ext
      (congrArg (fun z => (Additive.toMul (z i)).val) h)))
  · ext x
    rw [splitTorus_mem_bounded_iff]
    constructor
    · rintro ⟨y,rfl⟩ i
      let u : ℤ_[p]ˣ := Additive.toMul (y i)
      exact PadicInt.isUnit_iff.mp u.isUnit
    · intro hx
      let a i : ℤ_[p] := ⟨(Additive.toMul (x i)).val,(hx i).le⟩
      have hu i : IsUnit (a i) := PadicInt.isUnit_iff.mpr (hx i)
      exact ⟨fun i => Additive.ofMul (hu i).unit,
        funext fun _ => Additive.toMul.injective (Units.ext rfl)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
