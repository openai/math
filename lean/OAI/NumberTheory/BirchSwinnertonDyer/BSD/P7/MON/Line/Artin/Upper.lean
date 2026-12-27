module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin.Weak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEulerKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
# The upper bound on idèle class characters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin

open CFT Common Filter Topology Function

variable {K : Type} [Field K] [NumberField K] [Places K]

open _root_.CategoryTheory CategoryTheory CRep
variable {S : Finset Nat.Primes} {n : ℕ}

/-- Conditions on an idèle class character at level (S,n). -/
structure Admits (S : Finset Nat.Primes) (n : ℕ) (A : Classes K →* QZ) : Prop where
  small : Small A
  kill (x) : A x ^ n = 1
  calm (v : FPlace K) : v.p ∉ S → Calm (A.comp q) v

abbrev Targets (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) (n : ℕ) :=
  {A : Classes K →* QZ // Admits S n A}

section Upper
variable [NeZero n] (hn : SupportedOn S n) (r : Ref K)

/-! Kummer compatibility as in BaselineImpl, arbitrary K. -/

def locIso (v : Place K) :
    ((muS K n hn).loc r v).H 1 ≃ₗ[ℤ] (muRep v.Completion n).H1 :=
  (h1Equiv _).trans (h1Congr (asIso (muS.atPlace K n hn r v)))

abbrev Raw (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :=
  Additive (restricted (Splaces K S))

def locKummer : Raw K S →+ (muS K n hn).localH r 1 where
  toFun x := ((muS K n hn).localHEquiv r 1).symm fun v =>
    (locIso hn r v).symm (muRep.kummer _ n (.ofMul (x.toMul.val v)))
  map_zero' := by
    rw [map_eq_zero_iff _ (LinearEquiv.injective _)]
    funext v
    change (locIso hn r v).symm (muRep.kummer _ n 0) = 0
    rw [map_zero, map_zero]
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext v
    rw [Pi.add_apply, ← map_add, ← map_add]
    rfl

def feed : Raw K S →+ (muS K n hn).Hc r 2 :=
  ((muS K n hn).toCompact r 1).hom.toAddMonoidHom.comp (locKummer hn r)

lemma locKummer_at (x : Raw K S) (v : SPlace K S) :
    locIso hn r v ((muS K n hn).localHEquiv r 1 (locKummer hn r x) v) =
      muRep.kummer _ n (.ofMul (x.toMul.val v)) := by
  simp only [locKummer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply]

lemma locIso_loc (c : (muS K n hn).H 1) (y : sUnits K S)
    (hy : muS.kummer K n hn y = (muS K n hn).h1Equiv c) (v : SPlace K S) :
    locIso hn r v ((muS K n hn).locAtH r v 1 c) =
      muRep.kummer _ n (mapAddUnits K v.val.Completion y) := by
  change (muS.atPlace K n hn r v).H1
    (((muS K n hn).res _).h1Equiv ((muS K n hn).restH _ 1 c)) = _
  rw [h1Equiv_rest, ← hy]
  exact muS.loc_kummer ..

lemma correction (h : PrincipalOut K S) (x : Raw K S) (hx : feed hn r x = 0) :
    ∃ y : sUnits K S, ∀ v : SPlace K S, ∃ z : v.val.Completionˣ,
      z ^ n = (x.toMul.val / principal K y.val.toMul) v := by
  obtain ⟨c, hc⟩ := (((muS K n hn).loc_exact₃ r 1).ex (locKummer hn r x)).mp hx
  change (muS K n hn).locH r 1 c = _ at hc
  obtain ⟨y, hy⟩ := muS.kummer_surjective K n hn h ((muS K n hn).h1Equiv c)
  refine ⟨y, fun v => (muRep.kummer_eq_zero_iff_pow _).mp ?_⟩
  change muRep.kummer v.val.Completion n
    (Additive.ofMul (x.toMul.val v) - mapAddUnits K v.val.Completion y) = 0
  simp only [map_sub, sub_eq_zero]
  refine (locKummer_at hn r x v).symm.trans ((congrArg (locIso hn r v)
    ?_).trans (locIso_loc hn r c y hy v))
  exact (congrArg (fun b => (muS K n hn).localHEquiv r 1 b v) hc.symm).trans
    ((muS K n hn).localHEquiv_locH r 1 c v)

lemma kills (h : PrincipalOut K S) (x : Raw K S) (hx : feed hn r x = 0)
    (A : Classes K →* QZ) (ha : Admits S n A) : A (q x.toMul.val) = 1 := by
  obtain ⟨y, hy⟩ := correction hn r h x hx
  let i := x.toMul.val / principal K y.val.toMul
  have e : q i = q x.toMul.val := by rw [show i = _ / _ from rfl, map_div, q_one, div_one]
  rw [← e]
  refine q_mem_of_lip ha.small i (fun v => ?_)
  change A (lip v (i v)) = 1
  by_cases hv : v ∈ Splaces K S
  · obtain ⟨z, hz : z ^ n = i v⟩ := hy ⟨v, hv⟩
    rw [← hz, map_pow, map_pow, ha.kill]
  cases v with
  | infinite => exact (hv trivial).elim
  | finite w =>
    apply ha.calm w hv
    rw [← U_finite]
    exact (U _).div_mem (x.toMul.property _ hv)
      ((U_finite w _).mpr (mem_sUnits.mp y.property w hv))

/-- At level (S,n), class characters inject into dual compact support. -/
lemma upper (h : PrincipalOut K S) (c : Clears (Splaces K S)) :
    ∃ f : Targets K S n → QModZ.Dual ((muS K n hn).Hc r 2), Injective f := by
  have ext (A : Targets K S n) :
      ∃ χ : QModZ.Dual ((muS K n hn).Hc r 2), ∀ x, χ (feed hn r x) = A.val (q x.toMul.val) := by
    let g := MonoidHom.toAdditive ((A.val.comp q).comp (restricted (Splaces K S)).subtype)
    obtain ⟨χ, hχ⟩ := QModZ.factor (feed hn r) g (fun x hx => kills hn r h x hx _ A.property)
    exact ⟨χ, DFunLike.congr_fun hχ⟩
  choose f hf using ext
  refine ⟨f, fun A B he => Subtype.ext (DFunLike.ext _ _ fun a => ?_)⟩
  obtain ⟨x, rfl⟩ := open_q.surjective a
  obtain ⟨y, hy⟩ := c x
  let z : Raw K S := Additive.ofMul ⟨_, hy⟩
  have hz : q z.toMul.val = q x := by
    change q (x / principal K y) = _
    rw [map_div, q_one, div_one]
  rw [← hz, ← hf, ← hf, he]

end Upper

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin
