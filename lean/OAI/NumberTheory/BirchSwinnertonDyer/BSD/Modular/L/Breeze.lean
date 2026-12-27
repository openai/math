module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Visible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.Cofree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Siren
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Packets

/-!
# Getting through the typhoon

Visibility and a local constraint from the octahedral seed are enough to
prepare a vector witnessing our goal palettes for p=3. This will give
the first light.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Auto Filter
open Nat (Primes)
open Auto.LocalLevel (ball)

variable {p : Primes} {X : Start p}

/-- Input from the seed theorem. -/
def Squall (X : Start p) : Prop :=
  ∃ η, X.Restore η ∧
    (∀ q ≠ p, ∀ i ∈ Iq q, X.r.loc q i = 1 → η.loc q i = 1) ∧
    ∃ K : Level,
      (∀ q ≠ p, X.r.UnramAt q → K q = ⊤) ∧
      (∀ q ≠ p, (X.r.loc q).Tame → ball q 1 ≤ K q) ∧
      X.Visible K η

/-- The first-light witness. -/
def Fair (X : Start p) (μ : GRep Gℚ ℤ_[p]) : Prop :=
  ∃ (x : X.H) (F : B.Expr p Gℚ), Selects X F (palette X μ) ∧ F.op X.t x ≠ 0 ∧
    (∀ q ≠ p, X.r.UnramAt q → FixedAt q ⊤ x) ∧
    (∀ q, Clear X q → hue X q μ = 2 → FixedAt q (iw q) x)

private lemma hull (h3 : p.val = 3) (x : X.H)
    (hu : ∀ q ≠ p, X.r.UnramAt q → FixedAt q ⊤ x)
    (hc : ∀ q, Clear X q → FixedAt q (ball q 1) x) :
    ∃ K : Level, Hull K ∧ (∀ q : Bay X, Pier K q.val) ∧
      (∀ q ≠ p, X.r.UnramAt q → K q = ⊤) ∧ Fixed K x := by
  classical
  have ne {q} (h : q ≠ p) : q ≠ prime3 := (show p = prime3 from Subtype.ext h3) ▸ h
  obtain ⟨L,hL⟩ := x.smooth
  obtain ⟨N,-,hN⟩ := (L ⊓ neat).exists_principal_le
  let U (q : Primes) := q ≠ p ∧ X.r.UnramAt q
  let k (q : Primes) := if U q then ⊤ else if Clear X q then ball q 1 else Level.principal N q
  have full : ∀ᶠ q in cofinite, k q = ⊤ := by
    filter_upwards [eventually_cofinite_ne p, eventually_unram X] with q hp hq
    exact _root_.ite_eq_left (show U q from ⟨hp,hq⟩)
  let K : Level := ⟨k,full⟩
  have : K.compact.Normal := by
    apply Level.compact_normal.mpr
    intro q
    change (k q).sub.Normal
    unfold k
    split
    · rw [LocalLevel.sub_top]; infer_instance
    split
    · infer_instance
    rw [Level.principal_apply]
    infer_instance
  refine ⟨K.center,⟨K.centered_center,(Level.center_le neat_centered).mpr ?_,
    le_trans (Level.sub_mono le_top) K.center.top_le_normalizer⟩,?_,?_,?_⟩
  · intro q
    change k q ≤ _
    unfold k
    split
    next a => rw [neat_ne (ne a.1)]
    next =>
      split
      next a => rw [neat_ne (ne a.ne)]; exact le_top
      next => exact (hN.trans inf_le_right) q
  · intro q
    refine ⟨ne q.clear.ne,?_⟩
    change (k q.val).center = _
    unfold k
    rw [_root_.ite_eq_right (fun a => q.clear.ram a.2),_root_.ite_eq_left q.clear]
  · intro q hp hq
    change (k q).center = ⊤
    unfold k
    rw [_root_.ite_eq_left (show U q from ⟨hp,hq⟩),LocalLevel.center_top]
  · apply Fixed.center _ x.central
    rw [x.smooth.fixed_iff]
    intro q
    change FixedAt q (k q) x
    unfold k
    split
    next a => exact hu _ a.1 a.2
    next =>
      split
      next a => exact hc _ a
      next => exact (hL.mono (hN.trans inf_le_left)).here q

variable {η μ : GRep Gℚ ℤ_[p]}

private lemma may_shift (hm : X.Mild) (hμ : X.Restore μ)
    (hη : X.Restore η) (hf : ∀ q ≠ p, ∀ i ∈ Iq q, X.r.loc q i = 1 → η.loc q i = 1) :
    Shift X η μ := by
  intro q
  apply q.clear.switch hm hμ hη
  apply q.clear.seed hm hη
  let i := tau X q.val
  obtain ⟨w,hw⟩ := (Group.isUnit i).map (X.r.loc q.val)
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite w)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  change (η.loc q.val i)^n = 1
  rw [← map_pow]
  apply hf _ q.clear.ne _ ((Iq _).pow_mem (gen ..).mem n)
  rw [map_pow,← hw,← Units.val_pow_eq_pow_val,e,Units.val_one]

private lemma fair_of_surf {K : Level} {ρ : GRep Gℚ (Cp p)} (hm : X.Mild)
    (h : Hull K) (hp : ∀ q : Bay X, Pier K q.val)
    (hu : ∀ q ≠ p, X.r.UnramAt q → K q = ⊤)
    (hw : Surf X K ρ) (hc : palette X μ ρ) : Fair X μ := by
  obtain ⟨F,hF⟩ := detect_palette X μ
  obtain ⟨x,hx,he,hk,hb⟩ := wave_iw hm h hp hw
  obtain ⟨u,ne⟩ : ∃ u, F.op X.t (x u) ≠ 0 := by
    by_contra! hn
    apply smul_ne_zero ((hF ρ hw.1).mpr hc) hx
    exact Spectral.ext fun u => by rw [← he.op_test,hn]; rfl
  refine ⟨x u,F,(fun _ h => (hF _ h).mp),ne,
    fun q hp hq => (x.fixed_iff.mp hk u).fixedAt (hu _ hp hq),fun q hq e => ?_⟩
  have eq : hue X q ρ = 2 := by rw [hc q hq.toPort,e,map_ofNat]
  exact x.fixedAt_iff.mp (hb ⟨q,hq.mem⟩ eq) u

open Submodule.IsPrincipal in
private lemma baer_of_div {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
    (div : ∀ x : M, ∃ y, p.val • y = x) : Module.Baer ℤ_[p] M := by
  have dv (x : M) (n : ℕ) : ∃ y, (p.val : ℤ_[p]) ^ n • y = x := by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨y,e⟩ := ih
      obtain ⟨z,h⟩ := div y
      exact ⟨z, by rw [pow_succ,mul_smul,Nat.cast_smul_eq_nsmul,h,e]⟩
  intro I g
  let a : ℤ_[p] := generator I
  let b : I := ⟨a,generator_mem I⟩
  obtain ⟨y,h⟩ : ∃ y, a • y = g b := by
    by_cases ha : a = 0
    · exact ⟨0, by rw [smul_zero,show b = 0 from Subtype.ext ha,map_zero]⟩
    let u := PadicInt.unitCoeff ha
    obtain ⟨y,e⟩ := dv ((u⁻¹).val • g b) a.valuation
    refine ⟨y, ?_⟩
    rw [PadicInt.unitCoeff_spec ha,mul_smul,e,← mul_smul,Units.mul_inv,one_smul]
  refine ⟨LinearMap.toSpanSingleton _ _ y,fun x hx => ?_⟩
  obtain ⟨r,rfl⟩ := (mem_iff_eq_smul_generator I).mp hx
  change (r * a) • y = g (r • b)
  rw [mul_smul,h,map_smul]

private lemma afloat (X : Start p) : Afloat X := by
  refine ⟨fun h _ => H.divisible h.le, ?_⟩
  intro K h
  refine ⟨baer_of_div ?_, h.n, h.low, ?_⟩
  · intro x
    obtain ⟨y,hy,e⟩ := H.divisible h.le x.prop
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  · obtain ⟨n,d,hd⟩ := Level.reps K neat
    obtain ⟨f,hf,tr⟩ := H.average X.packet h.le h.center
      (hd.deck (fun i => h.normal (hd.mem i))) hd.mem
    let t : Module.End ℤ_[p] (fixedSpace X.H ℤ_[p] K) := {
      toFun := fun x => ⟨f x.val,hf _⟩
      map_add' := fun _ _ => Subtype.ext (map_add f ..)
      map_smul' := fun _ _ => Subtype.ext (X.hmap_smul f ..) }
    refine ⟨Fin n,inferInstance,(fun i => ⟨d i,hd.mem i⟩),t,⟨(fun _ => trivial),
      (fun h => hd.inj h),(fun x _ => hd.cover x.val x.prop)⟩,fun x => Subtype.ext ?_⟩
    rw [Submodule.coe_sum]
    exact tr _ x.prop

lemma fair (h3 : p.val = 3) (hs : Squall X) (hm : X.Mild) (hμ : X.Restore μ) :
    Fair X μ := by
  have a := afloat X
  obtain ⟨η,hη,hf,L,hu,hc,hv⟩ := hs
  obtain ⟨F,hF,ne⟩ := seed_palette hη
  obtain ⟨x,hx,hne⟩ := hv F ne
  obtain ⟨K,h,hp,hu',hk⟩ := hull h3 x
    (fun q hp hq => hu q hp hq ▸ hx _ hp)
    (fun q hq => (hx q hq.ne).mono (hc _ hq.ne hq.tame))
  obtain ⟨ρ,⟨hl,y,hy,he,hky⟩,hn⟩ := X.exists_occurs
    (fixedSpace X.H ℤ_[p] K).toAddSubgroup _ (fun _ => id)
    (a.div h) (fun g _ hy => X.fixed_t hy g) F hk hne
  have hw : Surf X K ρ := ⟨hl,y,hy,he,y.fixed_iff.mpr hky⟩
  obtain ⟨τ,w,c⟩ := typhoon hm h hp h3 a hη hμ
    (may_shift hm hμ hη hf) hw (hF ρ hl hn)
  exact fair_of_surf hm h hp hu' w c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
