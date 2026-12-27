module
import Mathlib.Algebra.Module.CharacterModule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction

/-!
# Building the discrete partner

A mirror of a compact CRep `M` is a discrete CRep classifying
the locally constant additive characters, with twist. We expose
only the interface to keep definitional costs low.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

section

open CategoryTheory Common

variable {R G : Type} [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G]

structure Mirror (ν : G →ₜ* R) (M : CRep R G) where
  D : CRep R G
  [disc : DiscreteTopology D]
  [smooth : ContinuousSMul R D]
  pair : D →+ QModZ.Dual M
  lc x : IsLocallyConstant (pair x)
  ext {x x'} : (∀ y, pair x y = pair x' y) → x = x'
  lift (f : QModZ.Dual M) : IsLocallyConstant f → ∃ x, pair x = f
  cyc g x y : pair (D.ρ g x) (M.ρ g y) = pair x (ν g • y)
  bal (r : R) x y : pair (r • x) y = pair x (r • y)

namespace Mirror

attribute [instance] disc smooth

variable {ν : G →ₜ* R} {M : CRep R G}
variable (m : Mirror ν M)

def back (f : End M) (x : m.D) : m.D :=
  (m.lift ((m.pair x).comp f.hom.toAddMonoidHom)
    ((m.lc x).comp_continuous f.cont)).choose

lemma pair_back (f : End M) (x : m.D) (y : M) :
    m.pair (m.back f x) y = m.pair x (f.hom y) :=
  DFunLike.congr_fun (m.lift ((m.pair x).comp f.hom.toAddMonoidHom)
    ((m.lc x).comp_continuous f.cont)).choose_spec y

def mirror : End M →ₗ[R] End m.D where
  toFun f :=
    { hom :=
        { toFun := m.back f
          map_add' x x' := m.ext fun y => by simp [m.pair_back]
          map_smul' r x := m.ext fun y => by rw [RingHom.id_apply, m.pair_back, m.bal, m.bal,
            m.pair_back, map_smul f.hom] }
      comm g x := m.ext fun y => by
        rw [← show M.ρ g (M.ρ g⁻¹ y) = y from by simp]
        change m.pair (m.back _ _) _ = m.pair (m.D.ρ g (m.back _ _)) _
        rw [m.pair_back, f.comm, m.cyc, m.cyc, m.pair_back, map_smul f.hom]
      cont := continuous_of_discreteTopology }
  map_add' f g := by
    apply CRep.hom_ext
    intro x
    exact m.ext fun y => show m.pair (m.back _ _) _ = m.pair (m.back _ _ + m.back _ _) _ by
      simp [m.pair_back]
      exact map_add (m.pair x) _ _
  map_smul' r f := by
    apply CRep.hom_ext
    intro x
    exact m.ext fun y => show m.pair (m.back _ _) _ = m.pair (r • m.back _ _) _ by
      rw [m.pair_back, m.bal, m.pair_back, map_smul f.hom]; rfl

lemma adj (f : End M) (x : m.D) (y : M) :
    m.pair ((m.mirror f).hom x) y = m.pair x (f.hom y) := m.pair_back ..

lemma mirror_one : m.mirror 1 = 1 :=
  CRep.hom_ext fun x => m.ext fun y => m.adj 1 x y

def flip {A : Type*} [CommMonoid A] (h : A →* End M) : A →* End m.D where
  toFun a := m.mirror (h a)
  map_one' := by rw [map_one, m.mirror_one]
  map_mul' a b := CRep.hom_ext fun x => m.ext fun y => by
    change m.pair ((m.mirror _).hom x) y = m.pair ((m.mirror _).hom ((m.mirror _).hom _)) _
    rw [m.adj, m.adj, m.adj, mul_comm a b, map_mul]
    rfl

variable (ν M) [ContinuousInv G] [CompactSpace M] [ContinuousSMul R M]

theorem exists_mirror : Nonempty (Mirror ν M) := by
  let U : Submodule R (CharacterModule M) :=
    { carrier := {x | IsLocallyConstant x}
      zero_mem' := IsLocallyConstant.const (0 : QModZ)
      add_mem' := fun hx hy => IsLocallyConstant.add hx hy
      smul_mem' := fun r x hx => IsLocallyConstant.comp_continuous (g := x) (f := (r • ·)) hx (continuous_const_smul r) }
  have lc (x : U) : IsLocallyConstant x.val := x.property
  have ext {x y : U} (h : ∀ z, x.val z = y.val z) : x = y := Subtype.ext (DFunLike.ext _ _ h)
  let : TopologicalSpace U := ⊥
  let : DiscreteTopology U := ⟨rfl⟩
  have test {A : Type} [TopologicalSpace A] (f : A → U)
      (h : IsLocallyConstant fun a : A × M => (f a.1).val a.2) : Continuous f := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [(lcCurry (f := fun a y => (f a).val y) h).eventually_eq a] with _ e using ext (congrFun e)
  have : ContinuousSMul R U :=
    ⟨continuous_prod_of_discrete_right.mpr fun x =>
      test _ ((lc x).comp_continuous continuous_smul)⟩
  let act (g : G) : Module.End R U :=
    (CharacterModule.dual (ν g • M.ρ g⁻¹)).restrict fun x hx =>
      IsLocallyConstant.comp_continuous (g := x) (f := fun y => ν g • M.ρ g⁻¹ y) hx
        ((CRep.continuous_ρ continuous_const continuous_id).const_smul (ν g))
  have act_eq g (x : U) y : (act g x).val y = x.val (ν g • M.ρ g⁻¹ y) := rfl
  let D : CRep R G :=
    { V := U
      ρ :=
        { toFun := act
          map_one' := LinearMap.ext fun x => ext fun y => by simp [act_eq]
          map_mul' g h := LinearMap.ext fun x => ext fun y => by simp [act_eq, smul_smul, mul_comm (ν h)] }
      cont := continuous_prod_of_discrete_right.mpr fun x => test _
        ((lc x).comp_continuous ((ν.continuous.comp continuous_fst).smul
          (CRep.continuous_ρ continuous_fst.inv continuous_snd))) }
  exact ⟨{
    D := D
    disc := inferInstanceAs (DiscreteTopology U)
    smooth := inferInstanceAs (ContinuousSMul R U)
    pair := let f : U →+ CharacterModule M := U.subtype.toAddMonoidHom; f
    lc := lc
    ext := ext
    lift := fun f hf => ⟨(⟨f, hf⟩ : U), rfl⟩
    cyc := fun g (x : U) y => (act_eq g x (M.ρ g y)).trans (by
      change x.val _ = x.val _
      simp)
    bal := fun _ _ _ => rfl }⟩

end Mirror
end

/-!
# A Tate-reading dictionary

`Recorded` gives the bijection
$$ E[p^\infty] ≃ \operatorname{Hom}_{\text{lc}}(T,\mathbf Q/\mathbf Z), $$
using the alternating pairing and our fixed Betti coordinates.
We keep track of the twist explicitly via `Recorded.act`.
-/

open Common _root_.Matrix Matrix QModZ Filter Topology
open Nat (Primes)
abbrev Lattice (E : EC ℚ) (p : Primes) := E.cofShape → ℤ_[p]
abbrev Pts (E : EC ℚ) := E.pts (AlgebraicClosure ℚ)

def tv (E : EC ℚ) (p : Primes) (r : ℕ) : Lattice E p →+ Pts E :=
  (Tate.eval r).comp (E.tateCofEquiv p).toAddMonoidHom

variable {E : EC ℚ} {p : Primes} {r s : ℕ}

lemma pow_tv (r : ℕ) (v : Lattice E p) :
    p.val^r • tv E p r v = 0 :=
  Tate.pow_smul _ _

lemma exists_tv (x : Pts E) (h : p.val^r • x = 0) :
    ∃ v, tv E p r v = x := by
  obtain ⟨t, ht⟩ := E.surjective_proj p r ⟨x, h⟩
  obtain ⟨v, rfl⟩ := (E.tateCofEquiv p).surjective t
  exact ⟨v, congrArg Subtype.val ht⟩

lemma tv_act (g : GalAbs ℚ) (r : ℕ) (v : Lattice E p) :
    tv E p r (E.cof.act p g *ᵥ v) = g • tv E p r v :=
  congrArg (Tate.eval r) (E.tateCofEquiv_act p g v)

def J (E : EC ℚ) (p : Primes) : Lattice E p →+ Lattice E p where
  toFun v := E.luff.castInt ℤ_[p] *ᵥ v
  map_zero' := mulVec_zero _
  map_add' := mulVec_add _

lemma J_sq (v : Lattice E p) : J E p (J E p v) = -v := by
  simp only [J, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mulVec_mulVec, ← Matrix.castInt_mul,
    E.luff_mul_self, castInt_neg, castInt_one, neg_mulVec, one_mulVec]

lemma J_cont : Continuous (J E p) :=
  continuous_const.matrix_mulVec continuous_id

lemma brace_cont (v : Lattice E p) : Continuous (E.brace v) :=
  continuous_const.dotProduct J_cont

def chord (r : ℕ) (v : Lattice E p) : Lattice E p →+ QModZ where
  toFun t := padicStep r (E.brace v t)
  map_zero' := by simp [EC.brace]
  map_add' _ _ := by rw [E.brace_add_right, map_add]

lemma chord_apply (r : ℕ) (v t : Lattice E p) :
    chord r v t = padicStep r (E.brace v t) := rfl

lemma chord_lc (r : ℕ) (v : Lattice E p) :
    IsLocallyConstant (chord r v) :=
  (padicStep_lc r).comp_continuous (brace_cont v)

lemma chord_zero_iff (r : ℕ) (v : Lattice E p) :
    chord r v = 0 ↔ tv E p r v = 0 := by
  rw [show tv E p r v = E.tateCofEquiv p v r from rfl, Tate.apply_eq_zero_iff]
  constructor
  · intro h
    have div (i) : ∃ x, v i = p.val^r • x := by
      have q := DFunLike.congr_fun h (-(J E p (Pi.single i 1)))
      rw [chord_apply, show E.brace v _ = v ⬝ᵥ J E p _ from rfl, map_neg, J_sq,
        neg_neg, dotProduct_single_one, AddMonoidHom.zero_apply, padicStep_apply,
        map_eq_zero_iff _ (ofZMod_injective _), ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton] at q
      simpa [nsmul_eq_mul, dvd_def] using q
    choose x hx using div
    exact ⟨E.tateCofEquiv p x, by rw [← map_nsmul, show v = p.val^r • x from funext hx]⟩
  · rintro ⟨x, h⟩
    obtain ⟨w, rfl⟩ := (E.tateCofEquiv p).surjective x
    rw [← map_nsmul, (E.tateCofEquiv p).injective.eq_iff] at h
    subst v
    refine AddMonoidHom.ext fun t => ?_
    rw [AddMonoidHom.zero_apply, chord_apply, ← Nat.cast_smul_eq_nsmul ℤ_[p], E.brace_smul_left,
      padicStep_apply, map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_zero]

lemma exists_chord (f : Lattice E p →+ QModZ) (hf : IsLocallyConstant f) :
    ∃ r v, chord r v = f := by
  have h : ∀ᶠ r in atTop, ∀ i, ∃ x : ℤ_[p], padicStep r x = f (Pi.single i 1) := by
    rw [eventually_all]
    intro i
    have lim : Tendsto (fun r => ((p.val ^ r : ℕ) : ℤ_[p])) atTop (𝓝 0) := by
      simp_rw [Nat.cast_pow]
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [PadicInt.norm_def, PadicInt.coe_natCast]
        exact Padic.norm_p_lt_one)
    have hlim := lim.smul_const (Pi.single i 1 : Lattice E p)
    rw [zero_smul] at hlim
    filter_upwards [hlim.eventually (hf.eventually_eq 0)] with r h
    change _ ∈ (padicStep r).range
    rw [padicStep_range, mem_torsion, ← map_nsmul]
    rwa [Nat.cast_smul_eq_nsmul, map_zero] at h
  obtain ⟨r, hr⟩ := h.exists
  choose x hx using hr
  refine ⟨r, J E p x, AddMonoidHom.pi_ext fun i =>
    have single := continuous_single (A := fun _ => ℤ_[p]) i
    congrFun (PadicInt.denseRange_natCast.equalizer
    ((chord_lc r (J E p x)).continuous.comp (single)) (hf.continuous.comp (single))
    (funext fun n => ?_))⟩
  simp only [Function.comp_apply]
  rw [← nsmul_one, Pi.single_smul, map_nsmul, map_nsmul, chord_apply, E.brace_comm,
    show E.brace _ _ = _ ⬝ᵥ J E p _ from rfl, J_sq, dotProduct_neg, single_one_dotProduct,
    neg_neg, hx]

def Recorded (f : Lattice E p →+ QModZ) (x : Pts E) : Prop :=
  ∃ r v, chord r v = f ∧ tv E p r v = x

namespace Recorded

variable {f g : Lattice E p →+ QModZ} {x y : Pts E}

lemma mk (r : ℕ) (v : Lattice E p) :
    Recorded (chord r v) (tv E p r v) :=
  ⟨r, v, rfl, rfl⟩

lemma exists_point (hf : IsLocallyConstant f) : ∃ x, Recorded f x := by
  obtain ⟨r, v, rfl⟩ := exists_chord f hf
  exact ⟨_, mk r v⟩

lemma tiny (h : Recorded f x) : ∃ r : ℕ, p.val^r • x = 0 := by
  obtain ⟨r, v, -, rfl⟩ := h
  exact ⟨r, pow_tv r v⟩

lemma zero_iff (h : Recorded f x) : f = 0 ↔ x = 0 := by
  obtain ⟨r, v, rfl, rfl⟩ := h
  exact chord_zero_iff r v

lemma often (h : Recorded f x) :
    ∀ᶠ r in atTop, ∃ v, chord r v = f ∧ tv E p r v = x := by
  obtain ⟨s, hs⟩ := h
  filter_upwards [eventually_ge_atTop s] with r hr
  induction r, hr using Nat.le_induction with
  | base => exact hs
  | succ r _ ih =>
    obtain ⟨v, rfl, rfl⟩ := ih
    refine ⟨p.val • v, AddMonoidHom.ext fun t => ?_, ?_⟩
    · rw [chord_apply, chord_apply, ← Nat.cast_smul_eq_nsmul ℤ_[p], E.brace_smul_left,
        ← nsmul_eq_mul, map_nsmul, padicStep_succ]
    · rw [map_nsmul]
      exact Tate.step _ _

lemma add (h : Recorded f x) (k : Recorded g y) : Recorded (f + g) (x + y) := by
  obtain ⟨r, ⟨v, rfl, rfl⟩, w, rfl, rfl⟩ := (h.often.and k.often).exists
  exact ⟨r, v + w, AddMonoidHom.ext fun t => by
    rw [chord_apply, E.brace_add_left, map_add]; rfl, map_add _ _ _⟩

lemma neg (h : Recorded f x) : Recorded (-f) (-x) := by
  obtain ⟨r, v, rfl, rfl⟩ := h
  exact ⟨r, -v, AddMonoidHom.ext fun t => by
    rw [chord_apply, EC.brace, neg_dotProduct, map_neg]; rfl, map_neg _ _⟩

lemma eq_iff (h : Recorded f x) (k : Recorded g y) : f = g ↔ x = y :=
  sub_eq_zero.symm.trans ((show Recorded (f - g) (x - y) by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg).zero_iff.trans sub_eq_zero)

lemma act (h : Recorded f x) (σ : GalAbs ℚ)
    (hg : ∀ t, g (E.cof.act p σ *ᵥ t) = f ((cyc ℚ p σ).val • t)) :
    Recorded g (σ • x) := by
  obtain ⟨r, v, rfl, rfl⟩ := h
  refine ⟨r, E.cof.act p σ *ᵥ v, AddMonoidHom.ext fun u => ?_, tv_act σ r v⟩
  let t := E.cof.act p σ⁻¹ *ᵥ u
  have ht : E.cof.act p σ *ᵥ t = u := by
    rw [show t = _ from rfl, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  rw [← ht, hg t, chord_apply, chord_apply, E.brace_smul_right,
    E.brace_action _ _ _ _ (E.luff_act p σ)]

end Recorded

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef
