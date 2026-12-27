module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Local
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameCyclo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.ArtinConductor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Global

/-!
# Integrality of Artin conductors over ℚ

Integrality by local theory (Duty).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module Filter

variable (A : ArtinRep ℚ)

lemma exists_N :
    ∃ N : ℕ, N ≠ 0 ∧ A.logConductor = Real.log N ∧
      ∀ p : Nat.Primes, A.conductorExp (ratPlace p) = N.factorization p := by
  classical
  choose f hf using fun p : Nat.Primes => Duty.natural A (ratPlace p)
  have he : ∀ᶠ p in cofinite, A.conductorExp (ratPlace p) = 0 :=
    A.eventually_conductorExp
  let s := (eventually_cofinite.mp he).toFinset
  have hs p (hp : p ∉ s) : A.conductorExp (ratPlace p) = 0 := by simpa [s] using hp
  refine ⟨∏ p ∈ s, p.val ^ f p, Finset.prod_ne_zero_iff.mpr (by intro q _; have := q.prop.pos; positivity), ?_,?_⟩
  · rw [Nat.cast_prod,Real.log_prod (by intro q _; have := q.prop.pos; positivity),
      logConductor_rat,tsum_eq_sum (s:=s) (fun p hp => by rw [hs p hp,mul_zero])]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow,hf]
    ring
  · intro p
    rw [Nat.factorization_prod_apply (by intro q _; have := q.prop.pos; positivity), Finset.sum_eq_single p]
    · simp [Nat.factorization_pow,p.prop.factorization,hf]
    · intro q _ hq
      simp [Nat.factorization_pow,q.prop.factorization,Finsupp.single_eq_of_ne
        (show p.val ≠ q.val from fun e => hq (Subtype.ext e.symm))]
    · intro hp
      have : f p = 0 := by simpa [hs p hp] using (hf p).symm
      simp [this]

public section

/-- Artin conductor. -/
def N := A.exists_N.choose

lemma N_ne : A.N ≠ 0 := A.exists_N.choose_spec.1

lemma N_pos : 0 < A.N := Nat.pos_of_ne_zero A.N_ne

instance : NeZero A.N := ⟨A.N_ne⟩

lemma log_N : Real.log A.N = A.logConductor := A.exists_N.choose_spec.2.1.symm

lemma factorization_N (p : Nat.Primes) :
    (A.N.factorization p : ℝ) = A.conductorExp (ratPlace p) :=
  (A.exists_N.choose_spec.2.2 p).symm

variable (v : FPlace ℚ)

@[expose] def fixedDim := finrank ℂ (A.ρ.pull v.inertia.subtype).invariants

@[expose] def swan := ∫ r in Set.Ioi (0 : ℝ), A.codim v r

lemma swan_nonneg : 0 ≤ A.swan v := MeasureTheory.integral_nonneg (A.codim_nonneg v)

lemma conductor_split : A.conductorExp v = A.dim - A.fixedDim v + A.swan v := by
  have h0 : (-1 : ℝ) ≤ 0 := by norm_num
  have hi := A.integrableOn_codim v
  rw [conductorExp, ← Set.Ioc_union_Ioi_eq_Ioi h0, MeasureTheory.setIntegral_union
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi h0)),
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        (g := fun _ => (A.dim : ℝ) - A.fixedDim v)
        (fun r hr => by rw [codim,v.absUpper_nonpos hr.2]; rfl),
      MeasureTheory.setIntegral_const]
  simp [swan]

lemma fixedDim_le : A.fixedDim v ≤ A.dim := Submodule.finrank_le _


lemma inertia_of_fixedDim (h : A.fixedDim v = A.dim) : v.inertia ≤ A.ρ.ker := by
  have ht := Submodule.eq_top_of_finrank_eq h
  intro g hg
  exact LinearMap.ext fun x =>
    (show x ∈ (A.ρ.pull v.inertia.subtype).invariants from ht ▸ Submodule.mem_top) ⟨g,hg⟩

lemma conductor_eq_zero : A.conductorExp v = 0 ↔ v.inertia ≤ A.ρ.ker := by
  constructor
  · rw [A.conductor_split]
    exact fun he => A.inertia_of_fixedDim v (le_antisymm (A.fixedDim_le v)
      (Nat.cast_le (α:=ℝ) |>.mp (by linarith [A.swan_nonneg v])))
  · exact fun h => MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r _ =>
      A.codim_zero_of_ker v r ((v.absUpper_le r).trans h)

lemma not_dvd_N (p : Nat.Primes) : ¬ p.val ∣ A.N ↔ (ratPlace p).inertia ≤ A.ρ.ker := by
  rw [← A.conductor_eq_zero, ← A.factorization_N, Nat.cast_eq_zero]
  exact ⟨Nat.factorization_eq_zero_of_not_dvd, fun hz hd =>
    (p.prop.factorization_pos_of_dvd A.N_ne hd).ne' hz⟩

lemma swan_zero (h : ∀ r : ℝ, 0 < r → v.absUpper r ≤ A.ρ.ker) :
    A.swan v = 0 :=
  MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ hr =>
    A.codim_zero_of_ker v _ (h _ hr)

lemma conductor_le (h : ∀ r : ℝ, 0 < r → v.absUpper r ≤ A.ρ.ker) :
    A.conductorExp v ≤ A.dim := by rw [A.conductor_split,A.swan_zero v h]; simp


/-! ## Twisting by a Dirichlet character at a prime -/

open Modular

variable (q : Nat.Primes) (χ : DirichletCharacter ℂ q)

def gal : Gℚ →* ℂ where
  toFun g := χ (cycMod ℚ q g)
  map_one' := by simp
  map_mul' _ _ := by simp

lemma gal_open : IsOpen ((gal q χ).ker : Set Gℚ) :=
  Subgroup.isOpen_mono (by
    intro g hg
    change χ ↑(cycMod ℚ q g) = 1
    rw [show cycMod ℚ q g = 1 from hg]; simp)
    (cycMod_open_ker ℚ q)

lemma gal_apply (g : Gℚ) : gal q χ g = χ (cycMod ℚ q g) := by rfl

lemma gal_cyc (g : Gℚ) :
    gal q χ g = χ (PadicInt.toZMod (cyc ℚ q g).val) := by rw [gal_apply,cyc_toZMod]

lemma gal_frob {p : Nat.Primes} (hp : p ≠ q) :
    gal q χ (Frob p) = χ p.val := by rw [gal_cyc,cyc_Frob hp,map_natCast]

lemma gal_inertia {p : Nat.Primes} (hp : p ≠ q) {g} (hg : g ∈ (ratPlace p).inertia) :
    gal q χ g = 1 := by
  obtain ⟨σ,hσ,rfl⟩ := hg
  change gal q χ (loc p σ) = 1
  rw [gal_cyc,Modular.cyc_loc,cyc_Iq hp hσ]; simp

lemma gal_exists (h : χ ≠ 1) : ∃ g ∈ (ratPlace q).inertia, gal q χ g ≠ 1 := by
  by_contra! he
  refine h (MulChar.ext (fun x => ?_))
  rw [MulChar.one_apply x.isUnit]
  obtain ⟨u,rfl⟩ := redUnits_surjective q x
  obtain ⟨σ,hσ,rfl⟩ := cyc_Iq_surjective q u
  have t := he (loc q σ) ⟨σ,hσ,rfl⟩
  rwa [gal_cyc,Modular.cyc_loc, ← redUnits_val] at t

lemma gal_upper {r : ℝ} (hr : 0 < r) {g} (hg : g ∈ (ratPlace q).absUpper r) :
    gal q χ g = 1 := by
  obtain ⟨σ,hσ,rfl⟩ := hg
  change gal q χ (loc q σ) = 1
  rw [gal_cyc,Modular.cyc_loc, ← redUnits_val]
  change χ ↑(tameCyclo q σ) = 1
  rw [tameCyclo_wild (localUpper_le_wild _ hr hσ)]
  simp


@[expose] def tw : ArtinRep ℚ where
  carrier := A
  ρ := {
    toFun := fun g => gal q χ g • A.ρ g
    map_one' := by simp
    map_mul' x y := by simp only [map_mul,smul_mul_smul_comm]
  }
  openKer := Subgroup.isOpen_mono (show A.ρ.ker ⊓ (gal q χ).ker ≤ _ from by
    rintro g ⟨h,h'⟩
    change A.ρ g = 1 at h
    change gal q χ g = 1 at h'
    exact show gal q χ g • A.ρ g = 1 by rw [h',one_smul,h]) (A.openKer.inter (gal_open q χ))

lemma tw_apply (g) : (A.tw q χ).ρ g = gal q χ g • A.ρ g := by rfl

lemma character_tw (g) :
    (A.tw q χ).character g = gal q χ g * A.character g :=
  (LinearMap.trace ℂ A).map_smul _ _

lemma invariants_tw (S : Subgroup Gℚ) (h : ∀ g ∈ S, gal q χ g = 1) :
    ((A.tw q χ).ρ.pull S.subtype).invariants = (A.ρ.pull S.subtype).invariants := by
  change Representation.invariants (V := A) _ = _
  congr 1
  exact MonoidHom.ext fun g => show gal q χ g • A.ρ g = _ by rw [h g g.2,one_smul]; rfl


lemma swan_tw (p : Nat.Primes) :
    (A.tw q χ).swan (ratPlace p) = A.swan (ratPlace p) := by
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  unfold codim
  rw [A.invariants_tw]
  · rfl
  intro g hg
  by_cases h : p = q
  · subst p; exact gal_upper _ _ hr hg
  · exact gal_inertia _ _ h ((ratPlace p).absUpper_le _ hg)

lemma conductor_tw_ne {p : Nat.Primes} (hp : p ≠ q) :
    (A.tw q χ).conductorExp (ratPlace p) = A.conductorExp (ratPlace p) := by
  rw [conductor_split,conductor_split,swan_tw]
  unfold fixedDim
  rw [A.invariants_tw _ _ _ (fun _ => gal_inertia _ _ hp)]
  rfl

lemma invDim_zero (h : A.fixedDim v = 0) : A.invDim = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [← h]
  exact Submodule.finrank_mono fun _ hx g => hx g

lemma fixedDim_tw (hq : ¬ q.val ∣ A.N) (hχ : χ ≠ 1) :
    (A.tw q χ).fixedDim (ratPlace q) = 0 := by
  rw [fixedDim,Submodule.finrank_eq_zero,eq_bot_iff]
  obtain ⟨g,hg,ne⟩ := gal_exists q χ hχ
  intro x hx
  have e : (gal q χ g • A.ρ g) x = x := hx ⟨g,hg⟩
  have t : A.ρ g = 1 := (A.not_dvd_N q).mp hq hg
  rw [t,LinearMap.smul_apply,Module.End.one_apply] at e
  exact (smul_eq_zero.mp (show (gal q χ g - 1) • x = 0 by rw [sub_smul,one_smul,sub_eq_zero]; exact e)).resolve_left
    (sub_ne_zero.mpr ne)


lemma N_tw (hq : ¬ q.val ∣ A.N) (hχ : χ ≠ 1) :
    (A.tw q χ).N = A.N * q.val ^ A.dim := by
  refine Nat.eq_of_factorization_eq (NeZero.ne _) (NeZero.ne _) fun p => ?_
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨p,rfl⟩ : ∃ q : Nat.Primes, q.val = p := ⟨⟨p,hp⟩,rfl⟩
  rw [Nat.factorization_mul (NeZero.ne _) (NeZero.ne _),Nat.factorization_pow,
    q.prop.factorization,Finsupp.add_apply,Finsupp.smul_apply]
  apply Nat.cast_injective (R:=ℝ)
  by_cases h : p = q
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd hq,Finsupp.single_eq_same,smul_eq_mul,
      mul_one,zero_add,factorization_N,conductor_split,swan_tw,fixedDim_tw _ _ _ hq hχ]
    rw [A.swan_zero _ (fun _ _ => ((ratPlace q).absUpper_le _).trans ((A.not_dvd_N q).mp hq)),
      Nat.cast_zero,sub_zero,add_zero]
    rfl
  · rw [Finsupp.single_eq_of_ne (show p.val ≠ q.val from fun e => h (Subtype.ext e)),
      smul_zero,add_zero,factorization_N,factorization_N,conductor_tw_ne _ _ _ h]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
