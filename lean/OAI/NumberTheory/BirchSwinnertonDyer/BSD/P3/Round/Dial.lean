module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Tide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# The degree obstruction

Set two coordinates at a focus place. One reads off a necessary
ramification degree divisible by n to become unramified. The other
then makes a global lift divisible by n read out the *total*
degree times the multiplier, divided by n. Descend by trace and sum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open CategoryTheory Common CRep


section
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [LocalFld F] [LocalFld E] [NormedAlgebra F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    {M N : CRep ℤ (GalAbs F)}

structure Dial (n : ℕ) (y : M.H1) where
  plain : Plain M
  ramified : ∀ d : ℕ, UR (d • y) → n ∣ d
  ram : ∀ {E : Type} [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E),
    UR (pull i M y) → n ∣ localRam F E
  read : M →+ ZMod n
  spec : ∀ σ (k : ℕ), localDegreeMap F σ = ZHat.gen ^ k →
    read (plain.atσ σ y) = k

variable {n : ℕ}

lemma exists_dial [NeZero n] {ι : Type} [Nontrivial ι] [DiscreteTopology M]
    (e : M ≃+ (ι → ZMod n)) (hM : Plain M) (hN : Plain (muRep F n))
    (hn : ‖(n : F)‖ = 1) : ∃ y : M.H1, Nonempty (Dial n y) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  obtain ⟨π,hπ⟩ := orderVal_surjective (F := F) 1
  let r := rootIso F n
  obtain ⟨u,-,hu⟩ := hN.exists_ur (r 1) (muRep.killedBy F n _)
  let read (j : ι) := (Pi.evalAddMonoidHom (fun _ => ZMod n) j).comp e.toAddMonoidHom
  let g (j : ι) := hN.hom hM (e.symm.toAddMonoidHom.comp
    ((AddMonoidHom.single _ j).comp r.symm.toAddMonoidHom))
  have rg (j k : ι) (x : muRep F n) :
      read j (g k x) = (Pi.single k (r.symm x) : ι → ZMod n) j :=
    congrFun (e.apply_symm_apply _) _
  let f := hM.hom hN (r.toAddMonoidHom.comp (read a))
  let y := (g a).H1 (muRep.kummer F n π) + (g b).H1 u
  have hy : f.H1 y = muRep.kummer F n π := by
    have i : g a ≫ f = 𝟙 _ := hom_ext fun x => by
      change r (read a (g a x)) = x
      rw [rg,Pi.single_eq_same,r.apply_symm_apply]
    have z : g b ≫ f = 0 := hom_ext fun x => by
      change r (read a (g b x)) = 0
      rw [rg,Pi.single_eq_of_ne hab,map_zero]
    rw [show y = _ + _ from rfl, map_add,
      ← LinearMap.comp_apply, ← Hom.H1_comp,i,
      ← LinearMap.comp_apply f.H1, ← Hom.H1_comp,z,
      Hom.H1_id,Hom.H1_zero,LinearMap.zero_apply,add_zero]
    rfl
  refine ⟨y,⟨hM,?_,?_,read b,?_⟩⟩
  · intro d hd
    rw [← ur_mu_multiple π hπ hn, ← hy, ← map_nsmul]
    exact hd.map f hN.mild
  · intro E _ _ _ i hi
    rw [← ur_mu_pull i π hπ hn, ← hy, pull, ← LinearMap.comp_apply, restH1_naturality]
    exact hi.map _ (hN.res _).mild
  · intro σ k hk
    unfold y
    rw [map_add,map_add, hN.at_nat hM, hN.at_nat hM,rg,rg,Pi.single_eq_of_ne hab.symm,
      Pi.single_eq_same, zero_add,hu σ k hk,map_nsmul,r.symm_apply_apply,nsmul_one]

lemma Dial.count [FiniteDimensional F E] [Finite N] [DiscreteTopology N]
    {y : M.H1} (D : Dial n y)
    (hy : UR (pull i M y))
    (j : M ⟶ N) (h : Plain N) (d : ℕ)
    (z : (over i N).H1) (hz : UR z)
    (eqn : n • z = d • (j.res (GalAbs.restrict i)).H1 (pull i M y)) :
    ∃ (b : M) (t : ℕ),
      h.atσ (localFrob F) (tr i N z) = j b ∧
      D.read b = t ∧ n * t = d * Module.finrank F E := by
  obtain ⟨k,hk⟩ := D.ram i hy
  let a := D.plain.atσ (GalAbs.restrict i (localFrob E)) y
  refine ⟨k • d • a, k * d * localDeg F E, ?_, ?_, ?_⟩
  · rw [h.at_tr i hz, hk, mul_comm, mul_smul, ← map_nsmul, eqn, map_nsmul,
      (D.plain.res _).at_nat (h.res _), pull, D.plain.at_rest]
    change k • d • j.hom a = j.hom _
    rw [map_nsmul,map_nsmul]
  · have hr : D.read a = localDeg F E := D.spec _ _ (by
      rw [localDegreeMap_restrict,localDegreeMap_frob])
    rw [map_nsmul,map_nsmul,hr,Nat.cast_mul,Nat.cast_mul,nsmul_eq_mul,nsmul_eq_mul,
      mul_assoc]
  · rw [← localRam_mul_localDeg, hk]; ring

end

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    {M N : CRep ℤ (GalAbs K)}
    (v : FPlace K)

abbrev pl (v : FPlace K) := Place.finite v

def Clear (z : M.H1) := UR (loc (pl v) M z)

lemma clear_iff {u : Place K} (w : FPlace L) (hw : (pl w).below K = u) (z : (over i M).H1) :
    Clear w z ↔ UR (bend i hw M z) := by
  unfold Clear UR
  rw [← ker_h1Congr (angle i hw M) (loc (pl w) _ z)]
  rfl

lemma degree_trap [Finite N] [DiscreteTopology N] (j : M ⟶ N)
    (hj : Function.Injective j) (h : Plain (here (pl v) N))
    {n : ℕ} (y : M.H1) (D : Dial n (loc (pl v) M y))
    (d : ℕ) (z : (over i N).H1)
    (hu : ∀ w : FPlace L, w.below K = v → Clear w (pull i M y) ∧ Clear w z)
    (eqn : n • z = d • (j.res (GalAbs.restrict i)).H1 (pull i M y))
    (hz : loc (pl v) N (tr i N z) = 0) :
    n ^ 2 ∣ d * Module.finrank K L := by
  let H := Above.fiberF L v
  let I := {w : FPlace L // w.below K = v}
  let := Fintype.ofFinite I
  have hp (s : I) :
      ∃ (b : here (pl v) M) (t : ℕ),
        h.atσ (localFrob _) (trLoc (H.below s) _ (bend i (H.below s) N z)) = j.res (pl v).loc b ∧
        D.read b = t ∧ n * t = d * s.val.relDegree K := by
    have hw := H.below s
    obtain ⟨hy,hz⟩ := hu s.val s.2
    rw [clear_iff i _ hw,bend_pull] at hy
    rw [clear_iff i _ hw] at hz
    have e := congrArg (bend i hw N) eqn
    rw [map_nsmul,map_nsmul,bend_nat,bend_pull] at e
    let := (pl s.val).completionAlg hw
    have hf := (pl s.val).isCompletionTower hw
    have := hf.finiteDimensional
    have he : Module.finrank (pl v).Completion (pl s.val).Completion =
        s.val.relDegree K := hf.finrank
    rw [← he]
    exact D.count (localLift hw) hy (j.res _) h d _ hz e
  choose b t hb ht hd using hp
  have hz' : ∑ s, b s = 0 := by
    apply_fun h.atσ (localFrob _) at hz
    rw [loc_tr i H, map_sum,map_zero] at hz
    have e : Function.Injective (j.res (pl v).loc).hom := hj
    apply e
    rw [map_sum,map_zero,← hz]
    exact Finset.sum_congr rfl fun s _ => (hb s).symm
  have ht' : n ∣ ∑ s, t s := by
    apply_fun D.read at hz'
    rw [map_sum,map_zero] at hz'
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum,← hz']
    exact Finset.sum_congr rfl fun s _ => (ht s).symm
  have : n * (∑ s, t s) = d * Module.finrank K L := by
    rw [← v.sum_relDegree L,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hd s
  rw [← this,sq]
  exact mul_dvd_mul_left _ ht'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
