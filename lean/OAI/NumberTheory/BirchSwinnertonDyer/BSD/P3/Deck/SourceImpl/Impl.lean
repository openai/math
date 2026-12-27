module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl.Rows
import OAI.NumberTheory.BirchSwinnertonDyer.Level

/-!
# Arithmetic of the deck source

On the Laurent cover produce the degree-one cocycles and the family
of primitives at a higher level. Conclude both source calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Function
open _root_.CategoryTheory CategoryTheory Common

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

section Cover

variable {D : Type} [Group D] [TopologicalSpace D] (M : CRep R D)
    (ι : D →ₜ* G) (deg : D →ₜ* Multiplicative ZHat) (F : OpenNormalSubgroup G)

local notation "L" => K ι deg F
local notation "N" => M.res (sub ι deg F)
local notation "j" => ι.comp (sub ι deg F)
local notation "X" => Cover M ι deg F

private lemma compact [IsTopologicalGroup G] [CompactSpace D] : CompactSpace L :=
  let h : IsClosed (L : Set D) :=
    (isClosed_singleton.preimage deg.continuous).inter
      (F.toOpenSubgroup.isClosed.preimage ι.continuous)
  isCompact_iff_compactSpace.mp h.isCompact

-- The height function `c` is supplied by `clock`. We use its
-- step rule for every element as well as step one at the generator.
private lemma height (t : Tower (Nat.card M) L) (hj : HasSlice j) :
    ∃ c : C(G, ZMod (Nat.card M)),
      (∀ g g' (k : L), c (g' * ι k) - c (g * ι k) = c g' - c g) ∧
      (∀ g, c (g * ι t.τ) - c g = 1) := by
  obtain ⟨χ, step⟩ : ∃ χ : L →ₜ* Multiplicative (ZMod (Nat.card M)), (χ t.τ).toAdd = 1 := by
    suffices ∃ χ : L →ₜ* Multiplicative (ZMod (Nat.card M ^ 1)), (χ t.τ).toAdd = 1 by
      rwa [pow_one] at this
    exact ⟨t.χ 1, t.step 1⟩
  obtain ⟨c, -, hc⟩ := clock j hj χ
  change ∀ g (k : L), c (g * ι k) = _ at hc
  exact ⟨c, by simp [hc], by simp [hc, step]⟩

-- Scalars mod the group size act R-linearly on M.
private lemma scale : ∃ s : ZMod (Nat.card M) →+ Module.End R M, s 1 = 1 := by
  refine ⟨ZMod.lift _ ⟨zmultiplesHom _ 1, ?_⟩, ?_⟩
  · ext; simp
  · rw [← Int.cast_one (R := ZMod _), ZMod.lift_coe]
    simp

variable [Finite M] [DiscreteTopology M]
    [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup D]

-- Evaluation detects the class isomorphism.
private lemma iso [CompactSpace L] (t : Tower (Nat.card M) L) (hj : HasSlice j)
    (h : Splits M ι F)
    (z : Under M ⟶ (X).cycles 1)
    (s : Fin 2 → G) (hs : s 1 = s 0 * ι t.τ)
    (hz : ∀ a, ((X).iCycles 1 (z a)).1 s = a) :
    IsIso (z ≫ (X).homologyπ 1) := by
  have hi : Tower.Coinvariants (N).ρ (.id : N →ₗ[R] N) :=
    ⟨surjective_id, fun k => h _ k.2.2, fun _ _ => by simp⟩
  obtain ⟨e, he⟩ := low N j t hj hi s hs
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  convert e.symm.bijective using 1
  funext a
  apply e.injective
  rw [e.apply_symm_apply, ModuleCat.comp_apply, ← CochainComplex.cls_iCycles, he]
  exact hz a

open Filter

variable [TotallyDisconnectedSpace G]

-- The family of cocycles, lifted to primitives at a higher level.
private lemma character [CompactSpace L] (t : Tower (Nat.card M) L)
    (hj : HasSlice j) (h : Splits M ι F) :
    ∃ (z : Under M ⟶ (X).cycles 1),
      IsIso (z ≫ (X).homologyπ 1) ∧
      ∃ (F' : OpenNormalSubgroup G) (h' : F' ≤ F)
        (y : Under M ⟶ (Cover M ι deg F').X 0)
        (k : D), k ∈ L ∧
        y ≫ (Cover M ι deg F').d 0 1 =
          z ≫ (X).iCycles 1 ≫ (res M ι deg h').f 1 ∧
        (y ≫ (act M ι deg F' k).f 0) - y = const M ι deg F' (h.mono h') := by
  obtain ⟨c, hc, step⟩ := height M ι deg F t hj
  obtain ⟨s, s1⟩ := scale M
  have ct (a : M) : Continuous (fun x => s x a) := continuous_of_discreteTopology
  let Z : Under M ⟶ (X).X 1 := ModuleCat.ofHom {
    toFun a := ⟨⟨fun g => s (c (g 1) - c (g 0)) a, (ct a).comp (by fun_prop)⟩, fun g k =>
      (congrArg (fun x => s x a) (hc _ _ k)).trans (h _ (k⁻¹).2.2 _).symm⟩
    map_add' _ _ := by ext; simp [-map_sub]
    map_smul' _ _ := by ext; simp
  }
  obtain ⟨F', h', p, hp⟩ := ((eventually_le_atBot F).and
    (OpenNormalSubgroup.eventually_factor c.continuous)).exists
  have hk (g) (k : K ι deg F') : c (g * ι k) = c g := by
    rw [hp, hp g]
    exact congrArg p (F'.quotient_eq.mpr (by simp; exact k.2.2))
  let y : Under M ⟶ (Cover M ι deg F').X 0 := ModuleCat.ofHom {
    toFun a := ⟨⟨fun g => s (c (g 0)) a, (ct a).comp (by fun_prop)⟩, fun g k =>
      (congrArg (fun x => s x a) (hk _ k)).trans ((h.mono h') _ (k⁻¹).2.2 _).symm⟩
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp
  }
  have dy (a : M) : δ (y a).1 = (Z a).1 := by
    ext g
    rw [δ_pair]
    exact (congrArg (fun u : Module.End R M => u a) (map_sub s _ _)).symm
  have hZ : Z ≫ (X).d 1 2 = 0 := by
    ext a : 2
    refine Subtype.ext ((δ_d (n := 1) j (Z a)).symm.trans ?_)
    rw [← dy]
    exact δ_sq _
  let g : Fin 2 → G := fun i => if i = 0 then 1 else 1 * ι t.τ
  refine ⟨(X).liftCycles Z 2 (by simp) hZ,
    iso M ι deg F t hj h _ g rfl (fun a => ?_), F', h', y, t.τ, t.τ.2, ?_, ?_⟩
  · rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]
    change s (c (1 * ι t.τ) - c 1) a = a
    rw [step, s1]
    rfl
  · rw [HomologicalComplex.liftCycles_i_assoc]
    ext a : 2
    exact Subtype.ext ((δ_d (n := 0) _ (y a)).symm.trans (dy a))
  · ext a v
    change M.ρ t.τ (s (c (v 0 * ι t.τ)) a) - s (c (v 0)) a = a
    rw [h _ t.τ.2.2, ← LinearMap.sub_apply, ← map_sub, step, s1]
    rfl

end Cover

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G]

theorem laur (p : Nat.Primes) (M : CRep R (GalAbs ℚ_[p]))
    [Finite M] [DiscreteTopology M]
    (ι : GalAbs ℚ_[p] →ₜ* G) (hi : Injective ι) (h : ¬ p.val ∣ Nat.card M) :
    SourceGood M ι (localDegreeMap _) True := by
  let d := localDegreeMap ℚ_[p]
  have := compact ι d
  have : NeZero (Nat.card M) := ⟨Nat.card_pos.ne'⟩
  have t (F) : Nonempty (Tower (Nat.card M) (K ι d F)) :=
    tower _ (F.pull ι).toOpenSubgroup (by rw [← ker_localDegreeMap])
      (p.property.coprime_iff_not_dvd.mpr h).symm
  have hj (F) := hasSlice (ι.comp (sub ι d F)) (hi.comp Subtype.val_injective)
  constructor
  · intro F _ i hi hne
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ↑(n+2) := ⟨(i - 2).toNat, by simp at hne; omega⟩
    exact high _ _ (t F).some (hj F) n
  · exact fun F h _ => character M ι d F (t F).some (hj F) h
  · exact fun F _ => frob M ι d hi F

theorem disc (M : CRep R (Multiplicative ZHat)) [Finite M] [DiscreteTopology M]
    (ι : Multiplicative ZHat →ₜ* G) (hi : Injective ι) :
    SourceGood M ι (.id _) False := by
  let d := ContinuousMonoidHom.id (Multiplicative ZHat)
  constructor
  · intro F _ i hi _
    have : Subsingleton (K ι d F) :=
      ⟨fun x y => Subtype.ext ((show x.1 = 1 from x.2.1).trans (Eq.symm y.2.1))⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ↑(n+1) := ⟨(i - 1).toNat, by omega⟩
    exact disc_zero _ _ n
  · exact fun _ _ h => h.elim
  · exact fun F _ => frob M ι d hi F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl
