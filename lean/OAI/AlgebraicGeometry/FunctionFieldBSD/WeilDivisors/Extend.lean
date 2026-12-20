module
public import Mathlib.AlgebraicGeometry.Noetherian
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Reconstruct
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Extending lines across a flat monomorphism

Target regular locally Noetherian. We work componentwise on source,
extending prime divisors. No dominant or connected hypotheses needed.
-/

public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} {ι : Type}

/-- A Picard class is detected on a partition by opens. -/
lemma pic_zero_partition (U : ι → X.Opens) (cov : ∀ x : X, ∃! i, x ∈ U i)
    (c : X.Pic) (h : ∀ i, (U i).ι.picMap c = 0) : c = 0 := by
  obtain ⟨L,rfl⟩ := X.pic_surjective c
  have loc i : ∃ s : X.Raw, L.RegOn (U i) s ∧ ∀ x ∈ U i, IsUnit (s x) := by
    have hi := h i
    rw [Hom.picMap_pic, pic_eq_zero] at hi
    obtain ⟨u,hu⟩ := LineBundle.isomorphic_iff.mp hi.symm
    rw [mul_one] at hu
    obtain ⟨s,hs,e⟩ := LineBundle.exists_of_reg_pull (U i).ι (L := L)
      (hu ▸ reg_principalLine _ u)
    rw [Opens.range_ι] at hs
    refine ⟨s,hs,fun x hx => ?_⟩
    let y : (U i : Scheme) := ⟨x, hx⟩
    apply (isUnit_map_iff ((U i).ι.mapOs y) _).mp
    change IsUnit ((U i).ι.rawMap s y)
    rw [e]
    exact Pi.isUnit_iff.mp u.isUnit _
  choose s hs unit using loc
  choose idx mem using fun x => (cov x).exists
  let t : X.Raw := fun x => s (idx x) x
  have hu : IsUnit t := Pi.isUnit_iff.mpr fun x => unit _ _ (mem x)
  have hr : L.Reg t := by
    intro x
    refine (hs (idx x) (mem x)).congr ?_
    filter_upwards [(U (idx x)).isOpen.mem_nhds (mem x)] with y hy
    dsimp [t]
    rw [(cov y).unique (mem y) hy]
  rw [hr.eq_principalLine (u := hu.unit), pic_principalLine]

variable [IsLocallyNoetherian X]

private lemma extend_many {Y : ι → Scheme.{0}} [Finite ι]
    [∀ i, AlgebraicGeometry.IsNoetherian (Y i)] [∀ i, IsIntegral (Y i)]
    (reg : ∀ x, IsRegularLocalRing (X.Os x))
    (j : ∀ i, Y i ⟶ X) [∀ i, Flat (j i)] [∀ i, Mono (j i)]
    (disj : ∀ i i' y y', j i y = j i' y' → i = i')
    (c : ∀ i, (Y i).Pic) : ∃ a, ∀ i, (j i).picMap a = c i := by
  classical
  let := Fintype.ofFinite ι
  have single i : ∃ a, (j i).picMap a = c i ∧
      ∀ i', i' ≠ i → (j i').picMap a = 0 := by
    have reg' := (j i).regular_of_flat_mono reg
    obtain ⟨D,e⟩ := WeilDiv.toPic_surjective reg' (c i)
    rw [← e]
    clear e
    induction D using WeilDiv.inductionOn with
    | zero => exact ⟨0, by simp⟩
    | sub D E ih jh =>
      obtain ⟨a,h,g⟩ := ih
      obtain ⟨b,k,f⟩ := jh
      exact ⟨a-b, by rw [map_sub, map_sub, h,k],
        fun i' ne => by rw [map_sub, g _ ne, f _ ne, sub_zero]⟩
    | prime p =>
      obtain ⟨L,_,h⟩ := LineBundle.exists_cutsPrime reg ((j i).liftPrime p)
      refine ⟨X.pic L, ?_, fun i' ne => ?_⟩
      · exact (WeilDiv.toPic_of_cutsPrime reg' (h.pull (j i) p)).symm
      · exact h.pic_zero (j i') (by rintro ⟨z,hz⟩; exact ne (disj i' i z p hz))
  choose a ha h0 using single
  refine ⟨∑ i, a i, fun i => ?_⟩
  rw [map_sum, Fintype.sum_eq_single i, ha]
  exact fun i' ne => h0 i' i (Ne.symm ne)

theorem Hom.picMap_surjective {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]
    (j : Y ⟶ X) [Flat j] [Mono j]
    (reg : ∀ x, IsRegularLocalRing (X.Os x)) :
    Function.Surjective j.picMap := by
  have regY := j.regular_of_flat_mono reg
  have dom (y : Y) : IsDomain (Y.Os y) := IsRegularLocalRing.isDomain _
  let I := (irreducibleComponents Y : Type)
  have : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let U (i : I) : Y.Opens := ⟨i.1,(isClopen_component dom i.property).isOpen⟩
  have cov (y : Y) : ∃! i, y ∈ U i := by
    let i : I := ⟨_,irreducibleComponent_mem_irreducibleComponents y⟩
    have h : y ∈ i.1 := mem_irreducibleComponent
    exact ⟨i,h, fun k hk => Subtype.ext
      ((connectedComponent_eq dom k.property hk).symm.trans
        (connectedComponent_eq dom i.property h))⟩
  have noeth (i) : AlgebraicGeometry.IsNoetherian (U i : Scheme) := by
    have cp : CompactSpace (U i : Scheme) := isCompact_iff_compactSpace.mp
      (TopologicalSpace.NoetherianSpace.isCompact _)
    exact ⟨⟩
  have int (i) : IsIntegral (U i : Scheme) := by
    have := (U i).ι.regular_of_flat_mono regY
    have conn : ConnectedSpace (U i : Scheme) :=
      isConnected_iff_connectedSpace.mp i.property.1.isConnected
    exact isIntegral_of_domain (fun _ => IsRegularLocalRing.isDomain _)
  intro c
  obtain ⟨a,h⟩ := extend_many reg (fun i => (U i).ι ≫ j) (by
    intro i k y z e
    have eq : y.val = z.val := j.injective e
    exact (cov y.val).unique y.property (by rw [eq]; exact z.property))
    (fun i => (U i).ι.picMap c)
  exact ⟨a, sub_eq_zero.mp (pic_zero_partition U cov _ fun i => by
    rw [map_sub, Hom.picMap_picMap, h, sub_self])⟩

end AlgebraicGeometry.Scheme
