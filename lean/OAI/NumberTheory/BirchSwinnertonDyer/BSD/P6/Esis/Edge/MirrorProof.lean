module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.BettiHinge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Mirror.MirrorLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene

/-!
# Mirror lemma via duality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open BSD.Plate BSD.Plate.Sing Set Filter _root_.Topology Topology

namespace Mirror

variable {G : Type} [Group G]
variable {X : Type} [TopologicalSpace X]

namespace Action

variable [Fintype G] (A : Action G X) (χ : G →* ℤˣ)

def beam (x : Betti X ℚ) := tilt χ (fun g => bPull (A.continuous g) ℚ x)

lemma beam_idem (x : Betti X ℚ) : A.beam χ (A.beam χ x) = A.beam χ x := by
  refine tilt_idem χ (fun g => bPull (A.continuous g) ℚ) (fun g => map_add _) ?_ x
  intro g h x
  rw [bPull_bPull]
  exact DFunLike.congr_fun (bPull_congr _ _ _ (A.mul h g)).symm _

omit [Fintype G] in
lemma kp_push [T4Space X] (g : G) :
    A.kp g = compactPush (A.openEmb g⁻¹) ℚ := by
  symm
  ext a
  refine compactPush_eq _ (fun x _ => (A.homeo g⁻¹).surjective x) ?_
  rw [kp,coe_kPull,pull_pull,pull_congr ((A.continuous g).comp (A.continuous _)) continuous_id _ (A.homeo g).right_inv]
  simp

variable {M : Stage X} (o : M.Orientation) {n : ℕ}

lemma dual (hd : ∀ x, M.dim x = n) (hp : ∀ g, o.Preserves o (A.go g))
    (a : CompactBetti X ℚ) (b : Betti X ℚ) :
    o.pd ℚ ((A.shade χ).H a) b = o.pd ℚ a (A.beam χ b) := by
  have := M.metrizableSpace
  rw [shade_H]
  refine tilt_pair χ (fun x y => o.pd ℚ x y)
    (fun _ _ _ => by simp) (fun _ => map_add _) a b _ _ (fun g => ?_)
  rw [kp_push]
  exact o.pd_push o hd _ (hp _) _ _

variable {U : Type} [TopologicalSpace U] (B : Action G U)
variable {i : U → X} (hi : IsOpenEmbedding i)
  (comm : ∀ g x, A.go g (i x) = i (B.go g x))

include comm hi in
omit [Fintype G] in
lemma sector : A.Sector (range i)ᶜ where
  closed := hi.isOpen_range.isClosed_compl
  go := by
    intro g x hx
    rintro ⟨y,hy⟩
    exact hx ⟨B.go g⁻¹ y, by rw [←comm,hy,← A.mul,inv_mul_cancel,A.one]⟩

include comm in
lemma shade_push [T4Space X] (a : K U) :
    A.shade χ (compactPush hi ℚ a) = compactPush hi ℚ (B.shade χ a) := by
  rw [shade_eq,shade_eq,map_tilt]
  refine tilt_congr _ fun g =>
    kPull_compactPush hi hi _ _ (comm g)
      (fun _ hx => Classical.byContradiction fun h => (A.sector B hi comm).go g h hx) _ _ _

variable (hm : A.Mirrored χ (range i)ᶜ)

section
variable [T4Space X] [LocallyCompactSpace X] [OpenLC X]
include comm hm

lemma exit {x : K X} {a : K U} (h : (K X).d x = compactPush hi ℚ a) :
    ∃ (b : K U) (c : K X),
      (K U).d b = B.shade χ a ∧ compactPush hi ℚ b = A.shade χ x - (K X).d c := by
  have hd : (K X).d (A.shade χ x) = compactPush hi ℚ (B.shade χ a) := by
    rw [DG.Hom.d_apply₀,h,shade_push A χ B hi comm]
  obtain ⟨c,hc⟩ := wins (A.sector B hi comm) hm (A.shade_idem χ x)
    (by rw [hd]; exact supp_subset_iff.mp (supp_compactPush_subset ..))
  obtain ⟨b,hb⟩ := (range_compactPush hi _).mpr (supp_subset_iff.mpr hc)
  exact ⟨b,c,compactPush_injective hi ℚ
    (by rw [← DG.Hom.d_apply₀,hb,map_sub,DG.d_d,sub_zero,hd]), hb⟩

lemma ker (z : CompactBetti U ℚ) (hz : bCompactPush hi ℚ z = 0) :
    (B.shade χ).H z = 0 := by
  induction z using DG.H_induction
  rw [DG.Hom.H_cl,DG.cl_eq_zero] at hz ⊢
  obtain ⟨x,h⟩ := hz
  obtain ⟨b,_,hb,_⟩ := A.exit χ B hi comm hm h
  exact ⟨b,hb⟩

lemma cok (z : CompactBetti X ℚ) :
    ∃ y, bCompactPush hi ℚ y = (A.shade χ).H z := by
  induction z using DG.H_induction with
  | cl x hx =>
    obtain ⟨b,c,hb,hc⟩ := A.exit χ B hi comm hm
      (show (K X).d x = compactPush hi ℚ 0 from hx.trans (map_zero _).symm)
    rw [map_zero] at hb
    refine ⟨(K U).cl b hb, ?_⟩
    rw [DG.Hom.H_cl,DG.Hom.H_cl,eq_comm,← sub_eq_zero,← DG.cl_sub,DG.cl_eq_zero]
    exact ⟨c, by rw [hc, sub_sub_cancel]⟩

end

include comm hm in
/-- Restriction is an isomorphism on signed Betti cohomology if every
point outside the open is fixed by some negative-sign element. -/
theorem hinge {N : Stage U} (u : N.Orientation)
    (hd : ∀ x, M.dim x = n) (hu : ∀ y, N.dim y = n)
    (hp : ∀ g, o.Preserves o (A.go g)) (hq : ∀ g, u.Preserves u (B.go g))
    (he : u.Preserves o i) :
    Hinge (bPull hi.continuous ℚ) (A.beam χ) (B.beam χ) := by
  have := M.metrizableSpace
  have := M.openLC
  have := M.locallyCompactSpace
  refine hinge_dual (o.pd ℚ) (u.pd ℚ) (o.duality hd _) (u.duality hu _)
    (bCompactPush hi ℚ) (map_add _) (u.pd_push o hd hi he)
    _ _ _ _ (A.dual χ o hd hp) (B.dual χ u hu hq)
    (A.beam_idem χ) (B.beam_idem χ) ?_ (A.ker χ B hi comm hm) (A.cok χ B hi comm hm)
  intro x
  rw [beam,beam,map_tilt]
  refine tilt_congr _ fun g => ?_
  rw [bPull_bPull,bPull_bPull]
  exact DFunLike.congr_fun (bPull_congr _ _ _ (comm g)) _

end Action
end Mirror

namespace Family

open CategoryTheory AlgebraicGeometry BSD.Common
open scoped BSD.Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {B : Scene (X.pt here)} {b : Book D t B}
variable (fam : Family X b)

lemma preserves {Y : QP ℚ} (u : X ⟶ Y) [Etale u.hom.scheme.left] :
    (X.scene here).orientation.Preserves (Y.scene here).orientation (u.pt here) := by
  intro x
  apply (u.hol_pt here x).preservesAt
  rw [u.D_pt]
  exact u.hom.bijective_tangent x

lemma dim_scene {n} (h : X.Dim n) (x) : (X.scene here).dim x = 2*n := by
  rw [← Scene.two_cdim, h.cdim]

theorem mirrorHinge : BettiHinge fam.enter Swirl.sign fam.spin fam.twirl := by
  let A : Mirror.Action (Swirl D t) (X.pt here) := {
    go := fun g => (fam.spin g).pt here
    continuous := fun _ => TopCat.Hom.hom _ |>.continuous
    one := fun _ => by rw [spin_one]; rfl
    mul := fun _ _ _ => by rw [spin_mul]; rfl }
  let U : Mirror.Action (Swirl D t) (fam.mint.pt here) := {
    go := fun g => (fam.twirl g).pt here
    continuous := fun _ => TopCat.Hom.hom _ |>.continuous
    one := fun _ => by rw [twirl_one]; rfl
    mul := fun _ _ _ => by rw [twirl_mul]; rfl }
  have hi : IsOpenEmbedding (fam.enter.pt here) :=
    fam.enter.hom.isOpenEmbedding_app here
  refine A.hinge Swirl.sign (X.scene here).orientation U hi (fun _ _ => rfl) ?_
    (fam.mint.scene here).orientation (dim_scene fam.dim) (dim_scene fam.mint_dim)
    (fun g => preserves (fam.spin g)) (fun g => preserves (fam.twirl g))
    (preserves fam.enter)
  intro x hx
  rw [mem_compl_iff,enter_range] at hx
  push Not at hx
  exact hx

end Family
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
