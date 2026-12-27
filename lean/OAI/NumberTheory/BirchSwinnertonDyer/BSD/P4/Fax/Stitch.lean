module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Play
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

/-!
# Stitching a divisible lift

As in the high-twist extensions in Ops, here for a prescribed
division on the lift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open Filter _root_.CategoryTheory CategoryTheory P2 SharedCat Log

lemma section_nsmul {I T C : Type*} [Finite I] [AddCommGroup T] [Preorder T] [Category* C] [Abelian C]
    {X Y : Sh I T C} {k : ℕ} (f : X ⟶ Y) (t : T) :
    (Γmap (k • f)).app t = k • (Γmap f).app t :=
  (sectionsFunctor .. ⋙ (evaluation _ _).obj t).map_nsmul

variable {α I : Type} {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
  {U V : Obj (House R b B)}
  {k : ℕ}

private lemma cancel_reps (pos : 0 < k) (h : (reps _).essImage U) (g : (reps _).essImage V)
    {x y : U ⟶ V} (e : k • x = k • y) : x = y := by
  obtain ⟨_,⟨u⟩⟩ := RepBy.exists_repBy h
  obtain ⟨_,⟨v⟩⟩ := RepBy.exists_repBy g
  apply (u.equiv v).injective
  apply VP.Hom.ext
  intro i
  apply raw_cancel pos.ne'
  rw [← Addr.raw_nsmul,← Addr.raw_nsmul,← map_nsmul,← map_nsmul,e]


variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  [Finite I] [LinearOrder I] {D : Dial b I T}
  {X X' : Room R B D} {Y Y' : ∀ s : Sonde R b B, s.Room}
  (S : Scan D X Y) (S' : Scan D X' Y')

include S S'

open scoped Cut

lemma cancel_room (pos : 0 < k) {f g : X ⟶ X'} (e : k • f = k • g) : f = g := by
  refine S.pm.toIsSheaf.ext_high S'.pm.toIsSheaf ?_
  filter_upwards [S.pm.repr_high,S'.pm.repr_high] with t h g
  exact cancel_reps pos h g (by rw [← section_nsmul,e,section_nsmul])

lemma divide_room (pos : 0 < k) (f : X ⟶ X')
    (h : ∀ᶠ t in D.rays.high, ∃ x, k • x = (Γmap f).app t) :
    ∃ g, k • g = f := by
  have e := h.and (S.pm.repr_high.and S'.pm.repr_high)
  -- Extend these high sections as in TollHigh.
  obtain ⟨s,hs⟩ := S.pm.toIsSheaf.sat_lift_high (d := 0) S'.pm.toIsSheaf e
    (fun t ht => ht.1.choose ≫ (Γ X').map (homOfLE (add_zero t).ge)) (by
      intro t u ht hu l
      rw [Category.assoc,← Functor.map_comp]
      have j : (Γ X).map (homOfLE l) ≫ hu.1.choose = ht.1.choose ≫ (Γ X').map (homOfLE l) := by
        apply cancel_reps pos ht.2.1 hu.2.2
        rw [← Preadditive.comp_nsmul,← Preadditive.nsmul_comp (f := ht.1.choose),
          hu.1.choose_spec,ht.1.choose_spec]
        exact (Γmap f).naturality _
      rw [← Category.assoc,j,Category.assoc,← Functor.map_comp]; rfl)
  refine ⟨s.nat, S.pm.toIsSheaf.ext_high S'.pm.toIsSheaf (e.mono fun t ht => ?_)⟩
  rw [section_nsmul]
  change k • s.Γ.app t t (add_zero t).le = _
  rw [← s.Γ.post le_rfl (homOfLE (add_zero t).le),hs t ht,Category.assoc,
    ← Functor.map_comp]
  simpa using ht.1.choose_spec

lemma stitch (pos : 0 < k) (g : ∀ s, Y s ⟶ Y' s)
    (h : ∀ᶠ t in D.rays.high, (S.rig t).Lite (S'.rig t) k (Scan.natApp D g t)) :
    ∃ f, ∀ s, (S.test s).NatRel (S'.test s) (k • f) (g s) := by
  obtain ⟨f,hf⟩ := S.lift_nat_high S' g (h.mono fun _ e => e.lift)
  obtain ⟨z,rfl⟩ := divide_room S S' pos f
    ((h.and (S.represented_high.and S'.represented_high)).mono (by
      rintro t ⟨⟨x,h⟩,a,b⟩
      exact ⟨x,a.ap_injective b (h.trans (S.ap_nat S' hf _).symm)⟩))
  exact ⟨z,hf⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
