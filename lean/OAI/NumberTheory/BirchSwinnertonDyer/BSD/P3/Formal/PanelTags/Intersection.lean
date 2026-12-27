module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Desk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Complete

/-!
# The principal kernel intersection

In (P_S) the infinitesimal kernel defining the formal tag
is precisely the intersection of all the tails, taken in IP.
Indeed this is true locally in each Laurent by definition. Add
over places; the map from sufficiently deep tails to principal
parts is already monic, so intersections still work.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

noncomputable section

namespace BSD.P3.Formal.PanelTags

open Raw P4 Wide Common SharedCat

variable {C : Context} (X : Wide (Place ℚ) (Curr C)) (t : PanelTags X)
    (S : Finset Nat.Primes) {U : IP C}

private abbrev deep (S : Finset Nat.Primes) (d : ℝ) : SPlace ℚ S → ℝ := fun _ => d
private abbrev piece (d : ℝ) :
    Parts (fun v : SPlace ℚ S => (X.band v.val).J d)
      (X.tails _ (deep S d)) :=
  Parts.pi _

private theorem tail (d : ℝ) (v : SPlace ℚ S) :
    (piece X S d).ι v ≫ X.tailsY _ (deep S d) =
      (X.band v.val).jetι d ≫ component X v := by
  have e := ((piece X S d).comm_ι_iff_comm_π (adeleParts X S) _
      (fun w => (X.band w.val).jetι d)).mpr (X.tailsIn_π _ (deep S d)) v
  rw [Wide.tailsY,← assoc,e,assoc]; rfl

private theorem toZero (x : U ⟶ (incl C).obj (X.Y (Splaces ℚ S)))
    (h : Feeds (t.tag (.prin S)).ka x)
    (d : ℝ) :
    x ≫ (incl C).map (cokernel.π (X.tailsY _ (deep S d))) = 0 := by
  let := Fintype.ofFinite (SPlace ℚ S)
  obtain ⟨g,rfl⟩ := (t.prin_k S x).mp h
  rw [Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨y,e⟩ := (t.laur_k v.val _).mp ⟨g v,rfl⟩ d
  rw [← assoc,← e,assoc y,← Functor.map_comp,← tail,assoc,← Functor.map_comp,
      assoc,cokernel.condition,comp_zero,Functor.map_zero,comp_zero]

private theorem far : ∃ d : ℝ, Mono (X.tailsY _ (deep S d)) := by
  obtain ⟨n,h⟩ := X.exists_mono_tailsY_seq (d := fun n => deep S n)
    (fun _ _ l _ => Nat.cast_le.mpr l) (fun _ x => exists_nat_ge x)
  exact ⟨_,h⟩

private abbrev coord (d : ℝ) (v : SPlace ℚ S) :=
  (piece X S d).π v ≫ (X.band v.val).jetι d

private theorem stable (d b : ℝ) (h : d ≤ b) (v : SPlace ℚ S) :
    X.tailsInc (show deep S d ≤ deep S b from fun _ => h) ≫ coord X S d v =
      coord X S b v := by
  rw [coord, piece, Parts.pi_π, tailsInc_π_assoc,Band.jetInc_ι]; rfl

private theorem ofZero (x : U ⟶ (incl C).obj (X.Y (Splaces ℚ S)))
    (h : ∀ d, x ≫ (incl C).map (cokernel.π (X.tailsY _ (deep S d))) = 0) :
    Feeds (t.tag (.prin S)).ka x := by
  obtain ⟨d,m⟩ := far X S
  have lift (b : ℝ) (l : d ≤ b) : Feeds ((incl C).map (X.tailsY _ (deep S b))) x := by
    have : Mono (X.tailsY _ (deep S b)) := X.mono_tailsY_of_le (fun _ => l) m
    exact ⟨_,((IsSES.cokernel _).map (incl C)).lift_f _ (h b)⟩
  obtain ⟨y,rfl⟩ := lift d le_rfl
  have feeds (v : SPlace ℚ S) :
      Feeds (t.tag (.laur v.val)).ka (y ≫ (incl C).map (coord X S d v)) := by
    apply (t.laur_k ..).mpr
    intro p
    let b := max d p
    have l : d ≤ b := le_max_left ..
    have k : deep S d ≤ deep S b := fun _ => l
    obtain ⟨z,e⟩ := lift b l
    have r : z ≫ (incl C).map (X.tailsInc k) = y := by
      rw [← cancel_mono ((incl C).map (X.tailsY _ (deep S d))),assoc,
          ← Functor.map_comp,X.tailsInc_Y,e]
    refine ⟨z ≫ (incl C).map ((piece X S b).π v ≫ (X.band v.val).jetInc
      (show p ≤ b from le_max_right ..)),?_⟩
    rw [← r,assoc,assoc,← Functor.map_comp,← Functor.map_comp,
        stable X S d b l,assoc,Band.jetInc_ι]
  choose g e using feeds
  let := Fintype.ofFinite (SPlace ℚ S)
  refine (t.prin_k ..).mpr ⟨g,?_⟩
  conv =>
    lhs; rhs; arg 2
    rw [← id_comp (X.tailsY _ (deep S d)), ← (piece X S d).total (s := Finset.univ) (by simp)]
  rw [Preadditive.sum_comp,Functor.map_sum,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [assoc,tail,← assoc (g v),e, assoc, ← Functor.map_comp,coord,assoc]

public theorem intersection (x : U ⟶ (incl C).obj (X.Y (Splaces ℚ S))) :
    Feeds (t.tag (.prin S)).ka x ↔
    ∀ d, x ≫ (incl C).map (cokernel.π (X.tailsY (Splaces ℚ S) (fun _ => d))) = 0 :=
  ⟨toZero X t S x,ofZero X t S x⟩

end BSD.P3.Formal.PanelTags

end
end OAI.NumberTheory.BirchSwinnertonDyer
