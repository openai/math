module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fiber

/-!
# Paths through finite étale covers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon
open Land

variable {X Y Z : Land} {f : X ⟶ Y}

/-- Simultaneous charts through a finite list in a fiber. -/
theorem Et.family (hf : Et f) (y : Y.Pt) {s : Set X.Pt} (hs : s.Finite)
    (h : ∀ x ∈ s, f x = y) :
    ∃ (Z : Land) (g : Z ⟶ Y) (z : Z.Pt), Et g ∧ g z = y ∧
      ∀ x ∈ s, ∃ a : Z ⟶ X, a ≫ f = g ∧ a z = x := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨Y, 𝟙 _, y, .id _, rfl, by simp⟩
  | @insert x s _ _ ih =>
      obtain ⟨Z, g, z, ge, rfl, k⟩ := ih (fun x hx => h _ (.inr hx))
      obtain ⟨W, p, q, w, hq, e, rfl, rfl⟩ := hf.common g (h x (.inl rfl))
      refine ⟨W, q ≫ g, w, hq.comp ge, rfl, ?_⟩
      rintro x (rfl | hx)
      · exact ⟨p, e, rfl⟩
      · obtain ⟨a, rfl, rfl⟩ := k x hx
        exact ⟨q ≫ a, rfl, rfl⟩

private theorem proper_bad (hf : Proper f) {y y' : Y.Pt} (h : y'.top ⤳ y.top)
    (B : Set X.scm) (hb : IsClosed B) (hy : ∀ x, f x = y → x.top ∉ B) :
    ∀ x, f x = y' → x.top ∉ B := by
  obtain ⟨Z, i, hi, e⟩ := X.closed ⟨_, hb⟩
  have bi x : x ∈ Set.range i ↔ x.top ∈ B := Set.ext_iff.mp e x
  have hf' := hi.proper.comp hf
  rintro x rfl hx
  obtain ⟨w, rfl⟩ := (bi x).mpr hx
  have : y ∈ Set.range (i ≫ f) :=
    (hf'.ft.mem_range y).mpr (h.mem_closed (i ≫ f).scm.isClosedMap.isClosed_range
      ⟨w.top, (apply_top (i ≫ f) w).symm⟩)
  obtain ⟨z, hz⟩ := this
  exact hy _ hz ((bi _).mp ⟨z, rfl⟩)

private theorem exhaustive (hf : Et f) (pf : Proper f) {g : Z ⟶ Y} {I : Type}
    (a : I → (Z ⟶ X)) (w : ∀ i, a i ≫ f = g)
    {z z' : Z.Pt} (h : z'.top ⤳ z.top)
    (d : ∀ x, f x = g z → ∃ i, a i z = x) :
    ∀ x, f x = g z' → ∃ i, a i z' = x := by
  obtain ⟨P, p, q, pb⟩ := hf.ft.pb g
  have ww i : (q ≫ a i) ≫ f = p ≫ f := by rw [Category.assoc, w, pb.w]
  choose U e using fun i => hf.eq_locus (ww i)
  let B : Set P.scm := (⋃ i, (U i : Set P.scm))ᶜ
  have m r : r.top ∉ B ↔ ∃ i, a i (q r) = p r := by
    rw [Set.notMem_compl_iff, Set.mem_iUnion]
    exact exists_congr fun i => (e i r).symm
  have hy : ∀ r, q r = z → r.top ∉ B := by
    rintro r rfl
    exact (m r).mpr (d _ (pb.apply r))
  intro x ex
  obtain ⟨r, rfl, rfl⟩ := pb.exists_pt _ _ ex
  exact (m r).mp (proper_bad (pf.bc pb) h B
    (isOpen_iUnion (fun i => (U i).isOpen)).isClosed_compl hy _ rfl)

/-- Some bijection across any path via lifting. -/
theorem Et.jet_equiv (hf : Et f) (pf : Proper f) (y y') (t : Jet y y') :
    ∃ e : {x // f x = y} ≃ {x // f x = y'},
      ∀ x, ∃ s : Jet x.val (e x).val, (s.map f).Same t := by
  obtain ⟨Z, g, z, ge, rfl, l⟩ := hf.family y (hf.fiber_finite y) (fun _ h => h)
  let I := {x // f x = g z}
  choose a w at_z using fun i : I => l i.val i.property
  revert y'
  refine ge.jet_ind z _ (fun z' t => ?_)
  let e (i : I) : {x // f x = g z'} :=
    ⟨a i z', by rw [← comp_apply, w]⟩
  have surj : Function.Surjective e := by
    rintro ⟨x, h⟩
    obtain ⟨i, hi⟩ := exhaustive hf pf a w t.specializes
      (fun y hy => ⟨⟨y, hy⟩, at_z _⟩) x h
    exact ⟨i, Subtype.ext hi⟩
  have inj : Function.Injective e := by
    intro i j h
    obtain ⟨C, c⟩ := pf.sepMap.eq_locus ((w i).trans (w j).symm)
    apply Subtype.ext
    rw [← at_z, ← at_z, c]
    exact t.specializes.mem_closed C.isClosed ((c _).mp (congrArg Subtype.val h))
  refine ⟨Equiv.ofBijective e ⟨inj, surj⟩, fun i => ?_⟩
  rw [← at_z i]
  exact ⟨t.map (a i),
    (Jet.Same.of_eq (t.map_comp _ _).symm).trans ((Jet.Same.refl t).map (w i))⟩

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
