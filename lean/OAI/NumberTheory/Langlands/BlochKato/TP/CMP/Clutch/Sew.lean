module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Pinch
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Pit
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Whole

/-! # Sewing a joint slot into a cube -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open DC Function
open scoped Cell

variable {R : Type} [Ring R]

open Studio

variable {D : Type} [AddCommGroup D] [PartialOrder D]
  {F : Fabric R D}

abbrev Posts (D : Type) (I : Finset ℕ) := ∀ (s : Finset ℕ), s ⊆ I → Post D

variable {I I' : Finset ℕ} {X : Posts D I} {z : Post D}

/-- Slot incidences everywhere on the cube. -/
structure Sheet (F : Fabric R D) (X : Posts D I) : Prop where
  arrow {s t : Finset ℕ} (a : s ⊆ t) (h : s ⊆ I) (k : t ⊆ I) : Inc F (X s h) (X t k)

/-- DC cube of those slots. -/
abbrev Sheet.cell (p : Sheet F X) : Cell R ℕ where
  live s := s ⊆ I
  convex _ a _ k := a.trans k
  X s h := (X s h).slot F
  res a h k := (p.arrow a h k).map
  res_self _ h := (p.arrow (fun _ => id) h h).map_self
  res_res a b h k l := (p.arrow a h k).map_trans (p.arrow b k l)

/-- The joint slot computes the total, compatibly with the map at ∅. -/
structure Sew (F : Fabric R D) (X : Posts D I) (z : Post D) : Prop where
  sheet : Sheet F X
  knit : Inc F z (X ∅ (Finset.empty_subset _))
  aug : ∃ f : z.slot F ⟶d sheet.cell.total, f.Quasi ∧
    ∀ x, f.f x ∅ ⟨Finset.empty_subset I⟩ = knit.map.f x

lemma sheet_empty (ei : I = ∅) : Sheet F X := by
  refine ⟨?_⟩
  intro s t a h k
  have : s = t := by subst I; simp_all
  subst t; exact Fabric.To.refl ..

lemma sew_empty (ei : I = ∅) (ez : z = X ∅ (Finset.empty_subset I)) :
    Sew F X z := by
  subst z
  let s : Sheet F X := sheet_empty ei
  let f := pit s.cell (Finset.empty_subset I)
  have b : Bijective f.f :=
    ⟨pit_inj _ (by intro t ht; change t ⊆ I at ht; simpa [ei] using ht), pit_surj _⟩
  let p := Fabric.To.refl F (X ∅ (Finset.empty_subset I)).cut
    (X ∅ (Finset.empty_subset I)).twist
  refine ⟨s,p,f.inv b,?_,fun x => (f.f_inv_f b x).trans (p.map_self x).symm⟩
  intro n
  exact ⟨LeftInverse.injective (f.H_inv_H b n),
    RightInverse.surjective (f.inv_H_H b n)⟩

variable {Y : Posts D I'} {i : ℕ}

lemma sew_step (p : Sheet F X) (q : Sew F Y z)
    (hi : i ∈ I) (e : I' = I.erase i)
    (h : ∀ s (a : s ⊆ I') (b : s ⊆ I),
      Pinch F (Y s a) (X s b) (X (insert i s) (Finset.insert_subset hi b))) :
    Sew F X z := by
  have l₀ s : q.sheet.cell.live s ↔ (p.cell.side0 i).live s := by
    change s ⊆ I' ↔ s ⊆ I ∧ i ∉ s
    rw [e]; grind
  have l₁ s : q.sheet.cell.live s ↔ (p.cell.side1 i).live s := by
    change s ⊆ I' ↔ insert i s ⊆ I ∧ i ∉ s
    rw [e]; grind
  let u : q.sheet.cell ⟶c p.cell.side0 i :=
    Cell.Hom.mkCompat _ _ (fun _ a b => ⟨(l₀ _).mp a, (l₀ _).mpr b⟩)
      (fun s a b => (h s a b.1).fst.map)
      (fun r a b c d x => ((h _ a b.1).fst.map_trans (p.arrow r b.1 d.1) x).trans
        ((q.sheet.arrow r a c).map_trans (h _ c d.1).fst x).symm)
  have ses : SES u.total.f (p.cell.axis i).total.f := by
    refine total_ses _ _ l₀ l₁ ?_
    intro s a b c
    rw [Cell.axis_app]
    simpa only [u, Cell.Hom.mkCompat_app] using (h s a b.1).ses
  obtain ⟨f,hf,h0⟩ := q.aug
  let l := (h ∅ (Finset.empty_subset _) (Finset.empty_subset _)).fst
  refine ⟨p,q.knit.trans l,(p.cell.augment i u.total ses.zero).comp f,
    (p.cell.augment_quasi i u.total ses).comp hf,?_⟩
  intro x
  rw [Hom.comp_f, LinearMap.comp_apply, Cell.augment_out _ _ _ _ _ _ (by simp),
    Cell.Hom.total_live _ _ _ (Finset.empty_subset I')]
  simp only [u, Cell.Hom.mkCompat_app, h0]
  exact q.knit.map_trans l x

namespace Sew

variable {n : ℤ}

lemma computes (p : Sew F X z) (c : Clear p.sheet.cell n)
    (i j : ℤ) (e : n+i = j) :
    Nonempty ((layer p.sheet.cell n).total.H i ≃ₗ[R] (z.slot F).H j) := by
  obtain ⟨f,hf,-⟩ := p.aug
  obtain ⟨g⟩ := c.total i j e
  exact ⟨g.trans (hf.equiv j).symm⟩

lemma van (p : Sew F X z) (c : Clear p.sheet.cell n)
    (i : ℤ) (h : (z.slot F).Van (n+i)) :
    (layer p.sheet.cell n).total.Van i := by
  obtain ⟨g⟩ := p.computes c i _ rfl
  exact ⟨fun _ _ => g.injective (h.elim _ _)⟩

lemma injective (p : Sew F X z) (c : Clear p.sheet.cell n) :
    Injective (p.knit.map.H n) := by
  obtain ⟨f,hf,h0⟩ := p.aug
  let l := Finset.empty_subset I
  intro x y e
  apply (hf n).1
  apply c.pit_injective l
  simpa only [H_trans f (pit p.sheet.cell l) p.knit.map h0] using e

lemma exact (p : Sew F X z) (c : Clear p.sheet.cell n)
    (x : ((X ∅ (Finset.empty_subset I)).slot F).H n) :
    (∃ y, p.knit.map.H n y = x) ↔
      ∀ i (k : ({i} : Finset ℕ) ⊆ I),
        (p.sheet.arrow (Finset.empty_subset _) (Finset.empty_subset _) k).map.H n x = 0 := by
  obtain ⟨f,hf,h0⟩ := p.aug
  let l := Finset.empty_subset I
  refine Iff.trans ?_ (c.pit_range (l := l) x)
  have key := H_trans f (pit p.sheet.cell l) p.knit.map h0 n
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,key y⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (hf n).2 y
    exact ⟨z,(key z).symm⟩

end Sew
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
