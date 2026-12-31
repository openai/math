module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Green
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Whole

/-! # Cubes over fans with fixed root -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open DC Function
open scoped Cell

variable {R : Type} [Ring R]

structure Canopy (h : ℝ) (I : Finset ℕ) where
  root : ℕ
  fan (s : Finset ℕ) : s ⊆ I → ShortFan h
  rooted (s a) : (fan s a).1.root = root
  anti {s t} (a : s ⊆ I) (b : t ⊆ I) : s ⊆ t → fan t b ≤ fan s a

namespace Canopy

variable {h : ℝ} {I : Finset ℕ} (C : Canopy h I)

abbrev ins (D : Fan) (hd : D.Short h) (I) : Canopy h I where
  root := D.root
  fan := (D.insShort I hd).area
  rooted _ _ := rfl
  anti := (D.insShort I hd).anti

abbrev trim (D : Fan) (hd : D.Short h) (v) (hv : v ≤ D.win) : Canopy h D.leaves where
  root := D.root
  fan := (D.trimShort v hv D.leaves hd).area
  rooted _ _ := rfl
  anti := (D.trimShort v hv D.leaves hd).anti

abbrev strip : Strip (ShortFan h) ℕ where
  live s := s ⊆ I
  area := C.fan
  mid _ b _ e := e.trans b
  anti := C.anti

variable {X : Germ R h} (V : Vault X)

abbrev tail (t : ℝ) : Strip V.Key ℕ where
  live s := s ⊆ I
  area s a := ⟨C.fan s a, t⟩
  mid _ b _ e := e.trans b
  anti a b e := ⟨C.anti a b e, V.fixed _ ((C.rooted ..).trans (C.rooted ..).symm) _⟩

def tuck (t : ℝ) : V.slot.cell (C.tail V t) ⟶c X.cell C.strip :=
  V.pay.cell _

lemma finite_faces (I : Finset ℕ) : Finite {s : Finset ℕ // s ⊆ I} :=
  Finite.of_injective (β := ↥(I.powerset))
    (fun x => ⟨x, Finset.mem_powerset.mpr x.prop⟩)
    (fun _ _ e => Subtype.ext (Subtype.mk.inj e))

lemma tuck_app (t s) (a : s ⊆ I) (x) :
    ((C.tuck V t).app s a a).f x = x.val := by
  erw [tuck, Sys.Hom.cell, Cell.Hom.mkCompat_app]
  rfl

lemma tuck_inj (t) : Injective (C.tuck V t).total.f := by
  refine total_inj _ (fun _ => .rfl) ?_
  intro s a b x y
  rw [tuck_app,tuck_app]
  exact Subtype.ext

lemma tuck_surj (hx : ∀ D y, ∃ t, y ∈ V.tail D t)
    (x : (X.cell C.strip).total) : ∃ t y, (C.tuck V t).total.f y = x := by
  let f (s : {s : Finset ℕ // s ⊆ I}) :=
    (hx (C.fan _ s.prop) (x s.val ⟨s.prop⟩)).choose
  have := finite_faces I
  obtain ⟨t,ht⟩ := (Set.finite_range f).bddBelow
  have h (s) (a : s ⊆ I) : x s ⟨a⟩ ∈ V.tail (C.fan s a) t :=
    V.anti _ (ht (Set.mem_range_self (f := f) ⟨s,a⟩)) (hx _ _).choose_spec
  refine ⟨t,fun s a => ⟨x s ⟨a.down⟩,h _ _⟩,?_⟩
  funext s ⟨a⟩
  rw [Cell.Hom.total_live (C.tuck V t) _ _ a, tuck_app]

lemma van_of_tail (hx : ∀ D y, ∃ t, y ∈ V.tail D t) (n)
    (hv : ∀ t, (V.slot.cell (C.tail V t)).total.Van n) :
    (X.cell C.strip).total.Van n := by
  rw [DC.van_iff]
  intro x px dx
  obtain ⟨t,y,rfl⟩ := C.tuck_surj V hx x
  rw [Hom.p_f] at px
  rw [Hom.d_f, ← map_zero (C.tuck V t).total.f] at dx
  obtain ⟨z,rfl⟩ := (DC.van_iff _ _).mp (hv t) y (C.tuck_inj V t px) (C.tuck_inj V t dx)
  exact ⟨_,Hom.d_f (C.tuck V t).total z⟩

end Canopy
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
