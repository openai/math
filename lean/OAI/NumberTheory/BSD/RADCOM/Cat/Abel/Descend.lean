module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Core

/-!
# Descent through a test

Given a compatible pair of legs we can construct an arrow realizing
the test. Also a solution set lemma used to find universal tests.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

private lemma realize_leg (A : Window j I) (dt : j.Dom T.X)
    (ha : Leg T I a) (i : D.Arr) (hi : i.im = j.cut T.hi) :
    ∃ r, (r :ₒ i.src ⟶ A.obj) ∧ ∀ x, r x = A.cls (j.arr a (i x)) := by
  have tgt : (j.arr a ⊚ i).tgt = A.i.tgt :=
    (j.arr_on ha.on).tgt.trans A.i_on.tgt.symm
  have le : (j.arr a ⊚ i).im ≤ A.i.im := by
    rw [A.i_im]
    exact map_le_iff.mpr (fun x _ => ha.mem dt A.dom (hi ▸ i.apply_mem_im x))
  obtain ⟨g, hg, e⟩ := (exists_comp_eq_iff A.valid.mono tgt).mpr le
  exact ⟨A.p ⊚ g, ⟨hg.src, A.valid.p.tgt⟩, fun x => by
    rw [← comp_apply (j.arr a), ← e, comp_apply, comp_apply, A.cls_i]⟩

variable [D.Reg]

lemma descend (A : Window j I) (B : Window j J) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) (cov : a.map T.hi = I.hi)
    (compat : nullCut T I a ≤ nullCut T J b) :
    ∃ f, Test A B f T a b := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have epi : r.Epi := by
    apply epi_iff.mpr
    intro x hx
    obtain ⟨z, hz, rfl⟩ := A.cover ha dt cov (hr.tgt ▸ hx)
    obtain ⟨y, hy, rfl⟩ := mem_im.mp (hi.symm ▸ hz)
    exact ⟨y, hr.src ▸ hy, er y⟩
  have src := hs.src.trans hr.src.symm
  have le : r.ker ≤ s.ker := by
    intro x hx
    rw [mem_ker, er] at hx
    have hh := (A.mem_null dt ha).mpr ⟨hi ▸ i.apply_mem_im x, hx.2⟩
    rw [mem_ker, src, es]
    exact ⟨hx.1, ((B.mem_null dt hb).mp (j.cut_mono compat hh)).2⟩
  obtain ⟨f, on, e⟩ := (exists_eq_comp_iff epi src).mpr le
  rw [hr.tgt, hs.tgt] at on
  refine ⟨f, on, dt, ha, hb, ?_⟩
  intro z hz
  rw [← hi] at hz
  obtain ⟨y, _, rfl⟩ := mem_im.mp hz
  rw [← er, ← comp_apply, e, es]

lemma solution (hf : f :ₒ A.obj ⟶ B.obj) (dt : j.Dom T.X)
    (ha : Leg T I a) (hb : Leg T J b) :
    ∃ V : D.Cut, ∀ z, z ∈ V ↔ z ∈ j.cut T.hi ∧
      f (A.cls (j.arr a z)) = B.cls (j.arr b z) := by
  have hi := im_incl (j.cut_le_full dt T.bound)
  generalize (j.ob T.X).incl (j.cut T.hi) = i at hi
  obtain ⟨r, hr, er⟩ := realize_leg A dt ha i hi
  obtain ⟨s, hs, es⟩ := realize_leg B dt hb i hi
  have e (x) : x ∈ (f ⊚ r - s).ker ↔ x ∈ i.src.full ∧
      f (A.cls (j.arr a (i x))) = B.cls (j.arr b (i x)) := by
    rw [mem_ker, src_sub, src_comp, hr.src, sub_apply ((hf.comp hr).par hs),
      comp_apply, er, es, sub_eq_zero]
  refine ⟨i.map (f ⊚ r - s).ker, fun z => ?_⟩
  rw [← hi, mem_im, mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [e] at hx
    exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, eq⟩
    exact ⟨x, (e x).mpr ⟨hx, eq⟩, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
