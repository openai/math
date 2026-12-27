module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lengths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Needle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds

/-!
# The pivot cube at full price
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context}

namespace Meter

def toll (P : Pulse) (k : ℕ) (o : Wide.Pole (Place ℚ)) : ℝ :=
  Wide.deg o - k * Spoke.nu (fun _ => P.w)

section
variable {D : Sheet C} {M : FAb} {J : Finset ℝ}
variable (N : Needle D J M)

lemma slice_iso {b : Cabin C} (h : N.Holds b) (s) :
    ∃ i : (D.wide (N.a s) M).E N.o ≅ (N.slices b).obj s,
      i.hom ≫ h.send s = (D.wide (N.a s) M).intoTotal (N.high s) := by
  have := h.send_mono s
  refine ⟨Subobject.isoOfMkEqMk ((D.wide (N.a s) M).intoTotal (N.high s)) (h.send s) ?_, ?_⟩
  · rw [← imageSubobject_mono, ← imageSubobject_mono, h.send_image, Wide.cap_high _ (N.high s)]
  · simp

lemma read_guest
    (Y : Subsets J ⥤ PIP C)
    (e : ∀ s, Y.obj s ≅ (guests C).obj ((D.wide (N.a s) M).E N.o))
    (sq : ∀ ⦃s t⦄ (f : s ⟶ t),
      Y.map f ≫ (e t).hom ≫ (guests C).map ((D.wide (N.a t) M).intoTotal (N.high t)) =
        (e s).hom ≫ (guests C).map (((D.wide (N.a s) M).intoTotal (N.high s)) ≫
          (D.shift D (N.a s) (N.a t) M).mapTotal)) :
    FinLen (((cubeFr J).cochain Y).homology J.card) ∧
      flen (((cubeFr J).cochain Y).homology J.card) =
        D.charge M.obj * (N.bill / (D.width N.r * N.u^J.card)) := by
  obtain ⟨b,h⟩ := N.exists_holds
  choose i fi using slice_iso N h
  have : Nonempty (Y ≅ N.slices b ⋙ guests C) := by
    refine ⟨NatIso.ofComponents (fun s => e s ≪≫ (guests C).mapIso (i s)) ?_⟩
    intro s t f
    have := h.send_mono t
    change Y.map f ≫ (e t).hom ≫ (guests C).map (i t).hom =
      ((e s).hom ≫ (guests C).map (i s).hom) ≫ (guests C).map ((N.slices b).map f)
    rw [← cancel_mono ((guests C).map (h.send t))]
    simp only [Category.assoc, ← Functor.map_comp, fi, sq, ← h.sends]
    rw [← Category.assoc, fi]
  obtain ⟨z⟩ := this
  let c := cubeFr J
  let n : ℤ := J.card
  let u := c.cochainFunctor.mapIso z ≪≫ (c.cochainIso (guests C) (N.slices b)).symm
  let v := (homologyFunctor _ _ n).mapIso u ≪≫ mapHomologyIso _ _ _
  unfold FinLen flen
  erw [plen_iso v, guest_length]
  exact h.price
end

/-- Pricing an insertion cube of meromorphic slots, after lowering all seams. -/
theorem read (D : Sheet C) (M : FAb) (P : Pulse)
    (J : Finset ℝ) (r : ℝ) (dj : r ∉ J)
    (ε : ℝ) (pos : 0 < ε) (thick : 0 < P.width ε) (root : D.width r = ε^2)
    (leaf : ∀ i ∈ J, D.width i = P.width ε)
    (o : Wide.Pole (Place ℚ)) (hr : 0 < ε^2 + toll P J.card o)
    (a : Subsets J → Spokes) (grow : Monotone a) (good : ∀ s, Valid C (a s))
    (center : ∀ s, (a s).root = r) (face : ∀ s, (a s).face = insert r s.val)
    (pulse : ∀ s i g, (a s).wind i g = P.w)
    (hi : ∀ s, (D.wide (a s) M).High o)
    (Y : Subsets J ⥤ PIP C)
    (e : ∀ s, Y.obj s ≅ (guests C).obj ((D.wide (a s) M).E o))
    (sq : ∀ ⦃s t⦄ (f : s ⟶ t),
      Y.map f ≫ (e t).hom ≫ (guests C).map ((D.wide (a t) M).intoTotal (hi t)) =
        (e s).hom ≫ (guests C).map (((D.wide (a s) M).intoTotal (hi s)) ≫
          (D.shift D (a s) (a t) M).mapTotal)) :
    FinLen (((cubeFr J).cochain Y).homology J.card) ∧
      flen (((cubeFr J).cochain Y).homology J.card) =
        D.volume * Real.log (Nat.card M.obj) * P.bill J.card (toll P J.card o) ε := by
  let w : Spoke := fun _ => P.w
  have mass : w.mass = 1 := (Spoke.mass_const _).trans P.mass
  have delta : w.mass - P.width ε = P.h*ε := by rw [mass,Pulse.width]; ring
  have enters : P.width ε ≤ w.mass := by
    linarith [mul_pos P.h_pos pos]
  have net : ε^2 + toll P J.card o = D.width r + Wide.deg o - J.card * w.nu := by
    rw [root,toll,← add_sub_assoc]
  let N : Needle D J M := {
    a := a
    mono := grow
    valid := good
    r := r
    w := w
    star_root := center
    leaves s := by
      rw [face,center, Finset.erase_insert (fun h => dj (s.property h))]
    seam s i _ := funext (pulse s i)
    u := _
    width := leaf
    pos := thick
    thin := enters
    o := o
    high := hi
    solvent := by linarith
  }
  have h : P.bill J.card (toll P J.card o) ε =
      N.bill / (D.width N.r * N.u^J.card) := by
    rw [Needle.bill]
    dsimp only [N]
    rw [← net,root,delta]
    rfl
  rw [h]
  exact read_guest N Y e sq

end Meter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
