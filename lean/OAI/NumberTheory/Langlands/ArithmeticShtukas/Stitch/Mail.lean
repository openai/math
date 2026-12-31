module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pitch
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Delivery at the final destination
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open CategoryTheory UpperHalfPlane Filter Topology
open ArithmeticGeometry.Langlands.Slot LatticeModifications Replay Sweep

section
variable {X Y : RatSlot} {p : Port X} {q : Port Y}
  {B : Grid} {n : ℕ} {k : ℤ} {e h : ℝ} {u : X.Act} {v : Y.Act}
  {F : X.Act ⥤ Y.Act}

private lemma tail_eq {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {F : C ⥤ D} (d : P.Display Q F) (a : ℝ)
    {u : C} {v : D} (s : F.obj u ≅ v) :
    Q.mass (Q.lower a v) = P.mass (P.lower a u) :=
  (Q.mass_iso ((Q.lower_iso a s.symm).some ≪≫ (d.lower a _).some)).trans (d.mass _)

/-- Compare all tracking requirements but the port itself. -/
lemma tracking
    (d : ∀ i, (X.P (B.gap i)).Display (Y.P (B.gap i)) F)
    (s : F.obj u ≅ v) :
    (q.covers n e h v → OnTrack B p n k e h u → OnTrack B q n k e h v) ∧
    (p.covers n e h u → OnTrack B q n k e h v → OnTrack B p n k e h u) := by
  have b : (X.P I).Display (Y.P I) F := d 0
  have m := ((Y.P I).mass_iso s.symm).trans (b.mass _)
  have c := tail_eq b (cutoff k) s
  have g := tail_eq (d n) (cutoff k) s
  constructor

  · exact fun a x => ⟨x.e_nonneg,x.h_nonneg,a,m.trans_le x.mass_le,c.trans_le x.tail,
      g.trans_le x.gap_tail⟩
  · exact fun a x => ⟨x.e_nonneg,x.h_nonneg,a,m.symm.trans_le x.mass_le,c.symm.trans_le x.tail,
      g.symm.trans_le x.gap_tail⟩
end

def Fare.finish (X : RatSlot) : Fare X where
  port := ⟨fun _ _ _ _ => True, by simp, by simp⟩
  carry := fun _ => True

lemma Regular.finish {B : Grid} {X Y Z : RatSlot} {n}
    {fx : Fare X} {fy : Fare Y} {E : Edge B X Y n} {c ε}
    (h : Regular fx fy E c ε)
    (α : Y.Act ⥤ Z.Act) (ex : TriCat.Exact α)
    (d : ∀ i, (Y.P (B.gap i)).Display (Z.P (B.gap i)) α) :
    Regular fx (Fare.finish Z) (post α E) c ε where
  exactS := fun _ _ _ _ _ t => ex (h.exactS t)
  exactL := fun _ _ _ _ _ t => ex (h.exactL t)
  carry _ := trivial
  glove := {
    phase := fun j hj => by
      simpa only [post, add_zero] using (h.glove.phase j hj).trans (d j).sends
    mass := fun j hj V => ((d j).mass _).trans_le (h.glove.mass j hj V)
    carry := fun _ _ => trivial }
  seed j hj := by simpa only [post, add_zero] using (h.seed j hj).trans (d j).sends
  cost := by
    obtain ⟨D,p,a,m⟩ := h.cost
    refine ⟨D,p,?_,fun V => ((d 0).mass _).trans_le (m V)⟩
    intro k e h A t M q hit v b tri

    have t' : Z.Act.tri (α.map (E.L.map q ≫ E.β.app A)) b := by rw [α.map_comp]; exact tri
    obtain ⟨u,f,s⟩ := Y.Act.cone (E.L.map q ≫ E.β.app A)
    obtain ⟨i,_⟩ := (ex s).cone_iso t'
    exact (tracking d i).1 trivial (a t q hit s)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
