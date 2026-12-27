module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Readout

/-!
# Laws of edge readout

Via the square calculus for Tate-twisted edges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z W : Obj} {p q r u v : Pad}
variable {d e : Grid} {x : X ⟶ˢ Y} {y : Y ⟶ˢ Z}

lemma weight_pad (p q : Pad) : p.w + (q.pt-p.pt).2 = q.w := add_sub_cancel ..

lemma weight_comp (p q r : Pad) :
    p.w + ((q.pt-p.pt).2 + (r.pt-q.pt).2) = r.w := by
  rw [← add_assoc,weight_pad,weight_pad]

lemma detectS (h : Pure d x) (k : pull x = 0) (l : readout d.2 x = 0) : x = 0 := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr h
  rw [ghost_stamp] at k
  have i := reads (weight_pad p q) k
  rw [l] at i
  have z := Tr.right_eq i (Tr.zero ..) (addPad_bij ..)
  rw [detect k (by simpa [signed] using z),map_zero]

lemma partS (h : Pure d x) (k : pull x = 0) (j) :
    ((proj X (j + d.1 - 1)).twist d.2).push (readout d.2 x) =
      (proj Y j).pull (readout d.2 x) := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr h
  rw [ghost_stamp] at k
  have i := reads (weight_pad p q) k
  rw [← Tr.plain]
  exact Tr.square i i (rise_bij X _)
    (((Tr.plain ..).mpr (edge_part k (j+q.d))).sign p.d) (add_comm ..)
    (addPad_part q Y (add_sub_cancel_right ..))
    (addPad_part p X (by rw [Prod.fst_sub]; unfold Pad.d; omega))

def vert (h : Pure d x) : H Y ⇒ᶜ (H X).twist d.2 := ⟨_,equivariant h⟩

lemma leftS (h : Pure d x) (k : Pure e y) (l : pull x = 0) :
    readout (d.2+e.2) (x ≫ˢ y) =
      (vert k).pull (Cord.Ext.slide e.2 _ rfl (readout d.2 x)) := by
  obtain ⟨p,q,r,f,g,rfl,rfl,rfl,rfl⟩ := repr₂ h k
  rw [ghost_stamp] at l
  have t : see (f ≫ g) = 0 := by rw [see_comp,l,CM.zero_comp]
  have b : (CM.id _).push (edge (f ≫ g)) = (see g).pull (edge f) := by
    rw [CM.id_push,edge_left l]
  rw [stamp_seq,← Tr.slide]
  exact Tr.square (reads (weight_comp p q r) t) (reads (weight_pad p q) l) (rise_bij X _)
    (((Tr.plain ..).mpr b).sign p.d)
    (by rw [zero_add,weight_pad]) (pull_stamp g) (fun _ => rfl)

lemma rightS (h : Pure d x) (k : Pure e y) (l : pull y = 0) :
    readout (d.2+e.2) (x ≫ˢ y) =
      tw d.1 (((vert h).rise e.2 _ rfl).push (readout e.2 y)) := by
  obtain ⟨p,q,r,f,g,rfl,rfl,rfl,rfl⟩ := repr₂ h k
  rw [ghost_stamp] at l
  have t : see (f ≫ g) = 0 := by rw [see_comp,l,CM.comp_zero]
  have b : (see f).push (signed g) = (CM.id _).pull (tw (q.d-p.d) (signed (f ≫ g))) := by
    rw [signed,signed,map_tw,CM.id_pull,tw_sub_apply,tw_tw,edge_right f l]
  rw [stamp_seq,← tw_eq_comm,eq_comm,← CM.id_pull (tw _ _),← Tr.plain]
  exact Tr.square (reads (weight_pad q r) l) (Tr.sign (reads (weight_comp p q r) t) _)
    (rise_bij X _) ((Tr.plain ..).mpr b) (add_comm ..) (fun _ => rfl) (pull_stamp f)

lemma read_eff {f : X ⟶ Y} (h : see f = 0) :
    (CM.cool _).push (readout 0 (eff f)) = edge f := by
  rw [eff_eq f 0, ← CM.id_pull (edge f), ← Tr.plain]
  have i := reads (add_zero _) (((line 0).ghost_left_iff f).mpr h)
  exact Tr.via i ((line 0).edge_insert h) ((line 0).insert_bij X)
    (add_zero _) (fun _ => rfl) (fun _ => rfl)

lemma read_cone (a : X ⟶ᵈ Y) (h : a.BQ = 0) :
    (CM.cool _).push (readout 0 (carry a)) = (a.coneSeq h).cls := by
  have k := (Raw.b_zero_iff a).mpr h
  rw [carry_eff,read_eff (by rw [see_put,k])]
  exact (Eff.edge_raw k).trans (Raw.edge_eq k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
