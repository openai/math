module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Night
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Shade

/-!
# The main grids on each row
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {D : Deck} {toll : ℝ} {A B C : Pack D} {I J : Finset ℕ} {t : Times}

lemma Pack.sheet_eq (G : Grid A I) : A.sheet I G =
    nullZone I ⊔ ⨆ p : (PLift (A.r ∈ I)) × G, (fan p.1.down p.2.val.wind).area := by
  refine le_antisymm ?_ (sup_le A.oil.null_canvas (iSup_le fun p => sheet_dot p.2.property))
  exact A.oil.canvas_le le_sup_left (fun hr q hq =>
    (le_iSup (fun p : PLift (A.r ∈ I) × G =>
      (fan p.1.down p.2.val.wind).area) (⟨hr⟩,⟨q,hq⟩)).trans le_sup_right)

lemma Here.sheet {G : Grid A I} (h : Here I t (A.sheet I G)) (fin : G.Finite) :
    ∃ q ∈ G, q.Hit t := by
  rw [Pack.sheet_eq] at h
  have := fin.to_subtype
  obtain ⟨p,hp⟩ := (h.sup.resolve_left Here.not_null).iSup
  exact ⟨_,p.2.property,hp.hit⟩

inductive Tag (D : Deck)
  | all
  | wall
  | cut (B : Pack D)

def Tag.shade : Bool → Tag D
  | false => .all
  | true => .wall

namespace Seat

variable {a b : Seat D toll} {q : Query A I} {T : Tag D}

def grid (a : Seat D toll) (A : Pack D) (I) : Tag D → Grid A I
  | .all => {q | a.d.X q}
  | .wall => {q | a.d.Y q}
  | .cut B => {q | a.d.Slice B q}

lemma grid_x (h : q ∈ a.grid A I T) : a.d.X q := by
  cases T
  · exact h
  · exact Dial.Y.x h
  · exact h.1

lemma grid_shade (o : Bool) :
    q ∈ a.grid A I (.shade o) ↔ a.d.Wanted o q := by cases o <;> exact Iff.rfl

lemma grid_finite : (a.grid A I T).Finite :=
  (a.d.finite_x A I).subset (fun _ => grid_x)

lemma grid_low : IsLowerSet (a.grid A I T) := by
  intro q p le h
  cases T
  · exact Dial.X.lower h le
  · exact Dial.Y.lower h le
  · exact Dial.Slice.lower h le

lemma grid_mono (le : a ≤ b) : a.grid A I T ⊆ b.grid A I T := by
  intro q h
  cases T
  · exact more_x le h
  · exact more_y le h
  · exact more_slice le h

lemma grid_proj (ij : I ⊆ J) (ai : A.U ⊆ I) :
    ∀ q ∈ a.grid A J T, q.project I ∈ a.grid A I T := by
  intro q h
  cases T
  · exact Dial.X.project h ai ij
  · exact Dial.Y.project h ai ij
  · exact Dial.Slice.project h ai ij

abbrev bed (a : Seat D toll) (A : Pack D) (I) (T : Tag D) :=
  A.sheet I (a.grid A I T)

lemma bed_all : a.bed A I T ≤ a.bed A I .all :=
  Pack.sheet_mono (fun _ => grid_x)

lemma bed_wall : a.bed A I (.cut B) ≤ a.bed A I .wall :=
  Pack.sheet_mono (fun _ h => ⟨B,h⟩)

lemma bed_mono (le : a ≤ b) : a.bed A I T ≤ b.bed A I T :=
  Pack.sheet_mono (grid_mono le)

lemma bed_proj (ij : I ⊆ J) (ai : A.U ⊆ I) :
    a.bed A J T ≤ a.bed A I T :=
  Pack.sheet_proj ij (ai A.root) (grid_proj ij ai)

lemma bed_cover (a : Seat D toll) (A : Pack D) (I) :
    a.bed A I .wall ≤ ⨆ B, a.bed A I (.cut B) :=
  A.oil.canvas_le (le_iSup_of_le A A.oil.null_canvas) (by
    intro hr q h
    obtain ⟨B,hB⟩ := h
    exact le_iSup_of_le B (Pack.sheet_dot hB))

lemma Flood.bed (f : a.Flood b) :
    a.bed A I .all ⊓ b.bed A I T ≤ a.bed A I T := by
  rw [Pack.sheet_inter grid_low grid_low]
  refine Pack.sheet_mono (fun q h => ?_)
  cases T
  · exact h.1
  · exact f.y h.2 h.1
  · exact ⟨h.1,h.2.2.1,fun t ht => by rw [f.2]; exact h.2.2.2 t ht⟩

lemma Tie.bed (f : a.Tie b) :
    b.bed A I .all ≤ a.bed A I .all :=
  Pack.sheet_mono fun _ => (f.same _).mp

end Seat

variable {T : Tag D} {a : Seat D toll}

lemma Here.possible (h : Here I t (a.bed A I T)) : A.Possible I t := by
  obtain ⟨_,hq,hit⟩ := h.sheet Seat.grid_finite
  exact (Seat.grid_x hq).possible hit

lemma Here.trigger (h : Here I t (a.bed A I (.cut B))) :
    B < A ∧ B.Score I t a.d.trig := by
  obtain ⟨_,hq,hit⟩ := h.sheet Seat.grid_finite
  exact ⟨hq.2.1, Dial.Slice.score hq hit⟩

namespace Run

variable {E : Point} {X : Sys E.R Area} (c : Run X D) {a b : Seat D c.toll}
  {x : ambient X I}

abbrev still (a : Seat D c.toll) (A : Pack D) (I) (T : Tag D) :=
  c.night A I a.z (a.grid A I T)

lemma still_all : c.still a A I .all ≤ c.still a A I T :=
  c.earlier (fun _ => Seat.grid_x) le_rfl

lemma still_wall : c.still a A I .wall ≤ c.still a A I (.cut B) :=
  c.earlier (fun _ h => ⟨_,h⟩) le_rfl

lemma still_anti (le : a ≤ b) : c.still b A I T ≤ c.still a A I T :=
  c.earlier (Seat.grid_mono le) le.z

lemma still_cover (h : ∀ B, x ∈ c.still a A I (.cut B)) :
    x ∈ c.still a A I .wall := by
  rintro q ⟨B,hB⟩
  exact h B q hB

lemma still_proj (ij : I ⊆ J) (ai : A.U ⊆ I) (h : x ∈ c.still a A I T) :
    rp X ij x ∈ c.still a A J T :=
  c.night_proj ij (ai A.root) (Seat.grid_proj ij ai) h

lemma still_out (o : ¬ A.U ⊆ I) : x ∈ c.still a A I T :=
  fun _ h => (o (Seat.grid_x h).pack).elim

lemma still_top (e : a.z = ⊤) :
    c.still a A I T = zeroOn X I (a.bed A I T) := by rw [still,e,c.night_top]

lemma loose (fi : I ⊆ D.base) : Loose X I (a.bed A I T) :=
  c.loose_sheet fi Seat.grid_finite Seat.grid_low

lemma meter (fi : I ⊆ D.base) (q) (h : q ∈ a.grid A I T) :
    c.Meter a.z q :=
  ⟨fi,fun f => (Seat.grid_x h).neutral (a.base f),a.deep⟩

lemma lift_wall (fi : I ⊆ D.base)
    (h : x ∈ c.still a A I .wall) :
    ∃ y ∈ zeroOn X I (a.bed A I .wall), x - y ∈ c.still a A I .all :=
  c.lift_night Seat.grid_finite Seat.grid_low (c.meter fi)
    Seat.grid_low (fun _ => Seat.grid_x) h

include c in
lemma hush_sheet {G : Grid A I} (fin : G.Finite)
    (h : ∀ hr : A.r ∈ I, ∀ q ∈ G, q.Hit t →
      x ∈ hush X I t (fan hr q.wind).area) :
    x ∈ hush X I t (A.sheet I G) := by
  have := fin.to_subtype
  rw [Pack.sheet_eq,c.hush_sup,c.hush_iSup]
  exact ⟨local_hush c.vanish_null,fun p => c.hush_here
    (fun k => h _ _ p.2.property k.hit)⟩

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
