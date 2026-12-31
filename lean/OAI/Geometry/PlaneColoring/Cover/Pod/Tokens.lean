module

public import OAI.Geometry.PlaneColoring.Cover.ClosedPostTokens

/-!
# Pod tokens

For each pod:

* `boss`: center (erased)
* `R`, `E`: the tokens of the fill color at root and base respectively
* `bar i`: token of wide color `i` on its leg
* `mates`: the companion colors

At double roots `P.Twin Q` says `Q` is the other pod. Don't confuse twin
and partner.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}

namespace Pod

variable (P)

def R : H.Token := H.tok P.root.x P.fill
def E : H.Token := side P.base
def bar (i : Bool) : H.Token := side (P.leg i)
def mates : Palette := (H.M P.root.x).erase P.fill

structure Twin (Q : H.Pod) : Prop where
  root : P.root.x = Q.root.x
  ne : P ≠ Q

/-! ## Twins -/

theorem Twin.symm {P} (h : P.Twin Q) : Q.Twin P := ⟨h.root.symm,h.ne.symm⟩

section
variable [H.Shapes]

theorem twin_exists (hd : H.Double P.root.x) : ∃ Q, P.Twin Q := by
  obtain ⟨Q,⟨hr,hn⟩,-⟩ := Shapes.double_mate P hd
  exact ⟨Q, hr.symm, hn.symm⟩

namespace Twin
variable {P} (h : P.Twin Q)
include h

theorem double : H.Double P.root.x := (Shapes.same_root h.root h.ne).1
theorem center : P.center = Q.fill := (Shapes.same_root h.root h.ne).2.1
theorem fill : P.fill = Q.center := h.symm.center.symm
theorem kept (hp : P.Kept) : Q.Kept := (Shapes.same_root h.root h.ne).2.2.mp hp

theorem unique {Q'} (h' : P.Twin Q') : Q = Q' :=
  (Shapes.double_mate P h.double).unique ⟨h.symm.root,h.symm.ne⟩ ⟨h'.symm.root,h'.symm.ne⟩

end Twin

/-- All shapes through this root have it as root. -/
theorem sg_root_front (S : H.Shape) (h : P.root.x ∈ frontier S.K) :
    ∃ Q, S = .pod Q ∧ P.root.x = Q.root.x := by
  by_cases hd : H.Double P.root.x
  · obtain ⟨k,hk,he⟩ := Shapes.crown_vertex S.toCell P.root.crown h
    obtain ⟨Q,e,rfl⟩ := Shapes.double_root hk (he.symm ▸ hd)
    exact ⟨Q,e,he.symm⟩
  · exact ⟨P,(unique_single (.pod P) P.root_mem hd S h).symm,rfl⟩

theorem sg_knot_root (k : H.Knot) (he : k.x = P.root.x) :
    ∃ Q : H.Pod, k = Q.root ∧ P.root.x = Q.root.x := by
  obtain ⟨S,hk,-⟩ := Shapes.vertex k
  obtain ⟨Q,rfl,he'⟩ := P.sg_root_front S (he ▸ Shapes.vertex_front _ hk)
  exact ⟨Q, Q.inj_verts hk Q.root_mem (he.trans he'), he'⟩

end

/-! ## Companions -/

theorem sg_C : P.center ∈ H.narrow P.root.x := pair_left P.root_narrow
theorem sg_F : P.fill ∈ H.narrow P.root.x := pair_right P.root_narrow
theorem sg_W (i) : P.wide i ∈ H.wide P.root.x := by
  cases i
  · exact pair_left P.root_wide
  · exact pair_right P.root_wide

theorem sg_wide_cases (hb : b ∈ H.wide P.root.x) : ∃ i, b = P.wide i := by
  rcases (pair_mem P.root_wide).mp hb with rfl|rfl <;> exact ⟨_,rfl⟩

theorem fill_not_mates : P.fill ∉ P.mates := Finset.notMem_erase _ _

variable [H.Knots]

theorem sg_CF : P.center ≠ P.fill := Palette.ne_of_eq_pair P.root.crown.narrow_card P.root_narrow
theorem sg_FW (i) : P.fill ≠ P.wide i := mix_ne P.root.crown P.sg_F (P.sg_W i)
theorem sg_CW (i) : P.center ≠ P.wide i := mix_ne P.root.crown P.sg_C (P.sg_W i)

theorem mates_card : P.mates.card = 3 := by
  rw [mates, Finset.card_erase_of_mem (P.root.crown.narrow_subset P.sg_F), P.root.crown.card_four]

theorem center_mates : P.center ∈ P.mates :=
  Finset.mem_erase.mpr ⟨P.sg_CF, P.root.crown.narrow_subset P.sg_C⟩

theorem wide_mates (i) : P.wide i ∈ P.mates :=
  Finset.mem_erase.mpr ⟨(P.sg_FW i).symm, P.root.crown.wide_subset (P.sg_W i)⟩

theorem mates_cases (hb : b ∈ P.mates) : b = P.center ∨ ∃ i, b = P.wide i := by
  obtain ⟨hn,hb⟩ := Finset.mem_erase.mp hb
  rcases P.root.crown.mem_iff_pairs.mp hb with h | h
  · exact .inl (((pair_mem P.root_narrow).mp h).resolve_right hn)
  · exact .inr (P.sg_wide_cases h)

/-! ## Pre-edges -/

theorem R_at : P.R.At P.root.x P.fill := H.at_tok (P.root.crown.narrow_subset P.sg_F)
theorem R_firm : P.R.Firm := P.R_at.firm P.root.crown
theorem R_color : P.R.color = P.fill := P.R_at.col

theorem R_bar_live (i) : H.Live P.root.x {P.fill, P.wide i} :=
  mix_live P.root.crown P.sg_F (P.sg_W i)

variable [H.Shapes]

theorem Twin.boss {P : H.Pod} (h : P.Twin Q) : P.boss = Q.R :=
  (P.boss_vertex P.root_mem).unique (by rw [h.root, h.center]; exact Q.R_at)

theorem R_jump : Jump P.root.x P.fill P.center P.R P.boss :=
  ⟨P.R_at, P.boss_vertex P.root_mem, P.root.crown,
    P.root_narrow.trans (Finset.pair_comm ..)⟩

theorem E_arc : Arc P.base P.fill P.center P.E P.boss :=
  (side_arc' (.pod P) P.base_mem (P.base_narrow.trans (Finset.pair_comm ..))).symm

theorem bar_arc (i) : Arc (P.leg i) P.center (P.wide i) P.boss (P.bar i) :=
  side_arc' (.pod P) (P.leg_mem i) (P.leg_narrow i)

theorem E_at (i) : P.E.At (P.ear i).x P.fill := P.E_arc.left (P.base_adj i).mem
theorem E_firm : P.E.Firm := (P.E_at false).firm (P.ear false).crown
theorem E_color : P.E.color = P.fill := (P.E_at false).col

theorem bar_root (i) : (P.bar i).At P.root.x (P.wide i) :=
  (P.bar_arc i).right (P.leg_root i).mem

theorem bar_ear (i) : (P.bar i).At (P.ear i).x (P.wide i) :=
  (P.bar_arc i).right (P.leg_ear i).mem

theorem bar_color (i) : (P.bar i).color = P.wide i := (P.bar_root i).col

theorem R_bar (i) : Gate P.root.x P.fill (P.wide i) P.R (P.bar i) :=
  P.R_at.gate (P.bar_root i) P.root.crown P.sg_F (P.sg_FW i)

theorem E_jump (i) : Jump (P.ear i).x P.fill (P.wide i) P.E (P.bar i) :=
  ⟨P.E_at i, P.bar_ear i, (P.ear i).crown, P.ear_narrow i⟩

theorem R_occ (hp : P.Kept) (hd : ¬H.Double P.root.x) : P.R.Occ P.root.x :=
  P.R_at.occ (exterior_single hp P.root_mem hd P.R_at.mem P.sg_CF.symm)

theorem E_occ (hp : P.Kept) (i) : P.E.Occ (P.ear i).x :=
  occ_side hp P.base_mem (P.base_adj i).mem

theorem E_posted (hp : P.Kept) : P.E.Posted := (P.E_occ hp false).posted

theorem bar_root_occ (hp : P.Kept) (i) : (P.bar i).Occ P.root.x :=
  occ_side hp (P.leg_mem i) (P.leg_root i).mem

theorem bar_ear_occ (hp : P.Kept) (i) : (P.bar i).Occ (P.ear i).x :=
  occ_side hp (P.leg_mem i) (P.leg_ear i).mem

end Pod
end OAI.Geometry.PlaneColoring.Cover
