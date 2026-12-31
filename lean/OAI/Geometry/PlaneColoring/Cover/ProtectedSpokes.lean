module

public import OAI.Geometry.PlaneColoring.Cover.Token.PostRule

/-!
# Wheel spokes

We identify all post-edges out of a wheel center, prove the spoke part
of the post rule, and finish the protection proof at wheel vertices.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}

variable {i j : ℤ}

/-- Neighboring indices. -/
def Token.Nbr (i j : ℤ) : Prop := j = i - 1 ∨ j = i + 1

namespace Token.Nbr

theorem symm (h : Nbr i j) : Nbr j i := by unfold Nbr at *; omega
theorem prev : Nbr i (i-1) := .inl rfl
theorem next : Nbr i (i+1) := .inr rfl

end Token.Nbr

namespace Wheel

variable (W)

def jump (i : ℤ) : H.Token := H.tok (W.vert i).x (W.label i)
def arc (i : ℤ) : H.Token := side (W.vert i)

theorem sg_adj (h : Nbr i j) : (W.vert i).Adj (W.vert j) := by
  rcases h with rfl|rfl
  · simpa only [sub_add_cancel] using (W.adj (i - 1)).symm
  · exact W.adj i

theorem sg_N (i) : W.label i ∈ H.narrow (W.vert i).x := pair_right (W.narrow i)

theorem sg_W (h : Nbr i j) : W.label j ∈ H.wide (W.vert i).x := by
  rcases h with rfl|rfl
  · exact pair_left (W.wide i)
  · exact pair_right (W.wide i)

theorem sg_W_cases (ha : a ∈ H.wide (W.vert i).x) : ∃ j, Nbr i j ∧ a = W.label j := by
  rcases (pair_mem (W.wide i)).mp ha with rfl|rfl
  · exact ⟨_, .prev, rfl⟩
  · exact ⟨_, .next, rfl⟩

theorem jump_congr (h : i ≡ j [ZMOD W.n]) : W.jump i = W.jump j := by
  unfold jump
  rw [W.vert_eq.mpr h, W.label_eq.mpr (h.of_dvd (Int.natCast_dvd_natCast.mpr W.period_dvd))]

theorem arc_congr (h : i ≡ j [ZMOD W.n]) : W.arc i = W.arc j := by
  rw [arc, arc, W.vert_eq.mpr h]

theorem sg_ground [H.Shapes] (i) : (W.vert i).x ∈ H.ground :=
  vertex_ground (Shape.kept_wheel W) (W.vert_mem i)

variable [H.Knots]

theorem sg_CN (i) : W.center ≠ W.label i :=
  Palette.ne_of_eq_pair (W.vert i).crown.narrow_card (W.narrow i)

theorem sg_ne (h : Nbr i j) : W.label i ≠ W.label j :=
  mix_ne (W.vert i).crown (W.sg_N i) (W.sg_W h)

theorem jump_at (i) : (W.jump i).At (W.vert i).x (W.label i) :=
  H.at_tok ((W.vert i).crown.narrow_subset (W.sg_N i))

theorem jump_color (i) : (W.jump i).color = W.label i := (W.jump_at i).col

variable [H.Shapes]

theorem spoke_jump (i) : Jump (W.vert i).x W.center (W.label i) W.boss (W.jump i) :=
  ⟨W.boss_vertex (W.vert_mem i), W.jump_at i, (W.vert i).crown, W.narrow i⟩

theorem spoke_arc (i) : Arc (W.vert i) W.center (W.label i) W.boss (W.arc i) :=
  side_arc' (.wheel W) (W.vert_side i) (W.narrow i)

theorem arc_at (h : Nbr i j) : (W.arc j).At (W.vert i).x (W.label j) :=
  (W.spoke_arc j).right (W.sg_adj h.symm).mem

theorem arc_color (i) : (W.arc i).color = W.label i :=
  (W.arc_at Nbr.prev.symm).col

theorem jump_occ (i) : (W.jump i).Occ (W.vert i).x :=
  (W.jump_at i).occ (exterior_single (Shape.kept_wheel W) (W.vert_mem i)
    (Shapes.wheel_single W (W.vert_mem i)) (W.jump_at i).mem (W.sg_CN i).symm)

theorem arc_occ (h : Nbr i j) : (W.arc j).Occ (W.vert i).x :=
  occ_side (Shape.kept_wheel W) (W.vert_side j) (W.sg_adj h.symm).mem

theorem jump_special (i) : Special W.boss (W.jump i) :=
  (W.spoke_jump i).gate.special (W.vert i).crown (W.sg_ground i)
    (center_boss W).posted (W.jump_occ i).posted

theorem arc_special (i) : Special W.boss (W.arc i) :=
  ((W.spoke_arc i).gate (W.adj i).mem).special (W.vert _).crown (W.sg_ground _)
    (center_boss W).posted (W.arc_occ Nbr.next.symm).posted

theorem wing (h : Nbr i j) :
    Gate (W.vert i).x (W.label i) (W.label j) (W.jump i) (W.arc j) :=
  (W.jump_at i).gate (W.arc_at h) (W.vert i).crown (W.sg_N i) (W.sg_ne h)

theorem wing_special (h : Nbr i j) : Special (W.jump i) (W.arc j) :=
  (W.wing h).special (W.vert i).crown (W.sg_ground i)
    (W.jump_occ i).posted (W.arc_occ h).posted

theorem edge_boss :
    Step W.boss t ↔ (∃ i, W.jump i = t) ∨ (∃ i, W.arc i = t) := by
  constructor
  · intro h
    have hc := center_boss W
    cases h with
    | exterior ho => exact (ho.not_center hc).elim
    | special h =>
      cases h with
      | aa e =>
        obtain ⟨_,ho⟩ := e.occ
        exact (ho.not_center hc).elim
      | virtual h =>
        obtain ⟨P,_,hp,_,he,_⟩ := h
        exact ((P.E_occ hp false).not_center (he ▸ hc)).elim
      | corner g hcr hg =>
        obtain ⟨k,hk,rfl⟩ := Shapes.crown_vertex W.toCell hcr
          (ground_front (S := .wheel W) hg (W.boss_sub g.left.loc))
        rw [W.verts_eq] at hk
        obtain ⟨i,rfl⟩ := hk
        rw [W.boss_color] at g
        rcases hcr.mem_iff_pairs.mp g.right.mem with hn|hw
        · have e := ((pair_mem (W.narrow i)).mp hn).resolve_left g.ne.symm
          exact .inl ⟨i, (W.jump_at i).unique (e ▸ g.right)⟩
        · obtain ⟨j,hj,e⟩ := W.sg_W_cases hw
          exact .inr ⟨j, (W.arc_at hj).unique (e ▸ g.right)⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (W.jump_special i).step
    · exact (W.arc_special i).step

/-! ## Opposite spokes -/

theorem jump_arc_color (i) : (W.jump i).color = (W.arc i).color :=
  (W.jump_color i).trans (W.arc_color i).symm

theorem opposite (i) : (W.jump i).nu (W.arc i) = false :=
  Bool.eq_false_iff.mpr fun hn =>
    (W.spoke_arc i).clash (W.boss_vertex (W.vert_mem i)) (W.jump_at i)
      ((nu_diag _).trans hn.symm)

theorem mod_of_far (hc : (W.jump i).color = (W.arc j).color)
    (hn : (W.jump i).nu (W.arc j) = false) : i ≡ j [ZMOD W.n] := by
  rw [W.jump_color, W.arc_color] at hc
  refine W.vert_eq.mp (W.inj_verts (W.vert_mem i) (W.vert_mem j) ?_)
  symm
  refine (W.spoke_arc j).center_of_clash (W.boss_vertex (W.vert_mem i)) (hc ▸ W.jump_at i) ?_
  rw [nu_diag, nu_symm, hn]
  decide

theorem jump_near (hc : (W.jump i).color = (W.jump j).color) :
    (W.jump i).nu (W.jump j) = true := by
  rw [W.jump_color, W.jump_color] at hc
  exact ((W.spoke_jump i).compare (hc.symm ▸ W.spoke_jump j)).symm.trans (nu_diag _)

theorem arc_near (hc : (W.arc i).color = (W.arc j).color) :
    (W.arc i).nu (W.arc j) = true := by
  rw [W.arc_color, W.arc_color] at hc
  exact ((W.spoke_arc i).compare (hc.symm ▸ W.spoke_arc j)).symm.trans (nu_diag _)

theorem jump_eq : W.jump i = W.jump j ↔ i ≡ j [ZMOD W.n] :=
  ⟨fun e => W.mod_of_far (e.symm ▸ W.jump_arc_color j) (e.symm ▸ W.opposite j),
    W.jump_congr⟩

theorem arc_eq : W.arc i = W.arc j ↔ i ≡ j [ZMOD W.n] :=
  ⟨fun e => W.mod_of_far (e ▸ W.jump_arc_color i) (e ▸ W.opposite i),
    W.arc_congr⟩

theorem jump_ne_arc (i j) : W.jump i ≠ W.arc j := by
  intro e
  have hc : (W.jump j).color = (W.jump i).color := e.symm ▸ W.jump_arc_color j
  have h := W.jump_near hc
  rw [e, W.opposite] at h
  contradiction

end Wheel

namespace Token

variable [H.Knots] [H.Shapes]

theorem Center.spoke (h : s.Center) (e : Step s t) :
    Special s t ∧ s.color ≠ t.color ∧ ¬t.Center := by
  obtain ⟨W,rfl⟩ := h
  rw [W.boss_color]
  rcases W.edge_boss.mp e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [W.jump_color]
    exact ⟨W.jump_special i, W.sg_CN i, (W.jump_occ i).not_center⟩
  · rw [W.arc_color]
    exact ⟨W.arc_special i, W.sg_CN i, (W.arc_occ Nbr.prev.symm).not_center⟩

theorem Center.rule [H.Good] [H.HasParity] (h : s.Center)
    (e : Step s t) (f : Step u v) (ha : s.color = u.color) (hb : t.color = v.color)
    (hc : s.nu u ≠ t.nu v) : u = s := by
  obtain ⟨hs,hne,ht⟩ := h.spoke e
  rcases hs.share f hne ha hb hc with h'|h'
  · exact h'.2.symm
  · exact (ht h'.1).elim

theorem Center.opposite (h : s.Center) (e : Step s t) :
    ∃! v, Step s v ∧ v.color = t.color ∧ t.nu v = false := by
  obtain ⟨W,rfl⟩ := h
  rcases W.edge_boss.mp e with ⟨i,rfl⟩|⟨i,rfl⟩
  · refine ⟨_, ⟨(W.arc_special i).step, (W.jump_arc_color i).symm, W.opposite i⟩, ?_⟩
    rintro v ⟨hv,hc,hn⟩
    rcases W.edge_boss.mp hv with ⟨_,rfl⟩|⟨_,rfl⟩
    · rw [W.jump_near hc.symm] at hn; contradiction
    · exact (W.arc_congr (W.mod_of_far hc.symm hn)).symm
  · refine ⟨_, ⟨(W.jump_special i).step, W.jump_arc_color i, (nu_symm ..).trans (W.opposite i)⟩, ?_⟩
    rintro v ⟨hv,hc,hn⟩
    rcases W.edge_boss.mp hv with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact W.jump_congr (W.mod_of_far hc ((nu_symm ..).trans hn))
    · rw [W.arc_near hc.symm] at hn; contradiction

end Token

/-! ## Protection -/

variable [H.Knots] [H.Shapes] [H.Good] [H.HasParity]

namespace Wheel

variable (W)

private theorem avoid (h : P.Detect s) (hs : s.Posted)
    (g : Gate (W.vert i).x a b s t) (hm : b ∈ P.mates) : False := by
  obtain ⟨Q,_,hq,_⟩ := h.post_gate hs hm g
  exact Shape.wheel_ne_pod (unique_single (.wheel W) (W.vert_mem i)
    (Shapes.wheel_single W (W.vert_mem i)) _ (Q.partner.side_front Q.partner.base_mem hq))

private theorem protected_narrow (hs : s.Posted) (ha : s.At (W.vert i).x a)
    (hn : a ∈ H.narrow (W.vert i).x) : s.Protected := by
  intro _ h
  obtain ⟨_,hm,_,g⟩ := h.has_gate ha (W.vert i).crown hn
  exact W.avoid h hs g hm

theorem boss_protected : W.boss.Protected :=
  W.protected_narrow (center_boss W).posted (W.spoke_jump 0).left (pair_left (W.narrow 0))

theorem jump_protected (i) : (W.jump i).Protected :=
  W.protected_narrow (W.jump_occ i).posted (W.jump_at i) (W.sg_N i)

/-- The arc token also has pre-edges to all three colors of the corresponding
vertex other than its own color, at the two neighbors. -/
theorem arc_protected (i) : (W.arc i).Protected := by
  intro P h
  have hs := (W.arc_special i).symm.posted
  have hc := (W.vert i).crown
  have hc' : 3 ≤ ((H.M (W.vert i).x).erase (W.label i)).card := by
    rw [Finset.card_erase_of_mem (W.jump_at i).mem, hc.card_four]
  obtain ⟨b,hb,hm⟩ := P.hits_mates hc'
    (by rw [← h.color, W.arc_color]; exact Finset.notMem_erase _ _)
  obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
  rcases hc.mem_iff_pairs.mp hb with hn|hw
  · obtain rfl := ((pair_mem (W.narrow i)).mp hn).resolve_right hne
    exact W.avoid h hs ((W.spoke_arc i).gate (W.adj i).mem).symm hm
  · obtain ⟨j,hj,rfl⟩ := W.sg_W_cases hw
    exact W.avoid h hs (W.wing hj.symm).symm hm

end Wheel

theorem Token.Center.edge_protected (h : s.Center) (e : Step s t) : t.Protected := by
  obtain ⟨W,rfl⟩ := h
  rcases W.edge_boss.mp e with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact W.jump_protected i
  · exact W.arc_protected i

end OAI.Geometry.PlaneColoring.Cover
