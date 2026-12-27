module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Locker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Spanway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardContact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trays

/-!
# Contact of canopy packets

Source cuts restricting to target cuts, in point windows. All
packet geometry in log-frequency units:
* thickness places the edge on simultaneous leg cuts;
* thinness and room place the leaf leg on the root leg plus edge;
* passage to a narrower star imposes the old edges there, hence
  only needs checking the old root leg (thinness if changing root).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace Rect

variable {τ : ℕ}
variable {I J : Slab} {s : Scene} {B : Plate} {y : ℝ}

private lemma slab_set (I : Slab) :
    Set.Ico I.bottom I.hi = Set.Ico I.lo I.hi := by
  rcases le_total I.lo I.hi with h|h
  · rw [I.bottom_eq h]
  · simp [Slab.bottom,min_eq_right h,Set.Ico_eq_empty_of_le h]

private lemma thick_contact (b : Thick τ s B) (hy : s.Leaf y) :
    Leg.Thick (s.uniform.spoke y).seam
      (B.slab y).bottom (B.slab y).hi (B.slab s.root).bottom (B.slab s.root).hi τ τ := by
  intro v hv z hz
  rw [slab_set] at hv hz
  have le := b.lt y hy _ (Set.Ico_subset_Icc_self hz)
    _ (Set.Ico_subset_Icc_self hv)
  rw [add_sub_cancel_left] at le
  rw [Spoke.seam_toProfile,(s.uniform_valid y).apply]
  change _ ≤ s.wind y () z.t
  nlinarith only [le, Real.exp_pos v]

private lemma thin_contact (t : Thin s I.lo) (hy : s.Leaf y)
    (r : Room (s.wind y ()) I J) :
    Leg.Thin (s.uniform.spoke y).seam.transpose I.bottom I.hi J.bottom J.hi := by
  intro u hu z hz
  rw [slab_set] at hu ⊢
  rw [Seam.toProfile_transpose, Profile.transpose_apply,
      Spoke.seam_toProfile, (s.uniform_valid y).apply, TimeType.R, ← Real.exp_neg] at hz ⊢
  refine ⟨(t y hy (-z.t)).le.trans (Real.exp_le_exp.mpr hu.1), ?_⟩
  have e : s.wind y () (-z.t) ≠ 0 := fun he => hz.ne' (by
    change _ * s.wind y () (-z.t) = 0
    rw [he,mul_zero])
  obtain ⟨l,h⟩ := r _ (subset_closure e)
  constructor
  · linarith only [l,hu.1]
  · linarith only [h,hu.2]

end Rect

namespace WX.Anchor

open Rect _root_.CategoryTheory CategoryTheory LegTwist

variable {τ υ ξ : ℕ}
variable {C : Context} {W : WX C} {i : W.α}
variable {D E : Backdrop C} {p q : Packet}
variable {ps qs : List (Cut W.T)} {x y : W.I}

variable {s t : Scene} {I J : Slab} {A B : Plate}

private lemma restr_sets (h : ∀ r ∈ ps, W.station.Restr [r] qs) :
    W.station.Restr ps qs := by
  induction ps with
  | nil => exact W.station.restr_nil
  | cons r ps ih =>
    change W.station.Restr ([r] ++ ps) _
    exact Station.restr_append.mpr
      ⟨h _ List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))⟩

private lemma restr_item {r} (m : r ∈ qs) : W.station.Restr [r] qs :=
  W.station.restr (by simpa)


private lemma legBand_anti (τ : ℕ) (b : W.b.Light) (x : W.I) : Antitone (legBand τ b x) :=
  fun _ _ e => (oneLeg x).monotone' (fun _ => nsmul_le_nsmul_right (Slab.leg_anti e) τ)

private lemma restr_act (h : W.Anchor i D τ (.cell A) ps x)
    (k : W.Anchor i E τ (.cell B) qs y) (act : A ≤ B) :
    W.station.Restr ps qs := by
  apply W.station.restr_of_le
  intro r m
  obtain ⟨z,n,rfl⟩ := h.mem_iff_teeth.mp m
  have a := h.mem_nodes.mp n
  exact ⟨_,k.tooth_mem (k.mem_nodes.mpr (act.1 a)),
    legBand_anti τ _ _ (act.2 _ a)⟩

private lemma pull_leg (k : W.Anchor i E τ (.step t J) qs y)
    (mx : W.k i x ∈ t.face)
    (e : W.k i x = t.root → I ≤ J)
    (n : W.k i x ≠ t.root → Thin t J.lo ∧ Rect.Room (t.wind (W.k i x) ()) J I) :
    W.station.Restr [legBand τ k.light x I] qs := by
  by_cases l : W.k i x = t.root
  · obtain rfl := (W.k i).injective (l.trans k.root.symm)
    apply W.station.restr_of_le
    intro r m; obtain rfl := List.mem_singleton.mp m
    exact ⟨_,k.leg_mem,legBand_anti τ _ _ (e l)⟩
  have := k.one
  obtain ⟨r,L⟩ := Covers.legLays (s := t) k.covers 1
  obtain rfl := k.root_eq (L.legging i τ J)
  have hy : t.Leaf (W.k i x) := ⟨mx,l⟩
  have m := (L.mem_leaves i x).mp ((Ribbon.mem_leaves _).mpr hy)
  let d : Cut W.S := ⟨L.seam x,L.seam_nonneg _⟩
  refine (W.restr_thin (r.ne_root m).symm (revCut d)
    (legPiece τ k.light J) (legPiece τ k.light I) ?_).trans ?_
  · intro j
    refine ⟨_,_,_,_,τ,J.bottom_hi,I.bottom_hi,
      rfl,rfl,?_⟩
    change Leg.Thin (L.seam x j).transpose _ _ _ _
    rw [k.one.elim j i,L.seam_apply m]
    exact Rect.thin_contact (n l).1 hy (n l).2
  · rw [edgeCut_rev]
    apply W.station.restr
    intro c cm
    rcases List.mem_cons.mp cm with rfl|cm
    · exact k.leg_mem
    · obtain rfl := List.mem_singleton.mp cm
      exact (L.pants_perm J k).subset (List.mem_cons_of_mem _ (L.cut_mem m))

private lemma restr_skim (h : W.Anchor i D τ (.cell B) ps x)
    (k : W.Anchor i E τ (.step s (B.slab s.root)) qs y) (b : Gen s B) :
    W.station.Restr ps qs := by
  apply restr_sets
  intro c m; obtain ⟨a,n,rfl⟩ := h.mem_iff_teeth.mp m
  have mx := b.face.ge (h.mem_nodes.mp n)
  exact k.pull_leg mx (by intro e; rw [e])
    (fun e => ⟨b.thin,b.generous _ ⟨mx,e⟩⟩)

private lemma restr_thick (h : W.Anchor i D τ (.step s (B.slab s.root)) ps x)
    (k : W.Anchor i E τ (.cell B) qs y) (b : Thick τ s B) :
    W.station.Restr ps qs := by
  have := h.one
  obtain ⟨r,L⟩ := Covers.legLays (s := s) h.covers 1
  obtain rfl := h.root_eq (L.legging i τ _)
  have root : W.k i r.root = s.root := h.root
  have root_mem : legBand τ k.light r.root (B.slab s.root) ∈ qs := by
    rw [← root]
    apply k.tooth_mem
    rw [k.mem_nodes,root]
    exact b.face.le s.root_mem
  apply restr_sets
  intro c m
  rcases List.mem_cons.mp ((L.pants_perm _ h).symm.subset m) with rfl|m
  · exact restr_item root_mem
  obtain ⟨a,n,rfl⟩ := L.mem_ps.mp m
  have hy : s.Leaf (W.k i a) :=
    (Ribbon.mem_leaves _).mp ((L.mem_leaves i a).mpr n)
  refine (W.restr_thick (r.ne_root n)
    ⟨L.seam a,L.seam_nonneg _⟩
    (legPiece τ k.light (B.slab (W.k i a))) (legPiece τ k.light (B.slab s.root)) ?_).trans ?_
  · intro j
    refine ⟨_,_,_,_,τ,τ,(B.slab (W.k i a)).bottom_hi,(B.slab s.root).bottom_hi,
      rfl,rfl,?_⟩
    change Leg.Thick (L.seam a j) _ _ _ _ _ _
    rw [h.one.elim j i,L.seam_apply n]
    exact Rect.thick_contact b hy
  · apply W.station.restr
    intro c cm
    rcases List.mem_cons.mp cm with rfl|cm
    · exact k.tooth_mem (k.mem_nodes.mpr (b.face.le hy.1))
    obtain rfl := List.mem_singleton.mp cm
    exact root_mem

private lemma restr_pass (h : W.Anchor i D τ (.step s I) ps x)
    (k : W.Anchor i E τ (.step t J) qs y) (pass : Pass s t I J) :
    W.station.Restr ps qs := by
  have := h.one
  obtain ⟨r,L⟩ := Covers.legLays (s := s) h.covers 1
  obtain ⟨r',L'⟩ := Covers.legLays (s := t) k.covers 1
  refine (W.station.restr (L.pants_perm I h).symm.subset).trans ?_
  change W.station.Restr ([_] ++ _) _
  refine Station.restr_append.mpr ⟨?_,?_⟩
  · have root : W.k i r.root = s.root := L.root i
    apply k.pull_leg
    · rw [root]; exact pass.le.1 s.root_mem
    · rw [root]; exact pass.narrow
    · rw [root]; exact fun n => (pass.move n).2
  · have step : W.station.Restr L.box.ps L'.box.ps :=
      L.spokes_restr_probe L' (fun _ => (P3.Stars.Aster.uniform_le ..).mpr pass.le)
    exact step.trans (W.station.restr fun _ m =>
      (L'.pants_perm J k).subset (List.mem_cons_of_mem _ m))

theorem canopy_contact (h : W.Anchor i D τ p ps x) (k : W.Anchor i E τ q qs y) (e : Contact τ p q) :
    W.station.Restr ps qs := by
  induction e generalizing D E ps qs x y with
  | act a => exact restr_act h k a
  | turn b => exact restr_pass h k b
  | skim b => exact restr_skim h k b
  | showCell b => exact restr_thick h k b
  | @trans p u q _ b left right =>
    have c : W.Covers (E.foot u.face) i :=
      ⟨k.one,(E.foot_mono b.face).trans k.covers.subset⟩
    obtain ⟨_,_,t⟩ := Covers.anchor (p := u) c τ
    exact (left h t).trans (right t k)

private lemma packet_lower (p : Packet) (le : υ ≤ τ) :
    ∀ a ∈ p.cuts τ, ∃ b ∈ p.cuts υ, b ≤ a := by
  intro a m
  have nn (c : Cut (TT ℝ)) : 0 ≤ c := c.prop
  cases p with
  | step s I =>
    rcases Multiset.mem_cons.mp m with rfl|n
    · exact ⟨_,(Packet.step s I).cut_mem _, nsmul_le_nsmul_left (nn _) le⟩
    exact ⟨_, Multiset.mem_cons.mpr (.inr n), le_rfl⟩
  | cell A =>
    obtain ⟨j,n,rfl⟩ := Multiset.mem_map.mp m
    exact ⟨_, A.cut_mem υ n, nsmul_le_nsmul_left (nn _) le⟩

theorem canopy_spanway (h : W.Anchor i D τ p ps x) (k : W.Anchor i E υ q qs y)
    (t : Spanway τ p υ q) : W.station.Restr ps qs := by
  obtain ⟨rs,_,l⟩ := h.covers.anchor (p := p) υ
  refine (W.station.restr_of_le ?_).trans (l.canopy_contact k t.contact)
  intro a m
  obtain ⟨b,n,le⟩ := packet_lower p t.le ((W.stamp i).cut a)
    (h.cuts ▸ Multiset.mem_coe.mpr (List.mem_map.mpr ⟨a,m,rfl⟩))
  rw [← l.cuts] at n
  obtain ⟨c,z,rfl⟩ := List.mem_map.mp n
  exact ⟨_,z, le_iff_stamp_lin.mpr (fun j => by rw [h.one.elim j i]; exact le)⟩

end WX.Anchor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
