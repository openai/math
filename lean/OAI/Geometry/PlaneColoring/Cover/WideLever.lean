module

public import OAI.Geometry.PlaneColoring.Cover.SharedLevers

/-!
# The wide lever

When x has a W neighbor there cannot be a double at x; such a W
neighbor would be uniquely determined and already accounted for as
an N neighbor. Comparing the arc to the W neighbor gives a strict
side for the two tips.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} [H.SignatureRules] [H.TieRules] {x y u z : ℂ}

variable [H.ArcRules] [H.ChainRules]

omit [H.TieRules] in
theorem Ledge.at_double {p} (he : H.Ledge x p) (hd : H.Double x) :
    ∃ y, H.NTie x y ∧ H.narrow y = p := by
  obtain ⟨k,l,rfl,hx,ne⟩ := hd
  have pp (b) : k.pos b := (k.ntie_tip b).pos_of_double (k.double_of_ne hx.symm ne)
  obtain ⟨a,b,c,d,t⟩ := k.table false
  obtain ⟨back₁,back₂⟩ := t.backside l hx ne.symm
  obtain ⟨i,hi,j,hj,rfl⟩ := he.mix k.crown
  change i ∈ k.P at hi
  change j ∈ k.R at hj
  rw [t.narrow,Finset.mem_insert,Finset.mem_singleton] at hi
  rw [t.wide,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ⟨_,k.ntie_tip _, t.pos' (pp _)⟩
  · exact ⟨_,k.ntie_tip _, t.pos (pp _)⟩
  · rw [← hx]; exact ⟨_,l.ntie_tip _, back₁⟩
  · rw [← hx]; exact ⟨_,l.ntie_tip _, back₂⟩

variable [H.Good] [H.HasParity]

private theorem WTie.single (w : H.WTie x y) : ¬ H.Double x := by
  intro hd
  obtain ⟨u,n,eq⟩ := w.ledge.at_double hd
  obtain rfl := w.ledge.unique ((w.rightC.split).symm w.rightC)
    (eq ▸ n.rightC.split) w.symm.dist_eq n.symm.dist_eq
  exact w.not_narrow n.left_sub

namespace Tag.Valid
open Pipes
variable {s : Score H} (v : Valid s H.wide)
include v

omit [H.SignatureRules] [H.ArcRules] [H.TieRules] [H.ChainRules] in
private theorem wide_ne (w : H.WTie x y) (n : H.NTie x u) : dist u y ≠ 1 := by
  obtain ⟨a,rfl⟩ := exists_add_ray_eq w.dist_eq
  obtain ⟨b,rfl⟩ := exists_add_ray_eq n.dist_eq
  exact v.spacing w.leftC (v.of_ntie n (a := b) rfl).t
    (v.active_if_wide w.leftC w.rightC (a := a) rfl w.left_sub) w.rightC

private theorem both_side (w : H.WTie x y) :
    (∀ u, H.NTie x u → dist u y < 1) ∨ (∀ u, H.NTie x u → 1 < dist u y) := by
  by_cases h : ∀ u, H.NTie x u → dist u y < 1
  · exact .inl h
  right
  push Not at h
  obtain ⟨u,nu,hu⟩ := h
  intro z nz
  by_contra! le
  obtain ⟨k,rfl⟩ := w.leftC.exists_knot
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (w.symm.corner.ge.trans' (by decide))
  obtain ⟨ha,hp⟩ := Finset.mem_inter.mp ha
  exact H.straddle (k.arc.isConnected_trace _).isPreconnected
    (fun _ hm => H.mem_M.mp (k.covers hm hp))
    ⟨z,single_trace k rfl w.single nz,by rw [dist_comm]; exact le.lt_of_ne (v.wide_ne w nz)⟩
    ⟨u,single_trace k rfl w.single nu,by rw [dist_comm]; exact hu.lt_of_ne (v.wide_ne w nu).symm⟩
    (H.mem_M.mp (w.rightC.wide_subset ha))

theorem wideRules : WideRules H where
  not_double := WTie.single
  both := v.both_side

end Tag.Valid
end OAI.Geometry.PlaneColoring.Cover
