module

public import OAI.Geometry.PlaneColoring.Cover.Tag.Intrinsic
public import OAI.Geometry.PlaneColoring.Cover.KnotSeats

/-!
# Tie table

Under a valid tagging the tests yield the tie classification.
In this file we can and do take the tagging to be intrinsic.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover

open Pipes

variable {H : Cover} [H.Good] [H.HasParity] [H.SignatureRules]
  {s : Score H} {x y : ℂ} {a : Ang}

namespace Tag.Valid

variable (v : Valid s H.wide)
include v

omit [H.SignatureRules] in
theorem of_ntie (nt : H.NTie x y) (he : y = x + dir a) :
    N s x y (H.wide x) (H.wide y) a :=
  (v.narrow_edge nt.leftC nt.rightC he nt.left_sub).resolve_right
    (fun c => c.no_right (v.narrow_blocker nt.rightC).letter.nonempty nt.right_sub)

theorem of_wtie (wt : H.WTie x y) (he : y = x + dir a) :
    W s x y (H.wide x) (H.wide y) a := by
  have ha := v.active_if_wide wt.leftC wt.rightC he wt.left_sub
  rcases v.edge _ _ _ he ha wt.leftC wt.rightC with n|w|c|c
  · exact (wt.not_narrow n.left).elim
  · exact w
  · exact (c.no_left wt.leftC.wide_blocker.letter.nonempty wt.left_sub).elim
  · exact (c.no_left wt.rightC.wide_blocker.letter.nonempty wt.right_sub).elim

theorem of_shaft (t : H.Shaft x y) (he : y = x + dir a) :
    C s x y (H.wide x) (H.wide y) a :=
  v.shared_edge t.leftC t.rightC he (show H.Blocker y (H.narrow x) from
    t.match_eq.symm ▸ t.rightC.wide_blocker)

omit [H.SignatureRules] in
theorem ntie_of_tip (hx : H.Crown x) (ht : Tip s x (H.wide x) a) :
    H.NTie x (x+dir a) := by
  have hy := (v.node _ hx).to_crown _ (v.tip_active hx ht) ht.subset
  have n := (v.narrow_edge hx hy rfl ht.subset).resolve_right (fun c => c.t ht)
  exact ⟨⟨hx,hy,by simp [dist_eq_norm]⟩,n.left,n.right⟩

omit [H.SignatureRules] in
private theorem tie_cases (h : H.CTie x y) :
    H.QTie x y ∨ H.NTie x y ∨ H.WTie x y ∨ H.Shaft x y ∨ H.Shaft y x := by
  obtain ⟨t,he⟩ := exists_add_ray_eq h.dist_eq
  have he : y = x + dir t := he.symm
  by_cases ha : s.active x t
  · right
    rcases v.edge _ _ _ he ha h.leftC h.rightC with n|w|c|c
    · exact .inl ⟨h,n.left,n.right⟩
    · exact .inr (.inl ⟨h,w.left,w.right,w.card⟩)
    · exact .inr (.inr (.inl ⟨h,c.shared⟩))
    · exact .inr (.inr (.inr ⟨h.symm,c.shared⟩))
  · have he' : x = y + dir ((t : Ang)+3) := by simp [he]
    have ha' : ¬ s.active y ((t : Ang)+3) := by rwa [he,s.active_opposite]
    exact .inl ⟨h,mt (v.active_if_narrow h.leftC h.rightC he) ha,
      mt (v.active_if_wide h.leftC h.rightC he) ha,
      mt (v.active_if_narrow h.rightC h.leftC he') ha',
      mt (v.active_if_wide h.rightC h.leftC he') ha'⟩

end Tag.Valid

omit [H.HasParity] in
theorem QTie.edge (h : H.QTie x y) {i j : Color} (ne : i ≠ j)
    (hi : i ∈ H.M x ∩ H.M y) (hj : j ∈ H.M x ∩ H.M y) :
    H.Edge x i j := by
  obtain ⟨hix,hiy⟩ := Finset.mem_inter.mp hi
  obtain ⟨hjx,hjy⟩ := Finset.mem_inter.mp hj
  by_contra hn
  rcases h.leftC.split.of_nonedge (Finset.card_pair ne) (pal_pair_sub hix hjx)
      (fun l => hn l.edge) with eq|eq
  · exact h.left_n (eq ▸ pal_pair_sub hiy hjy)
  · exact h.left_w (eq ▸ pal_pair_sub hiy hjy)

private theorem QTie.agree (h : H.QTie x y) {i j : Color}
    (hi : i ∈ H.M x ∩ H.M y) (hj : j ∈ H.M x ∩ H.M y)
    (hn : H.Near x y i) : H.Near x y j := by
  by_cases ne : i = j
  · exact ne ▸ hn
  obtain ⟨t,rfl⟩ := exists_add_ray_eq h.dist_eq
  apply (h.leftC.signed ⟨h.dist_eq,Finset.mem_inter.mp hj⟩).resolve_right
  intro hf
  have e := h.symm.edge ne (by rwa [Finset.inter_comm]) (by rwa [Finset.inter_comm])
  exact (pay_of_edge_near_far (a := t) e hn hf).blocker.not_live (h.edge ne hi hj).live

omit [H.SignatureRules] in
private theorem CTie.near_flip (h : H.CTie x y) {i : Color}
    (hn : H.Near x y i) : H.Near y x i :=
  (h.rightC.signed hn.1.symm).resolve_right hn.not_far_symm

theorem Tag.Valid.ties (v : Tag.Valid s H.wide) : TieRules H where
  cases_table := v.tie_cases
  n_meet h := by
    obtain ⟨t,e⟩ := exists_add_ray_eq h.dist_eq
    exact (v.of_ntie h (a := t) e.symm).meet
  w_meet h := by
    obtain ⟨t,e⟩ := exists_add_ray_eq h.dist_eq
    exact (v.of_wtie h (a := t) e.symm).meet
  crystal h := by
    obtain ⟨t,e⟩ := exists_add_ray_eq h.dist_eq
    have c := v.of_shaft h (a := t) e.symm
    exact ⟨c.j,c.j'⟩
  unanimous h _ _ hi hj := ⟨h.agree hi hj,h.agree hj hi⟩
  near_symm h := ⟨h.near_flip,h.symm.near_flip⟩
  opposite h := h.leftC.diagonal_signs h.dist_eq

end OAI.Geometry.PlaneColoring.Cover
