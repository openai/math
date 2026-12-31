module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Post.WorldGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Pin.Slice

/-!
# Pinning planar pieces after clean free extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Post

open Assembly World Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {u v w : D.post.W}
variable {a : Apt N} {t b : ℝ}

open Assembly.Model Capture

variable [Engine] [Nontrivial N] [Law D.post]
variable {M : Model D.post} [Good M]
variable {x : M.A w t} {y z : Raw p Ls}

omit [Engine] [Nontrivial N] in
lemma preserve {c : Cell Plane} (h : w ≤ v) (ho : (M.cuts w t a).On c x) :
    (M.cuts v t a).On c (M.map h x) := by
  rw [CellCuts.On, ← Good.map_cuts,ho.proj_eq]

omit [Engine] [Nontrivial N] in
private lemma move (h : w ≤ v) (hz : w.val.Live t z) (e : M.val w t z = x) :
    M.val v t z = M.map h x := by
  rw [← e]
  exact (Good.map_val h hz).symm

private lemma split (hz : w.val.Val t z b) (a : Apt N) {c} (hc : c ≠ 0) :
    ∃ v, Reach w v ∧ ∃ y, v.val.Cut t z b c y ∧
      ((M.cuts v t a).proj (below hc) (M.val v t z) = M.val v t y ∧
       (M.cuts v t a).proj (above hc) (M.val v t z) = M.val v t (z-y)) := by
  obtain ⟨v,hv,pv,y,k⟩ := prints_cut hz hc
  let r : D.post.W := ⟨v,pv w.property⟩
  have h : M.val r t z = M.val r t y + M.val r t (z-y) :=
    calc
      _ = M.val r t (y+(z-y)) := congrArg _ (show z = y+(z-y) by abel)
      _ = _ := Good.val_add (w := r) k.right.val.1 k.left.val.1
  have lo : (M.cuts r t a).On (below hc) (M.val r t y) :=
    Good.on_right (w := r) k.right a hc
  have hi : (M.cuts r t a).On (above hc) (M.val r t (z-y)) :=
    Good.on_left (w := r) k.left a hc
  have hd : Disjoint (below hc) (above hc) := disjoint_below_above le_rfl
  refine ⟨r,hv,y,k,?_,?_⟩
  · rw [h,map_add,lo.proj_eq,hi.disjoint hd.symm,add_zero]
  · rw [h,map_add,hi.proj_eq,lo.disjoint hd,zero_add]

private lemma pin_aux {s : Slice} (hz : w.val.Val t z b)
    (ho : (M.cuts w t a).On s.cell (M.val w t z)) :
    ∃ v, Reach w v ∧ ∃ y, v.val.Pin a t b s y ∧ M.val v t y = M.val v t z := by
  have up {v} (h : Reach w v) : (M.cuts v t a).On s.cell (M.val v t z) := by
    rw [move (M := M) (visit_le h) hz.1 rfl]
    exact preserve _ ho
  cases s with
  | low c hc =>
    obtain ⟨v,hv,y,k,lo,_⟩ := split (M := M) hz a hc
    refine ⟨v,hv,y,⟨k.right.val,?_,?_,?_⟩,lo.symm.trans (up hv).proj_eq⟩
    · simp only [Slice.right,Finset.mem_singleton,forall_eq]; exact ⟨k.right,k.sight_right⟩
    · simp [Slice.left]
    · simp [Slice.rays]
  | high c hc =>
    obtain ⟨v,hv,y,k,_,hi⟩ := split (M := M) hz a hc
    refine ⟨v,hv,z-y,⟨k.left.val,?_,?_,?_⟩,hi.symm.trans (up hv).proj_eq⟩
    · simp [Slice.right]
    · simp only [Slice.left,Finset.mem_singleton,forall_eq]; exact ⟨k.left,k.sight_left⟩
    · simp [Slice.rays]
  | mid C c d le hc hd bd s =>
    obtain ⟨v,hv,y,k,_,hi⟩ := split (M := M) hz a hc
    have e := hi.symm.trans ((up hv).mono (bd.trans inf_le_left)).proj_eq
    obtain ⟨u,hu,r,j,lo,_⟩ := split (M := M) k.left.val a hd
    have on : (M.cuts u t a).On C (M.val u t z) := up (visit_trans hv hu)
    have er : M.val u t r = M.val u t z := by
      have ez : M.val u t (z-y) = M.val u t z := by
        rw [move (visit_le hu) k.left.val.1 e,
          move (visit_le hu) ((hz.1 : w.val.Live ..).extend (visit_le hv)) rfl]
      rw [← lo,ez, (on.mono (bd.trans inf_le_right)).proj_eq]
    have cl : u.val.Left t r b c := by
      simpa using (k.left.extend (visit_le hu)).sub (j.left.mono le_rfl le)
    have cs : u.val.Sight (Set.Iic t) r := by
      simpa using (k.sight_left.extend (visit_le hu)).sub j.sight_left
    have cp : D.post.Compact u r := ⟨_,_,_,_,cl,j.right⟩
    refine ⟨u,visit_trans hv hu,r,⟨j.right.val,?_,?_,?_⟩,er⟩
    · simp only [Slice.right,Finset.mem_singleton,forall_eq]; exact ⟨j.right,j.sight_right⟩
    · simp only [Slice.left,Finset.mem_singleton,forall_eq]; exact ⟨cl,cs⟩
    · exact (Good.on_val (M := M) cp t a C s.s s.ne s.eq s.gap).mp (er.symm ▸ on)

lemma pin (s : Slice) (hx : Grade x b) (ho : (M.cuts w t a).On s.cell x) :
    ∃ v, ∃ h : Reach w v, ∃ y, v.val.Pin a t b s y ∧ M.val v t y = M.map (visit_le h) x := by
  obtain ⟨v,hv,z,hz,e⟩ := Good.represent x
  have h : Grade (M.val v t z) b := by
    rw [← e]; exact hx.of_norm_le (Good.norm_map_le ..)
  have on : (M.cuts v t a).On s.cell (M.val v t z) := by
    rw [← e]; exact preserve _ ho
  obtain ⟨r,k,y,p,j⟩ := pin_aux ⟨hz,(Good.grade_val hz _).mp h⟩ on
  exact ⟨r,visit_trans hv k,y,p,j.trans ((move (visit_le k) hz e.symm).trans (Good.map_trans ..))⟩

end Post

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
