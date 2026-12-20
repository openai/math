module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.PDEuler
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Theory
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic

/-! Single pen calculus, placement. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Eul

namespace Face

lemma pair_supp (e : Face) : {e.a} ∪ {e.b} = e.supp := by simp [supp]
lemma pair_disjoint (e : Face) : Disjoint ({e.a} : Finset ℕ) {e.b} := by simp [e.ne]

lemma on_diag (e : Face) (x y : ℝ) : (e.diag x y).On e.supp :=
  (((HMat.on_diagId {e.a}).smul x).mono (by simp)).add
    (((HMat.on_diagId {e.b}).smul y).mono (by simp))

lemma diag_rat (e : Face) (x y : ℚ) :
    e.diag x y = x • HMat.diagId {e.a} + y • HMat.diagId {e.b} := by
  simp [diag,Rat.cast_smul_eq_qsmul]

lemma width_diag (e : Face) (x y : ℚ) : (e.diag x y).Width e.supp := by
  rw [diag_rat]
  exact (((HMat.Width.diagId {e.a}).rat_smul x).mono (by simp)).add
    (((HMat.Width.diagId {e.b}).rat_smul y).mono (by simp))

lemma pd_diag (e : Face) {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    (e.diag x y).PD e.supp := by
  rw [diag_rat, ← pair_supp]
  exact ((HMat.PD.diagId _).rat_smul hx).add_union ((HMat.PD.diagId _).rat_smul hy)

lemma diag_add (e : Face) (x y z w) :
    e.diag (x+z) (y+w) = e.diag x y + e.diag z w := by
  simp only [diag,add_smul]; exact add_add_add_comm ..

lemma diag_smul (e : Face) (x y a : ℝ) : e.diag (a*x) (a*y) = a • e.diag x y := by
  rw [diag,diag,smul_add,smul_smul,smul_smul]

variable {e f : Face}

lemma Maps.axes {g} (m : e.Maps f g) (s : e.shape = f.shape) :
    AxisBij g e.supp f.supp := by
  refine ⟨fun i hi => ?_,m.bijOn⟩
  rcases (e.mem_supp i).mp hi with rfl|rfl
  · rw [m.a]; exact congrArg Shape.src s.symm
  · rw [m.b]; exact congrArg Shape.tgt s.symm

lemma axes (s : e.shape = f.shape) : AxisBij (e.perm f) e.supp f.supp :=
  (e.maps_perm f).axes s

lemma Maps.ren_diag {g} (m : e.Maps f g) (x y) :
    (e.diag x y).ren g = f.diag x y := by
  simp [diag, HMat.ren_diagId, m.a,m.b]

variable {s : Finset ℕ} {p : Poly (HMat ℕ)}

private lemma ax_lin (hp : p.Shell s) (i : ℕ) (W : HMat ℕ) (b : ℝ)
    (t : ∀ x : ℚ, 0 < x → p (W+(x:ℝ) • HMat.diagId {i}) = x+b)
    (x : ℝ) : p (W+x • HMat.diagId {i}) = x+b := by
  have a : p.Along (HMat.diagId {i}) := by
    rw [← QMat.sq_unitRow]
    exact hp.along (.unitRow _)
  rw [a.eval_add_smul]
  have r := t 1 (by norm_num)
  have u := t 2 (by norm_num)
  rw [a.eval_add_smul,Rat.cast_one] at r
  rw [a.eval_add_smul,Rat.cast_ofNat] at u
  have m : (d (HMat.diagId {i}) • p) W = 1 := by linarith
  rw [m] at r ⊢
  linarith

lemma diag_ext (e : Face) (hp : p.Shell s)
    (t : ∀ x y : ℚ, 0 < x → 0 < y → p (e.diag x y) = x+y)
    (x y : ℝ) : p (e.diag x y) = x+y := by
  rw [diag, add_comm x y]
  refine ax_lin hp e.b _ x (fun q hq => ?_) y
  rw [add_comm,add_comm _ x]
  refine ax_lin hp e.a _ q (fun r hr => ?_) x
  rw [add_comm]
  exact t r q hr hq

end Face

variable {T : Tower} {C : Sheet} [C.Linear KB] {F G : Pen T C} {e f g : Face}

section
variable [T.BasicLaws]

lemma place_pd (h : F.PD e.supp) (s : f.shape = e.shape) : (place F e f).PD f.supp :=
  h.ren (Face.axes s).clr (Face.axes s).bij

lemma place_same_peer (h : F.PD e.supp) : (place F e e).Peer F := by
  rw [place,Face.perm_self]
  exact h.fine.peer_ren_id h.supp

lemma place_peer (h : F.Peer G) (s : f.shape = e.shape) (hs : F.supp = e.supp) :
    (place F e f).Peer (place G e f) :=
  h.rename (hs.symm ▸ Face.axes s)

omit [T.BasicLaws] in
lemma ren_place_peer (h : F.Fine) (hs : F.supp = e.supp)
    (sg : g.shape = f.shape) (sf : f.shape = e.shape)
    [T.Laws] [Pen.Laws] {σ} (m : g.Maps f σ) :
    ((place F e f).ren g.supp σ).Peer (place F e g) :=
  h.peer_ren_comp (m.axes sg) (hs.symm ▸ Face.axes sf)
    ((m.trans (f.maps_perm e)).eqOn (g.maps_perm e))

end

namespace Single
open Sheet
variable [C.Length]

lemma fine (h : Single e F) : F.Fine := h.toPD.fine

lemma rv (h : Single e F) : Single e.rv F where
  toPD := by rw [Face.supp_rv]; exact h.toPD
  diag hx hy := by rw [Face.diag_rv,h.diag hy hx, add_comm]

lemma ren [T.BasicLaws] (h : Single e F) {σ} (m : f.Maps e σ) (s : f.shape = e.shape) :
    Single f (F.ren f.supp σ) where
  toPD := h.toPD.ren (m.axes s).clr (m.axes s).bij
  diag hx hy := by rw [Pen.ren_obj, m.ren_diag,h.diag hx hy]

lemma placed [T.BasicLaws] (h : Single e F) (s : f.shape = e.shape) :
    Single f (place F e f) :=
  h.ren (f.maps_perm e) s

variable [T.Laws]

lemma ep_diag (h : Single e F) (x y : ℝ) :
    F.ep Ob.rk (e.diag x y) = x+y :=
  e.diag_ext h.shell (fun _ _ hx hy => (h.ep (e.pd_diag hx hy)).trans (h.diag hx hy)) x y

lemma of_peer (h : Single e F) (p : F.Peer G) (k : G.PD e.supp) : Single e G where
  toPD := k
  diag hx hy := (p.rk (h.mem (e.pd_diag hx hy)) (k.mem (e.pd_diag hx hy))).symm.trans
    (h.diag hx hy)

end Single
end OAI.NumberTheory.BSD.RADCOM.Ori
