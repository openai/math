module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Focus
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Prefix
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Encode
public import OAI.NumberTheory.EllipticRank.XTR.FirstSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open ScaleSeq

theorem iter_mod : ledgerD.Mod iterCap := by unfold ledgerD iterCap; trop

@[internal] def stamp (n t : ℕˢ) : HFin (n+1) := ★(⟨min t n,by omega⟩)
@[simp] theorem stamp_val (n t : ℕˢ) : hval (stamp n t) = min t n := by standardize; rfl

theorem Equipped.writes {P : Recipient E} (h : Equipped O P) : Writes O := by
  intro W hw I inst l r ld p mr F lF b
  obtain ⟨V,v,idc,_⟩ := h.focus hw
  have ml : G.Mod l := by
    have : 0 ≤ (l : ℝˢ) ∧ (l : ℝˢ) ≤ iterCap :=
      ⟨by standardize; simp, by exact_mod_cast ld⟩
    trop only [this,h.coarse,iter_mod]
  let a (t : ℕˢ) : ℤˢ := (min t l : ℕˢ) * r
  let n t := a t + a t
  have sz (t) : 0 ≤ a t ∧ a t ≤ l*r := by
    unfold a
    exact ⟨mul_nonneg (by standardize; omega) p,
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right t l) p⟩
  have cr : FitsZ G (l*r) :=
    ⟨(sz l).1.trans (sz l).2,by push_cast; trop only [ml,mr]⟩
  have ct t : FitsZ G (a t) := cr.subsize (sz t).1 (sz t).2
  have ma t : G.Mod ((-a t : ℤˢ) : ℝˢ) := by push_cast; trop only [(ct t).mod]
  have mn t : FitsZ G (n t) := (ct t).add (ct t)
  have m : FitsZ G (r+r) := FitsZ.add ⟨p,mr⟩ ⟨p,mr⟩
  have az : a 0 = 0 := by unfold a; standardize; simp
  have nz : n 0 = 0 := by simp [n,az]
  have step (t) (k : t < l) : a (t+1) = r + a t := by
    unfold a; rw [min_eq_left (show t+1 ≤ l by standardize with k; omega),
      min_eq_left k.le]; push_cast; ring
  have ns (t) (k : t < l) : n (t+1) = r+r + n t := by unfold n; rw [step t k]; ring
  have := Scale.small_hFin (show G.Mod ((l+1:ℕˢ) : ℝˢ) by push_cast; trop only [ml])
  have := Scale.Small.testable G (HFin (l+1))
  obtain ⟨z,lz,rz⟩ := v.encode (a := -r) m
    (X := fun j : I ×ᵢ HFin (l+1) => F (ifst j) (hval (isnd j))) (by legal)
    (fun j => by rw [show -r+(r+r)=r by ring]; exact b ..)
  let x t i := z (ipair i (stamp l t))
  obtain ⟨y,ly,ry,cy,y0,s⟩ := v.accum idc ld ml (cr.add cr) m n (by legal)
    (fun t => ⟨(mn t).nn,add_le_add (sz t).2 (sz t).2⟩) nz ns (x := x)
    (by legal) (fun _ _ => (rz _).ready) (fun _ _ => (rz _).clean)
  let X i t := (ry (min t l) i).decode (cy _ (min_le_right ..) i) (mn _) _ (ma (min t l))
  have read i t : v.Reads (y (min t l) i) (n (min t l)) (-a (min t l)) (X i t) :=
    (ry _ i).reads _ _ _ _
  have rd i t (k : t ≤ l) : v.Reads (y t i) (n t) (-a t) (X i t) := by
    simpa only [min_eq_left k] using read i t
  refine ⟨X,by legal,fun i t => ?_,fun i => ?_,fun i t k => ?_⟩
  · exact (read i t).box.mono (neg_le_neg (sz _).2)
      (by unfold n; linarith only [(sz (min t l)).2])
  · have e := rd i 0 (by standardize; omega)
    rw [y0,nz,az,neg_zero] at e
    exact e.unique v.reads_nil
  · have e := rd i (t+1) (by standardize with k; omega)
    rw [s t k, ns t k, step t k, neg_add] at e
    have u : v.Reads (x t i) (r+r) (-r) (F i t) := by
      simpa [x,min_eq_left k.le] using rz (ipair i (stamp l t))
    exact (e.unique (u.merge (rd i t k.le) m)).trans (Flag.plus_comm ..)

end OAI.NumberTheory.RankCircuits.XTR
