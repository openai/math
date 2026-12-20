module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Execute
public import OAI.NumberTheory.EllipticRank.XTR.DAG.MergeBill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {I : NSA.Obj.{0}} [Testable I]

theorem accum {d len : ℕˢ} (h : V.IDC d) (ld : len ≤ d) (ml : G.Mod len)
    {m N : ℤˢ} (cap : FitsZ G N) (mx : FitsZ G m)
    (n : ℕˢ → ℤˢ) (ln : Legal n) (size : ∀ t, 0 ≤ n t ∧ n t ≤ N)
    (n0 : n 0 = 0) (ns : ∀ t < len, n (t+1) = m + n t)
    {x : ℕˢ → I → ℤˢ → V.Sector} (lx : Legal x)
    (rx : ∀ t i, v.Ready m (x t i)) (cx : ∀ t i, v.clean (x t i)) :
    ∃ y : ℕˢ → I → ℤˢ → V.Sector, Legal y ∧ (∀ t i, v.Ready (n t) (y t i)) ∧
      (∀ t ≤ len, ∀ i, v.clean (y t i)) ∧ (∀ i, y 0 i = v.nil) ∧
      ∀ t < len, ∀ i, y (t+1) i = v.merge mx (x t i) (y t i) := by
  have := (mx.mono v.fine).seg
  obtain ⟨y,ly,ry,y0,s⟩ := v.execute cap h ld n ln size (x := fun _ : I => v.nil) (by legal)
    (fun _ => n0.symm ▸ v.ready_nil) (fun t i z => v.merge mx (x t i) (z i))
    (by
      unfold merge weave
      apply Braid.join
      exact .inf (.const (by legal)) (v.fetch_braid cap (by legal) (by legal) (by legal)))
    (by
      intro t k i z r
      rw [ns t k]
      exact ready_merge mx (rx t i) (r i))
  refine ⟨y,ly,ry,fun t tl i => ?_,congrFun y0,s⟩
  have tc : 0 ≤ (t : ℝˢ) ∧ (t : ℝˢ) ≤ len := by standardize with tl; simp [tl]
  have e := descendNat v.fine (show G.Mod t by trop only [ml,tc])
    (fun a => v.bill cap (y a i) (n a)) (by
      intro a at'
      have k := at'.trans_le tl
      rw [s a k, ns a k]
      have u := bill_merge cap mx (rx a i) (ry a i) (size a).1
        (by rw [←ns a k]; exact (size _).2)
      trop only [u,(cx a i).bill cap (by legal) m])
  rw [n0,v.bill_zero cap (by legal)] at e
  exact (ry t i).clean_of cap (size t).2 e

end OAI.NumberTheory.RankCircuits.XTR.Vertical
