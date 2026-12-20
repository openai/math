module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Braid
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Form
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Merge

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {N : ℤˢ} (cap : FitsZ G N)
variable {I P : NSA.Obj.{0}}

def fetch (n : ℤˢ) (w : I ×ᵢ ZSeg 0 N → V.Sector) (i : I) :=
  v.form cap n (fun j => w (ipair i j))

@[legal] theorem legal_fetch : Legal (@fetch G H D κ C κ₂ E V O v) := by unfold fetch; legal

theorem fetch_braid {n : P → ℤˢ} {r : P → I} {k : P → ℤˢ}
    (ln : Legal n) (lr : Legal r) (lk : Legal k) :
    Braid (fun p w => v.fetch cap (n p) w (r p) (k p)) := by
  have := (cap.mono v.fine).seg
  unfold fetch form gate
  apply Braid.join
  refine .ite (.const (by legal)) (.ite ?_ (.const (by legal)) (by legal)) (by legal)
  exact .sup (.inf (.read (by legal)) (.const (by legal))) (.const (by legal))

theorem execute [Testable I] {d len : ℕˢ} (h : V.IDC d) (ld : len ≤ d)
    (n : ℕˢ → ℤˢ) (ln : Legal n) (range : ∀ t, 0 ≤ n t ∧ n t ≤ N)
    {x : I → ℤˢ → V.Sector} (lx : Legal x) (rx : ∀ i, v.Ready (n 0) (x i))
    (f : ℕˢ → I → (I → ℤˢ → V.Sector) → ℤˢ → V.Sector)
    (prog : Braid (fun p w => f (ifst p) (ifst (isnd p)) (v.fetch cap (n (ifst p)) w)
      (ZSeg.val (a := 0) (b := N) (isnd (isnd p)))))
    (rf : ∀ t < len, ∀ i z, (∀ j, v.Ready (n t) (z j)) → v.Ready (n (t+1)) (f t i z)) :
    ∃ y : ℕˢ → I → ℤˢ → V.Sector, Legal y ∧ (∀ t i, v.Ready (n t) (y t i)) ∧
      y 0 = x ∧ ∀ t < len, ∀ i, y (t+1) i = f t i (y t) := by
  have := cap.seg
  have := Scale.Small.testable G (ZSeg 0 N)
  obtain ⟨w,lw,w0,s⟩ := h.braid (x := fun p : I ×ᵢ ZSeg 0 N => x (ifst p) (ZSeg.val (isnd p)))
    (by legal) (fun t p a => f t (ifst p) (v.fetch cap (n t) a) (ZSeg.val (isnd p))) prog
  let y t := v.fetch cap (n t) (w t)
  have r t i : v.Ready (n t) (y t i) := v.ready_form cap (range t).1 (by legal)
  refine ⟨y,by legal,r, ?_,fun t k i => ?_⟩
  · funext i
    simpa [y,fetch,w0] using (rx i).form_eq cap (range 0).1 (range 0).2
  · simpa [y,fetch,s t (k.trans_le ld)] using
      (rf t k i _ (r t)).form_eq cap (range _).1 (range _).2

end OAI.NumberTheory.RankCircuits.XTR.Vertical
