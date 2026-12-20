module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Split
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Execute
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Coins

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Coins

variable {m : ℤˢ} {n : ℕˢ} {I : NSA.Obj.{0}}

/-- Rounded midpoint merge ensemble. The flip compatibility lets us
pay for bills in pairs using the step coin. -/
structure Trail (mx : FitsZ G m) (a b : ℕˢ → I → I) (x : I → ℤˢ → V.Sector)
    (y : ℕˢ → I → Coins n → ℤˢ → V.Sector) : Prop where
  leg : Legal y
  ready (t i s) : v.Ready m (y t i s)
  zero (i s) : y 0 i s = x i
  flip (t) (k : t ≤ n) (i s) : y t i (flip t s) = y t i s
  step (t) (k : t < n) (i s) :
    y (t+1) i s = v.roundMerge mx (y t (a t i) s) (y t (b t i) s) (bit s t)

theorem trail (mx : FitsZ G m) (h : V.IDC iterCap) (nc : n ≤ iterCap) [Testable I]
    {a b : ℕˢ → I → I} (la : Legal a) (lb : Legal b)
    {x : I → ℤˢ → V.Sector} (lx : Legal x) (rx : ∀ i, v.Ready m (x i)) :
    ∃ y, v.Trail (n := n) mx a b x y := by
  have := (mx.mono v.fine).seg
  have := Coins.testable nc
  obtain ⟨w,lw,rw,w0,e⟩ := v.execute mx h nc (fun _ => m) (by legal)
    (fun _ => ⟨mx.nn,le_rfl⟩) (x := fun p : I ×ᵢ Coins n => x (ifst p))
    (by legal) (fun _ => rx _) (fun t p z => v.roundMerge mx
      (z (ipair (a t (ifst p)) (keep t (isnd p))))
      (z (ipair (b t (ifst p)) (keep t (isnd p)))) (bit (isnd p) t))
    (by
      unfold roundMerge merge weave
      apply Braid.join; apply Braid.inf <;> apply fetch_braid <;> legal)
    (fun _ _ _ _ r => ready_round mx (r _) (r _) (choices ..))
  refine ⟨(fun t i s => w t (ipair i (keep t s))),
    by legal,fun _ _ _ => rw ..,fun i s => by simp [w0],
    fun t _ i s => by rw [keep_flip], fun t k i s => ?_⟩
  simp [e t k,keep_keep,bit_keep]

end OAI.NumberTheory.RankCircuits.XTR.Vertical
