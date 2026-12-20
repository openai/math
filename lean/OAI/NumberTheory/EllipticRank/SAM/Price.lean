module
public import OAI.NumberTheory.EllipticRank.SAM.Marks

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {I J K : NSA.Obj.{0}} [Testable I] [Nonempty I] [Testable J] [Nonempty J]
variable [Testable K] [Nonempty K]

theorem variance_reindex {p : J ⟶ᵢ I} (h : Balanced p)
    (F : I → V.Flag) (l : Legal F := by legal) :
    variance (fun j => F (p j)) = variance F := by
  unfold variance; symm
  rw [← h.reindex _]
  congr; funext j; rw [← h.reindex _]

theorem variance_equiv (e : HEquiv J I) (F : I → V.Flag) (l : Legal F := by legal) :
    variance (fun j => F (e j)) = variance F := by
  unfold variance; symm
  rw [← ravg_equiv e _]
  congr; funext j; rw [← ravg_equiv e _]

theorem edge_reseed {g : K ⟶ᵢ J} (h : Balanced g)
    (p : Net I J) (q : Net I K) (eq : ∀ k, q k = p (g k))
    (F : I → V.Flag) (l : Legal F := by legal) :
    edge q F = edge p F := by
  unfold edge; symm; rw [← h.reindex _]
  simp_rw [eq]

theorem edge_equiv (e : HEquiv J I)
    (p : Net I K) (q : Net J K) (eq : ∀ k j, p k (e j) = e (q k j))
    (F : I → V.Flag) (l : Legal F := by legal) :
    edge q (fun j => F (e j)) = edge p F := by
  unfold edge; congr; funext k; symm; rw [← ravg_equiv e _]; simp_rw [eq]

theorem variance_pair (F : (I ×ᵢ J) → V.Flag) (l : Legal F := by legal) :
    variance F ≤
      2 * ravg (fun i => variance fun j => F (ipair i j)) +
      2 * ravg (fun j => variance fun i => F (ipair i j)) := by
  let d i j k s := (F (ipair i j)).d (F (ipair k s)) ^ 2
  have ld : Legal d := by legal
  calc
    _ = ravg (fun i => ravg fun j => ravg fun k => ravg fun s => d i j k s) := by
      unfold variance; rw [ravg_pair _]; congr; funext; congr; funext; rw [ravg_pair _]
    _ ≤ ravg (fun i => ravg fun j =>
        2 * ravg (fun k => d i j k j) + 2 * ravg (fun k => ravg fun s => d k j k s)) := by
      focus_sum; intro; focus_sum; intro; focus_sum; intro; focus_sum; intro
      exact d_sq_tri ..
    _ = _ := by
      rw [ravg_swap _]
      unfold variance
      rw [ravg_swap (fun i : I => fun j => ravg fun s => d i j i s)]
      focus_sum; intro j
      rw [ravg_add (by legal) (by legal),ravg_mul _ (by legal),ravg_const]
      exact add_comm ..

theorem edge_nonneg (p : Net I J) (F : I → V.Flag) (l : Legal F := by legal) :
    0 ≤ edge p F := by
  unfold edge; focus_sum; intro; focus_sum; intro; exact sq_nonneg _

/-- Expansion defect. -/
def price (p : Net I J) (F : I → V.Flag) := variance F - 100 * edge p F

@[legal] theorem legal_price : Legal (@price G kx C) := by unfold price; legal

variable {d : G.R}
theorem d_sq_near {X Y A B : V.Flag}
    (x : X.d Y ^ 2 ≺ₐ[d] 1) (a : A.d B ^ 2 ≺ₐ[d] 1)
    (m : X.d A ^ 2 ≼ₐ[d] 1) :
    X.d A ^ 2 =ₐ[d] Y.d B ^ 2 := by
  have h : X.d A =ₐ[d] Y.d B ∧ Y.d B ≼ₐ[d] 1 := by
    trop [X.d_triangle Y A,Y.d_triangle B A,Y.d_triangle X B,X.d_triangle A B,
      X.d_comm Y,A.d_comm B]
  trop [sq_sub_sq (X.d A) (Y.d B)]

theorem price_near (p : Net I J) (F A : I → V.Flag)
    (x : ∀ i, (F i).d (A i)^2 ≺ₐ[d] 1) (v : ∀ i, (F i).Within 0 1)
    (m : V.dim ≼ₐ[d] 1)
    (lF : Legal F := by legal) (lA : Legal A := by legal) :
    price p F =ₐ[d] price p A := by
  have k i j := d_sq_near (x i) (x j)
    (by trop only [d_sq_unit (v i) (v j),m])
  have ev : variance F =ₐ[d] variance A := by
    unfold variance; focus_sum; intro; focus_sum; intro; exact k _ _
  have ee : edge p F =ₐ[d] edge p A := by
    unfold edge; focus_sum; intro; focus_sum; intro; exact k _ _
  unfold price; trop only [ev,ee]

theorem gap_shift (e : HPerm I) (A B : I → V.Flag) (lA : Legal A) (lB : Legal B) :
    gap A (fun z => A (e z)) ≤ 6 * gap A B + 4 * gap B (fun z => B (e z)) := by
  let X z := A (e z); let Y z := B (e z)
  have h : gap X Y = gap A B := ravg_equiv e (fun z => (A z).d (B z) ^ 2)
  change gap A X ≤ _ + 4 * gap B Y
  linarith only [gap_tri A B X, gap_tri B Y X, gap_comm Y X, h]

end OAI.NumberTheory.EllipticRank.SAM
