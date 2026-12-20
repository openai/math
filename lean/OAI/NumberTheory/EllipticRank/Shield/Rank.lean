module

public import OAI.NumberTheory.EllipticRank.Shield.API
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.HX.Meet

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj}

lemma ker_rank {Y : C.Obj} (f : X ⟶ₕ Y) : f.ker.dim + f.rank = X.dim := by
  simpa only [top_inf_eq, Obj.Sub.dim_top, Hom.rank, Hom.range] using f.dim_inf_ker_add_image ⊤

lemma mem_pi_ker {I : NSA.Obj.{0}} [G.Small I] {Y : I → C.Obj}
    {f : ∀ i, X ⟶ₕ Y i} {x : X.El ⊤}
    (hY : Legal Y := by legal) (hf : Legal f := by legal) :
    x ∈ₕ (Hom.pi f).ker ↔ ∀ i, f i x = 0 := by
  rw [Hom.mem_ker]
  refine ⟨fun e i => ?_, fun h => HX.Obj.El.pi_ext (fun i => ?_)⟩
  · rw [← Hom.eval_pi, e, HX.Obj.El.eval_zero]
  · rw [Hom.eval_pi, h, HX.Obj.El.eval_zero]

variable {n : ℕˢ} [G.Small (HFin n)] {Y : HFin n → C.Obj}
variable (f : ∀ i, X ⟶ₕ Y i)

def past (k : ℕˢ) : X.Sub :=
  ⋀ₕ i, (if hval i < k then (f i).ker else ⊤)

variable {f} (hY : Legal Y) (hf : Legal f)

include hY hf

lemma mem_past {x : X.El ⊤} {k : ℕˢ} :
    x ∈ₕ past f k ↔ ∀ i, hval i < k → f i x = 0 := by
  rw [past, Obj.Sub.mem_meet]
  refine forall_congr' fun i => ?_
  split <;> simp [*]

lemma rank_pi :
    (Hom.pi f).rank = Scale.sum (fun i => ((f i).image (past f (hval i))).dim) := by
  have zero : past f 0 = ⊤ := by
    ext
    rw [mem_past hY hf]
    simp [show ∀ k : ℕˢ, ¬k < 0 by standardize; omega]
  have last : past f n = (Hom.pi f).ker := by
    ext
    rw [mem_past hY hf, mem_pi_ker]
    simp [show ∀ i : HFin n, hval i < n by standardize; intro i; exact i.isLt]
  have step (i : HFin n) : past f (hval i + 1) = past f (hval i) ⊓ (f i).ker := by
    ext
    rw [Obj.Sub.mem_inf, mem_past hY hf, mem_past hY hf, Hom.mem_ker]
    simp [show ∀ j : HFin n, hval j < hval i + 1 ↔ hval j < hval i ∨ j = i by
      standardize; intro j; omega, or_imp, forall_and]
  have tel := Legal.sum_step (f := fun k => -(past f k).dim) (by unfold past; legal) n
  rw [zero,last,Obj.Sub.dim_top] at tel
  rw [show (Hom.pi f).rank = - (Hom.pi f).ker.dim - -X.dim by
    linarith only [ker_rank (Hom.pi f)], ← tel]
  congr 1; funext i
  rw [step]
  linarith only [(f i).dim_inf_ker_add_image (past f (hval i))]

lemma rank_pi_le :
    (Hom.pi f).rank ≤ Scale.sum (fun i => (f i).rank) := by
  rw [rank_pi hY hf]
  exact Scale.sum_mono (by unfold past; legal) (by legal) fun i =>
    Obj.Sub.dim_mono (Hom.image_le_range ..)

lemma le_rank_pi {m : HFin n → X.End} (hm : Legal m)
    (h : ∀ i j, hval i < hval j → (f i).comp (m j) = 0) :
    Scale.sum (fun i => ((f i).comp (m i)).rank) ≤ (Hom.pi f).rank := by
  rw [rank_pi hY hf]
  refine Scale.sum_mono (by legal) (by unfold past; legal) fun i => Obj.Sub.dim_mono ?_
  unfold Hom.range
  rw [Hom.image_comp]
  apply Hom.image_mono
  rw [Hom.image_le_iff]
  intro x _
  rw [mem_past hY hf]
  intro j hj
  rw [← Hom.comp_apply, h j i hj]
  simp
