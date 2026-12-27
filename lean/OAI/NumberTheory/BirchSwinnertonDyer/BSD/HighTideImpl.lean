module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Flash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny.BoxPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Haul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Thin

/-!
# Assembling the rapidity theorem
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5 Depth.RankCat

variable {C : Context} {I : Type} {u : I → ℝ} {X Y : I → Ribbon} {z : I → Zone}

lemma Skinny.rank_zone (hx : Skinny C u X) (hz : Zone.Small u z) :
    ExpLin u (fun i => rk (𝟙 ((X i).bandObj C (z i)))) :=
  (hx.size hz.size hz.k hz.l).of_le' fun i => by
    rw [abs_of_nonneg (rk_nonneg _),← C.R.W.logRankA_mat_eq_rk C.R.W_dim]
    exact Rank.le_col ..

lemma Skinny.cheap_static
    (hx : Skinny C u X) (hy : Skinny C u Y) (hz : Zone.Small u z)
    (r : ∀ i, Restrict (X i) (Y i))
    {s : I → Set ℝ} (b : BoundedCard s)
    (base : ∀ i j, j ∉ s i → (X i).base j = (Y i).base j)
    (tgt : ∀ i j, j ∉ s i → (X i).target j = (Y i).target j) :
    Cheap u (fun i => bandRes C (X i) (Y i) (z i)) := by
  have f i := (r i).tight (hx.valid i) (hy.valid i) (z i).v
  exact ((hx.paid_static_on hy hz.size (fun i => (r i).switch) b base tgt).app
    hz.k hz.l hz.k hz.l
    (fun i => (f i).strict.refl _) (fun i => (f i).strict.refl _)).affordable.congr
    fun i => ((f i).bandRes_eq _).symm

lemma Skinny.cheap_lift
    (hx : Skinny C u X) (hy : Skinny C u Y) (hz : Zone.Small u z)
    (r : ∀ i, Shrink (X i) (Y i))
    {s : I → Set ℝ} (b : BoundedCard s)
    (tgt : ∀ i j, j ∉ s i → (X i).target j = (Y i).target j) :
    Cheap u (fun i => bandLift (hx.valid i) (hy.valid i) (z i)) := by
  refine .comp (.along_eq (fun i => ((hy.valid i).mirror_coincide _).obj (z i) |>.symm)) <|
    ((hy.mirror _).cheap_static (hx.mirror _) hz
      (fun i => ((r i).inc (hx.valid i) (hy.valid i) _).restrict)
      b ?_ ?_).comp (.along_eq _)
  · intro i j h
    rw [base_mirror,base_mirror,tgt i j h,(r i).width,(r i).base]
  · intro i j h
    rw [target_off _ (by simp),target_off _ (by simp),width_mirror,width_mirror,tgt i j h]

end BSD.P4.Ribbon

namespace BSD.P5.Rack
open P4 Ribbon Log Slice.Test

variable {C : Context} {I : Type} {u : I → ℝ} {r : I → Rack} {p : I → Nat.Primes}
variable {M : I → Type} {d : ∀ i, M i → Paddle C.R.b} {k l : I → ℝ}

private lemma undo
    (g : ∀ i, Dock C (r i) (p i) (d i))
    {a b : ∀ i, Test (r i)} (h : ∀ i, (a i).Critical (b i) C.R.b) :
    Cheap u (fun i => ((g i).cube 1 (k i) (l i)).undo (h i)) := by
  have c i := (g i).coincide 1 (h i)
  refine (Affordable.along_eq (fun i => ((c i).obj (port (p i) (k i) (l i))).symm)).congr fun i => ?_
  have := ((g i).cube 1 (k i) (l i)).critical (h i)
  rw [← cancel_mono (((g i).fixed 1 (k i) (l i)).arr (h i).le),
      CubeRack.undo_arr,Dock.fixed_arr,(c i).eq]
  simp; rfl

public lemma Tide.quick_aux (t : Tide C u p d k l)
    (g : ∀ i, Dock C (r i) (p i) (d i)) :
    Quick u C.R.b (fun i => (g i).fixed 1 (k i) (l i)) where
  cube i := (g i).cube ..
  rank_id ha := (skinny g ha).rank_zone t.small
  subQ_arr ha hb h :=
    ((skinny g ha).subQ_restrict (skinny g hb) t.small
      (fun i => pier_restrict C 1 (h i)) (fun _ => rfl)).congr
      fun i => ((g i).fixed_arr ..).symm
  subQ_undo _ _ h := (undo g h).subQ
  subQ_lift ha hb h :=
    ⟨_,(actTests t.small).lift (skinny g ha) (skinny g hb) (fun i => pier_shrink C 1 (h i)),
      fun i => by rw [Dock.fixed_arr]; exact (pier_shrink C 1 (h i)).bandLift_res ..⟩
  subQ_box ha _ _ hs := (skinny g ha).subQ_box (fun i => (g i).shortAt 1 _) t.small hs
  cheap_sparse ha hb h := by
    choose j e using fun i => pier_sparse C 1 (h i)
    exact ((skinny g ha).cheap_static (skinny g hb) t.small
      (fun i => pier_restrict C 1 (h i).le) (BoundedCard.ofSingle j)
      (fun _ _ _ => rfl) e).congr fun i => ((g i).fixed_arr ..).symm
  cheap_lift ha hb h s := by
    choose j e using fun i => pier_sparse C 1 (s i)
    exact ⟨_,(skinny g ha).cheap_lift (skinny g hb) t.small
        (fun i => pier_shrink C 1 (h i)) (BoundedCard.ofSingle j) e, fun i => by
        rw [Dock.fixed_arr]
        exact (pier_shrink C 1 (h i)).bandLift_res ..⟩
  cheap_remove ha hb m _ _ h :=
    (skinny g hb).cheap_remove (skinny g ha) t.small (t.branch m _ _ _)
      (fun i => (g i).run 1 (m i) (h i)) (fun i => ((g i).away (m i)).symm)
  cheap_interval ha j k' hj hk s hs :=
    (skinny g ha).cheap_interval (fun i => (g i).shortAt 1 _) t.small hj hk hs
  cheap_undo _ _ h _ := undo g h

end BSD.P5.Rack

end OAI.NumberTheory.BirchSwinnertonDyer
