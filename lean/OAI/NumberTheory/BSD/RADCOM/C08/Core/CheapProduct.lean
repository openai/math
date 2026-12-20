module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

/-!
# Cheapness for cylinders
-/

set_option maxHeartbeats 60000
public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Cheap
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
variable {A B : W.C.Ob} {ι : Type*} {l : Filter ι} {x y : ι → W.G.Cut}

omit [W.Strict] [W.TensorCompat] in
private lemma transform (h : W.Cheap A l x) (a : W.Neutral A) (b : W.Neutral B)
    (f : W.G.Cut → W.G.Cut) (r : ℝ)
    (hr : ∀ X, W.Reg A X → W.Reg B (f X))
    (hd : ∀ X, W.Reg A X → W.deg B (f X) = r * W.deg A X)
    (hl : ∀ X Y, dist (f X) (f Y) ≤ r * dist X Y) :
    W.Cheap B l (fun i => f (x i)) := by
  obtain ⟨z,hz,h1,h2⟩ := h.approx a
  have ht := (h1.const_mul r).sub (h2.const_mul r)
  rw [sub_self] at ht
  refine squeeze_zero (fun _ => b.chargeDist_nonneg _) (fun i => ?_) ht
  refine (b.chargeDist_le _ (hr _ (hz i))).trans ?_
  rw [hd _ (hz i)]
  exact sub_le_sub (hl _ _) le_rfl

lemma mul_full (h : W.Cheap A l x) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap (A * B) l (fun i => x i * (W.η.ob B).full) :=
  transform h a (a.mul b) _ (W.r B)
    (fun _ hr => hr.mul b.bundle.reg_full)
    (fun _ hr => by rw [hr.deg_mul_full b.bundle, b.eq, mul_zero, zero_add, mul_comm])
    (fun _ _ => (Cut.dist_mul_right_le ..).trans_eq (mul_comm ..))

lemma full_mul (h : W.Cheap B l y) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap (A * B) l (fun i => (W.η.ob A).full * y i) :=
  transform h b (a.mul b) _ (W.r A)
    (fun _ hr => a.bundle.reg_full.mul hr)
    (fun _ hr => by rw [hr.deg_full_mul a.bundle, a.eq, zero_mul, add_zero])
    (fun _ _ => Cut.dist_mul_left_le ..)

lemma cyl (hx : W.Cheap A l x) (hy : W.Cheap B l y) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap (A * B) l (fun i => W.cyl A B (x i) (y i)) :=
  (hx.mul_full a b).sup (hy.full_mul a b) (a.mul b)

end OAI.NumberTheory.BSD.RADCOM.Coh.Cheap
