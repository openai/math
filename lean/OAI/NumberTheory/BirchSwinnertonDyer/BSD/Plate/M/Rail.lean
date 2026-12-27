module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Edge

/-!
# Edges of classes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

open Cord Mesh

variable {X Y : Obj} {x : M X point} {y : M Y point} {f : M X Y} {a b c d : ℤ}

/-- The point's Betti. -/
def rootQ : ℚ ≃ₗ[ℚ] point.BQ :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ _) QP.trivial_bqOne

lemma over_rootQ : (unit meshQ).OverQ point.cordQ rootQ :=
  (QP.cordBQOne _).hom

lemma Deg.eval_fixed (hx : x.Pure a b) :
    (X.cordQ.twist b).FixedQ x.eval :=
  hx.cord.fixed (QP.cordBQOne _)

def evalPiece (x : M X point) (i : ℤ) : X.BQ.slice i :=
  X.BQ.sliceProj i x.eval

lemma Deg.evalPiece_val (hx : x.Pure a b) :
    (x.evalPiece a : X.BQ) = x.eval := hx.eval_deg.eq

lemma Deg.evalPiece_fixed (hx : x.Pure a b) (i : ℤ) :
    ((X.cordNQ i).twist b).FixedQ (x.evalPiece i) :=
  ((X.projQ i).twist b).fixed hx.eval_fixed

def railL (X : Obj) (b : ℤ) :
    M X point →ₗ[ℚ] (unit meshQ).Ext (X.cordQ.twist b) :=
  over_rootQ.pull ∘ₗ edgeL X point b

/-- Edge of class, as extension of unit. Specified for pure ghosts of weight b. -/
def rail (x : M X point) (b : ℤ) : (unit meshQ).Ext (X.cordQ.twist b) :=
  railL X b x

@[simp] lemma railL_apply (x : M X point) (b : ℤ) : railL X b x = x.rail b := rfl

lemma rail_eq (x : M X point) (b : ℤ) :
    x.rail b = over_rootQ.pull (x.edge b) := rfl

@[simp] lemma rail_zero (b : ℤ) :
    (0 : M X point).rail b = 0 :=
  map_zero (railL X b)

@[simp] lemma rail_add (x x' : M X point) (b : ℤ) :
    (x+x').rail b = x.rail b + x'.rail b :=
  map_add (railL X b) x x'

@[simp] lemma rail_neg (x : M X point) (b : ℤ) :
    (-x).rail b = -(x.rail b) :=
  map_neg (railL X b) x

@[simp] lemma rail_sub (x x' : M X point) (b : ℤ) :
    (x-x').rail b = x.rail b - x'.rail b :=
  map_sub (railL X b) x x'

@[simp] lemma rail_smul (r : ℚ) (x : M X point) (b : ℤ) :
    (r • x).rail b = r • (x.rail b) :=
  map_smul (railL X b) r x

@[simp] lemma rail_zsmul (r : ℤ) (x : M X point) (b : ℤ) :
    (r • x).rail b = r • (x.rail b) :=
  map_zsmul (railL X b) r x

lemma rail_sum {ι : Type*} (s : Finset ι) (x : ι → M X point) (b : ℤ) :
    (∑ i ∈ s, x i).rail b = ∑ i ∈ s, (x i).rail b :=
  map_sum (railL X b) x s

def sparkL (X : Obj) (i b : ℤ) :
    M X point →ₗ[ℚ] (unit meshQ).Ext ((X.cordNQ i).twist b) :=
  ((X.projQ i).twist b).push ∘ₗ railL X b

/-- Edge of class, projected to degree i. For a pure ghost of bidegree
`(a,b)` the relevant degree is `a-1`. -/
def spark (x : M X point) (i b : ℤ) :
    (unit meshQ).Ext ((X.cordNQ i).twist b) :=
  sparkL X i b x

@[simp] lemma sparkL_apply (x : M X point) (i b : ℤ) :
    sparkL X i b x = x.spark i b := rfl

lemma spark_eq (x : M X point) (i b : ℤ) :
    x.spark i b = ((X.projQ i).twist b).push (x.rail b) := rfl

@[simp] lemma spark_zero (j b : ℤ) :
    (0 : M X point).spark j b = 0 :=
  map_zero (sparkL X j b)

@[simp] lemma spark_add (x x' : M X point) (j b : ℤ) :
    (x+x').spark j b = x.spark j b + x'.spark j b :=
  map_add (sparkL X j b) x x'

@[simp] lemma spark_neg (x : M X point) (j b : ℤ) :
    (-x).spark j b = -(x.spark j b) :=
  map_neg (sparkL X j b) x

@[simp] lemma spark_sub (x x' : M X point) (j b : ℤ) :
    (x-x').spark j b = x.spark j b - x'.spark j b :=
  map_sub (sparkL X j b) x x'

@[simp] lemma spark_smul (r : ℚ) (x : M X point) (j b : ℤ) :
    (r • x).spark j b = r • (x.spark j b) :=
  map_smul (sparkL X j b) r x

@[simp] lemma spark_zsmul (r : ℤ) (x : M X point) (j b : ℤ) :
    (r • x).spark j b = r • (x.spark j b) :=
  map_zsmul (sparkL X j b) r x

lemma spark_sum {ι : Type*} (s : Finset ι) (x : ι → M X point) (j b : ℤ) :
    (∑ i ∈ s, x i).spark j b = ∑ i ∈ s, (x i).spark j b :=
  map_sum (sparkL X j b) x s

namespace Deg

lemma rail_zero_iff (hx : x.Pure a b) (h : x.Ghost) :
    x.rail b = 0 ↔ x = 0 := by
  rw [rail_eq, ← map_zero over_rootQ.pull, over_rootQ.pull_injective_of.eq_iff]
  exact hx.edge_zero_iff h

lemma incl_spark (hx : x.Pure a b) (h : x.Ghost) (i) (hi : a-1=i) :
    ((X.inclQ i).twist b).push (x.spark i b) = x.rail b := by
  rw [spark_eq,Hom.push_push,rail_eq,Hom.push_pull]
  change over_rootQ.pull (((X.partQ i).twist b).push _) = _
  rw [hx.edge_part h 0 i (by omega)]
  rw [(point.partQ 0).pull_congr (hom_id _) (fun _ => LinearMap.ext fun _ =>
    (QP.single_trivialBQ _).eq), Hom.pull_id]

lemma spark_zero_iff (hx : x.Pure a b) (h : x.Ghost) (i) (hi : a-1=i) :
    x.spark i b = 0 ↔ x = 0 := by
  refine ⟨fun k => (hx.rail_zero_iff h).mp ?_,by rintro rfl; simp⟩
  rw [← hx.incl_spark h i hi,k,map_zero]

lemma rail_right (hf : f.Pure a b) (hy : y.Pure c d) (h : y.Ghost)
    (n) (hn : b+d=n) :
    (f ≫ᵐ y).rail n = tw a ((hf.cord.raise d n hn).push (y.rail d)) := by
  rw [rail_eq,rail_eq,hf.edge_right hy h _ hn,map_tw,Hom.push_pull]

lemma spark_right (hf : f.Pure a b) (hy : y.Pure c d) (h : y.Ghost)
    (i) (hi : c-1=i) (j n) (hn : b+d=n) :
    (f ≫ᵐ y).spark j n =
      tw a (((hf.cordPiece i j).raise d n hn).push (y.spark i d)) := by
  rw [spark_eq,hf.rail_right hy h _ hn,map_tw,← hy.incl_spark h _ hi,
    Hom.push_push,Hom.push_push]

lemma rail_m (hy : y.Pure c d) (h : y.Ghost) (u : X ⟶ᵈ Y) :
    (u.m ≫ᵐ y).rail d = (u.cordBQL.twist d).push (y.rail d) := by
  rw [u.pure_m.rail_right hy h _ (zero_add _),tw_zero_apply]
  exact DFunLike.congr_fun (Hom.push_congr _ _
    (fun _ => LinearMap.ext (pull_m u))) _

lemma spark_m (hy : y.Pure c d) (h : y.Ghost) (u : X ⟶ᵈ Y) (i) (hi : c-1=i) :
    (u.m ≫ᵐ y).spark i d =
      ((u.cordBQPiece i i (add_zero _)).twist d).push (y.spark i d) := by
  rw [u.pure_m.spark_right hy h i hi _ _ (zero_add _),tw_zero_apply]
  refine DFunLike.congr_fun (Hom.push_congr _ _
    (fun _ => LinearMap.ext fun z => Subtype.ext ?_)) _
  exact (u.pure_m.pullPiece_apply i i (add_zero _) z).trans (pull_m _ _)

lemma rail_after_cone (hy : y.Pure c d) (u : X ⟶ᵈ Y) (h : u.BQ = 0) :
    (u.m ≫ᵐ y).rail d = hy.eval_fixed.hom.pull ((u.coneSeq h).twist d).cls := by
  rw [rail_eq,hy.edge_after_cone u h,Hom.pull_pull]
  refine DFunLike.congr_fun (Hom.pull_congr _ _ (fun _ => LinearMap.ext fun q => ?_)) _
  exact map_smul y.pull (show ℚ from q) (QP.trivial ℚ).bqOne

lemma spark_after_cone (hy : y.Pure c d) (u : X ⟶ᵈ Y) (h : u.BQ = 0)
    (i j) (hi : i+1=j) :
    (u.m ≫ᵐ y).spark i d =
      (hy.evalPiece_fixed j).hom.pull ((u.coneSeqN_full h i j hi).twist d).cls := by
  have e := ((u.coneSeq h).twist d).naturality
    ((u.coneSeqN_full h i j hi).twist d) ((X.projQ i).twist d)
    ((u.cone.projQ j).twist d) ((Y.projQ j).twist d)
  rw [spark_eq,hy.rail_after_cone u h,Hom.push_pull,e,Hom.pull_pull]
  · refine DFunLike.congr_fun (Hom.pull_congr _ _ (fun _ => LinearMap.ext fun q => ?_)) _
    exact map_smul (Y.BQ.sliceProjLinear ℚ j) (show ℚ from q) y.eval
  · subst j; exact fun _ z => Subtype.ext (u.π.BQ.map_part i z).symm
  · exact fun _ z => Subtype.ext (u.ι.BQ.part_apply₀ j z).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Deg
