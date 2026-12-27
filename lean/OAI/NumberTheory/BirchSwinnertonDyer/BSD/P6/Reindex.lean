module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Coord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Reindexing in PCat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I J : Type*} {W : C} {b : PBase W I} {c : PBase W J} {r : J → I}

namespace PMatrix

variable {x y : I → RList} {F : PMatrix (End (Formal.of W)) y x} {a : ℝ}

theorem Decay.reindex {d : PCoord y x → ℝ}
    (hf : F.Decay b a d) (hd : ∀ e, 0 ≤ d e) (hr : b.CanReindex c r) :
    (F.reindex r).Decay c a (fun e => d (e.reindex r)) := by
  obtain ⟨K,hK,_,hf⟩ := hf
  obtain ⟨L,hL,hL1,hL2⟩ := hr.bounds
  refine Bound.decay (K := K*L) ?_ (fun e => hd _) (by positivity)
  refine (((hf.pm.reindex (PCoord.reindex r)).mono (PCoord.poly_reindex r hr.param)).relax
    (fun _ => le_rfl) ?_).of_le ?_
  · intro e
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL2 _) (by positivity)
  · intro e
    have hrate : K * b.rate (r e.i) ≤ K*L * c.rate e.i := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL1 _) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (hd _) (mul_pos (by positivity) (b.rate_pos _)) hrate

theorem Delay.reindex (hf : F.Delay b a) (hr : b.CanReindex c r) :
    (F.reindex r).Delay c a :=
  hf.decay.reindex (drop_nonneg _) hr

theorem Supported.reindex (hf : F.Supported b) (hr : b.CanReindex c r) :
    (F.reindex r).Supported c :=
  fun j _ _ => Formal.support_mono (hr.supp j) (hf _ _ _)

theorem Good.reindex (hf : F.Good b) (hr : b.CanReindex c r) :
    (F.reindex r).Good c := by
  obtain ⟨a,ha⟩ := hf.bounded
  exact ⟨hf.source.reindex r hr.param, hf.target.reindex r hr.param,
    hf.supported.reindex hr, a, ha.reindex hr⟩

theorem weight_reindex {E : PMatrix (End W) y x}
    (hw : Weight (PCoord.param b.u) (fun _ => 0) E.entry) (hr : b.CanReindex c r) :
    Weight (PCoord.param c.u) (fun _ => 0) (E.reindex r).entry :=
  (hw.reindex (PCoord.reindex r)).mono (PCoord.poly_reindex r hr.param)

end PMatrix

namespace PCat

@[instance_reducible] def reindexObj (X : PCat b) (hr : b.CanReindex c r) : PCat c where
  l j := X.l (r j)
  e := X.e.reindex r
  format := X.format.reindex r hr.param
  depth j := X.depth (r j)
  supported j _ _ := hr.supp j (X.supported ..)
  weight := PMatrix.weight_reindex X.weight hr
  idem := congrArg (fun E => PMatrix.reindex E r) X.idem

variable [CostLinear ℝ C]
variable (hr : b.CanReindex c r)

/-- Pull back, possibly enlarging support, parameter, rate and/or roof. -/
@[instance_reducible] def reindex : PCat b ⥤ PCat c where
  obj X := X.reindexObj hr
  map f := Hom.of (f.mat.reindex r) (f.good.reindex hr)
    (congrArg (fun F => PMatrix.reindex F r) f.mat_e)
    (congrArg (fun F => PMatrix.reindex F r) f.e_mat)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (reindex hr).Additive where map_add := rfl
instance : (reindex hr).Linear ℝ where map_smul _ _ := rfl
instance : PreservesDel (reindex hr) where
  map_del h := (del_def.mp h).reindex hr
instance : PreservesForward (reindex hr) where
  map_forward h := h.decay.reindex PMatrix.dropF_nonneg hr

@[simp] theorem reindex_l (X : PCat b) (j) :
    ((reindex hr).obj X).l j = X.l (r j) := rfl

@[simp] theorem reindex_e (X : PCat b) (j) :
    ((reindex hr).obj X).e j = X.e (r j) := rfl

@[simp] theorem reindex_mat {X Y : PCat b} (f : X ⟶ Y) (j) :
    ((reindex hr).map f).mat j = f.mat (r j) := rfl

theorem reindex_id (b : PBase W I) :
    reindex b.can_id = 𝟭 (PCat b) := rfl

theorem reindex_trans {T : Type*} {d : PBase W T} {s : T → J} (hs : c.CanReindex d s) :
    reindex (hr.trans hs) = reindex hr ⋙ reindex hs := rfl

theorem faithful_reindex (h : Function.Surjective r) : (reindex hr).Faithful where
  map_injective {X Y f g} e := by
    apply Hom.ext; apply PMatrix.ext; intro i
    obtain ⟨j,rfl⟩ := h i
    intro a d
    exact congrArg
      (fun f : (reindex hr).obj X ⟶ (reindex hr).obj Y => f.mat j a d) e

/-- Specialize at a point, keeping support (basic base on the singleton index). -/
abbrev point (b : PBase W I) (i : I) : PCat b ⥤ PCat (b.point i) :=
  reindex (b.can_point i)

theorem point_ext {X Y : PCat b} {f g : X ⟶ Y}
    (h : ∀ i, (point b i).map f = (point b i).map g) : f = g :=
  Hom.ext (PMatrix.ext fun i a d => congrArg
    (fun f : (point b i).obj X ⟶ (point b i).obj Y => f.mat () a d) (h i))

end PCat

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
