module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Tooth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Fold
import OAI.NumberTheory.Langlands.CRT

/-!
# Reels

A tape with larger coefficient field is copies of the tape with the
original coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed _root_.NumberField
open scoped Ac

variable {o : OrdFrame} {m l : o.Axes} {U W : o.Width} {F K : GField}

def stencil (m : o.Axes) (f : 𝓞 F →+ 𝓞 K) : Op F m K m :=
  fun _ => AddMonoidHom.mk' (fun x i => f (x i)) (fun _ _ => funext fun _ => map_add ..)

section

variable (h : F ≤ K) (a : 𝓞 K)

private lemma house_incl (x : F) :
    house (GField.incl h x) ≤ house x :=
  (pi_norm_le_iff_of_nonneg (house_nonneg x)).mpr (fun σ =>
    norm_embedding_le_house _ (σ.comp _))

lemma Bound.toExtension {A : Mat F m l} {u} (hb : Bound A u) :
    Bound (extend h A) u := by
  obtain ⟨g,hg⟩ := hb
  exact ⟨g,hg.mono fun _ hx i j => (house_incl h _).trans (hx i j)⟩

def crumb (m : o.Axes) : Op F m K m := stencil m (tooth h a)

lemma fits_crumb (u : ℝ) : Fits (crumb h a m) u u := by
  rintro Y x ⟨g,hg⟩
  let c := house (a:K)
  have hc : 0 ≤ c := house_nonneg _
  refine ⟨g.cMul (c+1) (by positivity),hg.mono fun n hx i j => (house_mul_le ..).trans ?_⟩
  change house (GField.incl h (x n i j)) * c ≤ (c+1) * g n
  rw [mul_comm _ c]
  exact mul_le_mul (by linarith) ((house_incl h _).trans (hx i j)) (house_nonneg _)
    (by positivity)

/-- Projection at a basis element; does not require it to be part of a basis. -/
def reel (m : o.Axes) (U : o.Width) : Mor (tape K m U) (tape F m U) :=
  arrow U U (crumb h a m)

lemma reel_row (A : Mat F m l) :
    row U W (extend h A) ≫ₐ reel h a l W = reel h a m U ≫ₐ row U W A := by
  refine (arrow_comp W W U _ (matrix (extend h A)) (fits_crumb h a _)).trans
    (Eq.trans ?_ (arrow_comp_fold (matrix A) (crumb h a m)).symm)
  refine congrArg _ (funext fun n => AddMonoidHom.ext fun x => funext fun i => ?_)
  change (∑ j, incl h (A n i j) * tooth h a (x j)) = tooth h a (∑ j, A n i j * x j)
  simp only [map_sum,tooth_mul]

lemma reel_rad (i : Ix) :
    rad K m U W i ≫ₐ reel h a m W = reel h a m U ≫ₐ rad F m U W i := by
  unfold rad reel
  rw [arrow_comp _ _ _ _ _ (fits_crumb ..),arrow_comp_fold]
  refine congrArg _ (funext fun n => AddMonoidHom.ext fun x => ?_)
  simp only [AddMonoidHom.coe_comp,Function.comp_apply,scaleOp_apply,map_nsmul]

end

namespace Comb

private lemma iso_of_both {C : Ac} {X Y : C} {f : Mor X Y} {g : Mor Y X}
    (a : (f ≫ₐ g).IsIso) (b : (g ≫ₐ f).IsIso) : f.IsIso := by
  obtain ⟨u,hu,_⟩ := a
  obtain ⟨v,_,hv⟩ := b
  rw [Mor.seq_assoc] at hu
  rw [← Mor.seq_assoc] at hv
  have eq : g ≫ₐ u = v ≫ₐ g := by
    calc
      _ = ((v ≫ₐ g) ≫ₐ f) ≫ₐ (g ≫ₐ u) := by rw [hv,Mor.aid_seq]
      _ = _ := by rw [Mor.seq_assoc,hu,Mor.seq_aid]
  exact ⟨_,hu,by rw [eq,hv]⟩

variable {h : F ≤ K} (c : Comb h) (m : o.Axes) (U : o.Width)

lemma iso_reels :
    (bipro.lift (X := fun _ => tape F m U) (fun i => reel h (c.a i) m U)).IsIso := by
  apply iso_of_both (g := bipro.desc (fun i => arrow U U (stencil m (c.b i))))
  · rw [bipro.lift_desc]
    simp only [reel,arrow_comp_fold, ← map_sum]
    convert scalar_isIso K m c.pos U using 1
    refine congrArg _ (funext fun n => AddMonoidHom.ext fun x => funext fun j => ?_)
    rw [scaleOp_apply,Finset.sum_apply,AddMonoidHom.finsetSum_apply,Finset.sum_apply]
    exact c.total _
  convert (bipro.iso (fun _ : c.I => (scalar_isIso F m c.pos U).iso)).hom_isIso using 1
  rw [bipro.iso_hom]
  refine bipro.ext_out fun i => bipro.ext_in fun j => ?_
  rw [bipro.incl_desc_seq,Mor.seq_assoc,bipro.lift_proj,reel,arrow_comp_fold,
    bipro.incl_map,Mor.seq_assoc]
  by_cases hij : i = j
  · subst j
    rw [bipro.incl_proj,Mor.seq_aid]
    change _ = arrow U U (scaleOp (fun _ => c.d))
    refine congrArg _ (funext fun n => AddMonoidHom.ext fun x => funext fun j => ?_)
    rw [scaleOp_apply]
    exact c.diag ..
  rw [bipro.incl_proj_ne _ hij,Mor.seq_zero]
  refine (congrArg _ (funext fun n => AddMonoidHom.ext fun x => funext fun j => ?_)).trans
    (map_zero _)
  exact c.off hij _

def reels : Series c.I (tape F m U) (tape K m U) where
  iso := (c.iso_reels m U).iso

lemma reels_proj (i) : (c.reels m U).proj i = reel h (c.a i) m U :=
  bipro.lift_proj (X := fun _ => tape F m U) (fun i => reel h (c.a i) m U) _

end Comb
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
