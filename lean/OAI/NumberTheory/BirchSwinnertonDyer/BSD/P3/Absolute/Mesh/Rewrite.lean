module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Mix

/-!
# Global rewrite operators

On any mesh we thus have an instance of `Radial.Steps`; rescalings turn
into pairwise step rescalings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}

namespace Mesh
open Shape
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable (M : Mesh I L) {q r : Shape I} {Z Z' : Zone I} {x y : I → ℝ}
variable {e f : Edge I} {i j : I} {a b : ℝ}
variable {A B : Band}

open FM
variable {u v : El L}

theorem detects : M.cuts.Detects := by
  intro X d h
  suffices g : imageSubobject d = ⊥ by
    apply ap_ext
    intro x
    rw [ap_zero, ← mem_bot,← g]
    exact (mem_imageSubobject ..).mpr ⟨x,rfl⟩
  apply M.separated
  intro q k
  rw [← M.paint_zone_compl, ← M.kernel_cut]
  rw [Subobject.image_le_kernel_iff,h _ k.bdd]

def W (e : Edge I) (A : Band) : L ⟶ L :=
  Subobject.splitProj (M.strip_compl e A)

lemma W_image : imageSubobject (M.W e A) = M.paint (A.cut (ax e.i)) :=
  Subobject.image_splitProj _

lemma W_kernel : kernelSubobject (M.W e A) = M.K e A.width :=
  Subobject.kernel_splitProj _

lemma W_fixed : ap (M.W e A) u = u ↔ u ∈ M.paint (A.cut (ax e.i)) :=
  split_fixed _

lemma W_zero : ap (M.W e A) u = 0 ↔ u ∈ M.K e A.width :=
  split_zero _

lemma W_mem (e A u) : ap (M.W e A) u ∈ M.paint (A.cut (ax e.i)) :=
  split_mem _ _

lemma W_diff (e A u) : u - ap (M.W e A) u ∈ M.K e A.width :=
  split_diff _ _

lemma W_on {T : Subobject L} (h : T ≤ M.paint (A.cut (ax e.i)))
    (hu : u ∈ M.K e A.width ⊔ T) : ap (M.W e A) u ∈ T := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hu
  rw [map_add,M.W_zero.mpr hx,M.W_fixed.mpr (mem_of_le h hy),zero_add]
  exact hy

lemma W_front (l : q.Lit e) (lo : q.lo e.i = A.lo) (hu : u ∈ M.box q) :
    ap (M.W e A) u ∈ M.box (q.front e.i A.pos) :=
  M.W_on ((M.front_paint l.1 lo).le.trans inf_le_right)
    (mem_of_le ((M.interp l A.pos).symm.cover.trans (sup_le_sup inf_le_right le_rfl)) hu)

lemma W_pair : M.cuts.Raises (M.W e A) e.pair := by
  intro u s h
  apply (M.supp (s := high e.pair s)).mpr
  exact mem_of_le (M.paint_mono inf_le_right)
    (M.W_on (M.paint_mono inf_le_left) (mem_of_le (M.land e A s) (M.supp.mp h)))

lemma W_spec (h : e.Away i) : M.cuts.Level (M.W e A) (ax i) := by
  intro u a
  apply split_eq
  · exact M.supp.mp (M.cuts.ev_cut _ (M.supp.mpr (M.W_mem ..)))
  · rw [← map_sub]
    exact mem_of_le (M.K_cut h A.pos a) ((mem_push ..).mpr ⟨_,M.W_diff e A u,rfl⟩)

lemma W_total : M.cuts.Raises (M.W e A) total :=
  (M.detects.raises_iff_pair M.regular (fun _ h => M.W_spec h)).mpr M.W_pair

lemma supp_band :
    (∀ᶠ x in M.cuts.supp u, x i ∈ A) ↔ u ∈ M.paint (A.cut (ax i)) := by
  simpa using M.supp (s := A.cut (ax i)) (u := u)

private lemma strip_remove (h : f.Away e.i) (g : e.Away f.i) (hb : 0 < b) :
    M.paint (A.cut (ax e.i)) ⊓ (M.K e A.width ⊔ M.K f b) ≤ M.K f b := by
  let U n := (M.K e A.width ⊓ M.whole 0 n) ⊔ M.K f b
  have d : Monotone U :=
    fun _ _ l => sup_le_sup (inf_le_inf le_rfl (M.whole_mono l)) le_rfl
  have eq : ⨆ n, U n = (M.K e A.width ⊔ M.K f b) := by
    unfold U; rw [iSup_sup_eq, M.iSup_inf_whole, iSup_const]
  rw [← eq,Subobject.inf_iSup_of_monotone d]
  refine iSup_le fun n => FM.le_iff.mpr ?_
  intro u hu
  obtain ⟨hs,hk⟩ := mem_inf.mp hu
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hk
  let q := rays (shift (0 : I → ℝ) n)
  let B : Band := ⟨q.lo f.i,b,hb⟩
  apply (M.W_zero (e := f) (A := B)).mp
  apply disjoint_zero (M.strip_disjoint e A)
  · exact M.supp_band.mp ((M.W_spec h _).band (M.supp_band.mpr hs))
  · rw [map_add,(M.W_zero (A := B)).mpr hw,add_zero]
    let T := M.box (q.front f.i hb) ⊓ M.K e A.width
    refine mem_of_le (show T ≤ _ from inf_le_right) (M.W_on (inf_le_left.trans
      ((M.front_paint (q := q) (by trivial) (by rfl)).le.trans inf_le_right)) ?_)
    have l := M.leaf (q := q) lit_rays lit_rays g hb A.pos
    rw [inf_comm,sup_comm] at l
    exact mem_of_le (l.trans (sup_le_sup inf_le_right le_rfl)) hv

theorem W_leaf (h : f.Away e.i) (hb : 0 < b) : Keeps (M.W e A) (M.K f b) := by
  have l : M.paint (A.cut (ax e.i)) ⊓ (M.K e A.width ⊔ M.K f b) ≤ M.K f b := by
    by_cases k : f.i = e.j
    · rw [← M.rev f]
      exact M.strip_remove ⟨h.2,h.1⟩ ⟨h.2.symm, k ▸ f.ne.symm⟩ hb
    · exact M.strip_remove h ⟨h.1.symm,k⟩ hb
  intro u hu
  apply mem_of_le l
  refine mem_inf.mpr ⟨M.W_mem .., mem_sup.mpr ⟨_,(M.K e _).neg_mem (M.W_diff e A u),_,hu,?_⟩⟩
  abel

lemma pre_eq (g : L ⟶ L)
    (h : ∀ u ∈ M.K e A.width, ap g u = 0) : M.W e A ≫ g = g :=
  ap_ext fun u => by
    rw [ap_comp]
    symm
    simpa [sub_eq_zero] using h _ (M.W_diff e A u)

/-- The radial system attached to a mesh. -/
def steps : Steps I L where
  toCuts := M.cuts
  W := M.W
  proj e A := ap_ext fun u => by rw [ap_comp]; exact M.cut_fixed.mpr (M.W_mem ..)
  incl e A := ap_ext fun u => by rw [ap_comp]; exact M.W_fixed.mpr (M.cut_mem ..)
  shrink e f A B h hw := M.pre_eq _ fun _ hu => M.W_zero.mpr (by
    rcases h with rfl|rfl
    · exact mem_of_le (M.anti _ hw) hu
    · rw [M.rev]; exact mem_of_le (M.anti _ hw) hu)
  leaf e f A B h := M.pre_eq _ fun _ hu => by
    rw [ap_comp]; exact M.W_zero.mpr (M.W_leaf h B.pos hu)
  triangle e f g A B D hi hj hk hw := M.pre_eq _ fun _ hu => by
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp (mem_of_le ((M.anti e hw).trans
      (M.triangle e f g hi hj hk B.pos D.pos)) hu)
    have away : g.Away f.i := ⟨by rw [hi,hj]; exact e.ne, by rw [←hk]; exact f.ne⟩
    rw [ap_comp,map_add,M.W_zero.mpr hv,zero_add]
    exact M.W_zero.mpr (M.W_leaf away D.pos hw)
  spec e A i h := Cuts.level_iff.mp (M.W_spec h)
  tri e A := Cuts.raises_iff.mp M.W_total

lemma steps_K : M.steps.K e A = M.K e A.width := M.W_kernel

lemma W_idem : M.W e A ≫ M.W e A = M.W e A := Subobject.splitProj_idem _

theorem Rescale.rescaled {M N : Mesh I L} {ha : 0 < a} (h : M.Rescale N e ha) :
    M.steps.Rescaled N.steps e ha where
  zones := h.cuts_eq
  edge A := by
    change N.W e (A.scale ha) = M.W e A
    rw [Subobject.idem_eq_iff N.W_idem M.W_idem,W_image,W_image,W_kernel,W_kernel,
      h.paint_eq,Band.scale_width,h.here]
    refine ⟨M.paint_mono ?_,le_rfl⟩
    simp [Zone.le_def]
  apart f A k := by
    change N.W f A = M.W f A
    rw [Subobject.idem_eq_iff N.W_idem M.W_idem,W_image,W_image,W_kernel,W_kernel,
      h.paint_eq,h.apart _ _ k]
    refine ⟨M.paint_mono ?_,le_rfl⟩
    simp [Zone.le_def, Edge.scale_away k.1]

theorem canScale (h : M.Large) : M.steps.CanScale := by
  intro e b
  obtain ⟨n,p,N,l,k,g⟩ := h e b
  exact ⟨n,l,p,k,N.steps,N.regular,g.rescaled⟩

end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
