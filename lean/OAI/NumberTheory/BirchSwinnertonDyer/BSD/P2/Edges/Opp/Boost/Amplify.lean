module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGradeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact

/-!
# Amplification on fixed bundles

Tensor a constant family with a calibrated passive factor and realize
in the arithmetic limit. Preserve saturated exact sequences, degree
and slope law on all rational intervals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Edges.Opp.Boost

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H hiding Cut
open SharedCat
open BSD.H.Bundles ALimit

universe v

abbrev Idx := ULift.{v} ℕ
def uf : Ultrafilter Idx := (hyperfilter ℕ).map ULift.up

lemma tendsto_uf {α} {f : Idx → α} {l : Filter α} :
    Tendsto f uf l ↔ Tendsto (fun n => f (.up n)) ultra l := tendsto_map'_iff

instance : CountablyIncomplete uf :=
  ⟨ULift.down,tendsto_uf.mpr (tendsto_id.mono_right ultra_le)⟩

abbrev Batch (A : Arith.{v}) := Fam (fun _ => A) uf
abbrev Stock (A : Arith.{v}) [FrameCompat A] := Receipt (fun _ => A) uf

variable {A : Arith.{v}}

@[instance_reducible] def fixed (X : A.C) [Bundle X] : Batch A where
  rep _ := X
  bundle _ := inferInstance
  bound := ⟨mass X, .of_forall fun _ => le_rfl⟩
  h0 _ h := ((lim_H0 X).eventually (gt_mem_nhds h)).exists.imp
    fun _ ha => .of_forall fun _ => ha
  h1 _ h := ((lim_H1 X).eventually (gt_mem_nhds h)).exists.imp
    fun _ ha => .of_forall fun _ => ha

variable [FrameCompat A] {r : Stock A}

/-- A calibrated family ready for use as passive factor. -/
structure Cooler (r : Stock A) where
  cold : Batch A
  cool : Neutral (r.F.obj cold)
  unit : mass (r.F.obj cold) = 1

namespace Cooler

variable (K : Cooler r)

@[instance_reducible] def fam (X : A.C) [Bundle X] : Batch A := fixed X ⊗ K.cold
@[instance_reducible] def out (X : A.C) [Bundle X] : r.arith.C := r.F.obj (K.fam X)

def iso (X : A.C) [Bundle X] : (r.F.obj K.cold) ⊗ r.F.obj (fixed X) ≅ K.out X :=
  (β_ _ _) ≪≫ Functor.Monoidal.μIso r.F (fixed X) K.cold

lemma degree (X : A.C) [Bundle X] : deg (K.out X) = deg X := by
  have := K.cool
  rw [← deg_iso (K.iso X),deg_tensor,K.unit,K.cool.deg_zero,zero_mul,one_mul,add_zero]
  exact tendsto_nhds_unique (r.tendsto_deg (fixed X)) tendsto_const_nhds

lemma calls (X : A.C) [Bundle X] : H0 (K.out X) = H0 X := by
  have := K.cool
  have := FrameCompat.tensorSlope r.arith
  ext b
  rw [← H0_iso (K.iso X), (semistable_zero _).H0_tensor (r.F.obj (fixed X)),
    K.unit,one_mul,zero_add]
  exact tendsto_nhds_unique (r.tendsto_H0 (fixed X) b) tendsto_const_nhds

instance (X : A.C) [Neutral X] : Neutral (K.out X) := by
  have := K.cool
  have := r.neutral (fixed X) (.of_forall fun _ => inferInstanceAs (Neutral X))
  exact Neutral.of_iso (K.iso X).symm inferInstance

section
variable {X Y Z : A.C} [Bundle X] [Bundle Y] [Bundle Z]

def mf (f : X ⟶ Y) : K.fam X ⟶ K.fam Y := ⟨fun i => f ▷ K.cold.rep i⟩
def map (f : X ⟶ Y) : K.out X ⟶ K.out Y := r.F.map (K.mf f)

lemma comp (f : X ⟶ Y) (g : Y ⟶ Z) : K.map (f ≫ g) = K.map f ≫ K.map g :=
  (congrArg _ (Fam.hom_ext fun _ => comp_whiskerRight ..)).trans (r.F.map_comp ..)

lemma ses {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) : IsSES (K.map f) (K.map g) :=
  r.isSES_map _ _ (.of_forall fun i => h.map (tensorRight (K.cold.rep i)))

instance (f : X ⟶ Y) [Mono f] : Mono (K.map f) :=
  r.mono_map _ (.of_forall fun i => inferInstanceAs (Mono (f ▷ K.cold.rep i)))

def cut (x : H.Cut X) : H.Cut (K.out X) :=
  r.cut (K.fam X) (fun _ => x ⊗ₖ ⊤)

lemma top : K.cut (⊤ : H.Cut X) = ⊤ :=
  (r.cut_congr _ (.of_forall fun i => tensorCut_top_top X (K.cold.rep i))).trans (r.cut_top _)

lemma bot : K.cut (⊥ : H.Cut X) = ⊥ :=
  (r.cut_congr _ (.of_forall fun _ => bot_tensorCut X _)).trans (r.cut_bot _)

lemma push (f : X ⟶ Y) (x : H.Cut X) :
    K.cut (pushCut f x) = pushCut (K.map f) (K.cut x) :=
  (r.cut_congr _ (.of_forall fun _ => (pushCut_whiskerRight f x ⊤).symm)).trans
    (r.cut_pushCut _ _)

lemma dr (x y : H.Cut X) : dirDist (K.cut x) (K.cut y) = dirDist x y := by
  refine tendsto_nhds_unique (r.tendsto_dirDist _ _ _) ?_
  have h := (r.tendsto_mass K.cold).const_mul (dirDist x y)
  rw [K.unit,mul_one] at h
  exact h.congr fun i => by
    simpa only [size_top] using!
      (dirDist_tensorCut_right x y (⊤ : H.Cut (K.cold.rep i))).symm

variable {x y : H.Cut X}

lemma rep (hx : Rational x) :
    K.cut x = liftCut (imageSubobject (K.map (sat x).arrow)) := by
  rw [liftCut_image,← Subobject.push_top]
  change _ = pushCut _ _
  rw [← K.top, ← K.push, pushCut,Subobject.push_top,← liftCut_image,
    imageSubobject_mono,Subobject.mk_arrow,hx.liftCut_sat]

lemma rational (hx : Rational x) : Rational (K.cut x) := by
  rw [K.rep hx]
  exact rational_liftCut _

instance : Bundle (K.out X) := inferInstanceAs (Bundle (r.F.obj (K.fam X)))

lemma saturate (hx : Rational x) : sat (K.cut x) = Subobject.mk (K.map (sat x).arrow) := by
  rw [K.rep hx,← imageSubobject_mono]
  have h := K.ses (IsSES.cokernel (sat x).arrow)
  rw [imker.mp h.toExactPair]
  exact (saturated_kernel _).sat_liftCut

lemma cutDeg_eq (hx : Rational x) : cutDeg (K.cut x) = cutDeg x := by
  rw [← subdeg_sat, K.saturate hx,subdeg_mk,K.degree]
  exact subdeg_sat _

end

@[instance_reducible] def room (U : Glass A) : Glass r.arith := ⟨K.out U.obj⟩

def view (U : Glass A) : Lens U (K.room U) where
  app x := du _ (K.cut (pr x))
  dr x y := by rw [dirDist_pr,dirDist_pr x]; exact K.dr (pr y) (pr x)
  top := K.bot

private lemma graded {C : Type*} [Category* C] [Abelian C]
    {W X Y Z : C} {s t : Subobject W} {i : X ⟶ W} {j : Y ⟶ W}
    [Mono i] [Mono j] (si : s = Subobject.mk i) (tj : t = Subobject.mk j)
    (st : s ≤ t) {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSES f g) (eq : f ≫ j = i) : Nonempty (Z ≅ s.grade t) := by
  let a := Subobject.isoOfMkEqMk i s.arrow (by rw [Subobject.mk_arrow,si])
  let b := Subobject.isoOfMkEqMk j t.arrow (by rw [Subobject.mk_arrow,tj])
  have h' : IsSES (Subobject.ofLE s t st) (s.gradeπ t) :=
    (Subobject.gradeSC_shortExact st).ses
  exact ⟨(h.isCokernel.coconePointUniqueUpToIso (cokernelIsCokernel _)) ≪≫
    cokernel.mapIso _ _ a b (by rw [← cancel_mono t.arrow]; simp [a,b,eq]) ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso h'.isCokernel⟩

lemma pure (U : Glass A) : (K.view U).Pure where
  rat h := K.rational h.primal
  pay h := congrArg _ (K.cutDeg_eq h.primal)
  grade {x y} h := by
    have h' : Band (K.view U x) (K.view U y) :=
      ⟨K.rational h.lo.primal,K.rational h.hi.primal,(K.view U).mono h.le⟩
    have le := h.hi.primal.sat_mono h.lo.primal h.le
    have ses : IsSES (Subobject.ofLE _ _ le) ((sat (pr y)).gradeπ (sat (pr x))) :=
      (Subobject.gradeSC_shortExact le).ses
    have := h.bundle
    obtain ⟨e⟩ : Nonempty (K.out (layer x y) ≅ layer (K.view U x) (K.view U y)) :=
      graded (K.saturate h.hi.primal) (K.saturate h.lo.primal)
        (h'.hi.primal.sat_mono h'.lo.primal h'.le)
        (K.ses ses) (by rw [← K.comp,Subobject.ofLE_arrow])
    rw [← h.calls, ← h'.calls, ← K.calls]
    exact funext (H0_iso e.symm)

def amp (U : Glass A) : Amp U r.arith :=
  ⟨K.room U,K.view U,K.top,K.pure U⟩

end Cooler
end BSD.P2.Edges.Opp.Boost

end OAI.NumberTheory.BirchSwinnertonDyer
