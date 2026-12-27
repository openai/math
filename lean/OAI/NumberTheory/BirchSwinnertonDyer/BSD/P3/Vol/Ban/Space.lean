module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


namespace Ban

variable {X Y Z : Ban 𝕜 P}

/-- Kernel subspace. -/
def ker [P.Saturated] (f : X ⟶ Y) : X.Space where
  sub := kernelSubobject f.hom
  stable := by rw [← Subobject.pull_bot]; exact Stable.bot.pull f
  closed := (continuous f.hom).isClosed_kernel

namespace Space

/-- Forward image, including closure. -/
def push (f : X ⟶ Y) (S : X.Space) : Y.Space :=
  .cl _ (S.stable.push f)

/-- Inverse image. -/
def pull [P.Saturated] (f : X ⟶ Y) (S : Y.Space) : X.Space where
  sub := S.sub.pull f.hom
  stable := S.stable.pull f
  closed := S.closed.pull (continuous f.hom)

/-- Lift through a closed subspace. -/
def lift (S : X.Space) (f : Y ⟶ X) (h : range f ≤ S) : Y ⟶ S.obj :=
  ⟨S.sub.factorThru f.hom (Subobject.image_le_iff.mp (range_le.mp h)),
   S.ι.linear.cancel_mono (by rw [ι_hom, Subobject.factorThru_arrow]; exact f.linear)⟩

@[reassoc (attr := simp)]
theorem lift_ι (S : X.Space) (f : Y ⟶ X) (h) : S.lift f h ≫ S.ι = f :=
  hom_ext (Subobject.factorThru_arrow _ _ (Subobject.image_le_iff.mp (range_le.mp h)))

theorem lift_real (S : X.Space) (f : Y ⟶ X) (h) :
    (S.lift f h).real = S.real.lift f.real h := rfl

def inclusion {S T : X.Space} (h : S ≤ T) : S.obj ⟶ T.obj := T.lift S.ι (by simpa)

@[reassoc (attr := simp)]
theorem inclusion_ι {S T : X.Space} (h : S ≤ T) : inclusion h ≫ T.ι = S.ι :=
  lift_ι ..

instance {S T : X.Space} (h : S ≤ T) : Mono (inclusion h) :=
  have : Mono (inclusion h ≫ T.ι) := by rw [inclusion_ι]; infer_instance
  mono_of_mono _ T.ι

theorem sub_push (f : X ⟶ Y) (S : X.Space) :
    (S.push f).sub = Y.gauge.closure (S.sub.push f.hom) := rfl

theorem part_push (f : X ⟶ Y) (S : X.Space) :
    (S.push f).part = Y.gauge.cl (S.part.image f.hom) := by
  rw [part, sub_push, Balls.part_closure, Subobject.part_push]

theorem push_le {f : X ⟶ Y} {S : X.Space} {T : Y.Space} :
    S.push f ≤ T ↔ S.sub.push f.hom ≤ T.sub := cl_le _

theorem push_le_iff {f : X ⟶ Y} {S : X.Space} {T : Y.Space} :
    S.push f ≤ T ↔ S.part ≤ T.part.preimage f.hom := by
  rw [push_le, ← Subobject.part_le_iff, Subobject.part_push, Part.image_le_iff_le_preimage]

@[simp] theorem push_top (f : X ⟶ Y) : push f ⊤ = range f := by
  apply ext
  rw [sub_push, sub_top, Subobject.push_top]; rfl

theorem range_ι_comp (S : X.Space) (f : X ⟶ Y) : range (S.ι ≫ f) = S.push f := rfl

@[simp] theorem push_id (S : X.Space) : S.push (𝟙 X) = S := by
  apply ext
  rw [sub_push, id_hom, Subobject.push_id, S.closed.closure_eq]

theorem push_mono (f : X ⟶ Y) : Monotone (push f) :=
  fun _ _ h => Y.gauge.closure_mono (Subobject.push_mono _ h)

theorem push_le_range (f : X ⟶ Y) (S : X.Space) : S.push f ≤ range f := by
  simpa using push_mono f (show S ≤ ⊤ from le_top)

/-- Restrict to subspaces. -/
def restrict (f : X ⟶ Y) {S : X.Space} {T : Y.Space} (h : S.push f ≤ T) :
    S.obj ⟶ T.obj := T.lift (S.ι ≫ f) h

@[reassoc (attr := simp)]
theorem restrict_ι (f : X ⟶ Y) {S : X.Space} {T : Y.Space} (h : S.push f ≤ T) :
    restrict f h ≫ T.ι = S.ι ≫ f := lift_ι ..

@[simp] theorem push_real (f : X ⟶ Y) (S : X.Space) :
    (S.push f).real = S.real.push f.real := rfl

variable [P.Saturated]

theorem sub_pull (f : X ⟶ Y) (T : Y.Space) :
    (T.pull f).sub = T.sub.pull f.hom := rfl

theorem part_pull (f : X ⟶ Y) (T : Y.Space) :
    (T.pull f).part = T.part.preimage f.hom := Subobject.part_pull _ _

@[simp] theorem pull_bot (f : X ⟶ Y) : pull f ⊥ = ker f := by
  apply ext
  rw [sub_pull, sub_bot, Subobject.pull_bot]; rfl

@[simp] theorem pull_id (S : X.Space) : S.pull (𝟙 X) = S :=
  ext (Subobject.pull_id _)

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (T : Z.Space) :
    T.pull (f ≫ g) = (T.pull g).pull f := ext (Subobject.pull_comp ..)

@[simp] theorem pull_real (f : X ⟶ Y) (S : Y.Space) :
    (S.pull f).real = S.real.pull f.real := rfl

theorem push_le_iff_le_pull {f : X ⟶ Y} {S : X.Space} {T : Y.Space} :
    S.push f ≤ T ↔ S ≤ T.pull f := push_le.trans Subobject.push_le_iff_le_pull

theorem gc (f : X ⟶ Y) : GaloisConnection (push f) (pull f) :=
  fun _ _ => push_le_iff_le_pull

theorem pull_mono (f : X ⟶ Y) : Monotone (pull f) := (gc f).monotone_u

theorem push_pull_le (f : X ⟶ Y) (T : Y.Space) : (T.pull f).push f ≤ T :=
  (gc f).l_u_le _

theorem le_pull_push (f : X ⟶ Y) (S : X.Space) : S ≤ (S.push f).pull f :=
  (gc f).le_u_l _

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S : X.Space) :
    S.push (f ≫ g) = (S.push f).push g :=
  eq_of_forall_ge_iff fun _ => by simp only [push_le_iff_le_pull, pull_comp]

omit [P.Saturated] in
@[simp] theorem push_bot (f : X ⟶ Y) : push f ⊥ = ⊥ := by
  apply ext
  rw [sub_push, sub_bot, Subobject.push_bot, Y.gauge.isClosed_bot.closure_eq, sub_bot]

@[simp] theorem pull_top (f : X ⟶ Y) : pull f ⊤ = ⊤ := (gc f).u_top

theorem push_sup (f : X ⟶ Y) (S S' : X.Space) :
    (S ⊔ S').push f = S.push f ⊔ S'.push f := (gc f).l_sup

theorem pull_inf (f : X ⟶ Y) (T T' : Y.Space) :
    (T ⊓ T').pull f = T.pull f ⊓ T'.pull f := (gc f).u_inf

theorem push_iSup {I : Sort*} (f : X ⟶ Y) (S : I → X.Space) :
    (⨆ i, S i).push f = ⨆ i, (S i).push f := (gc f).l_iSup

theorem pull_iInf {I : Sort*} (f : X ⟶ Y) (T : I → Y.Space) :
    (⨅ i, T i).pull f = ⨅ i, (T i).pull f := (gc f).u_iInf

@[simp] theorem ocost_ι (S : X.Space) : ocost S.ι 0 = 0 := by
  rw [ocost_eq_zero_iff, Real.exp_zero, image_ball]; exact inf_le_right

@[simp] theorem ocost_comp_ι (S : X.Space) (f : Y ⟶ S.obj) (t : ℝ) :
    ocost (f ≫ S.ι) t = ocost f t := by
  rw [ocost_preimage, ocost_preimage]; rfl

@[simp] theorem ocost_lift (S : X.Space) (f : Y ⟶ X) (h) (t : ℝ) :
    ocost (S.lift f h) t = ocost f t := by rw [← ocost_comp_ι, lift_ι]

@[simp] theorem ocost_inclusion {S T : X.Space} (h : S ≤ T) :
    ocost (inclusion h) 0 = 0 := by rw [← ocost_comp_ι, inclusion_ι, ocost_ι]

theorem ocost_ι_comp (S : X.Space) (f : X ⟶ Y) (t : ℝ) :
    ocost (S.ι ≫ f) t ≤ ocost f t := by simpa using ocost_comp S.ι f 0 t

theorem ocost_restrict (f : X ⟶ Y) {S : X.Space} {T : Y.Space}
    (h : S.push f ≤ T) (t : ℝ) :
    ocost (restrict f h) t ≤ ocost f t := by
  rw [← ocost_comp_ι, restrict_ι]
  exact S.ocost_ι_comp ..

end Space

variable [P.Saturated]

@[simp] theorem ker_real (f : X ⟶ Y) : ker f.real = (ker f).real := rfl

theorem sub_ker (f : X ⟶ Y) : (ker f).sub = kernelSubobject f.hom := rfl

theorem part_ker (f : X ⟶ Y) : (ker f).part = Part.preimage ⊥ f.hom :=
  Subobject.part_kernel _

@[simp] theorem part_ker_iff (f : X ⟶ Y) {U : P.C} (x : X.obj U) :
    (ker f).part x ↔ f.hom x = 0 := by rw [part_ker]; rfl

theorem ker_comp (f : X ⟶ Y) (g : Y ⟶ Z) : ker (f ≫ g) = (ker g).pull f := by
  simp only [← Space.pull_bot, Space.pull_comp]

theorem range_comp (f : X ⟶ Y) (g : Y ⟶ Z) : range (f ≫ g) = (range f).push g := by
  simp only [← Space.push_top, Space.push_comp]

theorem range_le_ker_iff {f : X ⟶ Y} {g : Y ⟶ Z} :
    range f ≤ ker g ↔ f ≫ g = 0 := by
  rw [range_le, sub_ker, Subobject.image_le_kernel_iff]
  exact ⟨fun h => hom_ext h, fun h => congrArg Hom.hom h⟩

theorem le_ker_iff {S : X.Space} {f : X ⟶ Y} :
    S ≤ ker f ↔ S.ι ≫ f = 0 := by rw [← range_le_ker_iff, Space.range_ι]

@[reassoc (attr := simp)] theorem ker_ι_comp (f : X ⟶ Y) : (ker f).ι ≫ f = 0 :=
  le_ker_iff.mp le_rfl

def kerLift (f : X ⟶ Y) (g : Z ⟶ X) (h : g ≫ f = 0) : Z ⟶ (ker f).obj :=
  (ker f).lift g (range_le_ker_iff.mpr h)

@[reassoc (attr := simp)]
theorem kerLift_ι (f : X ⟶ Y) (g : Z ⟶ X) (h) :
    kerLift f g h ≫ (ker f).ι = g := Space.lift_ι ..

@[simp] theorem ocost_kerLift (f : X ⟶ Y) (g : Z ⟶ X) (h) (t : ℝ) :
    ocost (kerLift f g h) t = ocost g t := by simp [kerLift]

def kerIsLimit (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι _ (ker_ι_comp f)) :=
  KernelFork.IsLimit.ofι' _ _ (fun g h => ⟨kerLift f g h, kerLift_ι ..⟩)

instance : HasKernels (Ban 𝕜 P) where
  has_limit f := ⟨⟨⟨_, kerIsLimit f⟩⟩⟩

def kerIsLimit_hom (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (ker f).ι.hom
      (show (ker f).ι.hom ≫ f.hom = 0 from congrArg Hom.hom (ker_ι_comp f))) :=
  KernelFork.IsLimit.ofι' _ _ (fun g h =>
    have hf : (ker f).sub.Factors g :=
      Subobject.image_le_iff.mp (Subobject.image_le_kernel_iff.mpr h)
    ⟨(ker f).sub.factorThru g hf, Subobject.factorThru_arrow _ _ hf⟩)

instance (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) (forget 𝕜 P) :=
  preservesLimit_of_preserves_limit_cone (kerIsLimit f)
    ((isLimitMapConeForkEquiv' _ _).symm (kerIsLimit_hom f))

instance (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) (forgetReal 𝕜 P) :=
  preservesLimit_of_preserves_limit_cone (kerIsLimit f)
    ((isLimitMapConeForkEquiv' _ _).symm (kerIsLimit f.real))

omit [P.Saturated] in
theorem range_eq_bot_iff {f : X ⟶ Y} : range f = ⊥ ↔ f = 0 := by
  rw [← le_bot_iff, range_le, Space.sub_bot, le_bot_iff,
    Subobject.image_eq_bot_iff]
  exact ⟨fun h => hom_ext h, fun h => congrArg Hom.hom h⟩

omit [P.Saturated] in
@[simp] theorem range_zero : range (0 : X ⟶ Y) = ⊥ := range_eq_bot_iff.mpr rfl

theorem ker_eq_bot_of_mono (f : X ⟶ Y) [Mono f] : ker f = ⊥ := by
  have h : (ker f).ι = 0 := by rw [← cancel_mono f, ker_ι_comp, zero_comp]
  rw [← Space.range_ι (ker f), h, range_zero]

instance (f : X ⟶ Y) [Mono f] : Mono f.hom :=
  Subobject.kernel_eq_bot_iff.mp (by rw [← sub_ker, ker_eq_bot_of_mono, Space.sub_bot])

instance : (forget 𝕜 P).PreservesMonomorphisms where
  preserves f _ := inferInstanceAs (Mono f.hom)

theorem mono_hom_iff (f : X ⟶ Y) : Mono f.hom ↔ Mono f :=
  ⟨(forget 𝕜 P).mono_of_mono_map, fun _ => inferInstance⟩

theorem ker_eq_bot_iff {f : X ⟶ Y} : ker f = ⊥ ↔ Mono f := by
  refine ⟨fun h => (mono_hom_iff _).mp (Subobject.kernel_eq_bot_iff.mp ?_),
    fun _ => ker_eq_bot_of_mono f⟩
  rw [← sub_ker, h, Space.sub_bot]

instance (f : X ⟶ Y) [Mono f] : Mono f.real :=
  (mono_hom_iff _).mp (show Mono f.hom by infer_instance)

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
