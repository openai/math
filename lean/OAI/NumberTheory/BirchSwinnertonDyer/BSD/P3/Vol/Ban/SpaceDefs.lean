module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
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

variable {X Y : Ban 𝕜 P} {U : P.C}

/-- Linear subspace condition on a subgroup. -/
def Stable (X : Ban 𝕜 P) (S : Subobject X.obj) : Prop :=
  ∀ a, S.push (X.scalar a) ≤ S

/-- Closed linear subspaces. -/
structure Space (X : Ban 𝕜 P) where
  sub : Subobject X.obj
  stable : X.Stable sub
  closed : X.gauge.IsClosed sub

namespace Stable

variable {S : Subobject X.obj}

theorem iff : X.Stable S ↔ ∀ ⦃U⦄ (a : 𝕜) ⦃x : X.obj U⦄, S.part x → S.part (X.scalar a x) := by
  simp only [Stable, ← Subobject.part_le_iff, Subobject.part_push,
    Part.image_le_iff_le_preimage]
  exact ⟨fun h _ a _ hx => h a hx, fun h a _ => h a⟩

theorem scalar_mem (h : X.Stable S) (a : 𝕜) {x : X.obj U} (hx : S.part x) :
    S.part (X.scalar a x) := iff.mp h a hx

theorem pull {T : Subobject Y.obj} (h : Y.Stable T) (f : X ⟶ Y) :
    X.Stable (T.pull f.hom) := by
  rw [iff, Subobject.part_pull]
  simp only [Part.preimage_apply, Hom.apply_scalar]
  exact fun _ a _ hx => h.scalar_mem a hx

theorem push (h : X.Stable S) (f : X ⟶ Y) : Y.Stable (S.push f.hom) := by
  intro a
  rw [← Subobject.push_comp, ← f.comm, Subobject.push_comp]
  exact Subobject.push_mono _ (h a)

theorem closure (h : X.Stable S) : X.Stable (X.gauge.closure S) := by
  intro a
  by_cases ha : a = 0
  · simp [ha]
  have na := norm_pos_iff.mpr ha
  rw [← Subobject.part_le_iff, Subobject.part_push, Balls.part_closure]
  refine le_iInf fun r => le_iInf fun hr => ?_
  refine (Part.image_mono _ (X.gauge.cl_le _ (div_pos hr na))).trans ?_
  rw [Part.image_add, X.gauge.image_ball_scalar, mul_div_cancel₀ _ na.ne', ← Subobject.part_push]
  exact add_le_add (Subobject.part_mono (h a)) le_rfl

theorem top : X.Stable ⊤ := fun _ => le_top
theorem bot : X.Stable ⊥ := fun _ => by simp

theorem sup {T} (hS : X.Stable S) (hT : X.Stable T) : X.Stable (S ⊔ T) := by
  intro a; rw [Subobject.push_sup]; exact sup_le_sup (hS a) (hT a)

theorem iSup {ι : Sort*} {S : ι → Subobject X.obj} (hS : ∀ i, X.Stable (S i)) :
    X.Stable (⨆ i, S i) := by
  intro a; rw [Subobject.push_iSup]; exact iSup_mono fun i => hS i a

end Stable

namespace Space

@[ext] theorem ext {S T : X.Space} (h : S.sub = T.sub) : S = T := by
  cases S; cases T; cases h; rfl

abbrev part (S : X.Space) := S.sub.part

instance : PartialOrder X.Space := .lift sub fun _ _ => ext

@[simp] theorem sub_le_sub {S T : X.Space} : S.sub ≤ T.sub ↔ S ≤ T := Iff.rfl
@[simp] theorem part_le_part {S T : X.Space} : S.part ≤ T.part ↔ S ≤ T :=
  Subobject.part_le_iff

/-- Closure of a vector subspace. -/
def cl (A : Subobject X.obj) (hA : X.Stable A) : X.Space where
  sub := X.gauge.closure A
  stable := hA.closure
  closed := X.gauge.isClosed_closure _

@[simp] theorem sub_cl (A : Subobject X.obj) (hA) :
    (cl A hA : X.Space).sub = X.gauge.closure A := rfl

theorem cl_le {A : Subobject X.obj} (hA) {S : X.Space} :
    cl A hA ≤ S ↔ A ≤ S.sub := S.closed.closure_le_iff

@[simp] theorem cl_sub (S : X.Space) : cl S.sub S.stable = S :=
  ext S.closed.closure_eq

/-- Generated closed subspace. -/
def span (A : Subobject X.obj) : X.Space :=
  cl (⨆ a, A.push (X.scalar a)) (by
    intro b; rw [Subobject.push_iSup]
    refine iSup_le fun a => ?_
    rw [← Subobject.push_comp, ← Scalars.mul]
    exact le_iSup (fun c => A.push (X.scalar c)) _)

theorem span_le {A : Subobject X.obj} {S : X.Space} : span A ≤ S ↔ A ≤ S.sub := by
  rw [span, cl_le, iSup_le_iff]
  exact ⟨fun h => by simpa using h 1, fun h a => (Subobject.push_mono _ h).trans (S.stable a)⟩

theorem le_span (A : Subobject X.obj) : A ≤ (span A : X.Space).sub :=
  span_le.mp le_rfl

def gi : GaloisInsertion span (sub (X := X)) where
  choice A h := ⟨A, by rw [← h.antisymm (le_span _)]; exact stable _,
    by rw [← h.antisymm (le_span _)]; exact closed _⟩
  gc _ _ := span_le
  le_l_u _ := le_span _
  choice_eq A h := ext (le_span _ |>.antisymm h)

instance : CompleteLattice X.Space := gi.liftCompleteLattice
instance : Inhabited X.Space := ⟨⊥⟩

@[simp] theorem span_sub (S : X.Space) : span S.sub = S := gi.l_u_eq _

theorem span_eq_cl {A : Subobject X.obj} (h : X.Stable A) : span A = cl A h :=
  eq_of_forall_ge_iff fun _ => by rw [span_le, cl_le]

theorem sub_span {A : Subobject X.obj} (h : X.Stable A) :
    (span A : X.Space).sub = X.gauge.closure A := by rw [span_eq_cl h]; rfl

@[simp] theorem sub_top : (⊤ : X.Space).sub = ⊤ := rfl

@[simp] theorem sub_inf (S T : X.Space) : (S ⊓ T).sub = S.sub ⊓ T.sub := rfl

@[simp] theorem sub_bot : (⊥ : X.Space).sub = ⊥ := by
  rw [← gi.gc.l_bot, sub_span .bot]
  exact X.gauge.isClosed_bot.closure_eq

theorem sub_sup (S T : X.Space) :
    (S ⊔ T).sub = X.gauge.closure (S.sub ⊔ T.sub) := by
  rw [← gi.l_sup_u, sub_span (S.stable.sup T.stable)]

theorem sub_iSup {ι : Sort*} (S : ι → X.Space) :
    (⨆ i, S i).sub = X.gauge.closure (⨆ i, (S i).sub) := by
  rw [← gi.l_iSup_u, sub_span (.iSup fun i => (S i).stable)]

theorem sub_iInf {ι : Sort*} (S : ι → X.Space) :
    (⨅ i, S i).sub = ⨅ i, (S i).sub := gi.gc.u_iInf

@[simp] theorem part_top : (⊤ : X.Space).part = ⊤ := Subobject.part_top
@[simp] theorem part_bot : (⊥ : X.Space).part = ⊥ := by simp [part]

theorem part_inf (S T : X.Space) : (S ⊓ T).part = S.part ⊓ T.part :=
  Subobject.part_inf ..

theorem part_sup (S T : X.Space) : (S ⊔ T).part = X.gauge.cl (S.part + T.part) := by
  simp only [part, sub_sup, Balls.part_closure, Subobject.part_sup]

theorem part_iInf {ι : Sort*} (S : ι → X.Space) :
    (⨅ i, S i).part = ⨅ i, (S i).part := by
  simp only [part, sub_iInf, Subobject.part_iInf]

theorem part_iSup {ι : Sort*} (S : ι → X.Space) (hd : Directed (· ≤ ·) S) :
    (⨆ i, S i).part = X.gauge.cl (⨆ i, (S i).part) := by
  simp only [part, sub_iSup, Balls.part_closure]
  rw [Subobject.part_iSup _ hd]

variable (S : X.Space)

/-- Banach structure on the subspace itself. -/
@[instance_reducible]
def obj : Ban 𝕜 P where
  obj := S.sub
  gauge := X.gauge.induced S.sub.arrow (by simpa using S.closed)
    (X.scalar.ofMono S.sub.arrow
      (fun a => Subobject.subRestrict _ (S.stable a))
      (fun a => Subobject.subRestrict_arrow _ (S.stable a)))
    (fun a => Subobject.subRestrict_arrow _ (S.stable a))

/-- Inclusion. -/
def ι : S.obj ⟶ X := ⟨S.sub.arrow, fun a => Subobject.subRestrict_arrow _ (S.stable a)⟩

@[simp] theorem obj_obj : S.obj.obj = S.sub := rfl
theorem ι_hom : S.ι.hom = S.sub.arrow := rfl
theorem obj_ball (r : ℝ) : S.obj.ball r = (X.ball r).preimage S.ι.hom := rfl
theorem image_ball (r : ℝ) : (S.obj.ball r).image S.ι.hom = S.part ⊓ X.ball r :=
  Part.image_preimage _ _

instance : Mono S.ι.hom := inferInstanceAs (Mono S.sub.arrow)
instance : Mono S.ι :=
  (forget 𝕜 P).mono_of_mono_map (show Mono S.ι.hom from inferInstance)

@[simp] theorem mk_ι : Subobject.mk S.ι.hom = S.sub := Subobject.mk_arrow _
@[simp] theorem image_ι : imageSubobject S.ι.hom = S.sub := by
  rw [← Subobject.push_top, ι_hom, Subobject.push_arrow_top]

theorem part_iff (x : X.obj U) :
    S.part x ↔ ∃ y : S.obj.obj U, S.ι.hom y = x := S.sub.part_apply x

@[simp] theorem part_ι (x : S.obj.obj U) : S.part (S.ι.hom x) := S.sub.arrow_part _

abbrev rank := S.obj.rank
protected abbrev dim := S.obj.dim
protected abbrev Finite := S.obj.Finite

theorem rank_le : S.rank ≤ X.rank :=
  iInf_mono fun _ => iInf_mono fun _ =>
    ENNReal.div_le_div_right (h_preimage_le _ _ S.ι.hom) _

/-- Restriction to real, on subspaces. -/
@[instance_reducible]
def real : X.real.Space where
  sub := S.sub
  stable a := S.stable a
  closed := S.closed

@[simp] theorem real_sub : S.real.sub = S.sub := rfl
@[simp] theorem real_obj : S.real.obj = S.obj.real := rfl
@[simp] theorem real_rank : S.real.rank = S.rank := rfl
@[simp] theorem real_dim : S.real.dim = S.dim := rfl
@[simp] theorem real_finite_iff : S.real.Finite ↔ S.Finite := Iff.rfl
theorem real_ι : S.real.ι = S.ι.real := rfl

@[simp] theorem real_le_real (T : X.Space) : S.real ≤ T.real ↔ S ≤ T := Iff.rfl
@[simp] theorem top_real : (⊤ : X.Space).real = ⊤ := rfl
@[simp] theorem bot_real : (⊥ : X.Space).real = ⊥ := ext (by simp)
@[simp] theorem inf_real (T : X.Space) : (S ⊓ T).real = S.real ⊓ T.real := rfl
@[simp] theorem sup_real (T : X.Space) : (S ⊔ T).real = S.real ⊔ T.real :=
  ext (by rw [real_sub, sub_sup, sub_sup]; rfl)

theorem iInf_real {I : Sort*} (T : I → X.Space) :
    (⨅ i, T i).real = ⨅ i, (T i).real :=
  ext (by rw [real_sub, sub_iInf, sub_iInf]; rfl)

theorem iSup_real {I : Sort*} (T : I → X.Space) :
    (⨆ i, T i).real = ⨆ i, (T i).real :=
  ext (by rw [real_sub, sub_iSup, sub_iSup]; rfl)

end Space

/-- Closure of the image of an arrow. -/
def range (f : X ⟶ Y) : Y.Space :=
  .cl (imageSubobject f.hom) (by rw [← Subobject.push_top]; exact Stable.top.push f)

theorem sub_range (f : X ⟶ Y) :
    (range f).sub = Y.gauge.closure (imageSubobject f.hom) := rfl

theorem part_range (f : X ⟶ Y) :
    (range f).part = Y.gauge.cl ((⊤ : X.obj.Part).image f.hom) := by
  rw [Space.part, sub_range, Balls.part_closure, Subobject.part_image]

theorem range_le {f : X ⟶ Y} {S : Y.Space} :
    range f ≤ S ↔ imageSubobject f.hom ≤ S.sub := Space.cl_le _

theorem image_le_range (f : X ⟶ Y) : imageSubobject f.hom ≤ (range f).sub :=
  range_le.mp le_rfl

theorem range_le_iff {f : X ⟶ Y} {S : Y.Space} :
    range f ≤ S ↔ ∀ ⦃U⦄ (x : X.obj U), S.part (f.hom x) := by
  rw [range_le, ← Subobject.part_le_iff, Subobject.part_image, Part.image_le_iff_le_preimage]
  exact ⟨fun h _ _ => h trivial, fun h _ x _ => h x⟩

@[simp] theorem mem_range (f : X ⟶ Y) (x : X.obj U) : (range f).part (f.hom x) :=
  range_le_iff.mp le_rfl x

@[simp] theorem range_real (f : X ⟶ Y) : range f.real = (range f).real := rfl

/-- Rank of an arrow, i.e. real dimension of the closed range. -/
def rk (f : X ⟶ Y) : ℝ≥0∞ := (range f).rank

@[simp] theorem rk_real (f : X ⟶ Y) : rk f.real = rk f := rfl

theorem rk_le (f : X ⟶ Y) : rk f ≤ Y.rank := (range f).rank_le

@[simp] theorem Space.range_ι (S : X.Space) : range S.ι = S := by
  apply Space.ext
  rw [sub_range, Space.image_ι, S.closed.closure_eq]

@[simp] theorem Space.rk_ι (S : X.Space) : rk S.ι = S.rank := by simp [rk]

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
