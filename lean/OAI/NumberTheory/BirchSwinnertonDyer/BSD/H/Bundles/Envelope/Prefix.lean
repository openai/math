module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Interval.IntervalCategory
import Mathlib.CategoryTheory.Preadditive.LeftExact


@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}

namespace Interval

variable (A B : Interval s)

/-- Unshifted degree on lifted cuts. -/
def raw (u : Subobject A.g) : WithBot ℝ := s.degree A.a (A.lift u)

/-- Graph criterion in terms of lifts of two graphs. -/
lemma integral_raw (f : A.g ⟶ B.g) :
    Integral A B f ↔ (A.add B).raw (graphSub 0) ≤ (A.add B).raw (graphSub f) := by
  rw [Integral, ← (A.zero_integral B).dg_graph]
  rw [← WithBot.add_le_add_iff_right (A.add B).bot, dg_add, dg_add]
  rfl

end Interval

namespace Band

variable (A B : Band s) (u : Subobject A.g)

@[instance_reducible]
def pre : Band s where
  r := A.r
  a := A.a
  g := u
  m := pullback u.arrow A.q
  i := pullback.snd _ _ ≫ A.i
  q := pullback.fst _ _

lemma pre_lift (v) :
    (A.pre u).lift v = A.lift (v.push u.arrow) := by
  simp only [lift, pre, Subobject.push_comp,
    Subobject.push_pull_of_isPullback (IsPullback.of_hasPullback _ _)]

omit [Length G] in
private lemma pre_square {X Y Z M N : G} (i : X ⟶ Z) [Mono i] (q : Y ⟶ Z) (p : M ⟶ N) :
    IsPullback (biprod.map p (pullback.fst i q))
      (biprod.map (𝟙 _) (pullback.snd i q)) (biprod.map (𝟙 _) i) (biprod.map p q) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · ext <;> simp [pullback.condition]
  · intro _ _ _ _ h; exact (cancel_mono _).mp h
  · intro T a b h
    have h₁ : b ≫ biprod.fst ≫ p = a ≫ biprod.fst := by
      simpa using congrArg (· ≫ biprod.fst) h.symm
    have h₂ : (a ≫ biprod.snd) ≫ i = (b ≫ biprod.snd) ≫ q := by
      simpa using congrArg (· ≫ biprod.snd) h
    refine ⟨biprod.lift (b ≫ biprod.fst) (pullback.lift _ _ h₂), ?_, ?_⟩
    · ext <;> simp [h₁]
    · ext <;> simp

lemma pre_lift_add (v) :
    (B.add (A.pre u)).lift v = (B.add A).lift (v.push (biprod.map (𝟙 _) u.arrow)) := by
  have h : pack F B.i (pullback.snd u.arrow A.q ≫ A.i) =
      biprod.map (𝟙 _) (pullback.snd _ _) ≫ pack F B.i A.i := by
    ext <;> simp [pack]
  dsimp only [lift, add, pre]
  rw [h, Subobject.push_comp, Subobject.push_pull_of_isPullback (pre_square ..)]

@[instance_reducible]
def suf : Band s where
  r := A.r
  a := A.a
  g := u.quot
  m := A.m
  i := A.i
  q := A.q ≫ u.proj

lemma suf_lift (v) :
    (A.suf u).lift v = A.lift (v.pull u.proj) := by
  simp only [lift, suf, Subobject.pull_comp]

lemma suf_lift_add (v) :
    ((A.suf u).add B).lift v = (A.add B).lift (v.pull (biprod.map u.proj (𝟙 _))) := by
  have h : biprod.map (A.q ≫ u.proj) B.q =
      biprod.map A.q B.q ≫ biprod.map u.proj (𝟙 _) := by ext <;> simp
  dsimp only [lift, add, suf]
  rw [h, Subobject.pull_comp]

end Band

namespace Interval

variable (A B : Interval s) {u : Subobject A.g} (h : A.dg.Rat u)

/-- Prefix at a rational cut. -/
@[instance_reducible]
def pre (h : A.dg.Rat u) : Interval s where
  toBand := A.toBand.pre u
  bot := by rw [Band.pre_lift, Subobject.push_bot]; exact A.bot
  top := by rw [Band.pre_lift, Subobject.push_arrow_top]; exact (A.dg_rat _).mp h

/-- Suffix at a rational cut. -/
@[instance_reducible]
def suf (h : A.dg.Rat u) : Interval s where
  toBand := A.toBand.suf u
  bot := by rw [Band.suf_lift, Subobject.pull_proj_bot]; exact (A.dg_rat _).mp h
  top := by rw [Band.suf_lift, Subobject.pull_top]; exact A.top

lemma dg_pre (v) :
    (A.pre h).dg v = A.dg (v.push u.arrow) := by
  symm; apply dg_eq_of_push
  intro x; rw [← Band.pre_lift]; rfl

lemma dg_suf (v) :
    (A.suf h).dg v + A.dg u = A.dg (v.pull u.proj) := by
  apply WithBot.add_right_cancel A.bot
  rw [add_assoc, A.dg_add, A.dg_add]
  have p := (A.suf h).dg_add v
  dsimp only [suf] at p
  rw [Band.suf_lift, Band.suf_lift, Subobject.pull_proj_bot] at p
  exact p

lemma d_pre : (A.pre h).d = A.dg.val u := by
  rw [← WithBot.coe_eq_coe, coe_d, dg_pre, Subobject.push_arrow_top, h.coe]

lemma d_suf : A.d = (A.pre h).d + (A.suf h).d := by
  rw [d_pre, ← WithBot.coe_eq_coe, A.coe_d, WithBot.coe_add, h.coe, coe_d,
    add_comm, dg_suf, Subobject.pull_top]

lemma raw_graph_pre (f : B.g ⟶ u) :
    (B.add (A.pre h)).raw (graphSub f) = (B.add A).raw (graphSub (f ≫ u.arrow)) := by
  dsimp only [raw, add, pre]
  rw [Band.pre_lift_add, graph_after]; rfl

lemma raw_graph_suf (f : u.quot ⟶ B.g) :
    ((A.suf h).add B).raw (graphSub f) = (A.add B).raw (graphSub (u.proj ≫ f)) := by
  dsimp only [raw, add, suf]
  rw [Band.suf_lift_add, graph_before]; rfl

lemma integral_pre (f : B.g ⟶ u) :
    Integral B (A.pre h) f ↔ Integral B A (f ≫ u.arrow) := by
  rw [integral_raw, integral_raw, raw_graph_pre, raw_graph_pre, zero_comp]

lemma integral_suf (f : u.quot ⟶ B.g) :
    Integral (A.suf h) B f ↔ Integral A B (u.proj ≫ f) := by
  rw [integral_raw, integral_raw, raw_graph_suf, raw_graph_suf, comp_zero]

def inc : A.pre h ⟶ A :=
  ⟨u.arrow, by
    have k := (A.integral_pre _ h _).mp (id_integral _)
    rw [Category.id_comp] at k; exact k⟩

def quo : A ⟶ A.suf h :=
  ⟨u.proj, by
    have k := (A.integral_suf _ h _).mp (id_integral _)
    erw [Category.comp_id] at k; exact k⟩

lemma generic_inc : (generic s).map (A.inc h) = u.arrow := rfl

lemma generic_quo : (generic s).map (A.quo h) = u.proj := rfl

instance : Mono (A.inc h) :=
  (generic s).mono_of_mono_map (inferInstanceAs (Mono u.arrow))

variable {A B}

abbrev kerSet (f : A ⟶ B) : Subobject A.g :=
  kernelSubobject ((generic s).map f)

lemma rat_kerSet (f : A ⟶ B) : A.dg.Rat (kerSet f) :=
  (integral_map f).rat_kernel

lemma inc_zero (f : A ⟶ B) : A.inc (rat_kerSet f) ≫ f = 0 :=
  (generic s).map_injective (kernelSubobject_arrow_comp ((generic s).map f))

def incIsKernel (f : A ⟶ B) :
    IsLimit (KernelFork.ofι _ (inc_zero f)) := by
  refine KernelFork.IsLimit.ofι' _ _ fun {C} k hk => ?_
  have h : (kerSet f).Factors ((generic s).map k) :=
    kernelSubobject_factors _ _ (congrArg ((generic s).map) hk)
  refine ⟨⟨(kerSet f).factorThru _ h, ?_⟩, (generic s).map_injective ((kerSet f).factorThru_arrow _ h)⟩
  apply (A.integral_pre ..).mpr
  rw [Subobject.factorThru_arrow]
  exact integral_map _

instance : HasKernels (Interval s) := ⟨fun f => ⟨⟨⟨_, incIsKernel f⟩⟩⟩⟩

lemma generic_ker (f : A ⟶ B) :
    PreservesLimit (parallelPair f 0) (generic s) := by
  apply preservesLimit_of_preserves_limit_cone (incIsKernel f)
  refine (KernelFork.isLimitMapConeEquiv ..).symm ?_
  change IsLimit (KernelFork.ofι _ (kernelSubobject_arrow_comp ((generic s).map f)))
  exact KernelFork.IsLimit.ofι' _ _ fun k h =>
    ⟨_, Subobject.factorThru_arrow _ _ (kernelSubobject_factors _ k h)⟩

lemma d_kernel (f : A ⟶ B) :
    (kernel f).d = A.dg.val (kerSet f) :=
  (d_iso ((kernelIsKernel f).conePointUniqueUpToIso (incIsKernel f))).trans (A.d_pre (rat_kerSet f))

instance : HasFiniteLimits (Interval s) :=
  have : HasEqualizers (Interval s) := Preadditive.hasEqualizers_of_hasKernels
  hasFiniteLimits_of_hasEqualizers_and_finite_products

attribute [local instance] generic_ker in
instance : PreservesFiniteLimits (generic s) :=
  (generic s).preservesFiniteLimits_of_preservesKernels

/-- Degree bound, image form of the splitting inequality. -/
lemma split_bound (f : A ⟶ B) :
    ↑(A.d - (kernel f).d) ≤ B.dg (imageSubobject ((generic s).map f)) := by
  rw [d_kernel, (integral_map f).rat_image.le_iff, sub_le_iff_le_add']
  exact (integral_map f).split'

/-- Euler degree is nonnegative on generically surjective presentations. -/
lemma split_nonneg (f : A ⟶ B) (he : Epi ((generic s).map f)) :
    A.d - (kernel f).d ≤ B.d := by
  have b := split_bound f
  rw [Subobject.image_eq_top_iff.mpr he] at b
  exact B.dg.rat_top.le_iff.mp b

lemma d_kernel_quo :
    A.d - (kernel (A.quo h)).d = (A.suf h).d := by
  have k : kerSet (A.quo h) = u := by
    change kernelSubobject u.proj = _
    rw [← Subobject.pull_bot, Subobject.pull_proj_bot]
  rw [d_kernel, k, A.d_suf h, d_pre]
  exact add_sub_cancel_left ..

end Interval
end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
