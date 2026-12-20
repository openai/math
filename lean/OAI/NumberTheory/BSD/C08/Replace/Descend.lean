module

public import OAI.NumberTheory.BSD.C08.Replace.Period
public import OAI.NumberTheory.BSD.C08.Replace.Negative
public import OAI.NumberTheory.BSD.C08.Pose.Red
import OAI.NumberTheory.BSD.C08.Pose.Seg
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-!
# Descending diagram structure to intervals

* Form a Frame from two invariant cuts. Lift morphisms.
* Depth descends along two poses if both endpoints respected with equality.
* Frames inherit witnesses to the crossing property provided the endpoint
  cuts respect crossings. We keep Desc evidence linking the witness and
  original crossing. No uniqueness needed until passing to the limit.
* `Frame.Top.reduced`: canonical reductions satisfy period estimate inputs,
  including preimage property from clarity.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Function
namespace OAI.NumberTheory.BSD

variable {A : AC}

namespace AC

variable {B D X Y : A.Bundle}

private theorem clear_comap [A.Tensor] (v : A.Place) (t : ℝ)
    (f : B ⟶ᵦ D) (h : B.Neutral) {U : D.Cut} (hu : D.Clear U) :
    v.spec t B (f.fiber.comap U) = (f.red v t).comap (v.spec t D U) := by
  let g := D.proj U hu.good
  have ker : g.fiber.ker = U := U.ker_proj
  rw [← ker, v.spec_ker _ g (g.isStrict_semistable hu.neutral hu.quot)]
  have e := v.spec_ker t (g ∘ᵦ f) ((g ∘ᵦ f).isStrict_semistable h hu.quot)
  rw [Bundle.Hom.comp_obj, AddFun.map_comp] at e
  exact e

theorem Bundle.Pose.Desc.depth [SharpAPI] {P : B.Pose X} {Q : D.Pose Y}
    {f g} (d : P.Desc Q f g) {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
    (hl : f.fiber.map P.lo = Q.lo) (hh : f.fiber.map P.hi = Q.hi) :
    g.Depth v lo hi := by
  obtain ⟨j, π, ι⟩ := d.square
  have hg := d.fiber.bijective hf.bijective.1 hl hh
  refine Hom.Depth.depth_sub (f := j) ?_
    P.injective P.strict Q.injective Q.strict hg ι.symm
  refine hf.depth_quot P.surjective Q.surjective ⟨?_, ?_⟩ π.symm
  · have e : (j ∘ᵦ P.π).fiber.ker = P.π.fiber.ker := by
      rw [← π, Hom.comp_fiber, Obj.Hom.ker_comp, P.ker_π, Q.ker_π,
        ← hl, Obj.Hom.comap_map_of_injective hf.bijective.1]
    refine Obj.Hom.ker_eq_bot.mp (le_bot_iff.mp fun x hx => ?_)
    obtain ⟨a,rfl⟩ := P.fiber_surjective x
    exact Obj.Cut.mem_bot.mpr (Obj.Hom.mem_ker.mp (e.le hx))
  · have h : Surjective (j ∘ᵦ P.π).fiber := by
      rw [← π]
      exact Q.fiber_surjective.comp hf.bijective.2
    exact Surjective.of_comp (g := P.π.fiber) h

end AC

namespace C08.Replace.Frame
open AC

variable {pr : Set Nat.Primes} {X Y : RDiag A pr} {c : ℝ}

theorem build (c : ℝ) (L U : ∀ v, (X.obj v).Cut)
    (le : ∀ v, L v ≤ U v)
    (lg : ∀ v, (X.obj v).Good (L v))
    (ug : ∀ v, (X.obj v).Good (U v))
    (hl : ∀ {v w} (e : REdge pr v w), (X.map e).fiber.map (L v) ≤ L w)
    (hu : ∀ {v w} (e : REdge pr v w), (X.map e).fiber.map (U v) ≤ U w) :
    ∃ Y, ∃ F : Frame X Y c,
      (∀ v, (F.pose v).lo = L (move c v)) ∧
      (∀ v, (F.pose v).hi = U (move c v)) := by
  let Z v := (X.obj v).interval _ _ (lg v) (ug v)
  let P v : (X.obj v).Pose (Z v) := (X.obj v).seg _ _ _ _ (le v)
  have a {v w} (e : REdge pr v w) : (P v).Adm (P w) (X.map e) := by
    constructor
    · simpa only [P, Bundle.seg_lo] using hl e
    · simpa only [P, Bundle.seg_hi] using hu e
  let Y : RDiag A pr := ⟨fun v => Z (move c v), fun e => (P _).desc _ _ (a (step c e))⟩
  exact ⟨Y, ⟨fun _ => P _, fun _ => Bundle.Pose.desc_spec ..⟩,
    fun _ => Bundle.seg_lo _ _ _ _ _ (le _), fun _ => Bundle.seg_hi _ _ _ _ _ (le _)⟩

variable (F : Frame X Y c)

theorem arrow {X' Y' : RDiag A pr} (F' : Frame X' Y' c) (f : X ⟶ᴰ X')
    (h : ∀ v, (F.pose v).Adm (F'.pose v) (f.app (move c v))) :
    ∃ g : Y ⟶ᴰ Y', ∀ v, (F.pose v).Desc (F'.pose v) (f.app (move c v)) (g.app v) := by
  choose g d using fun v => (F.pose v).exists_desc _ _ (h v)
  refine ⟨⟨g, fun e => ((d _).comp (F.desc e)).unique ?_⟩, d⟩
  rw [f.natural]
  exact (F'.desc _).comp (d _)

/-- A crossing on Y descending from the chosen crossing on X. -/
@[expose] def CrossDesc (v : A.BarePlace) (t : ℝ) (B C : Box) : Prop :=
  ∃ f, Y.IsCross v t B C f ∧ ∀ w,
    ((F.slot B w).red v t).Desc ((F.slot C w).red v t) (X.cross v t B C (w+c)) (f w)

theorem CrossDesc.has {v t B C} {F : Frame X Y c} (h : F.CrossDesc v t B C) :
    Y.HasCross v t B C :=
  h.choose_spec.1.has

private theorem comm {D : Stage} {A B U W : D.Obj} {P : A.Pose U} {Q : B.Pose W}
    {f g f' g'} (d : P.Desc Q f g) (d' : P.Desc Q f' g') (e : f = f') : g = g' :=
  d.unique (e ▸ d')

theorem crossDesc {v t B C} (hx : X.HasCross v t B C)
    (h : ∀ w, ((F.slot B w).red v t).Adm ((F.slot C w).red v t) (X.cross v t B C (w+c))) :
    F.CrossDesc v t B C := by
  have d := fun w => Obj.Pose.desc_spec _ _ _ (h w)
  refine ⟨_, ⟨?_, ?_⟩, d⟩
  · intro w
    exact comm ((d w).comp ((F.eval B w).red ..)) ((F.eval C w).red ..) (hx.eval _)
  · intro p a b hab
    exact comm ((d b).comp ((F.srad B p hab).red ..))
      (((F.srad C p hab).red ..).comp (d a)) (hx.rad p _)

end C08.Replace.Frame

theorem AC.Bundle.Pose.Desc.redHom {B C D E : A.Bundle} {P : B.Pose D} {Q : C.Pose E}
    {f g} (d : P.Desc Q f g) (v : A.BarePlace) (t : ℝ) :
    (P.red v t).Desc (Q.red v t) (f.red v t) (g.red v t) :=
  d.red v t

namespace C08.Replace.Frame
open AC

variable [A.Tensor] {pr : Set Nat.Primes} {X Y : RDiag A pr} {c : ℝ}

def Top.reduced {F : Frame X Y c} {r z L} (h : F.Top r z L) (v : A.Place) (t : ℝ) :
    F.Reduced v t where
  tape w := (F.tape w).red v t
  slot B w := (F.slot B w).red v t
  eval B w := (F.eval B w).redHom v t
  tape_hi w := ((F.tape w).spec_hi v t).symm
  slot_hi B w := ((F.slot B w).spec_hi v t).symm
  comap p a b hab := by
    rw [← Bundle.Pose.spec_hi, ← Bundle.Pose.spec_hi,
        ← clear_comap v t _ (h.clear a).neutral (h.clear b), h.comap p hab]

end C08.Replace.Frame
end OAI.NumberTheory.BSD
