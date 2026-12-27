module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.LimitScheme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Scheme.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ModelLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Convolution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.TensorMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum

/-!
# Arithmetic category limit: construction
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Filter Topology

universe v
variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}

namespace Construction

/-! ## Limit of frames -/

section

variable {C : I → Type v} [∀ i, SmallCategory (C i)] [∀ i, Abelian (C i)]
  [∀ i, Length (C i)] {V : Ultra C} {X Y Z : V.UL}
  {l : Subobject X → Subobject Z} {r : Subobject Y → Subobject Z}
  {ls : ∀ i, Subobject (X.rep i) → Subobject (Z.rep i)}
  {rs : ∀ i, Subobject (Y.rep i) → Subobject (Z.rep i)}

lemma lifts (hl : ∀ x, l (V.cut X x) = V.cut Z (fun i => ls i (x i)))
    {w : I → ℝ} (hw : V.ScaledBy w) (p : Tilt (Subobject X)) :
    ∃ q, Tilt.Fits w X q p ∧ Tilt.Fits w Z (fun i => (q i).via (ls i)) (p.via l) := by
  induction p with
  | nil => exact ⟨fun _ => [], Tilt.fits_nil, Tilt.fits_nil⟩
  | cons i p ih =>
    obtain ⟨x,a⟩ := i
    obtain ⟨S,rfl⟩ := V.cut_surjective X x
    obtain ⟨q,hq,h⟩ := ih
    rw [Tilt.via_cons, hl]
    exact ⟨_, hq.cons hw S a, h.cons hw _ _⟩

variable [∀ i, Length.Complete (C i)]
    {D : Degree (Subobject X)} {E : Degree (Subobject Y)} {P : Degree (Subobject Z)}
    {Ds : ∀ i, Degree (Subobject (X.rep i))}
    {Es : ∀ i, Degree (Subobject (Y.rep i))}
    {Ps : ∀ i, Degree (Subobject (Z.rep i))}

lemma callLimit {w : I → ℝ} (h : Relaxed w X Ds D) :
    Degree.CallLimit V.u w Ds D := by
  refine ⟨h.scaled.mono fun _ hi => hi.1, ?_, h.tendsto_top, h.tendsto_call⟩
  simpa only [V.cut_top] using h.scaled.tendsto_size X (fun _ => ⊤)

lemma frame [CountablyIncomplete V.u]
    (hd : Relaxed (fun _ => 1) X Ds D)
    (he : Relaxed (fun _ => 1) Y Es E)
    (hp : Relaxed (fun _ => 1) Z Ps P)
    (hl : ∀ x, l (V.cut X x) = V.cut Z (fun i => ls i (x i)))
    (hr : ∀ x, r (V.cut Y x) = V.cut Z (fun i => rs i (x i)))
    (h : ∀ i, Frame (Ds i) (Es i) (Ps i) (ls i) (rs i)) :
    Frame D E P l r where
  upper p q s := by
    obtain ⟨p',bp,bp'⟩ := lifts hl hd.scaled p
    obtain ⟨q',bq,bq'⟩ := lifts hr hd.scaled q
    refine le_of_tendsto_of_tendsto' ((hp.tilt (bp'.append bq')).tendsto_call s)
      ((callLimit (hd.tilt bp)).conv (callLimit (he.tilt bq)) s) (fun i => ?_)
    simpa only [one_mul] using (h i).upper (p' i) (q' i) s
  lower_l x hx := by
    obtain ⟨S,rfl,hs,t⟩ := hd.recover hx
    rw [hl]
    refine hp.le _ ((t.mul (callLimit he).mass).add
      ((hd.scaled.tendsto_size X S).mul he.tendsto_top)) ?_
    filter_upwards [hs] with i hi
    simpa only [one_mul] using Degree.coe_le_iff.mp ((h i).lower_l _ hi)
  lower_r x hx := by
    obtain ⟨S,rfl,hs,t⟩ := he.recover hx
    rw [hr]
    refine hp.le _ ((hd.tendsto_top.mul (he.scaled.tendsto_size Y S)).add
      ((callLimit hd).mass.mul t)) ?_
    filter_upwards [hs] with i hi
    simpa only [one_mul] using Degree.coe_le_iff.mp ((h i).lower_r _ hi)
  rect x y := by
    obtain ⟨S,rfl⟩ := V.cut_surjective X x
    obtain ⟨T,rfl⟩ := V.cut_surjective Y y
    rw [hl,hr,← V.cut_inf]
    refine tendsto_nhds_unique (hd.scaled.tendsto_size _ _) ?_
    exact ((hd.scaled.tendsto_size X S).mul (hd.scaled.tendsto_size Y T)).congr
      fun i => by rw [(h i).rect, one_mul, one_mul, one_mul]
  l_inf x y := by
    obtain ⟨S,rfl⟩ := V.cut_surjective _ x
    obtain ⟨T,rfl⟩ := V.cut_surjective _ y
    rw [← V.cut_inf, hl, hl, hl, ← V.cut_inf]
    exact congrArg _ (funext fun i => (h i).l_inf ..)
  l_sup x y := by
    obtain ⟨S,rfl⟩ := V.cut_surjective _ x
    obtain ⟨T,rfl⟩ := V.cut_surjective _ y
    rw [← V.cut_sup, hl, hl, hl, ← V.cut_sup]
    exact congrArg _ (funext fun i => (h i).l_sup ..)
  r_inf x y := by
    obtain ⟨S,rfl⟩ := V.cut_surjective _ x
    obtain ⟨T,rfl⟩ := V.cut_surjective _ y
    rw [← V.cut_inf, hr, hr, hr, ← V.cut_inf]
    exact congrArg _ (funext fun i => (h i).r_inf ..)
  r_sup x y := by
    obtain ⟨S,rfl⟩ := V.cut_surjective _ x
    obtain ⟨T,rfl⟩ := V.cut_surjective _ y
    rw [← V.cut_sup, hr, hr, hr, ← V.cut_sup]
    exact congrArg _ (funext fun i => (h i).r_sup ..)
  l_top := by
    rw [← V.cut_top X, hl, ← V.cut_top Z]
    exact congrArg _ (funext fun i => (h i).l_top)
  r_top := by
    rw [← V.cut_top Y, hr, ← V.cut_top Z]
    exact congrArg _ (funext fun i => (h i).r_top)

end

/-! ## Component degrees -/

section
variable {B : Arith} {X Y : B.C}

lemma degree_iso (f : X ⟶ Y) [IsIso f] (P : Cut X) :
    cutDegree (pushCut f P) = cutDegree P := by
  have rat : Rational (pushCut f P) ↔ Rational P := by
    refine ⟨fun h => ?_, fun h => h.push _⟩
    exact (pullCut_pushCut_of_mono f P) ▸ h.pull f
  unfold cutDegree
  by_cases h : Rational P
  · simp [rat,h,h.cutDeg_push_iso]
  · simp [rat,h]

lemma degree_sum (s : BinSum X Y) (P : Cut X) (Q : Cut Y) :
    cutDegree (X := s.pt) ((s.image B.η).subobj P Q) = cutDegree P + cutDegree Q := by
  let S : Cut s.pt := (s.image B.η).subobj P Q
  have e : S = pullCut s.fst P ⊓ pullCut s.snd Q := (s.image B.η).subobj_eq_pull ..
  have rat : Rational S ↔ Rational P ∧ Rational Q := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => e.symm ▸ ((h.1.pull _).inf (h.2.pull _))⟩
    · rw [show P = pushCut s.fst S from ((s.image B.η).push_fst ..).symm]
      exact h.push _
    · rw [show Q = pushCut s.snd S from ((s.image B.η).push_snd ..).symm]
      exact h.push _
  change cutDegree S = _
  unfold cutDegree
  by_cases h : Rational P
  · by_cases k : Rational Q
    · rw [_root_.ite_eq_left (rat.mpr ⟨h,k⟩), _root_.ite_eq_left h, _root_.ite_eq_left k, ← WithBot.coe_add, WithBot.coe_eq_coe]
      rw [cutDeg, e, (h.pull s.fst).sat_inf (k.pull _), h.sat_pull, k.sat_pull,
          ← s.subobj_eq_pull]
      exact (deg_iso ((s.subSum (sat P) (sat Q)).iso (BinSum.std ..))).trans (deg_biprod ..)
    · simp [rat,k]
  · simp [rat,h]

end

variable [∀ i, FrameCompat (A i)]

abbrev evG (A : I → Arith.{v}) (u : Ultrafilter I) (i : I) :
    Fam A u ⥤ (A i).G :=
  Fam.ev A u i ⋙ (A i).η

abbrev deco (A : I → Arith.{v}) (u : Ultrafilter I) [∀ i, FrameCompat (A i)] :=
  Decoration.trivial (Fam A u)

abbrev mark (X : Fam A u) : (deco A u).Mark X :=
  PUnit.unit

def component (A : I → Arith.{v}) (u : Ultrafilter I) [∀ i, FrameCompat (A i)] (i : I) :
    Scheme (deco A u) (evG A u i) where
  degree {X} _ := cutD (X.rep i)
  sum {X Y} _ _ := degree_sum ((BinSum.std X Y).image (Fam.ev A u i))
  invariant {_ _ _ _ e} _ := degree_iso ((Fam.ev A u i).map e.hom)

/-! ## Generic functor -/

omit [∀ i, FrameCompat (A i)] in
lemma lands : (U A u).Lands (evG A u) :=
  fun X => X.gen.2

abbrev generic (A : I → Arith.{v}) (u : Ultrafilter I) :=
  (U A u).into (evG A u) lands

open Functor.LaxMonoidal

lemma ε_generic :
    ε (generic A u) = (U A u).arrow (𝟙_ _) (𝟙_ (Fam A u)).gen (fun i => ε (A i).η) := by
  refine ((U A u).into_ε _ lands).trans (congrArg _ (funext fun i => ?_))
  erw [comp_ε, Fam.ev_ε, (A i).η.map_id, Category.comp_id]

lemma μ_generic (X Y : Fam A u) :
    μ (generic A u) X Y = (U A u).arrow (X.gen ⊗ Y.gen) (X ⊗ Y).gen
      (fun i => μ (A i).η (X.rep i) (Y.rep i)) := by
  refine ((U A u).into_μ _ lands _ _).trans (congrArg _ (funext fun i => ?_))
  erw [comp_μ, Fam.ev_μ, (A i).η.map_id, Category.comp_id]
  rfl

lemma tensor (X Y : Fam A u) (P : ∀ i, Cut (X.rep i)) (Q : ∀ i, Cut (Y.rep i)) :
    (((U A u).cut X.gen P).tensor ((U A u).cut Y.gen Q)).push (μ (generic A u) X Y) =
      (U A u).cut (X ⊗ Y).gen (fun i => P i ⊗ₖ Q i) := by
  erw [μ_generic, ← Ultra.cut_tensor, ← Ultra.cut_push]
  exact congrArg _ (funext fun i => (tensorCut_eq_push (P i) (Q i)).symm)

lemma left (X Y : Fam A u) (P : ∀ i, Cut (X.rep i)) :
    leftCut (generic A u) (X := X) Y ((U A u).cut X.gen P) =
      (U A u).cut (X ⊗ Y).gen (fun i => cylL (P i) (Y.rep i)) := by
  refine Eq.trans ?_ (tensor X Y P (fun _ => ⊤))
  rw [leftCut, Ultra.cut_top, Subobject.tensor_top, Subobject.image_comp]
  rfl

lemma right (X Y : Fam A u) (Q : ∀ i, Cut (Y.rep i)) :
    rightCut (generic A u) X (Y := Y) ((U A u).cut Y.gen Q) =
      (U A u).cut (X ⊗ Y).gen (fun i => cylR (X.rep i) (Q i)) := by
  refine Eq.trans ?_ (tensor X Y (fun _ => ⊤) Q)
  rw [rightCut, Ultra.cut_top, Subobject.top_tensor, Subobject.image_comp]
  rfl

/-! ## Limiting framed scheme -/

abbrev Sch (A : I → Arith.{v}) (u : Ultrafilter I) [∀ i, FrameCompat (A i)] :=
  Scheme (deco A u) (generic A u)

def Good (s : Sch A u) : Prop :=
  ∀ X : Fam A u, Relaxed (fun _ => 1) X.gen (fun i => cutD (X.rep i)) (s.degree (mark X))

omit [∀ i, FrameCompat (A i)] in
lemma ui (X : Fam A u) :
    SlopeUI u (fun _ => 1) (fun i => cutD (X.rep i)) := by
  constructor
  · intro ε hε
    obtain ⟨a,h⟩ := X.h1 _ hε
    exact ⟨-a, by simpa [put_cutD] using h⟩
  · intro ε hε
    obtain ⟨b,k⟩ := X.h0 _ hε
    exact ⟨-b, by simpa [call_cutD] using k⟩

variable [CountablyIncomplete u]

lemma exists_good : ∃ s : Sch A u, Good s := by
  obtain ⟨s,h⟩ := Scheme.exists_relaxed lands (component A u) Ultra.std_scaledBy
    (fun {X} _ => ui X)
  exact ⟨s, fun X => h (mark X)⟩

lemma framed {s : Sch A u} (h : Good s) : s.Framed := by
  intro X Y x y
  exact frame (X := X.gen) (Y := Y.gen) (Z := (X ⊗ Y).gen)
    (ls := fun i (P : Cut (X.rep i)) => cylL P (Y.rep i))
    (rs := fun i (Q : Cut (Y.rep i)) => cylR (X.rep i) Q)
    (h X) (h Y) (h (X ⊗ Y)) (left X Y) (right X Y)
    (fun i => FrameCompat.frame (X.rep i) (Y.rep i))

/-! ## Realization -/

variable {s : Sch A u} (m : s.Model)

@[instance_reducible] def pattern (A : I → Arith.{v}) (u : Ultrafilter I)
    [∀ i, FrameCompat (A i)] :
    (deco A u).Pattern (𝟭 (Fam A u)) where
  mark := mark
  shear _ := trivial
  tensor _ _ := trivial
  unit := trivial

abbrev F := m.functor (pattern A u)

def setup : Setup A u where
  category := m.category
  over := m.structureOver
  fiber X := m.fiber (mark X)
  map := (F m).map
  map_id := (F m).map_id
  map_comp := (F m).map_comp

lemma generic_map {X Y : Fam A u} (f : X ⟶ Y) :
    m.arith.η.map ((F m).map f) =
      (U A u).arrow X.gen Y.gen (fun i => (A i).η.map (f.rep i)) :=
  m.generic_map _ _

lemma generic_ε :
    ε m.arith.η ≫ m.arith.η.map (ε (F m)) =
      (U A u).arrow (𝟙_ _) (𝟙_ (Fam A u)).gen (fun i => ε (A i).η) := by
  rw [m.generic_ε]
  simp
  exact ε_generic

lemma generic_μ (X Y : Fam A u) :
    μ m.arith.η ((F m).obj X) ((F m).obj Y) ≫ m.arith.η.map (μ (F m) X Y) =
      (U A u).arrow (X.gen ⊗ Y.gen) (X ⊗ Y).gen
        (fun i => μ (A i).η (X.rep i) (Y.rep i)) := by
  rw [m.generic_μ]
  simp
  exact μ_generic ..

lemma relaxed (h : Good s) (X : Fam A u) :
    Relaxed (fun _ => 1) X.gen (fun i => cutD (X.rep i)) (cutD (m.obj (mark X))) := by
  rw [m.cutD_obj]
  exact h X

def receipt (h : Good s) : Receipt A u where
  r := setup m
  frameCompat' := m.frameCompat
  additive' := inferInstanceAs (F m).Additive
  braided' := inferInstanceAs (F m).Braided
  bundle' X := m.bundle_obj (mark X)
  span' B h := by
    have : Bundle (A := m.arith) B := h
    obtain ⟨X, _, M, i, p, t⟩ := m.exists_interval B
    exact ⟨X, M, i, p, t⟩
  relaxed' := relaxed m h
  generic_map' := generic_map m
  generic_ε' := generic_ε m
  generic_μ' := generic_μ m

public theorem exists_receipt (A : I → Arith.{v}) (u : Ultrafilter I)
    [CountablyIncomplete u] [∀ i, FrameCompat (A i)] :
    Nonempty (Receipt A u) := by
  obtain ⟨s,h⟩ := exists_good (A := A) (u := u)
  obtain ⟨m⟩ := s.exists_model (framed h)
  exact ⟨receipt m h⟩

end Construction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
