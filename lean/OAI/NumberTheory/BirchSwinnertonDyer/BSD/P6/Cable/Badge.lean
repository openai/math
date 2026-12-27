module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Log
namespace BSD.P6.Cable

variable {I J : Type}

section

variable {C : Type*} [Category* C]

/-- A presentation of X within some object. -/
structure Badge (X : C) where
  target : C
  encode : X ⟶ target
  decode : target ⟶ X
  roundtrip : encode ≫ decode = 𝟙 X

attribute [reassoc] Badge.roundtrip

namespace Badge

@[instance_reducible]
def refl (X : C) : Badge X :=
  ⟨X,𝟙 X,𝟙 X,Category.id_comp _⟩

structure Tame (T : TameSys C) (u : I → ℝ) {X : I → C} (c : ∀ i, Badge (X i)) : Prop where
  target : T.GoodObj u (fun i => (c i).target)
  encode : T.GoodMap u (fun i => (c i).encode)
  decode : T.GoodMap u (fun i => (c i).decode)

variable [Preadditive C] {T : TameSys C} [T.Law]
variable {u : I → ℝ} {X : I → C} {c : ∀ i, Badge (X i)}

lemma Tame.refl (hx : T.GoodObj u X) : Tame T u (fun i => Badge.refl (X i)) :=
  ⟨hx,hx.id,hx.id⟩

lemma Tame.reindex (hc : Tame T u c) (r : J → I) :
    Tame T (fun j => u (r j)) (fun j => c (r j)) :=
  ⟨hc.target.reindex _,hc.encode.reindex _,hc.decode.reindex _⟩

lemma Tame.mono (hc : Tame T u c) {v} (h : Poly v u) : Tame T v c :=
  ⟨hc.target.mono h,hc.encode.mono h,hc.decode.mono h⟩

lemma Tame.glue (p : I → Prop)
    (h : Tame T (fun i : {i // p i} => u i) (fun i => c i))
    (h' : Tame T (fun i : {i // ¬p i} => u i) (fun i => c i)) :
    Tame T u c :=
  ⟨.glue p h.target h'.target, .glue p h.encode h'.encode, .glue p h.decode h'.decode⟩

private lemma of_range (r : J → I)
    (h : Tame T (fun j => u (r j)) (fun j => c (r j)))
    {K : Type} (s : K → I) (hs : ∀ k, s k ∈ Set.range r) :
    Tame T (fun k => u (s k)) (fun k => c (s k)) := by
  choose t ht using hs
  rw [← show (fun k => r (t k)) = s from funext ht]
  exact h.reindex t

lemma Tame.cover {K : Type} (r : J → I) (s : K → I)
    (hs : ∀ i, i ∈ Set.range r ∨ i ∈ Set.range s)
    (h : Tame T (fun j => u (r j)) (fun j => c (r j)))
    (h' : Tame T (fun k => u (s k)) (fun k => c (s k))) :
    Tame T u c :=
  .glue (· ∈ Set.range r) (of_range _ h Subtype.val Subtype.property)
    (of_range _ h' Subtype.val fun i => (hs i).resolve_left i.property)

end Badge
end

open P4 Wide

variable {V : Type}

namespace Station

variable (D : Station V)

open Classical in
/-- Place for degree compensation, distinct from `v`. -/
def counter (v : V) : V := if v = D.p then D.q else D.p

open Classical in
/-- Place for detection, distinct from `v` and `counter v`. -/
def detect (v : V) : V := if v = D.z then D.q else D.z

lemma ne_counter (v) : v ≠ D.counter v := by
  rw [counter]
  split
  · rename_i h; rw [h]; exact D.ne
  · assumption

lemma ne_detect (v) : v ≠ D.detect v := by
  rw [detect]
  split
  · rename_i h; rw [h]; exact D.qz.symm
  · assumption

lemma detect_ne_counter (v) : D.detect v ≠ D.counter v := by
  rw [detect, counter]
  split_ifs with h h'
  · exact (D.pz (h'.symm.trans h)).elim
  · exact D.ne.symm
  · exact D.qz.symm
  · exact D.pz.symm

lemma moderate_counter (u : I → ℝ) (v : I → V) :
    Moderate u (fun i => D.h (D.counter (v i))) := by
  classical
  simp only [counter, apply_ite D.h]
  exact Moderate.ite _ (.const ..) (.const ..)

lemma moderate_detect (u : I → ℝ) (v : I → V) :
    Moderate u (fun i => D.h (D.detect (v i))) := by
  classical
  simp only [detect, apply_ite D.h]
  exact Moderate.ite _ (.const ..) (.const ..)

end Station

variable {R : Type*} [Ring R]

namespace Oval

variable (D : Station V) (X : Oval V R)

/-- Width of the fixed band used for detection. -/
abbrev width (X : Oval V R) : ℝ := 2 * X.head + 1

/-- Target object independent of band depth. -/
abbrev baseBand (D : Station V) (X : Oval V R) (v : V) : Raw R :=
  (X.wide.band (D.detect v)).B 0 X.width

namespace Band

variable (v : V)

/-- pole at v equal to -k; counter gets +l plus head. -/
abbrev pole (k l : ℝ) : Pole V :=
  anchor (anchor 0 (D.counter v) (-(X.head+l))) v k

/-- pole pushed back to low. -/
abbrev bottom (k l : ℝ) : Pole V :=
  anchor (pole D X v k l) (D.detect v) X.width

lemma deg (k l) : Wide.deg (pole D X v k l) = X.head + l - k := by
  unfold pole anchor
  rw [deg_update, deg_update, update_of_ne _ _ (D.ne_counter v)]
  simp
  ring

lemma high {k l} (h : k ≤ l) : X.wide.High (pole D X v k l) := by
  refine X.ceil_le.trans ?_
  rw [deg]
  linarith

lemma detect (k l) : pole D X v k l (D.detect v) = 0 := by
  rw [pole, anchor.away (D.ne_detect v).symm, anchor.away (D.detect_ne_counter v)]
  rfl

lemma zero (k l) : 0 = -pole D X v k l (D.detect v) := by rw [detect, neg_zero]

lemma bump {k l} (h : k ≤ l) : Bump v (pole D X v l l) (pole D X v k l) :=
  anchor.bump _ _ h

lemma bumpBottom (k l) : Bump (D.detect v) (bottom D X v k l) (pole D X v k l) :=
  Bump.of_update (by rw [detect]; exact neg_nonpos.mpr (by unfold width; positivity))

lemma low {k l} (h : l ≤ k + 1) : X.wide.Low (bottom D X v k l) := by
  refine le_trans ?_ X.le_floor
  rw [bottom, anchor, deg_update, deg, detect]
  unfold width
  linarith

end Band

/-- Encode any band of width ≤ 1. -/
@[instance_reducible]
def bandBadge (D : Station V) (X : Oval V R) (v : V) {k l : ℝ}
    (h : k ≤ l) (h' : l ≤ k + 1) :
    Badge ((X.wide.band v).B k l) :=
  let e := X.frame.bump' (Band.high D X v le_rfl) (Band.bump D X v h)
    (anchor.depth ..) (anchor.depth ..)
  let d := X.frame.detect' (Band.low D X v h') (Band.high D X v h)
    (Band.bumpBottom ..) (Band.zero ..) (anchor.depth ..)
  { target := X.baseBand D v
    encode := e.s ≫ X.wide.read (D.detect v) X.width (Band.high D X v h) (Band.zero ..).le
    decode := d.retraction ≫ X.wide.read v l (Band.high D X v h) (anchor.depth ..).le
    roundtrip := by rw [Category.assoc, d.id_assoc, e.s_p] }

section Tame

variable {u : I → ℝ} {T : TameSys (Raw R)} {D : Station V}
    {X : I → Oval V R} {v : I → V}
    (hx : Wide.Frame.Tame T D.h u (X := fun i => (X i).wide) (fun i => (X i).frame))
include hx

lemma moderate_width : Moderate u (fun i => (X i).width) :=
  ((Moderate.const ..).mul (moderate_head hx.obj)).add (.const ..)

/-- The fixed bands are tame even when the chosen places vary
arbitrarily, since the detector places have controlled heights. -/
lemma tame_baseBand (v : I → V) :
    T.GoodObj u (fun i => (X i).baseBand D (v i)) :=
  (hx.obj.here.band (D.moderate_detect u v)).B (.const ..) (moderate_width hx)

lemma tame_bandBadge [T.Law] (mv : Moderate u (fun i => D.h (v i)))
    {k l} (mk : Moderate u k) (ml : Moderate u l)
    (h : ∀ i, k i ≤ l i) (h' : ∀ i, l i ≤ k i + 1) :
    Badge.Tame T u (fun i => (X i).bandBadge D (v i) (h i) (h' i)) := by
  have a := (SmallPole.zero ..).anchor (D.moderate_counter u v)
    ((moderate_head hx.obj).add ml).neg
  have b : SmallPole D.h u (fun i => Band.pole D (X i) (v i) (k i) (l i)) :=
    a.anchor mv mk
  have mw := moderate_width hx
  have md := D.moderate_detect u v
  have high := fun i => Band.high D (X i) (v i) (h i)
  have zero := fun i => Band.zero D (X i) (v i) (k i) (l i)
  refine ⟨tame_baseBand hx v, ?_, ?_⟩
  · exact (hx.here.bump' mv (a.anchor mv ml) b (fun _ => Band.high _ _ _ le_rfl)
      (fun i => Band.bump _ _ _ (h i)) (fun _ => anchor.depth ..)
      (fun _ => anchor.depth ..)).s.comp
      (hx.obj.here.read md b (.const ..) mw high (fun i => (zero i).le))
  · exact (hx.here.detect' md (b.anchor md mw) b
      (fun i => Band.low _ _ _ (h' i)) high (fun _ => Band.bumpBottom ..)
      zero (fun _ => anchor.depth ..)).comp
      (hx.obj.here.read mv b mk ml high (fun _ => (anchor.depth ..).le))

end Tame
end Oval
end BSD.P6.Cable

end OAI.NumberTheory.BirchSwinnertonDyer
