module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
public import OAI.NumberTheory.Langlands.Ribbon.Tie.Wet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cableway
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Spring
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ZoomTensor

/-! Spring local motors.
`Wheel` packages the needed data for scaling on local arrows.
Then we send safe local arrows upstairs:
normalize energy (`wet`), scale (`raft`), pass via LMaps (`send`).
This respects tensor etc. and is compatible with
integral drip. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith

variable {R : Arith} {v : R.Place}

variable [v.Central] {A B C : R.Bundle}

abbrev loc (v : R.Place) [v.Central] (A B : R.Bundle) (u : Mor A.obj B.obj) :=
  v.atL.map (X := A.inB) (Y := B.inB) u

theorem scene {f} (hf : v.Visible A B f)
    {d : Mor B.obj C.obj} {u : Mor A.obj C.obj}
    (sq : f ≫ₐ B.map C d = A.map C u) :
    v.showing A B f ≫ₐ loc v B C d = loc v A C u := by
  have h : B.Budget C (B.map C d) 0 :=
    Bundle.Integral.budget ⟨_, rfl⟩
  have E := (v.showing_seq hf (v.visible_of_split h Twist.split_zero)).symm
  rw [sq, v.showing_map, v.showing_map] at E
  exact E

theorem loc_grow {D : R.Twist} {s : ℝ} (d : D.Split v s) (k : 0 ≤ D)
    (B : R.Bundle) :
    (loc v B (B.twist D) (B.grow k)).IsIso := by
  have h := (v.showingTwist B d).hom_isIso
  rw [v.showingTwist_grow B d k] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith

variable {R : Arith} (r : {x : ℝ // 0 < x})

variable {v : R.Place} {A B : R.Bundle}

structure Wheel (v : R.Place) [v.Central] (r : {x : ℝ // 0 < x})
    [(v.scale r).Central] [SlopeTensor R] [SlopeTensor (R.scale r)] where
  map {A B : R.B} (f : Mor (v.atL A) (v.atL B)) :
    Mor ((v.scale r).atL (Bundle.scale A r)) ((v.scale r).atL (Bundle.scale B r))
  add {A B : R.B} (f g : Mor (v.atL A) (v.atL B)) :
    map (f + g) = map f + map g
  seq {A B C : R.B} (f : Mor (v.atL A) (v.atL B)) (g : Mor (v.atL B) (v.atL C)) :
    map (f ≫ₐ g) = map f ≫ₐ map g
  tensor {A B C D : R.B} (f : Mor (v.atL A) (v.atL B)) (g : Mor (v.atL C) (v.atL D)) :
    map (A := A ⊗ₒ C) (B := B ⊗ₒ D) (f ⊗ₐ g) = map f ⊗ₐ map g
  atL {A B : R.B} (f : Mor A B) :
    map (v.atL.map f) = loc (v.scale r) (Bundle.scale A r) (Bundle.scale B r) f
  bound {A B : R.B} {f : Mor (v.atL A) (v.atL B)} {t} :
    v.HasBound f t → (v.scale r).HasBound (map f) (r * t)

namespace Wheel

variable {r} [v.Central] [(v.scale r).Central] [SlopeTensor R] [SlopeTensor (R.scale r)]
  (w : Wheel v r)

theorem loc_map (u : Mor A.obj B.obj) :
    w.map (loc v A B u) = loc (v.scale r) (A.scale r) (B.scale r) u :=
  @Wheel.atL _ _ _ _ _ _ _ w A B u

theorem id (A : R.B) : w.map (aid (v.atL A)) = aid _ := by
  rw [← AF.map_aid, w.atL]
  exact AF.map_aid _ _

private def af : AF v.L (v.scale r).L where
  obj X := Bundle.scale X r
  map := w.map
  map_add := w.add
  map_seq := w.seq
  map_aid := w.id

theorem showing {D f s} (h : A.Budget B f D) (d : D.Split v s) (k : 0 ≤ D) :
    w.map (v.showing A B f) = (v.scale r).showing (A.scale r) (B.scale r) f := by
  obtain ⟨u, hu⟩ := h
  have sq : f ≫ₐ B.map (B.twist D) (B.grow k) = A.map (B.twist D) u := by
    rw [hu, B.map_grow, Mor.seq_aid]
  have m := v.visible_of_split ⟨_, hu⟩ d
  have n := (v.scale r).visible_of_split (knot_budget r ⟨_, hu⟩) (knot_split _ d)
  have e : (w.map (loc v B (B.twist D) (B.grow k))).IsIso :=
    w.af.map_isIso (loc_grow d k B)
  apply e.cancel_right.mp
  rw [← w.seq, scene m sq, w.loc_map, w.loc_map]
  symm
  exact scene n sq

end Wheel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

structure Harbor (b : Spring J p F) (v : A.Place) (w : S.Place)
    [v.Central] [∀ i, (lock c v i).Central]
    [SlopeTensor A] [∀ i, SlopeTensor (ebb A c i)] where
  wheel (i) : Wheel v (speed c i)
  br : PlaceBridge p (lock c v) w

namespace Harbor
open Ribbon.Tie

variable {v : A.Place} [v.Central] {w : S.Place} [w.Central]
  [∀ i, (lock c v i).Central]
  [SlopeTensor A] [∀ i, SlopeTensor (ebb A c i)]
  [BandAPI A]
local notation "Tr" => Arbor c (localKit v)

variable {b : Spring J p F} (h : Harbor b v w)

def raft (X Y : Tr) (f : Arr X.obj Y.obj) (i) :
    (lock c v i).Lhom (pool J X i) (pool J Y i) :=
  (h.wheel i).map (wet ((X : Tree c A).tie J i) ((Y : Tree c A).tie J i) v (f i))

omit [w.Central] in
theorem raft_bound (X Y : Tr) (f : Arr X.obj Y.obj) {i} {t}
    (hf : v.HasBound (f i) (c.n i * t)) :
    (lock c v i).HasBound (h.raft X Y f i) t :=
  speed_n c i t ▸ (h.wheel i).bound (wet_bound _ _ v hf)

omit [w.Central] [∀ i, (lock c v i).Central] [∀ i, SlopeTensor (ebb A c i)] in
theorem uniform {X Y : Tr} {f} (hf : SafeMap X Y f) :
    ∃ t, ∀ᶠ i in c.U.f, v.HasBound (f i) (c.n i * t) := by
  obtain ⟨r, hr⟩ := hf.2
  refine ⟨(r : NNReal), hr.mono fun i hi => ?_⟩
  have E : ((c.n i • (r : NNReal) : NNReal) : ℝ) = c.n i * ((r : NNReal) : ℝ) := by
    erw [nsmul_eq_mul (α := NNReal), NNReal.coe_mul, NNReal.coe_natCast]
  rw [← E]
  exact hi

variable [GoodModelAPI]

abbrev Maps (X Y : Tr) (f : Arr X.obj Y.obj) (g : w.Lhom (b.bed X) (b.bed Y)) : Prop :=
  h.br.LMaps (b.over X) (b.over Y) (h.raft X Y f) g

def send (X Y : Tr) (f : Arr X.obj Y.obj) : w.Lhom (b.bed X) (b.bed Y) :=
  Classical.epsilon (h.Maps X Y f)

variable {X Y Z P : Arbor c (localKit v)}

theorem sends {f} (hf : SafeMap X Y f) : h.Maps X Y f (h.send X Y f) := by
  obtain ⟨t, ht⟩ := uniform hf
  have ex : ∃ g, h.Maps X Y f g := by
    apply PlaceBridge.exists_LMaps (t := t)
    exact ht.mono fun _ => h.raft_bound X Y f
  exact Classical.epsilon_spec ex

theorem send_of_maps {f g} (m : h.Maps X Y f g) : h.send X Y f = g := by
  have ex : ∃ g, h.Maps X Y f g := ⟨_, m⟩
  have m' : h.Maps X Y f (h.send X Y f) := Classical.epsilon_spec ex
  exact m'.unique m

theorem congr {f g} (hf : SafeMap X Y f) (eq : ∀ᶠ i in c.timer.fl, f i = g i) :
    h.send X Y f = h.send X Y g := by
  symm
  refine h.send_of_maps ((h.sends hf).congr (eq.mono ?_))
  intro i e
  rw [raft, raft, e]

theorem add {f g} (hf : SafeMap X Y f) (hg : SafeMap X Y g) :
    h.send X Y (f + g) = h.send X Y f + h.send X Y g := by
  refine h.send_of_maps (((h.sends hf).add (h.sends hg)).congr ?_)
  apply Eventually.of_forall; intro i
  unfold raft
  erw [← Wheel.add, ← wet_add (v := v)]
  rfl

theorem seq {f g} (hf : SafeMap X Y f) (hg : SafeMap Y Z g) :
    h.send X Z (fun i => f i ≫ₐ g i) = h.send X Y f ≫ₐ h.send Y Z g := by
  refine h.send_of_maps (((h.sends hf).seq (h.sends hg)).congr ?_)
  refine Eventually.of_forall fun i => ?_
  unfold raft; erw [← Wheel.seq, ← wet_seq _ _ _ _ (congrFun hf.1 i)]
  rfl

theorem tensor [SlopeTensor S] {f g} (hf : SafeMap X Y f) (hg : SafeMap Z P g) :
    h.send (X.pair Z) (Y.pair P) (fun i => f i ⊗ₐ g i) =
      h.send X Y f ⊗ₐ h.send Z P g := by
  refine h.send_of_maps (((h.sends hf).tensor (h.sends hg)).congr ?_)
  refine Eventually.of_forall fun i => ?_
  unfold raft; erw [← Wheel.tensor,
    ← wet_pair _ _ _ _ _ (congrFun hf.1 i) (congrFun hg.1 i)]
  rfl

theorem bound {f} (hf : SafeMap X Y f) {t}
    (bd : ∀ᶠ i in c.timer.fl, v.HasBound (f i) (c.n i * t)) :
    w.HasBound (h.send X Y f) t :=
  (h.sends hf).hasBound (bd.mono fun _ => h.raft_bound X Y f)

theorem integral (X Y : Tree c A) (f : Arr X.obj Y.obj) :
    h.send X Y (fun i => v.atL.map (f i)) =
      w.atL.map (b.brook.drip (X := X) (Y := Y) f) := by
  rw [b.drip]
  apply h.send_of_maps
  refine (h.br.LMaps_mor (b.over X) (b.over Y) _).congr ?_
  refine Eventually.of_forall fun i => ?_
  erw [raft]
  erw [wet_map _ _ v (f i), Wheel.atL]
  rfl

end Harbor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end
