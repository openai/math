module

public import OAI.NumberTheory.BirchSwinnertonDyer.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Head
import Mathlib.Topology.Homotopy.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.FiberedOps

/-!
# Fiber-path transport
-/

@[expose] public noncomputable section

/-! ## Bijectivity on paths -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate
open CategoryTheory

namespace PathQ

open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient Function
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x y : X}

lemma push_inj_of_left {f : X → Y} (hf : Continuous f) {g : Y → X} (hg : Continuous g)
    (e : LeftInverse g f) :
    Injective (fun p : PathQ x y => p.push hf) := by
  suffices key : ∀ u : X → X, (hu : Continuous u) → u = id →
      Injective (fun p : PathQ x y => p.push hu) by
    intro p q eq
    apply key _ (hg.comp hf) (funext e)
    dsimp only at eq ⊢
    rw [push_comp p hf hg, push_comp q hf hg, eq]
  rintro u hu rfl
  simp only [push_id]; exact injective_id

lemma push_snd_injective [SimplyConnectedSpace X] (x y : X × Y) :
    Injective (fun p : PathQ x y => p.push continuous_snd) := by
  obtain ⟨_,_⟩ := x
  obtain ⟨_,_⟩ := y
  intro p q h
  rw [← Path.Homotopic.prod_projLeft_projRight p,
    ← Path.Homotopic.prod_projLeft_projRight q]
  exact congrArg₂ _ (Subsingleton.elim ..) h

lemma bijective_of_product [SimplyConnectedSpace Z] {f : X → Y} (hf : Continuous f)
    (e : Y ≃ₜ Z × X) (he : ∀ x, (e (f x)).2 = x) :
    Bijective (fun p : PathQ x y => p.push hf) := by
  have hi : Injective (fun p : PathQ (f x) (f y) => p.push (continuous_snd.comp e.continuous)) := by
    simp_rw [fun p : PathQ (f x) (f y) => push_comp p e.continuous continuous_snd]
    exact (push_snd_injective ..).comp
      (push_inj_of_left e.continuous e.symm.continuous e.left_inv)
  have key (u : X → X) (hu : Continuous u) (eu : u = id) :
      Surjective (fun p : PathQ x y => p.push hu) := by
    subst u
    simp only [push_id]
    exact surjective_id
  refine ⟨push_inj_of_left hf (continuous_snd.comp e.continuous) he, fun q => ?_⟩
  have hc := continuous_snd.comp e.continuous
  obtain ⟨p,hp⟩ := key _ (hc.comp hf) (funext he) (q.push hc)
  exact ⟨p,hi ((push_comp p hf hc).symm.trans hp)⟩

lemma push_symm {f : X → Y} (p : PathQ x y) (hf : Continuous f) :
    p.symm.push hf = (p.push hf).symm := by
  induction p using Path.Homotopic.Quotient.ind; rfl

lemma push_const (p : PathQ x y) (b : Y) :
    p.push (continuous_const (y := b)) = .refl b := by
  induction p using Path.Homotopic.Quotient.ind; rfl

lemma symm_left {z : X} (p : PathQ x y) (q : PathQ x z) (r : PathQ y z) :
    p.symm.trans q = r ↔ q = p.trans r :=
  ⟨by rintro rfl; rw [← trans_assoc,trans_symm,refl_trans],
    by rintro rfl; rw [← trans_assoc,symm_trans,refl_trans]⟩

end PathQ
end BSD.Plate

/-! ## Extending a fiber-path over a plot -/

namespace BSD.Plate
open CategoryTheory

open Common
open scoped Common.Analytic
open Function TopologicalSpace _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient PathQ

namespace PathQ
variable {X : Type} [TopologicalSpace X] {x y z a b c : X}
lemma sandwich (p : PathQ x y) (q : PathQ y z) (u : PathQ x a)
    (f : PathQ a b) (g : PathQ b c) :
    (p.trans q).symm.trans (u.trans (f.trans g)) =
      q.symm.trans ((p.symm.trans (u.trans f)).trans g) := by
  rw [symm_left, trans_assoc, ← trans_assoc q, trans_symm, refl_trans,
    trans_assoc _ _ g, ← trans_assoc p, trans_symm, refl_trans, trans_assoc]

lemma sandwich_zero (u : PathQ x y) :
    (.refl x : PathQ x x).symm.trans (u.trans (.refl _)) = u := by
  rw [symm_left, refl_trans, trans_refl]

end PathQ

namespace QP

variable {R : Type} [CommRing R] {Y : QP R} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {σ : Param R B} {x y z : B}

/-- Section lift. -/
@[instance_reducible] def rail (s : Y.Seat) (σ : Param R B) (x : B) : Y.space.total σ :=
  ⟨x,s.tip (σ x)⟩

lemma continuous_rail (s : Y.Seat) (σ : Param R B) : Continuous (rail s σ) := by
  exact (s.hom.continuous_total σ).comp (Sch.trivialTotal σ).symm.continuous

abbrev rise (Y : QP R) (σ : Param R B) (b : B) {u v : Y.space.pt (σ b)}
    (p : PathQ u v) := p.push (Y.space.continuous_incl σ b)

abbrev railQ (s : Y.Seat) (σ : Param R B) (p : PathQ x y) :=
  p.push (continuous_rail s σ)

lemma Fibered.rise_bijective [MetrizableSpace B] [ContractibleSpace B] (h : Y.Fibered σ)
    (x : B) (u v) : Bijective (rise Y σ x (u:=u) (v:=v)) := by
  obtain ⟨e,-,he⟩ := h.trivialize x
  exact bijective_of_product _ e (fun z => congrArg Prod.snd (he z))

lemma rise_pull {g : A → B} (hg : Continuous g) {a : A} {u v : Y.space.pt (σ (g a))} (p : PathQ u v) :
    (rise Y (σ.pull g hg) a p).push (Y.space.continuous_pullTotal σ g hg) = rise Y σ (g a) p :=
  (push_comp ..).symm

lemma rail_pull {g : A → B} (hg : Continuous g) (s : Y.Seat) {a b : A} (p : PathQ a b) :
    (railQ s (σ.pull g hg) p).push (Y.space.continuous_pullTotal σ g hg) =
      railQ s σ (p.push hg) :=
  (push_comp ..).symm.trans (push_comp p hg (continuous_rail s σ))

/-- Paths to a fiber point. -/
abbrev Last (s : Y.Seat) (σ : Param R B) (y : Y.space.total σ) :=
  PathQ (s.tip (σ y.1)) y.2

namespace Last

abbrev base (f : A → Y.space.total σ) (hf : Continuous f) :=
  (Y.space.continuous_projTotal σ).comp hf

abbrev over (f : A → Y.space.total σ) (hf : Continuous f) :=
  σ.pull _ (base f hf)

@[instance_reducible] def plot {f : A → Y.space.total σ} (hf : Continuous f)
    (a : A) : Y.space.total (over f hf) := ⟨a,(f a).2⟩

lemma continuous_plot {f : A → Y.space.total σ} (hf : Continuous f) :
    Continuous (plot hf) :=
  (Y.space.topPB_pullTotal σ _ (base f hf)).continuous hf continuous_id

variable (s : Y.Seat) {f : A → Y.space.total σ} (hf : Continuous f)

def Square (u : ∀ a, Last s σ (f a)) : Prop :=
  ∀ ⦃a b⦄ (p : PathQ a b),
    rise Y (over f hf) b (u b) = (railQ s (over f hf) p).symm.trans
      ((rise Y (over f hf) a (u a)).trans (p.push (continuous_plot hf)))

variable (t : Y.Threaded σ)
include t
variable [MetrizableSpace A] [ContractibleSpace A]

lemma bijective (a : A) (u v) : Bijective (rise Y (over f hf) a (u:=u) (v:=v)) :=
  (t _ (base f hf)).rise_bijective a _ _

lemma through (a) (v : Last s σ (f a)) :
    ∃! u, Square s hf u ∧ u a = v := by
  let τ := over f hf
  let w := rise Y τ a v
  have hs (b : A) : ∃ x : Last s σ (f b), ∀ p : PathQ a b,
      rise Y τ b x = (railQ s τ p).symm.trans (w.trans (p.push (continuous_plot hf))) := by
    let p := PathQ.some a b
    obtain ⟨x,h⟩ := (bijective hf t b ..).2
      ((railQ s τ p).symm.trans (w.trans (p.push (continuous_plot hf))))
    exact ⟨x, fun q => (Subsingleton.elim p q ▸ h)⟩
  choose u hu using hs
  refine ⟨u, ⟨fun b c p => ?_, ?_⟩, ?_⟩
  · let q := PathQ.some a b
    rw [hu c (q.trans p), hu b q]
    simp only [railQ,push_trans]
    exact sandwich ..
  · apply (bijective hf t a ..).1
    exact (hu a (.refl a)).trans (sandwich_zero w)
  · rintro g ⟨hg,rfl⟩
    funext b
    apply (bijective hf t b ..).1
    exact (hg (PathQ.some a b)).trans (hu b _).symm

lemma pull {u} (hu : Square s hf u)
    {D : Type} [TopologicalSpace D] [MetrizableSpace D] [ContractibleSpace D]
    {g : D → A} (hg : Continuous g) :
    Square s (hf.comp hg) (fun a => u (g a)) := by
  intro a b p
  let τ := over f hf
  have hi (u v) : Injective (fun q : PathQ
      (Y.space.incl (τ.pull g hg) b u) (Y.space.incl (τ.pull g hg) b v) =>
      q.push (Y.space.continuous_pullTotal τ g hg)) := by
    intro q r e
    obtain ⟨q,rfl⟩ := (bijective (hf.comp hg) t b ..).2 q
    obtain ⟨r,rfl⟩ := (bijective (hf.comp hg) t b ..).2 r
    exact congrArg _ ((bijective hf t (g b) ..).1
      ((rise_pull (Y:=Y) (σ:=τ) (a:=b) hg q).symm.trans (e.trans (rise_pull (Y:=Y) (σ:=τ) (a:=b) hg r))))
  apply hi
  dsimp only
  erw [push_trans, push_trans, push_symm]
  erw [rail_pull (σ:=τ) hg, rise_pull (σ:=τ) hg, rise_pull (σ:=τ) hg]
  have pe : (p.push (continuous_plot (hf.comp hg))).push (Y.space.continuous_pullTotal τ g hg) =
      (p.push hg).push (continuous_plot hf) :=
    (push_comp ..).symm.trans (push_comp p hg (continuous_plot hf))
  erw [pe]
  exact hu (p.push hg)

end Last

namespace Threaded
open Last

variable (t : Y.Threaded σ) (s : Y.Seat)

def frame : PathSys.Plots (Last s σ) where
  good _f hf u :=
    ∀ (D : Type) [TopologicalSpace D] [MetrizableSpace D] [ContractibleSpace D]
      (g : D → _) (hg : Continuous g), Square s (hf.comp hg) (fun a => u (g a))
  pull h hg _ _ _ _ _ hi := h _ _ (hg.comp hi)
  through _ hf a v := by
    obtain ⟨u,⟨hu,e⟩,un⟩ := through s hf t a v
    exact ⟨u, ⟨fun _ _ _ _ _ => Last.pull s hf t hu, e⟩,
      fun w hw => un w ⟨hw.1 _ _ continuous_id,hw.2⟩⟩

abbrev ride := (t.frame s).pathSys

lemma ride_square [MetrizableSpace A] [ContractibleSpace A]
    {f : A → Y.space.total σ} (hf : Continuous f) {a b : A} (p : PathQ a b) (u) :
    rise Y (over f hf) b ((t.ride s).along (p.push hf) u) =
      (railQ s (over f hf) p).symm.trans
        ((rise Y (over f hf) a u).trans (p.push (continuous_plot hf))) := by
  obtain ⟨w,hw,rfl⟩ := ((t.frame s).through f hf a u).exists
  erw [show (t.ride s).along _ _ = w b from (t.frame s).flat hw p]
  exact hw _ _ continuous_id p

end Threaded
end QP
end BSD.Plate

/-! ## Section splitting -/

namespace BSD.Plate
open CategoryTheory

open Common
open scoped Common.Analytic
open Function TopologicalSpace _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient PathQ

namespace QP

variable {R : Type} [CommRing R] {Y : QP R} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {σ : Param R B} {x y z : B}

abbrev lower (Y : QP R) {a b : Y.space.total σ} (p : PathQ a b) :=
  p.push (Y.space.continuous_projTotal σ)

lemma lower_rail (s : Y.Seat) (σ : Param R B) (p : PathQ x y) :
    lower Y (railQ s σ p) = p :=
  (push_comp ..).symm.trans (push_id p)

namespace Threaded
open Last

variable (t : Y.Threaded σ) (s : Y.Seat)

lemma ride_rise {a b : Y.space.total σ} (p : PathQ a b) (u) :
    rise Y σ b.1 ((t.ride s).along p u) =
      (railQ s σ (lower Y p)).symm.trans ((rise Y σ a.1 u).trans p) := by
  induction p using PathSys.path_induction with
  | step f hf =>
    have h := t.ride_square s hf PathSys.unitPath u
    apply_fun (fun q => q.push (Y.space.continuous_pullTotal σ _ (base f hf))) at h
    erw [push_trans, push_trans, push_symm, rail_pull, rise_pull, rise_pull,
      ← push_comp] at h
    erw [push_comp PathSys.unitPath hf (Y.space.continuous_projTotal σ)] at h
    exact h

lemma ride_fiber (x : B) {a b : Y.space.pt (σ x)} (p : PathQ a b) (u : PathQ (s.tip (σ x)) a) :
    (t.ride s).along (rise Y σ x p) u = u.trans p := by
  induction p using PathSys.path_induction with
  | step g hg =>
    let f := Y.space.incl σ x ∘ g
    have hf : Continuous f := (Y.space.continuous_incl σ x).comp hg
    have hc : Continuous (Y := Y.space.pt (σ x)) (fun y : Y.space.total (over f hf) => (y.2 : Y.space.pt (σ x))) := by
      exact (Y.space.isEmbedding_incl σ x).continuous_iff.mpr
        (Y.space.continuous_pullTotal σ _ (base f hf))
    have h := t.ride_square s hf PathSys.unitPath u
    apply_fun (fun q => q.push hc) at h
    unfold rise railQ at h
    erw [push_trans, push_trans, push_symm,
      ← push_comp, ← push_comp, ← push_comp, ← push_comp] at h
    erw [push_id, push_id, push_const PathSys.unitPath (s.tip (σ x)), refl_trans] at h
    erw [push_comp PathSys.unitPath hg (Y.space.continuous_incl σ x)] at h
    exact h

include t in
lemma rise_inj {b : Y.space.pt (σ x)} :
    Injective (rise Y σ x (u:=s.tip (σ x)) (v:=b)) := by
  intro p q h
  have e := t.ride_fiber s x p (.refl _)
  rw [h,ride_fiber,refl_trans,refl_trans] at e
  exact e.symm

abbrev Lo (s : Y.Seat) (σ : Param R B) (x : B) :=
  PathQ (s.tip (σ x)) (s.tip (σ x))

abbrev leanQ (p : PathQ x y) : Lo s σ x → Lo s σ y :=
  (t.ride s).along (railQ s σ p)

lemma slide (p : PathQ x y) (u) :
    (rise Y σ x u).trans (railQ s σ p) =
      (railQ s σ p).trans (rise Y σ y (t.leanQ s p u)) := by
  rw [← symm_left]
  have h := t.ride_rise s (railQ s σ p) u
  rw [lower_rail] at h
  exact h.symm

include t in
lemma factor (p : PathQ (rail s σ x) (rail s σ y)) :
    ∃ g : Lo s σ y, p = (railQ s σ (lower Y p)).trans (rise Y σ y g) := by
  refine ⟨(t.ride s).along p (.refl _), (symm_left ..).mp ?_⟩
  have e := t.ride_rise s p (.refl _)
  unfold rise at e
  erw [push_refl,refl_trans] at e
  exact e.symm

lemma leanQ_mul (p : PathQ x y) (g h : Lo s σ x) :
    t.leanQ s p (g.trans h) = (t.leanQ s p g).trans (t.leanQ s p h) := by
  have e := (t.ride s).along_trans (rise Y σ x h) (railQ s σ p) g
  erw [t.slide, ride_fiber, PathSys.along_trans, ride_fiber] at e
  exact e.symm

lemma leanQ_one (p : PathQ x y) :
    t.leanQ s p (.refl _) = .refl _ := by
  let g := t.leanQ s p (.refl _)
  have e : g = g.trans g := by simpa using t.leanQ_mul s p (.refl _) (.refl _)
  have h := (symm_left ..).mpr e
  rw [symm_trans] at h
  exact h.symm

end Threaded
end QP
end BSD.Plate

/-! ## Transport of fiber loops -/

namespace BSD.Plate
open CategoryTheory

open Common
open scoped Common.Analytic
open Function TopologicalSpace _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient PathQ

namespace QP

variable {R : Type} [CommRing R] {Y : QP R} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {σ : Param R B} {x y z : B}

namespace Threaded
open TruncPath
variable (t : Y.Threaded σ) (s : Y.Seat) (d : ℕ) (q : PathQ x y)

local notation "P" x:arg => Y.tPath (σ x) d s s

def tilt : P x →ₗ[ℚ] P y :=
  lift ℚ d _ ((order_cls ℚ d).pullback (t.leanQ s q)
    (fun g => ⟨_, t.leanQ_mul s q g⟩))

lemma tilt_cls (g) :
    t.tilt s d q (cls ℚ d g) = cls ℚ d (t.leanQ s q g) :=
  lift_cls ..

lemma tilt_one : t.tilt s d q 1 = 1 := by rw [← cls_refl, tilt_cls, leanQ_one, cls_refl]

lemma tilt_loops (g) : ∃ h, cls ℚ d h = t.tilt s d q (cls ℚ d g) :=
  ⟨_, (t.tilt_cls s d q g).symm⟩

lemma tilt_mul (p u) :
    t.tilt s d q (p * u) = t.tilt s d q p * t.tilt s d q u := by
  induction p using TruncPath.P.inductionOn with
  | cls g =>
    induction u using TruncPath.P.inductionOn with
    | cls h => simp [TruncPath.mul_def,tilt_cls,leanQ_mul]
    | _ => simp_all [mul_add]
  | _ => simp_all [add_mul]

lemma tilt_trans (r : PathQ y z) (p) :
    t.tilt s d (q.trans r) p = t.tilt s d r (t.tilt s d q p) := by
  induction p using TruncPath.P.inductionOn with
  | cls =>
    rw [tilt_cls, tilt_cls, tilt_cls]
    unfold leanQ railQ
    rw [push_trans,PathSys.along_trans]
  | _ => simp_all

lemma tilt_refl (p) : t.tilt s d (.refl x) p = p := by
  induction p using TruncPath.P.inductionOn with
  | cls => rw [tilt_cls, leanQ, railQ, push_refl, PathSys.along_refl]
  | _ => simp_all

lemma tilt_aug (p) : aug (t.tilt s d q p) = aug p := by
  induction p using TruncPath.P.inductionOn <;> simp_all [tilt_cls]

lemma leanQ_map {Z : QP R} (u : Z.Threaded σ) (f : Y ⟶ Z) (g) :
    u.leanQ (s ≫ f) q (g.push (f.pt (σ x)).hom.continuous) =
      (t.leanQ s q g).push (f.pt (σ y)).hom.continuous := by
  have railM :
      (railQ s σ q).push (f.hom.continuous_total σ) = railQ (s ≫ f) σ q :=
    (push_comp ..).symm
  have ri (x : B) (g : Lo s σ x) :
      (rise Y σ x g).push (f.hom.continuous_total σ) =
        rise Z σ x (g.push (f.pt (σ x)).hom.continuous) :=
    (push_comp ..).symm.trans (push_comp g (f.pt (σ x)).hom.continuous _)
  apply u.rise_inj (s ≫ f)
  have e := t.slide s q g
  apply_fun (fun p => p.push (f.hom.continuous_total σ)) at e
  erw [push_trans,push_trans,railM,ri,ri] at e
  exact ((symm_left ..).mpr (u.slide ..)).symm.trans ((symm_left ..).mpr e)

lemma tilt_map {Z : QP R} (u : Z.Threaded σ) (f : Y ⟶ Z) {a : Z.Seat} (h : s ≫ f = a) (p) :
    u.tilt a d q (mapTo (f.pt (σ x)).hom (f.tip_eq h _) (f.tip_eq h _) p) =
      mapTo (f.pt (σ y)).hom (f.tip_eq h _) (f.tip_eq h _) (t.tilt s d q p) := by
  subst a
  induction p with
  | cls g =>
    rw [mapTo_cls,tilt_cls,tilt_cls,mapTo_cls]
    erw [send_rfl,send_rfl]
    exact congrArg _ (t.leanQ_map s q u f g)
  | _ => simp_all

open Sing

lemma tilt_head {Z : TopCat.{0}} (f : ∀ b, Y.pt (σ b) ⟶ Z)
    (hf : Continuous (fun y : Y.space.total σ => f _ y.2)) (h : 1 ≤ d) (p u) :
    head _ h (t.tilt s d q p) ((bPull (f y).hom.continuous ℚ).sliceQ 1 u) =
      head _ h p ((bPull (f x).hom.continuous ℚ).sliceQ 1 u) := by
  have back (b : B) (g : Lo s σ b) :
      head _ h (cls ℚ d g) ((bPull (f b).hom.continuous ℚ).sliceQ 1 u) =
        evalLoop (rise Y σ b g) (bPull hf ℚ u.1) := by
    rw [head_cls,evalLoop_bPull]
    unfold rise
    rw [← PathQ.push_comp]
    exact evalLoop_bPull g (f b).hom.continuous u.1
  induction p using TruncPath.P.inductionOn with
  | cls =>
    rw [tilt_cls,back,back,← evalLoop_conjugate (railQ s σ q)]
    erw [← t.slide, trans_assoc, trans_symm, trans_refl]
  | _ => simp_all

end Threaded
end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
