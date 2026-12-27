module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Bight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Bend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Register
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout.HdrTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header.HeaderRead

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Aft
open scoped ObjLinear

variable {C : Context} {W : WX C} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}

namespace Ward

variable (h : W.Ward ps x c) (m : W.Tagged ps x c) (r : W.Rear) (V : Primary) (d : W.T)
variable {X Y Z : W.vpG (Glass.rat C.R)}
variable (a : RepAt (W.stage (Glass.rat C.R) ps r.word) d X)
variable (b : RepAt (W.stage (Glass.rat C.R) ps (r.negVoice V x c)) d Y)
variable (z : RepAt (W.stage (Glass.rat C.R) ps (h.two r V)) d Z)


def rearVP (p : Nat.Primes) :=
  colSec (h.jetNegRear r V p) d (Box.onRep (x := (W.shelf ps r.word).box d) a (Glass.ratTowerPlus _ p))
    (Box.onRep (x := (W.shelf ps (r.negVoice V x c)).box d) b (Glass.ratTowerPlus _ p))

abbrev rearPitch : Neg V W.support X.raw Y.raw where
  cols i p := (h.rearVP r V d a b p).push (VP.eval i)
  over i p := ⟨fun l => ((h.rearVP r V d a b p).col l).over i,
    fun l => ((h.rearVP r V d a b p).row l).over i⟩

private lemma run {u v : W.α → Wrd W.I} (g : Glass C.R)
    {A B : W.vpG g} (i : Spool g (W.shelf ps u) d A) (j : Spool g (W.shelf ps v) d B)
    (k : g.Over) (f : ∀ w, WOp (u w) (v w)) :
    (k.pushVP W).map (i.ink j (W.evalG0 g ps f)) =
      (i.more k).ink (j.more k) (W.evalG0 (g.trans k) ps f) := by
  rw [← i.ink_cast j k]
  unfold evalG0
  rw [← cast_evalG,Tray.castSat_nat]


include m z in
lemma towed (hx : X.IsConcrete) (hy : Y.IsConcrete) :
    Towed W.b (h.rearPitch r V d a b) := by
  intro P hd n e
  obtain ⟨_,k⟩ := h.pass_rear m (h.partner r V) V d b z P hd
  let i := Spool.mk (m.blank r.valid) a
  let j := Spool.mk (m.blank (h.partner r V).valid) b
  let l := Spool.mk (m.blank
    ((h.partner r V).voice_ok V x c m.light)) z
  let f := l.ink i (W.evalG0 _ _ (h.capOp r V))
  let g := i.ink l (W.evalG0 _ _ (h.cupOp r V))
  refine bend e (W.layout P hd m.light) hx hy (h.rearPitch r V d a b) k.plot f g ?_ ?_
  · intro w p v
    rw [(k.plot.law w).columns_col, (k.plot.law w).write p _ _
      (fun u => (h.read (h.partner r V) V d b z w p).col_row v u)]
    let s := Glass.ratTowerPlus C.R p
    have k : (h.readVP (h.partner r V) V d b z p).col v ≫ (s.pushVP W).map f =
        (h.rearVP r V d a b p).row (Module.Dual.eval ℚ_[p] _ v) := by
      unfold f
      rw [run]
      exact ((j.more s).ink_comp (l.more s) (i.more s) ((h.jetRear _ V p).col v) _).symm.trans
        (congrArg _ (h.cap_pair r V p v))
    exact ((VP.eval w).map_comp _ _).symm.trans (congrArg (VP.eval w).map k)
  · intro w p v
    let s := Glass.ratTowerPlus C.R p
    have k : (s.pushVP W).map g ≫ (h.readVP (h.partner r V) V d b z p).row v =
        (h.rearVP r V d a b p).col v := by
      unfold g
      rw [run]
      exact ((i.more s).ink_comp (l.more s) (j.more s) _ ((h.jetRear _ V p).row v)).symm.trans
        (congrArg _ (h.cup_pair r V p v))
    exact ((VP.eval w).map_comp _ _).symm.trans (congrArg (VP.eval w).map k)

end Ward

open Bead

private lemma readN (H : W.Header) (V : Primary) (p : Nat.Primes) (τ : ℕ) :
    (H.ward τ).rearVP .solo V H.d (H.qrep (H.S τ)) (H.qrep (H.N V τ)) p =
      H.nVP V p τ := by
  unfold Ward.rearVP
  erw [H.onRep H.Q (H.S τ) (H.QF p), H.onRep H.Q (H.N V τ) (H.QF p)]
  rfl

lemma header_towed (H : W.Header) (V : Primary) (τ : ℕ)
    (a : Neg V W.support (fun i => ((H.bead i).S τ).rational)
      (fun i => ((H.bead i).N V τ).rational))
    (ha : ∀ i p, a.cols i p = (H.bead i).jetN V p τ) :
    Towed W.b a := by
  have e : a = (H.ward τ).rearPitch .solo V H.d (H.qrep (H.S τ)) (H.qrep (H.N V τ)) := by
    suffices ∀ x y : Neg V W.support _ _, x.cols = y.cols → x = y by
      refine this _ _ (funext₂ fun i p => ?_)
      rw [ha,H.bead_jetN, ← readN]
    rintro ⟨x,_⟩ ⟨y,_⟩ (h : x = y)
    cases h; rfl
  rw [e]
  exact (H.ward τ).towed (W.bead_tagged ..) .solo V H.d _ _
    (H.qrep (plus V H.s.hi * minus V H.s.hi,τ))
    (W.beadVP_concrete ..) (W.beadVP_concrete ..)


lemma axle {I : Type} (V : Primary) (s : Bead.Spec) (k : I → C.model.axes) (τ : ℕ)
    (a : Neg V (fun i => (s.on C (k i)).support)
      (fun i => ((s.on C (k i)).S τ).rational) (fun i => ((s.on C (k i)).N V τ).rational))
    (ha : ∀ i p, a.cols i p = (s.on C (k i)).jetN V p τ) :
    Towed (.basic 0) a := by
  let W := (hub C).pull k (.basic 0)
  have h : W.b.Bounded := ⟨(Budget.basic 0).u (),fun _ => le_rfl⟩
  exact header_towed ⟨h,(),s⟩ V τ a ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
