module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Optics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local

/-!
# Window arcs

Arc diagrams in finite windows and the obstruction splitting law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d : Stage}

namespace Stage

abbrev page (d : Stage) (A : Type*) (r : Pole) := d.layout A Seam r

abbrev Row (d : Stage) (I : Type) := d.Rows I Seam

abbrev RowV (d : Stage) (I : Type) (b : Budget ι) := d.Rows I (Ctrl b.u Seam)

def rowAt (j : ι) (s : d.RowV I b) : d.Row I :=
  ⟨atSeam j s.val, Stage.ok_ctrl.mp s.property j⟩

theorem rowAt_mono (j : ι) : Monotone (rowAt (d := d) (I := I) (b := b) j) :=
  fun _ _ h i k => h i k j

end Stage
open Stage

variable {W : ScalarCore (d.page A r) L M}

namespace WindowLaw

variable (H : WindowLaw d W)

def hereArc (k : I ↪ A) :
    d.Row I ⥤ Net (I → Arc Pole) (RawOver (M (Set.range k))) :=
  prolongFamily _ (H.here k) (fun _ _ => optic.zoom _)

def arc (k : I ↪ A) :
    d.Row I ⥤ Net (I → Arc Pole) (Raw R) :=
  H.hereArc k ⋙ (Functor.whiskeringRight _ _ _).obj (RawOver.forget _)

def vpArc (b : Budget ι) (k : ι → I ↪ A) :
    d.RowV I b ⥤ Net (I → Arc (Ctrl b.u Pole)) (VP L b (fun j => M (Set.range (k j)))) :=
  prolongFamily _ (H.vp b k) (fun _ _ => coptic.zoom _)

theorem hereBay (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) :
    Bay (fun i => optic.zoom (s.val.offset i)) (fun i => optic.zoom (t.val.offset i))
      ((H.hereArc k).go h) ((hereWin d W k).go h) :=
  (H.here k s).bay (H.here k t) _ _ _

theorem bay (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) :
    Bay (fun i => optic.zoom (s.val.offset i)) (fun i => optic.zoom (t.val.offset i))
      ((H.arc k).go h) ((rawWin d W k).go h) :=
  (H.hereBay k h).post (RawOver.forget _)

theorem vpBay (b : Budget ι) (k : ι → I ↪ A) {s t : d.RowV I b} (h : s ≤ t) :
    Bay (fun i => coptic.zoom (s.val.offset i)) (fun i => coptic.zoom (t.val.offset i))
      ((H.vpArc b k).go h) ((vpWin d W b k).go h) :=
  (H.vp b k s).bay (H.vp b k t) _ _ _

/-- Evaluation of the VP arcs agrees strictly with the pointwise arcs. -/
theorem eval_arc (k : ι → I ↪ A) {s t : d.RowV I b} (h : s ≤ t) (j : ι) :
    Same (Functor.whiskerRight ((H.vpArc b k).go h) (VP.eval j))
      (pullNat ((H.arc (k j)).go (rowAt_mono j h)) fun _ => arcs (look j).toOrderHom) :=
  let v := H.vpBay b k h
  let w := H.bay (k j) (rowAt_mono j h)
  (v.post (VP.eval j)).unique (w.pull
    (fun i => look_align (offset_at s.val j i))
    (fun i => look_align (offset_at t.val j i))
    (fun i => look_follows (offset_at s.val j i))
    (fun i => look_follows (offset_at t.val j i)))

end WindowLaw

namespace Stage

abbrev keyOn (d : Stage) (r : Pole) (k : I ↪ A) (s : d.Row I) (x : I → Pole) :=
  winKey_on (r := r) k s.property x

abbrev keyGood (d : Stage) (r : Pole) (k : I ↪ A) (s : d.Row I) (x : I → Pole) :=
  (d.keyOn r k s x).good

abbrev keyV (r : Pole) (k : ι → I ↪ A) (s : d.RowV I b) (x : I → Ctrl b.u Pole) :=
  fun j => winKey r (k j) (atSeam j s.val) (atPole j x)

abbrev keyFits (d : Stage) (r : Pole) (k : ι → I ↪ A) (s : d.RowV I b) (x : I → Ctrl b.u Pole) :=
  winKey_fits (r := r) k s.property x

theorem keyV_mono (k : ι → I ↪ A) {s t : d.RowV I b} {x y : I → Ctrl b.u Pole}
    (h : s ≤ t) (e : x ≤ y) :
    keyV r k s x ≤ keyV r k t y := fun j => winKey_mono _ (rowAt_mono j h) (fun i => e i j)

end Stage

variable (W)

theorem step_rawWin (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) {x y : I → Pole} (e : x ≤ y) :
    step ((rawWin d W k).go h) e =
      W.rawMap (d.keyGood r k s x) (d.keyGood r k t y) (winKey_mono k h e) :=
  W.rawMap_comp _ (d.keyGood r k s y) _ _ _

theorem step_hereWin (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) {x y : I → Pole} (e : x ≤ y) :
    step ((hereWin d W k).go h) e =
      W.hereMap (d.keyOn r k s x) (d.keyOn r k t y) (winKey_mono k h e) :=
  W.hereMap_comp _ (d.keyOn r k s y) _ _ _

theorem step_vpWin (k : ι → I ↪ A) {s t : d.RowV I b} (h : s ≤ t)
    {x y : I → Ctrl b.u Pole} (e : x ≤ y) :
    step ((vpWin d W b k).go h) e =
      W.map (d.keyFits r k s x) (d.keyFits r k t y) (keyV_mono k h e) :=
  W.map_comp _ (d.keyFits r k s y) _ _ _

theorem rawWin_split (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) (x) :
    IsSplitMono (((rawWin d W k).go h).app x) := by change IsSplitMono (W.rawMap _ _ _); infer_instance

theorem vpWin_split (k : ι → I ↪ A) {s t : d.RowV I b} (h : s ≤ t) (x) :
    IsSplitMono (((vpWin d W b k).go h).app x) := by change IsSplitMono (W.map _ _ _); infer_instance

variable {W}

/-- The test-independent splitting and binary laws. -/
structure Clear (d : Stage) (W : ScalarCore (d.page A r) L M) : Prop
    extends WindowLaw d W where
  softV {I ι : Type} [Finite I] {b : Budget ι}
    (k : ι → I ↪ A) {s t : d.RowV I b} (h : s ≤ t) :
    Softens s.val.offset t.val.offset ((vpWin d W b k).go h)

theorem RectLaw.clear {W : ScalarCore (RectLayout A Seam r) L M}
    (h : RectLaw W) : Clear .rect W where
  toWindowLaw := h.window
  softV {_ _ _ _} k {s t} _ := by
    have e : s = t := Subtype.ext ((show s.val = 0 from s.property).trans
      (show t.val = 0 from t.property).symm)
    subst t; rw [Functor.go_refl]
    exact (h.window.vp _ k s).softens

def constRow (b : Budget ι) (s : d.Row I) : d.RowV I b :=
  ⟨{
    atPair i j := Ctrl.const b.u (s.val i j)
    diagonal i := Ctrl.ext (funext fun _ => s.val.diagonal i)
    symm i j := Ctrl.ext (funext fun _ => s.val.symm i j)
  }, Stage.ok_ctrl.mpr fun _ => s.property⟩

theorem constRow_mono (b : Budget ι) : Monotone (constRow (I := I) (d := d) b) :=
  fun _ _ h i j _ => h i j

namespace Clear
variable (H : Clear d W)
include H

theorem softHere (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) :
    Softens s.val.offset t.val.offset ((hereWin d W k).go h) := by
  let b := spotBudget
  let f : Pole →o Ctrl b.u Pole := ⟨Ctrl.const _,fun _ _ h _ => h⟩
  let r₀ : ℝ →+o Ctrl b.u ℝ := ⟨Ctrl.const _,fun _ _ h _ => h⟩
  have g (s : d.Row I) (i) : Align (s.val.offset i) ((constRow b s).val.offset i) f r₀ :=
    ⟨fun t => ⟨Ctrl.ext (funext fun _ => t.inf_eq),Ctrl.ext (funext fun _ => t.sup_eq)⟩,
      fun a => Ctrl.ext <| funext fun _ => congrArg (mass a + ·) (offset_at (constRow b s).val _ i),
      fun _ => Ctrl.ext (funext fun _ => rfl)⟩
  have t := ((H.softV (fun _ => k) (constRow_mono b h)).post (VP.evalOver ())).pull
    (m := fun _ => f) (w := fun _ => r₀) (g s) (g t)
  exact t

theorem soft (k : I ↪ A) {s t : d.Row I} (h : s ≤ t) :
    Softens s.val.offset t.val.offset ((rawWin d W k).go h) :=
  (H.softHere k h).post (RawOver.forget _)

end Clear

theorem Softens.obsSplit {C : Type*} [Category* C] [Preadditive C]
    {o p : I → ℝ} {V W : Net (I → Pole) C} {f : V ⟶ W}
    (h : Softens o p f) : ObsSplit o p f := by
  intro F G g k
  obtain ⟨l,r,e,e',w⟩ := k
  exact h.on_iso l r e e' w

theorem Clear.nullLaw {V : Scalar (NullLayout A Seam r) L M}
    (h : Clear .full V.toScalarCore) : NullLaw V where
  window := h.toWindowLaw
  box k s := h.raw k s
  obs k _ _ e := (h.soft k e).obsSplit
  obs' k _ _ e := (h.softHere k e).obsSplit

theorem winKey_base {I : Type} [Finite I] (r : Pole) (k : I ↪ A) :
    winKey r k (0 : SeamTuple I Seam) (fun _ => r) = Twist.base r :=
  Twist.inflate_base ..

theorem winKey_trans {I J : Type} [Finite I] [Finite J]
    (r : Pole) (k : I ↪ A) (e : J ↪ I) (s : SeamTuple J Seam) (X) :
    winKey r k (s.extend e) (puts e (fun _ => r) X) = winKey r (e.trans k) s X := by
  rw [winKey,winKey, ← Twist.inflate_inflate]
  apply congrArg
  apply Twist.ext
  · funext i
    by_cases h : i ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h; simp
    · simp [h]
  · simp

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
