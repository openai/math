module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Preliminary
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap

/-!
# Interpolation of actions

Criterion: to check an identity of maps to a generic mixed width,
postcompose by sections to a split larger width. For natural maps
this just amounts to checking the identity there.

Intermediate stage of construction: an action integral, natural and
given at split widths, without yet requiring further laws.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {a : ℕ} {b : Frame a} {Q R A B d : HMat ℕ}

namespace Frame

structure FitBox (b : Frame a) (A B d : HMat ℕ) : Prop where
  valid : b.Valid
  src : (A-d).PD b.mark
  tgt : A.PD b.mark
  rear : b.rear.OK B

lemma Valid.ok_front (h : b.Valid) : b.front.OK A ↔ A.PD b.mark := by
  rw [front, ok_mk_mark]
  exact ⟨fun k => ⟨k.2.1, k.2.2⟩, fun k => ⟨h.color_mark, k.toWidth, k.pd⟩⟩

lemma FitBox.width (h : b.FitBox A B d) : d.Width b.mark := by
  simpa using h.tgt.toWidth.sub h.src.toWidth

lemma FitBox.fits (h : b.FitBox A B d) : b.Fits (A+B) d where
  ok := h.valid.ok_split (h.valid.ok_front.mpr h.tgt) h.rear
  sub := by
    rw [add_sub_right_comm]
    exact h.valid.ok_split (h.valid.ok_front.mpr h.src) h.rear
  on := h.width.on

lemma Fits.box (h : b.Fits (A+B) d) (hA : A.On b.mark) (hB : B.On b.aux) :
    b.FitBox A B d := by
  have m := h.mark
  have k := h.ok.aux
  rw [h.valid.front_add hA hB] at m
  rw [h.valid.rear_add hA hB] at k
  exact ⟨h.valid, h.valid.ok_front.mp m.sub, h.valid.ok_front.mp m.ok, k⟩

lemma FitBox.on_aux (h : b.FitBox A B d) : B.On b.aux :=
  (ok_mk_aux.mp h.rear).on

lemma Fits.above_box (h : b.Fits Q d) :
    ∃ A B, b.FitBox A B d ∧ Q ≤ A+B := by
  obtain ⟨_, ⟨A,hA,B,hB,rfl⟩, hw, hle⟩ :=
    (Pen.cofinal_all _).boxDom (Pen.cofinal_all _) h.valid.disj Q h.ok.width
  exact ⟨A, B, (h.of_le hw hle).box hA.on hB.on, hle⟩

end Frame

variable {T : Tower} {W : Coh} (M : Mix T W a)

abbrev go (b Q) := W.η.ob (M.obj b Q)
abbrev gm (b Q R x) := W.η.arr ((M.pen b).map Q R x)

lemma gm_on (b Q R x) : M.gm b Q R x :ₒ M.go b Q ⟶ M.go b R := by wt

structure Piece [W.Coords] (b : Frame a) (d : HMat ℕ) (m : LitMult T.E)
    (f : HMat ℕ → W.G.Arr) : Prop where
  on {Q : _} : b.Fits Q d → f Q :ₒ M.go b (Q-d) ⟶ M.go b Q
  natural {Q R : _} {x} : b.Fits Q d → b.Fits R d → x ∈ T.H (R-Q) →
    M.gm b Q R x ⊚ f Q = f R ⊚ M.gm b (Q-d) (R-d) x
  box {A B : _} : b.FitBox A B d →
    f (A+B) = W.act T.E (A-d) A m * (M.go b.rear B).id

class Interpolated [T.CoreBridge] [W.Coords] : Prop extends M.Preliminary where
  piece {b : _} {d : _} {m} : Adm d m → M.Piece b d m (fun Q => M.mult b Q d m)
  cost {b : _} {Q d : _} {m c} :
    Frame.Fits b Q d → Good d m c →
    W.Integral (M.obj b (Q-d)) ((W.place none).shift c (M.obj b Q)) (M.mult b Q d m)

section
variable [W.Coords] [T.Laws] [Pen.Laws] [M.Laws]

lemma gm_ext {f g X} (hq : b.OK Q) (hr : b.OK R) (hle : Q ≤ R)
    (hf : f :ₒ X ⟶ M.go b Q) (hg : g :ₒ X ⟶ M.go b Q)
    (he : ∀ x ∈ T.H (R-Q), M.gm b Q R x ⊚ f = M.gm b Q R x ⊚ g) :
    f = g :=
  ((M.ex hq.valid).toLex.pushT W.η).map_ext (hq.mem M) (hr.mem M) hle hf hg he

lemma Piece.unique {M : Mix T W a} [M.Laws] {m f g}
    (hf : M.Piece b d m f) (hg : M.Piece b d m g) (hq : b.Fits Q d) :
    f Q = g Q := by
  obtain ⟨A,B,h,hle⟩ := hq.above_box
  apply M.gm_ext hq.ok h.fits.ok hle (hf.on hq) (hg.on hq)
  intro x hx
  rw [hf.natural hq h.fits hx, hg.natural hq h.fits hx, hf.box h, hg.box h]

end

variable [W.Coords] [T.CoreBridge] [M.Interpolated]

lemma piece (b) {m} : Adm d m → M.Piece b d m (fun Q => M.mult b Q d m) :=
  Interpolated.piece

lemma gm_mult {m x} (hq : b.Fits Q d) (hr : b.Fits R d)
    (hm : Adm d m) (hx : x ∈ T.H (R-Q)) :
    M.gm b Q R x ⊚ M.mult b Q d m = M.mult b R d m ⊚ M.gm b (Q-d) (R-d) x :=
  (M.piece b hm).natural hq hr hx

lemma mult_box {m} (h : b.FitBox A B d) (hm : Adm d m) :
    M.mult b (A+B) d m = W.act T.E (A-d) A m * (M.go b.rear B).id :=
  (M.piece b hm).box h

end OAI.NumberTheory.BSD.RADCOM.Mix
