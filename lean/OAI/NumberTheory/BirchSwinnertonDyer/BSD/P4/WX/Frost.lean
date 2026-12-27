module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Sail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-!
# Unary operation formulas on marked slots

* Marked list `hx.frost v t`; literal list, independent of x in a tagging.
* `hx.frostSat hy v t f` evaluates a degree-zero WOp at that slot,
  for unary words x → y at the common root.
  `hx.frostR hy v a t f` that map on Γ in the full cap convention.
* Betti WOps `p.flashOut` etc. available, with clamp to nonnegative
  duration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat QSlot _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C) (t : W.Depth)

/-- Mark duration as cut (clamp). -/
abbrev span : Cut W.Depth := ⟨t ⊔ 0, le_sup_right⟩

lemma span_cuts (a) :
    (Gate.arch a (W.span t)).cuts W.dial = [W.pin a W.north t] :=
  (W.arch_cuts ..).trans (congrArg ([·]) (W.pin_max_zero ..))

abbrev FlashShort (c : W.α → ℝ) (t : W.Depth) :=
  Poly W.b.u (fun i => max (t i) 0 / Real.exp (c i))

namespace Pose

variable {W} {p : W.Pose} {X : W.α → Ribbon}
variable {x y : W.α → Wrd Unit}

abbrev face (p : W.Pose) (x : W.α → Wrd Unit) (i : W.α) :=
  (x i).reaxis fun _ => p.root

abbrev FaceOp (p : W.Pose) (x y : W.α → Wrd Unit) :=
  ∀ i, WOp (p.face x i) (p.face y i)

namespace Lays
variable (h : p.Lays X)

/-- Marked cuts. -/
abbrev frost (v t) := W.pin p.root v t :: h.box.ps

@[simp] lemma ice_span : h.ice (W.span t) = h.frost W.north t :=
  congrArg (· :: _) (W.pin_max_zero ..)

lemma frost_slot (v t) : W.station.Slot (h.frost v t) (p.word X) :=
  h.spokes_mark h.valid_word ..

variable (hx : p.Lays (fun i => (X i).tag (x i)))
variable (hy : p.Lays (fun i => (X i).tag (y i)))

lemma frost_face (v t) : W.station.Slot (hx.frost v t) (p.face x) :=
  hx.frost_slot v t

/-- Unary face action at a mark, evaluated at degree zero. -/
abbrev frostSat (v t) (f : p.FaceOp x y) :
    Sat (hx.sysR v t) (hy.sysR v t) 0 :=
  W.realize (hx.frost v t) 0 f

lemma same_top (a) : hx.top a + 0 ≤ hy.top a := (add_zero _).le

/-- Section formula at a mark, unary WOp. -/
abbrev frostR (v a t) (f : p.FaceOp x y) :
    (Γ (hx.sysR v t)).obj (hx.top a) ⟶ (Γ (hy.sysR v t)).obj (hy.top a) :=
  (hx.frostSat hy v t f).Γ.app _ _ (hx.same_top hy a)

abbrev frostB (v : W.Plc) (k l) (f : p.FaceOp x y) :=
  hx.frostR hy v (v.single (-k)) (l-k) f

lemma frost_has {v : W.Plc} {t : W.Depth} {x y : W.α → Wrd W.I}
    {f : ∀ i, WOp (x i) (y i)} {d}
    (hf : W.station.Has [W.pin p.root v t] d f) :
    W.station.Has (h.frost v t) d f := by
  exact hf.res (h.spokes_mark hf.src.valid ..) (h.spokes_mark hf.tgt.valid ..)
    (W.station.restr (by simp [frost]))

lemma pin_sub_frost (v t) : [W.pin p.root v t] ⊆ h.frost v t := by
  simp [frost]

@[reassoc]
lemma res_frostSat {v t} {f : p.FaceOp x y}
    (hf : W.station.Has [W.pin p.root v t] 0 f) (a b k) :
    (QSlot.res _ _ _ (killed_of_subset (W.trunk (p.face x)) (hx.pin_sub_frost v t))).app a ≫
      (hx.frostSat hy v t f).app a b k =
    (W.realize [W.pin p.root v t] 0 f).app a b k ≫
      (QSlot.res _ _ _ (killed_of_subset (W.trunk (p.face y)) (hy.pin_sub_frost v t))).app b :=
  W.res_realize hf (hx.frost_face ..) (hy.frost_face ..) (hx.pin_sub_frost v t) ..

section
variable {A : Primary} {c : W.α → ℝ}
variable (ha : p.Lays (fun i => (X i).prim A (c i)))
variable [Nonempty W.α]
include ha

lemma flashOut_pin :
    W.station.Has [W.pin p.root W.north t] 0 (p.flashOut A c (W.span t)) := by
  rw [← W.span_cuts]
  exact (W.works_prismOut ha.primary_light _ _ ha.primary_lin _).has

lemma flashRow_pin (j) :
    W.station.Has [W.pin p.root W.north t] 0 (p.flashRow A c (W.span t) j) := by
  rw [← W.span_cuts]
  exact (W.works_prismRow ha.primary_light _ _ ha.primary_lin _ j).has

variable {t}
variable (short : W.FlashShort c t)
include short

lemma flashIn_pin :
    W.station.Has [W.pin p.root W.north t] 0 (p.flashIn A c (W.span t)) := by
  rw [← W.span_cuts]
  exact (W.works_prismIn ha.primary_light _ _ ha.primary_lin _ short).has

lemma flashCol_pin (j) :
    W.station.Has [W.pin p.root W.north t] 0 (p.flashCol A c (W.span t) j) := by
  rw [← W.span_cuts]
  exact (W.works_prismCol ha.primary_light _ _ ha.primary_lin _ short j).has

end
end Lays
end Pose
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
