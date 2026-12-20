module

public import OAI.NumberTheory.BSD.C02.Spray.Kit
public import OAI.NumberTheory.BSD.C02.PriceSpace.Recovery
public import OAI.NumberTheory.BSD.C02.Shear.Calipers
import OAI.NumberTheory.HeckeWeil.AR.Shift

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter Topology HeckeWeil.AR

variable {I : Type 1} {K : Type} [Field K] [CharZero K]

/-- Recovered bilateral space from price kits. -/
structure Coda (cv : Canvas I K) [cv.toAtmos.Air] (D : Catalog Arena2) where
  lo : Ink cv D
  hi : ℝ → Ink cv D
  cal : Calipers lo hi
  kit : Sprayer lo hi
  W : WOps cv.toAtmos D
  [core : WCore W]
  recov : kit.B.paint.Recovery W
  stable : Paint.Stable kit.B.Gen

attribute [instance] Coda.core

namespace Coda

variable {cv : Canvas I K} [cv.toAtmos.Air] {D : Catalog Arena2} (c : Coda cv D)
variable {A A' : Row I} {R S : Rack D}

abbrev B := c.kit.B
abbrev emit (R : Rack D) {A : Row I} := c.kit.R.emit R (A := A)
abbrev rep {R : Rack D} {A : Row I} := c.recov.rep (R := R) (A := A)
abbrev Gen (R : Rack D) (x : Mist cv.U K R.slot A) : Prop := c.B.Gen (c.emit R x)

open Classical in
/-- Read a point from a raw row tensor. Meaningful only for generators. -/
def point (R : Rack D) (x : Stream K R.slot A) : c.W R A :=
  if h : x.Near cv.U then c.rep (c.emit R ⟨x,h⟩) else 0

lemma point_def (R : Rack D) (x : Mist cv.U K R.slot A) :
    c.point R x = c.rep (c.emit R x) := dite_eq_left x.near

lemma gen_compare (R : Rack D) {x : Mist cv.U K R.slot A} {b}
    (hx : x.Compare cv.toAtmos b) : c.Gen R x :=
  c.kit.gen_compare R hx

lemma gen_origin (R : Rack D) (A : Row I) : c.Gen R (.origin _ _ _ A) := by
  rw [Gen, emit, c.kit.R.emit_origin]
  exact c.stable.o ..

lemma point_origin (R : Rack D) (A : Row I) :
    c.point R (Mist.origin cv.U K R.slot A) = 0 := by
  rw [point_def, emit, c.kit.R.emit_origin]
  exact c.recov.rep_o ..

lemma point_match (R : Rack D) {x y : Mist cv.U K R.slot A}
    (h : ∀ᶠ i in cv.U, (x i).Match (y i)) : c.point R x = c.point R y := by
  rw [point_def, point_def, emit, c.kit.R.emit_match R h]

lemma point_mono {x y : Mist cv.U K R.slot A} (hx : c.Gen R x) (hy : c.Gen R y)
    (h : c.emit R x ≤ c.emit R y) : c.point R x ≤ c.point R y := by
  rw [point_def, point_def]
  exact c.recov.rep_mono hx hy h

lemma len_point {x : Mist cv.U K R.slot A} (hx : c.Gen R x) :
    len (c.point R x) = c.B.v (c.emit R x) := by
  rw [point_def]
  exact c.recov.len_rep hx

variable {x : Mist cv.U K R.slot A} {y : Mist cv.U K S.slot A'}

namespace Gen

variable {c}

lemma kron (hx : c.Gen R x) (hy : c.Gen S y) : c.Gen (R*S) (x.kron y) := by
  rw [Gen, emit, c.kit.R.emit_kron R S x y]
  exact c.stable.ten hx hy

lemma reindex (hx : c.Gen R x) (e : Row.Iso A A') : c.Gen R (x.reindex e) := by
  rw [Gen, emit, c.kit.R.emit_reindex]
  exact c.stable.act (.perm _ e) hx

lemma remap (hx : c.Gen R x) (e : Rack.Iso R S) : c.Gen S (x.remap e.perm) := by
  rw [Gen, emit, c.kit.R.emit_remap e]
  exact c.stable.via e hx

lemma post (hx : c.Gen R x) (g : Change cv.toAtmos A A') : c.Gen R (x.post g.hom) := by
  rw [Gen, emit, c.kit.R.emit_post R g.hom]
  exact c.stable.act g hx

lemma shift (hx : c.Gen R x) {s : I → ℝ} {t} (hs : Tendsto s cv.U (𝓝 t)) :
    c.Gen R (x.shift s) := by
  rw [Gen, emit, c.kit.R.emit_shift R x hs]
  exact c.stable.act (.token _ _ t) hx

end Gen

lemma point_kron (hx : c.Gen R x) (hy : c.Gen S y) :
    c.point (R*S) (x.kron y) = c.W.ten (c.point R x) (c.point S y) := by
  rw [point_def, point_def, point_def, emit, c.kit.R.emit_kron R S x y]
  exact c.recov.rep_ten hx hy

lemma point_reindex (hx : c.Gen R x) (e : Row.Iso A A') :
    c.point R (x.reindex e) = c.W.perm e (c.point R x) := by
  rw [point_def, point_def, emit, c.kit.R.emit_reindex]
  exact c.recov.rep_act (.perm _ e) hx

lemma point_remap (hx : c.Gen R x) (e : Rack.Iso R S) :
    c.point S (x.remap e.perm) = c.W.via e (c.point R x) := by
  rw [point_def, point_def, emit, c.kit.R.emit_remap e]
  exact c.recov.rep_via e hx

lemma point_post (hx : c.Gen R x) (g : Change cv.toAtmos A A') :
    c.point R (x.post g.hom) = c.W.act g (c.point R x) := by
  rw [point_def, point_def, emit, c.kit.R.emit_post R g.hom]
  exact c.recov.rep_act g hx

lemma point_shift (hx : c.Gen R x) {s : I → ℝ} {t} (hs : Tendsto s cv.U (𝓝 t)) :
    c.point R (x.shift s) = shift (c.point R x) t := by
  rw [point_def, point_def, emit, c.kit.R.emit_shift R x hs]
  exact c.recov.rep_shift hx t

lemma point_le_shift {z : Mist cv.U K R.slot A} (hx : c.Gen R x) (hz : c.Gen R z)
    {b : ℝ} (h : c.emit R x ≤ c.kit.R.P.shift (c.emit R z) b) :
    c.point R x ≤ shift (c.point R z) b := by
  rw [point_def, point_def, rep, ← c.recov.rep_shift hz b]
  exact c.recov.rep_mono hx (c.stable.act (.token _ _ b) hz) h

lemma point_bounds (R : Rack D) {x : Mist cv.U K R.slot A} {b}
    (hx : x.Compare cv.toAtmos b) :
    shift 0 (-b) ≤ c.point R x ∧ c.point R x ≤ shift 0 b := by
  have g := c.gen_compare R hx
  have og := c.gen_origin R A
  have oc : (Mist.origin cv.U K R.slot A).Centered :=
    .of_forall fun _ => Format.supp_atom ..
  rw [← c.point_origin R A]
  exact ⟨le_shift_iff.mp (c.point_le_shift og g
      (c.kit.R.emit_center_le R oc hx.1 hx.2.2)),
    c.point_le_shift g og (c.kit.R.emit_center_le R hx.1 oc hx.2.1)⟩

end Coda

end OAI.NumberTheory.BSD.C02
