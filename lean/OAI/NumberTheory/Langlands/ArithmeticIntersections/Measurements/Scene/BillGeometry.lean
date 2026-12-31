module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Discount
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TokenFuse

/-!
# Geometry of bills: interpolation in height, tensor products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable (p : Scene D (RayStar N) good) (w : Finset (Book N))

variable {p w}
variable {I J : Type} [Finite I] [Finite J]
variable {X Y Z : Panel (p.canvas w)} {n : ℕ} {H : ℝ}

lemma blend_bill [Nontrivial N] (c : Weight I) {H : I → ℝ} (h : ∀ i, 0 ≤ H i)
    {x : Block (p.canvas w)} (hx : x.Good) :
    p.Blend c (p.bill (c.bary H) x) (fun i => p.bill (H i) x) := by
  unfold bill
  refine Blend.mul (Blend.mul ?_ (p.blend_const c _))
    (((p.blend_const c _).vert (t := H) rfl).pull _)
  refine p.blend_arrow c (.leaf _ 0 0) (.leaf _ 0 0) _
    (c.bary_const (fun _ => 0)).symm
    (show (fun _ => c.bary H) = c.bary (fun i _ => H i) from
      funext fun j => (c.bary_apply (fun i _ => H i) j).symm) ?_ ?_
  · exact fun i => runs_leaf hx.lower.port hx.upper.port (h i) _
  · exact runs_leaf hx.lower.port hx.upper.port ((c.bary_const 0).symm.le.trans (c.bary_mono h)) _

set_option backward.isDefEq.respectTransparency.types false in
lemma ForTariff.convex (hp : p.ForTariff w) {x : Block (p.canvas w)} (hx : x.Good)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    {H H' : ℝ} (hH : 0 < H) (hH' : 0 < H') :
    (p.bill (a*H+b*H') x).price ≤ ↑a * (p.bill H x).price + ↑b * (p.bill H' x).price := by
  have := hp.rays
  let f (i : Bool) := if i then H' else H
  have hf : ∀ i, 0 ≤ f i
    | false => hH.le
    | true => hH'.le
  have := (blend_bill (Weight.pair b ⟨hb.le, by linarith⟩) hf hx).price hp.book
  rwa [Weight.pair_bary, Weight.pair_ebary, show 1 - b = a by linarith] at this

lemma through_unit (p : Scene D (RayStar N) good) (hH : 0 ≤ H) :
    p.through H (aid (tUnit D)) = 0 := by
  let f (_ : Unit) := aid (tUnit D)
  have h : Runnable good .one .one f := Runnable.scalar ..
  have ha := p.arrow_fuse (s := 0) (d := 0) (t := H) (c := 0) h (fun i => i.elim) (fun i => i.elim)
  have := p.point_arrow (runs_leaf p.law.good_unit p.law.good_unit hH f) ()
  exact this.symm.trans (by erw [ha, arrow_one]; simp)

lemma window_mul (X Y : Panel (p.canvas w)) :
    p.window (X * Y) = (p.window X).pull Prod.fst * (p.window Y).pull Prod.snd := by
  unfold window
  rw [Probe.pull_mul, Probe.pull_mul, mul_mul_mul_comm (X.state.val.pull _),
    Panel.mul_state, State.val_sup, State.val_pull, State.val_pull,
    pull_score, pull_score, score_mul]
  rfl

lemma window'_mul (X Y : Panel (p.canvas w)) :
    p.window' (X * Y) = (p.window' X).pull Prod.fst * (p.window' Y).pull Prod.snd := by
  unfold window'
  rw [Probe.pull_mul, Probe.pull_mul, mul_mul_mul_comm (X.state.val.pull _),
    Panel.mul_state, State.val_sup, State.val_pull, State.val_pull,
    pull_score, pull_score, score_mul]
  rw [show -(X*Y).score = (fun i => -X.score i.1 + -Y.score i.2) from funext fun _ => neg_add ..]
  rfl

lemma arrow_leaf_tensor {U U' V V' : D}
    {f : I → Mor U V} {g : I → Mor U' V'}
    (hf : Runnable good (.leaf U 0 0) (.leaf V H 0) f)
    (hg : Runnable good (.leaf U' 0 0) (.leaf V' H 0) g) :
    p.arrow (.leaf (U ⊗ₒ U') 0 0) (.leaf (V ⊗ₒ V') H 0) (fun i => f i ⊗ₐ g i) =
      p.arrow (.leaf U 0 0) (.leaf V H 0) f * p.arrow (.leaf U' 0 0) (.leaf V' H 0) g := by
  rw [← p.arrow_tensor hf hg]
  refine p.arrow_fuse (hf.tensor hg) ?_ ?_ <;> rintro (_|_) <;> exact ⟨rfl,rfl⟩

lemma bill_mul (hH : 0 ≤ H) {x y : Block (p.canvas w)} (hx : x.Good) (hy : y.Good) :
    p.bill H (x*y) =
      ((p.bill H x).pull Prod.fst * (p.bill H y).pull Prod.snd).push
        (Equiv.prodProdProdComm x.lower.space.abc x.upper.space.abc
          y.lower.space.abc y.upper.space.abc) := by
  let fx (i : x.lower.space.abc × x.upper.space.abc) := x.matrix i.1 i.2
  let fy (i : y.lower.space.abc × y.upper.space.abc) := y.matrix i.1 i.2
  let K := (x.lower.space.abc × x.upper.space.abc) × (y.lower.space.abc × y.upper.space.abc)
  let l (i : K) := (i.1.1,i.2.1)
  let r (i : K) := (i.1.2,i.2.2)
  have gather_ok (i j) :
      gather (fun k => (l k,r k)) (fun k => fx k.1 ⊗ₐ fy k.2) (i,j) = (x*y).matrix i j := by
    let e := Equiv.prodProdProdComm x.lower.space.abc x.upper.space.abc
      y.lower.space.abc y.upper.space.abc
    exact gather_single (e.symm (i,j)) rfl (fun _ h ne => (ne (e.injective h)).elim)
  refine Eq.trans (p.push_invoice (X := x.lower*y.lower) (Y := x.upper*y.upper)
    H hH (p.law.good_tensor hx.lower.port hy.lower.port)
    (p.law.good_tensor hx.upper.port hy.upper.port) gather_ok).symm ?_
  refine congrArg (Probe.push _) ?_
  have rx := runs_leaf hx.lower.port hx.upper.port hH fx
  have ry := runs_leaf hy.lower.port hy.upper.port hH fy
  rw [p.pull_bill H hH x hx.lower.port hx.upper.port,
    p.pull_bill H hH y hy.lower.port hy.upper.port]
  unfold invoice
  erw [arrow_leaf_tensor (rx.pull Prod.fst) (ry.pull Prod.snd), window_mul, window'_mul,
    vert_mul, vert_pull, vert_pull]
  simp only [Probe.pull_mul, ← Probe.pull_comp]
  have rearrange (a b c d e f : Probe p.data K) :
      a * b * (c * d) * (e * f) = a * c * e * (b * d * f) := by ac_rfl
  exact rearrange ..

lemma price_bill_mul (hH : 0 ≤ H) {x y : Block (p.canvas w)} (hx : x.Good) (hy : y.Good) :
    (p.bill H (x*y)).price = (p.bill H x).price + (p.bill H y).price := by
  rw [bill_mul hH hx hy, Probe.price_push, Probe.price_prod]

lemma capped_bill_mul (hH : 0 ≤ H) {x y : Block (p.canvas w)} (hx : x.Good) (hy : y.Good) (u) :
    p.capped u (p.bill H x) + p.capped u (p.bill H y) ≤ p.capped u (p.bill H (x*y)) := by
  rw [bill_mul hH hx hy]
  exact (p.capped_prod ..).trans (p.capped_le_push ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
