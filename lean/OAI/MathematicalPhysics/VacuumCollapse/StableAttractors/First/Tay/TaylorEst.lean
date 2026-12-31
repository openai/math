module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Regularity of Taylor coefficients

Smoothness and estimates of all derivatives, in the `Sym` calculus.

The ingredients are matrix operations, absolute value and square root, and algebraic
operations on tensors (using polynomiality API). All input jets and the determinant
inverse are assumed gauge bounded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Gauge ER

-- begin internal

section

variable {G : Gauge} {X I V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X I]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℋ X}

private lemma smul_est {f : ℋ (X → ℝ)} {u : ℋ (X → V)}
    (hf : G.Sym ⊤ f x 1 1) (hu : G.Sym ⊤ u x 1 1) :
    G.Sym ⊤ (fun y => f y • u y) x 1 1 := by
  simpa only [mul_one] using hf.smul hu

private def poly (G : Gauge) (x : ℋ X) : PolyRel X ℝ ℝ where
  rel _ f _ := G.Sym ⊤ f x 1 1
  zero _ := .zero
  rat _ := .fixed _
  add := Sym.add
  mul := smul_est

private lemma sqrt_est {f : ℋ (X → ℝ)}
    (hf : G.Sym ⊤ f x 1 1) (h : G.Dom (fun [Cur] => (1 : ℝ)) (f x))
    (hp : Ev (0 < f x)) : G.Sym ⊤ (fun y => Real.sqrt (f y)) x 1 1 := by
  apply (hf.drift.sqrt h hp).mono
  apply (hf.val.add (Dom.const 1)).mono_left
  evt [hp]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith only [hp, Real.sq_sqrt hp.le]

private lemma abs_est {f : ℋ (X → ℝ)}
    (hf : G.Sym ⊤ f x 1 1) (h : G.Dom (fun [Cur] => (1 : ℝ)) (f x)) :
    G.Sym ⊤ (fun y => |f y|) x 1 1 := by
  simp only [← Real.sqrt_sq_eq_abs]
  refine sqrt_est (by simpa using hf.pow 2) (by simpa using h.pow 2) ?_
  exact (h.ne_of_ne (Ev.all one_ne_zero)).mono fun h => sq_pos_of_ne_zero h

private lemma sym_est {f : ℋ (X → Mat 4)}
    (hf : G.Sym ⊤ f x 1 1) : G.Sym ⊤ (fun y => sym (f y)) x 1 1 := by
  refine .pi fun i => .pi fun j => ?_
  simp only [sym, div_eq_inv_mul]
  exact smul_est (V := ℝ) (.fixed _) (((hf.apply i).apply j).add ((hf.apply j).apply i))

variable {b u : X → Jt ℝ}

private lemma mat_est (hu : G.Sym ⊤ u x 1 1) (d : Dr) :
    G.Sym ⊤ (fun y => mat (u y) d) x 1 1 :=
  .pi fun i => .pi fun j => hu.apply (d, i, j)

private lemma ten_est (hu : G.Sym ⊤ u x 1 1) (d : Dr) (s : IdS) :
    G.Sym ⊤ (fun y => ten (u y) d s) x 1 1 :=
  pack.polyrel (poly G x) 0 (fun y => mat (u y) d) 0
    (fun i j => hu.apply (d, i, j)) s

private lemma gc_est' (hb : G.Sym ⊤ (fun y => gamma (b y)) x 1 1)
    (hu : G.Sym ⊤ u x 1 1) : G.Sym ⊤ (fun y => gc (b y) (u y)) x 1 1 := by
  unfold gc
  refine .sub (sym_est (.pi fun i => .pi fun j => ?_)) (.sum _ fun k _ => ?_)
  · refine .add (.neg (.sum _ fun k _ => ?_)) (.sum _ fun m _ => ?_)
    · exact ten_est hu (.two i k) s(k, j)
    · exact smul_est (V := ℝ) (((hb.apply m).apply i).apply j)
        (.sum _ fun k _ => ten_est hu (.one k) s(k, m))
  · have hk := mat_est hu (.two k k)
    exact hk.sub (sym_est hk)

end

section

variable {G : Gauge} {g : ℋ (Jt ℝ)}
    (bg' : G.Dom g 1) (hg : G.Dom (fun [Cur] => (1 : ℝ)) (met g).det)
include bg'

private lemma met_est : G.Sym ⊤ met g 1 1 :=
  .pi fun i => .pi fun j =>
    ten_est (u := fun y => y) (Drift.id.sym bg') .val s(i, j)

include hg

private lemma inv_est (s : IdS) : G.Sym ⊤ (fun y => inv y s) g 1 1 := by
  have h := hg.ne_of_ne (Ev.all one_ne_zero)
  have h' : G.Dom (met g).det⁻¹ 1 := by simpa using hg.inv_real (Ev.all one_ne_zero)
  have h'' := (met_est bg').mat_inv h (by simpa using (met_est bg').val.mat_inv h')
  exact pack.polyrel (poly G g) 0 (fun y => (met y).inv) 0
    (fun i j => (h''.apply i).apply j) s

private lemma ric_est (s : IdS) :
    G.Sym ⊤ (fun y => Raw.ric (inv y) (p1 y) (p2 y) s) g 1 1 := by
  have ht := ten_est (u := fun y => y) (G := G) (x := g) (Drift.id.sym bg')
  exact Raw.ric.polyrel (poly G g) 0 0
    inv 0 (inv_est bg' hg)
    p1 0 (fun i => ht (.one i))
    p2 0 (fun i j => ht (.two i j))
    s

private lemma rev_est (s : IdS) :
    G.Sym ⊤ (fun y => Raw.rev (ten y .val) (inv y) (Raw.ric (inv y) (p1 y) (p2 y)) s) g 1 1 :=
  Raw.rev.polyrel (poly G g) 0 0
    (fun y => ten y .val) 0
      (ten_est (u := fun y => y) (Drift.id.sym bg') .val)
    inv 0 (inv_est bg' hg)
    (fun y => Raw.ric (inv y) (p1 y) (p2 y)) 0 (ric_est bg' hg)
    s

end

-- end internal

section

variable {G : Gauge} {bg g : ℋ (Jt ℝ)}
    (bb : G.Dom bg 1) (hb : G.Dom (fun [Cur] => (1 : ℝ)) (met bg).det)
    (bg' : G.Dom g 1) (hg : G.Dom (fun [Cur] => (1 : ℝ)) (met g).det)
include bg' hg

public lemma E_est : G.Sym ⊤ E g 1 1 := /-impl-/ by
  have hd : G.Sym ⊤ (fun y => (met y).det) g 1 1 := by simpa using (met_est bg').det
  have hs := sqrt_est (abs_est hd hg) hg.abs_right
    ((hg.ne_of_ne (Ev.all one_ne_zero)).mono fun h => abs_pos.mpr h)
  unfold E
  refine smul_est hs (.pi fun i => .pi fun j => ?_)
  exact Raw.raiseBoth.polyrel (poly G g) 0 0
    inv 0 (inv_est bg' hg) _ 0 (rev_est bg' hg) s(i, j)

public lemma gamma_est : G.Sym ⊤ gamma g 1 1 := /-impl-/
  .pi fun k => .pi fun i => .pi fun j =>
    Raw.gamma.polyrel (poly G g) 0 0
      inv 0 (inv_est bg' hg)
      p1 0 (fun i => ten_est (u := fun y => y) (Drift.id.sym bg') (.one i)) k s(i, j)

public lemma gc_est {u : ℋ (Jt ℝ)} (hu : G.Dom u 1) :
    G.Sym ⊤ (Function.uncurry gc) (g, u) 1 1 := /-impl-/ by
  exact gc_est' (b := Prod.fst)
    ((gamma_est bg' hg).comp (f := Prod.fst) (x := (g, u)) Drift.id.fst.fits_one)
    (Drift.id.snd.sym hu)

public lemma d_est : G.Sym ⊤ d g 1 1 := /-impl-/
  .pi fun i => by simpa [d] using (E_est bg' hg).pd (l := ⊤) i le_top

public lemma q_est : G.Sym ⊤ q g 1 1 := /-impl-/
  .pi fun i => .pi fun j => smul_est (.fixed _) (by
    simpa using (E_est bg' hg).pds (l := ⊤) [i, j] le_top)

public lemma t_est : G.Sym ⊤ t g 1 1 := /-impl-/
  .pi fun i => .pi fun j => .pi fun k => smul_est (.fixed _) (by
    simpa using (E_est bg' hg).pds (l := ⊤) [i, j, k] le_top)

public lemma l0_est : G.Sym ⊤ (l 0) g 1 1 := /-impl-/ by
  refine .pi fun i => ?_
  exact ((d_est bg' hg).apply i).add (.fixed _)

include bb hb

public lemma l_est : G.Sym ⊤ (Function.uncurry l) (bg, g) 1 1 := /-impl-/ by
  have hd := (d_est bg' hg).comp (f := Prod.snd) (x := (bg, g)) (m := ⊤) Drift.id.snd.fits_one
  have hγ := (gamma_est bb hb).comp (f := Prod.fst) (x := (bg, g)) (m := ⊤) Drift.id.fst.fits_one
  refine .pi fun i => ?_
  exact (hd.apply i).add (gc_est' (b := Prod.fst) (u := fun _ => axis (Jt ℝ) i) hγ (.fixed _))

end

-- begin internal

private lemma fixed_dom {x : ℝ} (hx : x ≠ 0) :
    ordinary.Dom (fun [Cur] => (1 : ℝ)) x := by
  exact Dom.of_const (C := |x|⁻¹) (Ev.all (by simp [hx]))

-- end internal

section

variable {bg g : Jt ℝ} (hb : (met bg).det ≠ 0) (hg : (met g).det ≠ 0)
include hg

public lemma E_smooth : CAt ⊤ E g := /-impl-/
  (E_est (Dom.const g) (fixed_dom hg)).uc.cAt

public lemma gamma_smooth : CAt ⊤ gamma g := /-impl-/
  (gamma_est (Dom.const g) (fixed_dom hg)).uc.cAt

public lemma gc_smooth (u : Jt ℝ) : CAt ⊤ (Function.uncurry gc) (g, u) := /-impl-/
  (gc_est (Dom.const g) (fixed_dom hg) (Dom.const u)).uc.cAt

public lemma d_smooth : CAt ⊤ d g := /-impl-/
  (d_est (Dom.const g) (fixed_dom hg)).uc.cAt

public lemma q_smooth : CAt ⊤ q g := /-impl-/
  (q_est (Dom.const g) (fixed_dom hg)).uc.cAt

public lemma t_smooth : CAt ⊤ t g := /-impl-/
  (t_est (Dom.const g) (fixed_dom hg)).uc.cAt

public lemma l_snd_smooth (bg : Jt ℝ) : CAt ⊤ (l bg) g := /-impl-/ by
  have he : l bg = fun g => d g + (fun i => gc bg (axis (Jt ℝ) i)) := rfl
  rw [he]
  exact (d_smooth hg).add contDiffAt_const

include hb

public lemma l_smooth : CAt ⊤ (Function.uncurry l) (bg, g) := /-impl-/
  (l_est (Dom.const bg) (fixed_dom hb) (Dom.const g) (fixed_dom hg)).uc.cAt

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay
