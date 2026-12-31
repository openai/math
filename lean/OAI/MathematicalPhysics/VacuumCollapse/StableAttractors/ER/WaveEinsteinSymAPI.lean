module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Weight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.WaveEinsteinTwin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

-- internal

/-!
# Gauge symbol bounds on coefficients

Unit-size inputs with metric temporal and `temporalSize` also of unit size.
Difference bounds in `Gauge.Twin`. Exact scaling law for coefficients
to facilitate other sizes.

`tw_inv`, `tw_norm` (normalizer), `tw_wp` handle matrix and scalar inverse
and principal coefficient; the rest uses polynomiality. See in
particular `Inp.twin_all`, `Frozen.F_twin`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Wave

/-! ## Wavenumber scaling -/

def rescale {ι : Type} (s : ℝ) (a : Coeff ι) : Coeff ι :=
  (a.1, fun
    | none => (s^2) • a.2 none
    | some i => s • a.2 (some i))

namespace Inp
open scoped Weight
variable (j : Inp ℝ) (s : ℝ)

lemma mkCoeff_scale {ι : Type} [DecidableEq ι] {g g' : Ten ℝ}
    {f f' : Four (ι → ℝ) → ι → ℝ} {m m' : (ι → ℝ) → ι → ℝ}
    (hg : g' = g) (hf : ∀ v, f' v = s • f v) (hm : ∀ v, m' v = (s^2) • m v) :
    mkCoeff g' f' m' = rescale s (mkCoeff g f m) := /-impl-/ by
  subst g'
  refine Prod.ext rfl ?_
  funext i a b
  cases i
  · exact congrFun (hm _) _
  · exact congrFun (hf _) _

lemma eCoeff_scale : (j.scale s).eCoeff = rescale s j.eCoeff := /-impl-/ by
  unfold eCoeff r u
  rw [scale_g]
  refine mkCoeff_scale s rfl (fun v => Weight.smul1 ?_) (fun v => Weight.smul2 ?_) <;>
    poly_scaling

lemma xCoeffWith_scale (w : X 4) (dw : Mat 4) :
    (j.scale s).xCoeffWith (s • w) ((s^2) • dw) = rescale s (j.xCoeffWith w dw) := /-impl-/ by
  unfold xCoeffWith r u
  rw [scale_g]
  refine mkCoeff_scale s rfl (fun v => Weight.smul1 ?_) (fun v => Weight.smul2 ?_) <;>
    poly_scaling <;> simp [Weight.scaling]

lemma cCoeffWith_scale (w : X 4) :
    (j.scale s).cCoeffWith (s • w) = rescale s (j.cCoeffWith w) := /-impl-/ by
  unfold cCoeffWith r u
  rw [scale_g]
  refine mkCoeff_scale s rfl (fun v => Weight.smul1 ?_) (fun v => Weight.smul2 ?_) <;>
    poly_scaling
  simp [Weight.scaling]

lemma xCoeff_scale : (j.scale s).xCoeff = rescale s j.xCoeff := /-impl-/ by
  have hd : (j.scale s).dC j.u = (s^2) • j.dC j.u := by
    funext i
    rw [Pi.smul_apply]
    apply Weight.smul2
    poly_scaling
  rw [xCoeff, xCoeff, u, scale_g, ← u, C_scale, hd, xCoeffWith_scale]

lemma cCoeff_scale : (j.scale s).cCoeff = rescale s j.cCoeff := /-impl-/ by
  rw [cCoeff, cCoeff, u, scale_g, ← u, C_scale, cCoeffWith_scale]

end Inp

variable {G : Gauge} {k : ℕ∞} {d : ℋ ℝ}

/-! ## Pointwise equations and coefficients -/

section
open scoped Dominance
variable {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℋ E} {c : ℋ (ι → ℝ)} {m : Mask ι}
    {u v : ℋ (E → F)}

lemma tw_lower {l : ℕ∞} (h : G.Twin k u v x c d m) (hl : l ≤ k) : G.Twin l u v x c d m := /-impl-/
  ⟨h.left.lower hl, h.right.lower hl, h.sub_sym.lower hl⟩

lemma sym_pd_unit (h : G.Sym (k+1) u x 1 d) (i : ι) : G.Sym k (pd i u) x 1 d := /-impl-/ by
  simpa only [Pi.one_apply, mul_one] using h.pd i le_rfl

lemma tw_pd_unit (h : G.Twin (k+1) u v x 1 d) (i : ι) :
    G.Twin k (pd i u) (pd i v) x 1 d := /-impl-/ by
  refine ⟨sym_pd_unit h.left i, sym_pd_unit h.right i, (sym_pd_unit h.sub_sym i).congr ?_⟩
  have le : 1 ≤ k+1 := le_add_self
  exact ((h.left.uc.ev_one le).and (h.right.uc.ev_one le)).mono fun p =>
    ((p.1.ev (by simp)).and (p.2.ev (by simp))).mono fun _ q =>
      (pd_sub i q.1.diff1 q.2.diff1).symm

lemma adm_time {a : ℋ (Mat 4)} (h : G.Adm a) : G.Dom (1 : ℋ ℝ) (a.inv 0 0) := /-impl-/ by
  have e : Ev (a.inv 0 0 * - (a.lapse ^ 2) = 1) := h.temporal.mono fun t => by
    rw [t.inv_zero, neg_mul_neg, inv_mul_cancel₀ (pow_ne_zero _ t.lapse_pos.ne')]
  dominance only [e, h.lapse]

variable {v w : ℋ (E → Ten ℝ)}
    (h : G.Twin k v w x c d m)
    (hv : G.Adm (unpack (v x))) (hw : G.Adm (unpack (w x)))
include h hv hw

lemma tw_inv :
    G.Twin k (fun y => invTen (v y)) (fun y => invTen (w y)) x c d m := /-impl-/ by
  exact ((h.clm unpackCLM).mat_inv ((hv.temporal.and hw.temporal).mono fun p =>
    ⟨p.1.lorentz.det, p.2.lorentz.det⟩) hv.inv hw.inv).clm packCLM

lemma tw_norm :
    G.Twin k (fun y => normalizer (v y)) (fun y => normalizer (w y)) x c d m := /-impl-/ by
  have hu := (tw_inv h hv hw).clm unpackCLM
  apply ((hu.apply 0).apply 0).inv
  · simp only [unpackCLM_apply, invTen_unpack]; exact adm_time hv
  · simp only [unpackCLM_apply, invTen_unpack]; exact adm_time hw

lemma tw_wp :
    G.Twin k (fun y => wp (v y)) (fun y => wp (w y)) x c d m := /-impl-/ by
  simp only [wp, wpOf, ← invTen_unpack, div_eq_mul_inv]
  apply Gauge.Twin.prodMk
  · refine .pi fun i => .pi fun j => ?_
    exact ((tw_inv h hv hw).apply s(i.succ, j.succ)).neg.mul (tw_norm h hv hw)
  · exact (h.clm unpackCLM).shift hv hw

end

namespace Inp
open scoped PolyRel.Tactic

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {j j' : ℋ (E → Inp ℝ)} {x : ℋ E} {c : ℋ (ι → ℝ)} {m : Mask ι}

lemma mk_twin {g g' : ℋ (E → Ten ℝ)} {p p' : ℋ (E → Four (Ten ℝ))}
    {q q' : ℋ (E → Four (Four (Ten ℝ)))} {s s' : ℋ (E → Data ℝ)}
    (hg : G.Twin k g g' x c d m) (hp : G.Twin k p p' x c d m)
    (hq : G.Twin k q q' x c d m) (hs : G.Twin k s s' x c d m) :
    G.Twin k (fun y => mk (g y) (p y) (q y) (s y))
      (fun y => mk (g' y) (p' y) (q' y) (s' y)) x c d m := /-impl-/ by
  exact .pi fun
    | .g i => hg.apply i
    | .p j i => (hp.apply j).apply i
    | .q l j i => ((hq.apply l).apply j).apply i
    | .data i => hs.apply i

variable (hj : G.Twin k j j' x c d m)
    (hg : G.Adm (unpack (j x).g))
    (hg' : G.Adm (unpack (j' x).g))
include hj hg hg'

/-- Common polynomial argument for all lower coefficients. -/
lemma twin_all :
    G.Twin k (fun y => (j y).F (j y).u (j y).r)
      (fun y => (j' y).F (j' y).u (j' y).r) x c d m ∧
    G.Twin k (fun y => (j y).eCoeff) (fun y => (j' y).eCoeff) x c d m ∧
    G.Twin k (fun y => (j y).xCoeff) (fun y => (j' y).xCoeff) x c d m ∧
    G.Twin k (fun y => (j y).cCoeff) (fun y => (j' y).cCoeff) x c d m := /-impl-/ by
  let P := G.pairRel x c d j j' m k
  have tg : G.Twin k (fun y => (j y).g) (fun y => (j' y).g) x c d m :=
    .pi fun i => hj.apply (.g i)
  have tp := tw_wp tg hg hg'
  -- Relation ignores right slot; use a dummy input there.
  let j0 : Inp ℝ := 0
  have hj0 (i) : P.rel 0 (fun v => v i) (j0 i) := hj.apply i
  have hu (i) : P.rel 0 (fun v => v.u i) (j0.u i) := (tw_inv tg hg hg').apply i
  have hr : P.rel 0 (fun v => v.r) j0.r := tw_norm tg hg hg'
  have coeff (ι' : Type) [Fintype ι'] (f : Inp ℝ → Coeff ι')
      (principal : ∀ v, (f v).1 = wp v.g)
      (lower : ∀ i a b, P.rel 0 (fun v => (f v).2 i a b) ((f j0).2 i a b)) :
      G.Twin k (fun y => f (j y)) (fun y => f (j' y)) x c d m := by
    refine Gauge.Twin.prodMk (f := fun y => (f (j y)).1) ?_
      (.pi fun i => .pi fun a => .pi fun b => lower i a b)
    simp only [principal]
    exact tp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine .pi fun i => ?_
    change P.rel 0 (fun v => v.F v.u v.r i) (j0.F j0.u j0.r i)
    polyrel0
  · refine coeff _ eCoeff (fun _ => rfl) fun i a b => ?_
    cases i <;> simp only [eCoeff, mkCoeff] <;> polyrel0 <;> exact Gauge.Twin.fixed _
  · refine coeff _ xCoeff (fun _ => rfl) fun i a b => ?_
    cases i <;> simp only [xCoeff, xCoeffWith, mkCoeff] <;> polyrel0 <;> exact Gauge.Twin.fixed _
  · refine coeff _ cCoeff (fun _ => rfl) fun i a b => ?_
    cases i <;> simp only [cCoeff, cCoeffWith, mkCoeff] <;> polyrel0 <;> exact Gauge.Twin.fixed _

lemma F_twin :
    G.Twin k (fun y => (j y).F (j y).u (j y).r)
      (fun y => (j' y).F (j' y).u (j' y).r) x c d m := /-impl-/
  (twin_all hj hg hg').1

lemma eCoeff_twin :
    G.Twin k (fun y => (j y).eCoeff) (fun y => (j' y).eCoeff) x c d m := /-impl-/
  (twin_all hj hg hg').2.1

lemma xCoeff_twin :
    G.Twin k (fun y => (j y).xCoeff) (fun y => (j' y).xCoeff) x c d m := /-impl-/
  (twin_all hj hg hg').2.2.1

lemma cCoeff_twin :
    G.Twin k (fun y => (j y).cCoeff) (fun y => (j' y).cCoeff) x c d m := /-impl-/
  (twin_all hj hg hg').2.2.2

end Inp

/-! ## Fields -/

namespace Frozen
open scoped PolyEst

variable {s s' : ℋ Frozen} {g g' : ℋ TenF} {x c : ℋ (X 4)} {m : Mask (Fin 4)}

lemma sym_grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℋ (X 4 → E)}
    (h : G.Sym (k+1) u x 1 d) : G.Sym k (grad4 u) x 1 d := /-impl-/
  .pi (sym_pd_unit h)

lemma data_sym4 (ha : G.Sym k s.a x c d m)
    (hda : G.Sym k (grad4 s.a) x c d m)
    (hl : G.Sym k s.lam x c d m)
    (hf : G.Sym k s.f x c d m) :
    G.Sym k s.data x c d m := /-impl-/ by
  exact .pi fun
    | .a i => ha.apply i
    | .da i b => (hda.apply i).apply b
    | .lam => hl
    | .f i => hf.apply i

lemma data_sym (ha : G.Sym (k+1) s.a x 1 d)
    (hl : G.Sym k s.lam x 1 d)
    (hf : G.Sym k s.f x 1 d) :
    G.Sym k s.data x 1 d := /-impl-/
  data_sym4 (ha.lower le_self_add) (sym_grad ha) hl hf

lemma data_twin (ha : G.Twin (k+1) s.a s'.a x 1 d)
    (hl : G.Twin k s.lam s'.lam x 1 d)
    (hf : G.Twin k s.f s'.f x 1 d) :
    G.Twin k s.data s'.data x 1 d := /-impl-/ by
  exact .pi fun
    | .a i => (tw_lower ha le_self_add).apply i
    | .da i b => (tw_pd_unit ha i).apply b
    | .lam => hl
    | .f i => hf.apply i

lemma input_sym4 (hg : G.Sym k g x c d m)
    (hp : G.Sym k (grad4 g) x c d m)
    (hq : G.Sym k (hes4 g) x c d m)
    (hs : G.Sym k s.data x c d m) :
    G.Sym k (s.input g) x c d m := /-impl-/ by
  exact .pi fun
    | .g i => hg.apply i
    | .p j i => (hp.apply j).apply i
    | .q l j i => ((hq.apply l).apply j).apply i
    | .data i => hs.apply i

lemma input_sym (hg : G.Sym (k+2) g x 1 d)
    (hs : G.Sym k s.data x 1 d) :
    G.Sym k (s.input g) x 1 d := /-impl-/ by
  rw [show k+2 = k+1+1 from (add_assoc k 1 1).symm] at hg
  have h1 : G.Sym (k+1) g x 1 d := hg.lower le_self_add
  refine input_sym4 (h1.lower le_self_add) (sym_grad h1) ?_ hs
  exact .pi fun i => .pi fun j => sym_pd_unit (sym_pd_unit hg j) i

lemma input_twin (hg : G.Twin (k+2) g g' x 1 d)
    (hs : G.Twin k s.data s'.data x 1 d) :
    G.Twin k (s.input g) (s'.input g') x 1 d := /-impl-/ by
  rw [show k+2 = k+1+1 from (add_assoc k 1 1).symm] at hg
  have h1 : G.Twin (k+1) g g' x 1 d := tw_lower hg le_self_add
  unfold input
  exact Inp.mk_twin (tw_lower h1 le_self_add) (.pi (tw_pd_unit h1))
    (.pi fun l => .pi fun j => tw_pd_unit (tw_pd_unit hg j) l) hs

lemma F_twin (hg : G.Twin (k+2) g g' x 1 d)
    (ht : G.Adm (tensor g x)) (ht' : G.Adm (tensor g' x))
    (hs : G.Twin k s.data s'.data x 1 d) :
    G.Twin k (s.F g) (s'.F g') x 1 d := /-impl-/ by
  exact (Inp.F_twin (input_twin hg hs) ht ht' :)

lemma inv_sym (hg : G.Sym k g x c 1 m) (ht : G.Adm (tensor g x)) :
    G.Sym k (fun y => invTen (g y)) x c 1 m := /-impl-/
  (tw_inv hg.twin ht ht).left

lemma C_dom (hg : G.Sym 1 g x 1 1)
    (ht : G.Adm (tensor g x))
    (ha : G.Dom (s.a x) 1) :
    G.Dom (s.C g x) 1 := /-impl-/ by
  unfold C
  polyest [hg.val, (inv_sym hg ht).val, (sym_grad (k := 0) hg).val, ha]

lemma varC_dom (hg : G.Sym 1 g x 1 1)
    (ht : G.Adm (tensor g x))
    (ha : G.Dom (s.a x) 1)
    (ha' : G.Dom (s'.a x) d)
    (hh : G.Sym 1 g' x 1 d) :
    G.Dom (s.varC g s' g' x) d := /-impl-/ by
  change G.Dom
    ((Inp.mk (g x) (grad4 g x) 0 (Data.mk (s.a x) 0 0 0)).linC (invTen (g x))
      (Inp.mk (g' x) (grad4 g' x) 0 (Data.mk (s'.a x) 0 0 0))) d
  polyest [hg.val, hh.val, (inv_sym hg ht).val, ha, ha',
    (sym_grad (k := 0) hg).val, (sym_grad (k := 0) hh).val]

lemma normalizer_sym (hg : G.Sym k g x c 1 m)
    (ht : G.Adm (tensor g x)) :
    G.Sym k (fun y => normalizer (g y)) x c 1 m := /-impl-/
  (tw_norm hg.twin ht ht).left

lemma varF_sym (hs : G.Sym k (s.input g) x c 1 m)
    (ht : G.Adm (tensor g x))
    (hs' : G.Sym k (s'.input g') x c d m) :
    G.Sym k (s.varF g s' g') x c d m := /-impl-/ by
  have hg : G.Sym k g x c 1 m := .pi fun i => hs.apply (.g i)
  change G.Sym k (fun y => (s.input g y).linF (invTen (g y)) (normalizer (g y))
    (s'.input g' y)) x c d m
  polyest [hs, hs', inv_sym hg ht, normalizer_sym hg ht]

lemma div_sym (hg : G.Sym k g x c 1 m)
    (ht : G.Adm (tensor g x))
    (hp : G.Sym k (grad4 g) x c 1 m)
    (ha : G.Sym k s.a x c 1 m)
    (hh : G.Sym k g' x c d m)
    (hhp : G.Sym k (grad4 g') x c d m) :
    G.Sym k (s.div g g') x c d m := /-impl-/ by
  change G.Sym k (fun y => Raw.div (invTen (g y)) (Raw.gamma (invTen (g y))
    (Raw.physD (g y) (grad4 g y) (Raw.z (s.a y)))) (g' y) (grad4 g' y)) x c d m
  polyest [hg, inv_sym hg ht, hp, ha, hh, hhp]

end Frozen

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
