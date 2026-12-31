module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignLimitedCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignFrameCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignSymbolCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Stability estimates for pointwise symbol data
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix Ultra.Grow

section
namespace SignPerturb

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {b : Budget} {d e : Hy ℝ}
variable {E F : Type}
variable [NormedAddCommGroup E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Approximation with limited reference value. -/
structure Ap (b : Budget) (d : Hy ℝ) (x y : Hy E) : Prop where
  old : ‖y‖ ≲[b] 1
  diff : ‖x - y‖ ≲[b] d

namespace Ap
variable {x y : Hy E}

lemma new (h : Ap b d x y) (hd : d ≲[b] 1) : ‖x‖ ≲[b] 1 := by
  suffices ‖x - y + y‖ ≲[b] 1 by simpa using this
  vgrow [h.diff,h.old,hd]

lemma mono (h : Ap b d x y) (hd : d ≲[b] e) : Ap b e x y := ⟨h.old,h.diff.trans hd⟩

lemma both (h : ‖x‖ ≲[b] 1) : Ap b d x x :=
  ⟨h, by simp only [sub_self, norm_zero]; exact .zero⟩

lemma const (c : E) : Ap b d c c := both (.const _)

lemma congr (h : Ap b d x y) {x' y' : Hy E} (hx : Ev (x' = x)) (hy : Ev (y' = y)) :
    Ap b d x' y' := by
  constructor
  · exact .trans (.of_ev_eq (hy.mono fun p => congrArg _ p)) h.old
  · exact .trans (.of_ev_eq ((hx.and hy).mono fun p => by rw [p.1,p.2])) h.diff

lemma add {x' y' : Hy E} (h : Ap b d x y) (h' : Ap b d x' y') :
    Ap b d (x + x') (y + y') := by
  constructor
  · vgrow [h.old,h'.old]
  · simp only [add_sub_add_comm]
    vgrow [h.diff,h'.diff]

lemma sum {ι : Type} {s : Finset ι} {x y : Hy (ι → E)}
    (h : ∀ i ∈ s, Ap b d (x i) (y i)) :
    Ap b d (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable [NormedSpace ℝ E]

lemma map (h : Ap b d x y) (L : E →L[ℝ] F) : Ap b d (L x) (L y) := by
  constructor
  · vgrow [h.old]
  · simp only [← map_sub]; vgrow [h.diff]

lemma neg (h : Ap b d x y) : Ap b d (-x) (-y) :=
  h.map (-.id ℝ _)

lemma sub {x' y' : Hy E} (h : Ap b d x y) (h' : Ap b d x' y') :
    Ap b d (x-x') (y-y') := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

variable {u v : Hy ℝ}

lemma smul_e (h : Ap b d u v) (hd : d ≲[b] 1) (g : Ap b e x y) (he : d ≲[b] e) :
    Ap b e (u • x) (v • y) := by
  constructor
  · vgrow [h.old,g.old]
  · suffices ‖u • (x-y) + (u-v) • y‖ ≲[b] e by simpa [smul_sub, sub_smul] using this
    vgrow [h.new hd,g.old,g.diff,(h.mono he).diff]

lemma mul {x y : Hy ℝ} (h : Ap b d u v) (g : Ap b d x y) (hd : d ≲[b] 1) :
    Ap b d (u*x) (v*y) :=
  h.smul_e hd g .rfl

lemma inv (h : Ap b d u v) (hu : u ≐[b] 1) (hv : v ≐[b] 1) :
    Ap b d u⁻¹ v⁻¹ := by
  constructor
  · ugrow [hv]
  · have g : Ev (u ≠ 0 ∧ v ≠ 0) := by ugrow [hu,hv]
    have e : Ev (u⁻¹ - v⁻¹ = -(u-v)/(v*u)) := g.mono fun ⟨a,c⟩ => by field_simp; ring
    ugrow [hu,hv,e,h.diff]

lemma sqrt (h : Ap b d u v) (hd : d ≺[b] 1)
    (hp : Ev (0 < v)) (hv : 1 ≲[b] v) :
    Ap b d (Real.sqrt u) (Real.sqrt v) := by
  have hu : Ev (0 < u) := by ugrow [h.diff,hd,hp,hv]
  constructor
  · ugrow [h.old]
  · have e : Ev ((Real.sqrt u - Real.sqrt v)*(Real.sqrt u + Real.sqrt v) = u - v) :=
      (hu.and hp).mono fun p => by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt p.1.le, Real.sq_sqrt p.2.le]
    ugrow [hp,hv,e,h.diff]

end Ap

variable [NormedSpace ℝ E]

structure Costs (b : Budget) (d e : Hy ℝ) : Prop where
  small : d ≺[b] 1
  mono : d ≲[b] e

/-- First order approximation at a point, value scale d and derivative scale e. -/
structure Ap1 (b : Budget) (d e : Hy ℝ) (x : Hy E) (f g : Hy (E → ℝ)) : Prop where
  val : Ap b d (f x) (g x)
  df : Ev (DifferentiableAt ℝ f x)
  dg : Ev (DifferentiableAt ℝ g x)
  der : Ap b e (fderiv ℝ f x) (fderiv ℝ g x)

namespace Ap1

variable {x : Hy E} {f g f' g' : Hy (E → ℝ)}

lemma const (c : ℝ) : Ap1 b d e x (fun _ => c) (fun _ => c) :=
  ⟨.const _, .of_forall (differentiableAt_const _), .of_forall (differentiableAt_const _),
    by simp only [fderiv_fun_const]; exact .const _⟩

lemma linear (L : E →L[ℝ] ℝ) (h : ‖L x‖ ≲[b] 1) : Ap1 b d e x L L :=
  ⟨.both h, .of_forall L.differentiableAt, .of_forall L.differentiableAt,
    by simp only [L.fderiv]; exact .const _⟩

lemma add (h : Ap1 b d e x f g) (h' : Ap1 b d e x f' g') :
    Ap1 b d e x (fun y => f y + f' y) (fun y => g y + g' y) :=
  ⟨h.val.add h'.val,
   (h.df.and h'.df).mono fun p => p.1.add p.2, (h.dg.and h'.dg).mono fun p => p.1.add p.2,
   (h.der.add h'.der).congr ((h.df.and h'.df).mono fun p => fderiv_fun_add p.1 p.2)
     ((h.dg.and h'.dg).mono fun p => fderiv_fun_add p.1 p.2)⟩

lemma neg (h : Ap1 b d e x f g) : Ap1 b d e x (fun y => -f y) (fun y => -g y) :=
  ⟨h.val.neg,h.df.mono fun p => p.neg,h.dg.mono fun p => p.neg,
    by simpa only [fderiv_fun_neg] using h.der.neg⟩

lemma sub (h : Ap1 b d e x f g) (h' : Ap1 b d e x f' g') :
    Ap1 b d e x (fun y => f y - f' y) (fun y => g y - g' y) := by
  simp only [sub_eq_add_neg]; exact h.add h'.neg

lemma sum {ι : Type} {s : Finset ι} {f g : Hy (ι → E → ℝ)}
    (h : ∀ i ∈ s, Ap1 b d e x (f i) (g i)) :
    Ap1 b d e x (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma mul (h : Ap1 b d e x f g) (h' : Ap1 b d e x f' g') (c : Costs b d e) :
    Ap1 b d e x (fun y => f y * f' y) (fun y => g y * g' y) :=
  ⟨h.val.mul h'.val c.small.bound,
   (h.df.and h'.df).mono fun p => p.1.mul p.2, (h.dg.and h'.dg).mono fun p => p.1.mul p.2,
   ((h.val.smul_e c.small.bound h'.der c.mono).add
      (h'.val.smul_e c.small.bound h.der c.mono)).congr
        ((h.df.and h'.df).mono fun p => fderiv_fun_mul p.1 p.2)
        ((h.dg.and h'.dg).mono fun p => fderiv_fun_mul p.1 p.2)⟩

lemma sqrt (h : Ap1 b d e x f g) (c : Costs b d e)
    (hp : Ev (0 < g x)) (hl : 1 ≲[b] g x) :
    Ap1 b d e x (fun y => Real.sqrt (f y)) (fun y => Real.sqrt (g y)) := by
  have q : Ev (0 < f x) := by ugrow [c.small,h.val.diff,hp,hl]
  have v := h.val.sqrt c.small hp hl
  have s : Ap b d (1 / (2 * Real.sqrt (f x))) (1 / (2 * Real.sqrt (g x))) := by
    simp only [one_div]
    apply ((Ap.const 2).mul v c.small.bound).inv
    · ugrow [c.small,h.val.old,h.val.diff,hp,hl]
    · ugrow [h.val.old,hp,hl]
  exact ⟨v,
    (h.df.and q).mono fun p => p.1.sqrt p.2.ne', (h.dg.and hp).mono fun p => p.1.sqrt p.2.ne',
    (s.smul_e c.small.bound h.der c.mono).congr
      ((h.df.and q).mono fun p => fderiv_sqrt p.1 p.2.ne')
      ((h.dg.and hp).mono fun p => fderiv_sqrt p.1 p.2.ne')⟩

end Ap1

/-! ## Zeroth order -/

section
variable {I J : Type} {u : Hy (WC 3 I)} {w : Hy (WC 3 J)} {z : Hy (PS 3)}

def entry (i j : Fin 4) : Mat 4 4 →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

def ξproj (i : Fin 3) : V 3 →L[ℝ] ℝ := .proj i

lemma apξ (hz : ‖z.2‖ ≲[b] 1) (i : Fin 3) : Ap1 b d e z (fun y => y.2 i) (fun y => y.2 i) := by
  refine .linear ((ξproj i).comp (.snd ℝ (V 3) (V 3))) ?_
  change ‖ξproj i z.2‖ ≲[b] 1
  vgrow [hz]

def AEntries (b : Budget) (d e : Hy ℝ) (z : Hy (PS 3))
    (w : Hy (WC 3 J)) (u : Hy (WC 3 I)) : Prop :=
  ∀ i j, Ap1 b d e z (fun y => w.a y.1 i j) (fun y => u.a y.1 i j)

lemma apD (hz : ‖z.2‖ ≲[b] 1) (c : Costs b d e) (h : AEntries b d e z w u) :
    Ap1 b d e z w.D u.D :=
  .sum (s := Finset.univ) fun i _ => (h 0 i.succ).mul (apξ hz i) c

lemma apHsq (hz : ‖z.2‖ ≲[b] 1) (c : Costs b d e) (h : AEntries b d e z w u) :
    Ap1 b d e z w.Hsq u.Hsq := by
  have hd := apD hz c h
  unfold WC.Hsq Matrix.mulVec dotProduct
  simp only [sq]
  exact (hd.mul hd c).add (.sum fun i _ =>
    (apξ hz i).mul (.sum fun j _ => (h i.succ j.succ).mul (apξ hz j) c) c)

lemma apHsq_val (hz : ‖z.2‖ ≲[b] 1) (hd : d ≺[b] 1)
    (ha : Ap b d (w.a z.1) (u.a z.1)) :
    Ap b d (w.Hsq z) (u.Hsq z) := by
  have h : AEntries b d d z (fun _ => w z.1) (fun _ => u z.1) := by
    intro i j
    unfold WC.a
    exact ⟨ha.map (entry i j), .of_forall (differentiableAt_const _),
      .of_forall (differentiableAt_const _),
      by simp only [fderiv_fun_const]; exact .const _⟩
  exact (apHsq hz ⟨hd,.rfl⟩ h).val

end

variable {I J : Type} [Fintype I] {S : Hy (Set ℝ)}
variable {u : Hy (ℝ → WC 3 I)} {t : Hy ℝ} {z : Hy (PS 3)} {k : ℕ}

lemma lower (hu : WC.Limited b S k u) (ht : Ev (t ∈ S))
    (hz : 1 ≲[b] rad z.2) :
    Ev (0 < (u t).Hsq z) ∧ 1 ≲[b] (u t).Hsq z := by
  obtain ⟨M,hb,hm⟩ := hu.hyp ht
  have h : Ev (rad z.2 ^ 2 ≤ M * (u t).Hsq z) := hm.mono fun p => p.rad_sq_le z
  have hp : Ev (1 ≤ M) := hm.mono fun p => p.one_le
  constructor
  · ugrow [h,hp,hz]
  · ugrow [h,hp,hb,hz]

lemma limitedA (hu : WC.Limited b S k u) (ht : Ev (t ∈ S)) (x : Hy (V 3)) :
    ‖(u t).a x‖ ≲[b] 1 :=
  (jetTx (hu.jet ht x)).fst.val

lemma near_hyp (hu : WC.Limited b S k u) (ht : Ev (t ∈ S))
    {w : Hy (WC 3 J)}
    (hsymm : Ev (∀ x, (w.a x).IsSymm)) (htime : Ev (∀ x, w.a x 0 0 = -1))
    (ha : ∀ x : Hy (V 3), ‖w.a x - (u t).a x‖ ≺[b] 1) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (w.Hyp M) := by
  apply WC.limited_hyp_of_shell hsymm htime
  intro z hz
  have hg : ‖z.2‖ ≲[b] 1 := .of_le (.of_forall (norm_nonneg _))
    (hz.mono fun p => (norm_le_rad _).trans p.le)
  have h := apHsq_val hg (ha z.1) (w := w) (u := u t) ⟨limitedA hu ht _,.rfl⟩
  obtain ⟨hp,hl⟩ := lower hu ht (z := z) (by ugrow [hz])
  constructor
  · ugrow [ha z.1,h.diff,hp,hl]
  · ugrow [ha z.1,h.diff,hl]

def da (w : ℝ → WC 3 I) (t : ℝ) (z : PS 3) :=
  fderiv ℝ (Ground.uncurry fun s => (w s).a) (tx t z.1)

abbrev Diff (w : ℝ → WC 3 I) (t : ℝ) (z : PS 3) :=
  DifferentiableAt ℝ (Ground.uncurry w) (tx t z.1)

def cut : PS 3 →L[ℝ] V 4 :=
  .comp (txCLE 3).toContinuousLinearMap (.prod 0 (.fst ..))

section
variable {v : ℝ → WC 3 I} {s : ℝ} {y : PS 3}

lemma hasEntry (h : Diff v s y) (i j : Fin 4) :
    HasFDerivAt (fun z : PS 3 => (v s).a z.1 i j)
      ((entry i j).comp ((da v s y).comp cut)) y := by
  have hf : DifferentiableAt ℝ (Ground.uncurry fun r => (v r).a) (tx s y.1) := h.fst
  have hc : HasFDerivAt (fun z : PS 3 => tx s z.1) cut y :=
    (txCLE 3).hasFDerivAt.comp y ((hasFDerivAt_const ..).prodMk hasFDerivAt_fst)
  simpa only [Function.comp_def, Ground.uncurry_tx] using!
    ((entry i j).hasFDerivAt.comp y (hf.hasFDerivAt.comp y hc))

lemma dtA (h : Diff v s y) :
    WC.a (Ground.dt v s) y.1 = da v s y (tx 1 0) := by
  have he : Ground.dt v s y.1 =
      fderiv ℝ (Ground.uncurry v) (tx s y.1) (tx 1 0) := by
    simpa only [Function.comp_def, txCLE_apply, Ground.uncurry_tx] using!
      (h.hasFDerivAt.comp s ((txCLE 3).hasFDerivAt.comp s
        ((hasFDerivAt_id s).prodMk (hasFDerivAt_const y.1 s)))).hasDerivAt.deriv
  have hd : da v s y = (ContinuousLinearMap.fst ..).comp
      (fderiv ℝ (Ground.uncurry v) (tx s y.1)) := h.hasFDerivAt.fst.fderiv
  rw [hd, WC.a, he]
  rfl

end

structure Pack (b : Budget) (d e : Hy ℝ)
    (t : Hy ℝ) (z : Hy (PS 3)) (w u : Hy (ℝ → WC 3 I)) : Prop where
  cost : Costs b d e
  unit : ‖z.2‖ ≐[b] 1
  pos : Ev (0 < (u t).Hsq z)
  low : 1 ≲[b] (u t).Hsq z
  a : Ap b d ((w t).a z.1) ((u t).a z.1)
  da : Ap b e (da w t z) (da u t z)
  dw : Ev (Diff w t z)
  du : Ev (Diff u t z)

namespace Pack
variable {w : Hy (ℝ → WC 3 I)} (p : Pack b d e t z w u)
include p

lemma ent : AEntries b d e z (w t) (u t) :=
  fun i j =>
    ⟨p.a.map (entry i j),
     p.dw.mono (fun h => (hasEntry h i j).differentiableAt),
     p.du.mono (fun h => (hasEntry h i j).differentiableAt),
     (((p.da.map ((ContinuousLinearMap.compL ..).flip cut)).map
       (ContinuousLinearMap.compL ℝ _ _ _ (entry i j)))).congr
         (p.dw.mono fun h => (hasEntry h i j).fderiv)
         (p.du.mono fun h => (hasEntry h i j).fderiv)⟩

lemma time : Ap b e (WC.a (Ground.dt w t) z.1) (WC.a (Ground.dt u t) z.1) :=
  (p.da.map (ContinuousLinearMap.apply ℝ _ (tx 1 0))).congr (p.dw.mono fun h => dtA h)
    (p.du.mono fun h => dtA h)

lemma space (i : Fin 3) (j l : Fin 4) :
    Ap b e (pd i (fun x => (w t).a x j l) z.1) (pd i (fun x => (u t).a x j l) z.1) :=
  ((p.ent j l).der.map (ContinuousLinearMap.apply ℝ _ (Pi.single i 1,0))).congr
    (.of_forall (fderiv_space _ z (Pi.single i 1,0)).symm)
    (.of_forall (fderiv_space _ z (Pi.single i 1,0)).symm)

lemma hsq : Ap1 b d e z (w t).Hsq (u t).Hsq := apHsq p.unit.1 p.cost p.ent

lemma h : Ap1 b d e z (w t).H (u t).H := p.hsq.sqrt p.cost p.pos p.low

lemma hu : (u t).H z ≐[b] 1 := by
  unfold WC.H
  ugrow [p.pos,p.low,p.hsq.val.old]

lemma hw : (w t).H z ≐[b] 1 := by ugrow [p.hu,p.h.val.diff,p.cost.small]

lemma root (σ : Bool) : Ap1 b d e z ((w t).p σ) ((u t).p σ) :=
  (apD p.unit.1 p.cost p.ent).neg.sub ((Ap1.const _).mul p.h p.cost)

lemma lead (σ : Bool) :
    Ap b d (2 * (pol σ * (w t).H z))⁻¹ (2 * (pol σ * (u t).H z))⁻¹ :=
  ((Ap.const _).mul ((Ap.const _).mul p.h.val p.cost.small.bound)
    p.cost.small.bound).inv (by ugrow [pol_ne σ,p.hw]) (by ugrow [pol_ne σ,p.hu])

lemma ham (σ : Bool) :
    Ap b e (hamVF ((w t).p σ) z) (hamVF ((u t).p σ) z) :=
  (p.root σ).der.map
    (.prod (.pi fun i => .apply ℝ _ (0,Pi.single i 1))
      (.pi fun i => -ContinuousLinearMap.apply ℝ _ (Pi.single i 1,0)))

lemma radial (σ : Bool) :
    Ap b e (radialRate ((w t).p σ) z) (radialRate ((u t).p σ) z) := by
  have r : ‖(rad z.2)⁻¹‖ ≲[b] 1 := by
    have l : Ev (‖z.2‖ ≤ rad z.2) := .of_forall (norm_le_rad _)
    ugrow [l,p.unit]
  have h : Ap b d (dir z.2) (dir z.2) :=
    (Ap.both r).smul_e p.cost.small.bound (Ap.both p.unit.1) .rfl
  simp only [radialRate, div_eq_inv_mul, dotProduct]
  exact (Ap.both r).smul_e p.cost.small.bound
    (.sum fun i _ => (h.map (ξproj i)).smul_e p.cost.small.bound
      (((p.ham σ).map (.snd ..)).map (ξproj i)) p.cost.mono) p.cost.mono

variable [DecidableEq I] {r : Hy ℝ}
variable (hb : Ap b r ((w t).b z.1) ((u t).b z.1)) (hr : e ≲[b] r)
include hb hr

lemma coTime :
    Ap b r ((w t).correctedTime z.1) ((u t).correctedTime z.1) :=
  (hb.map (.proj 0)).sub
    (((Ap.sum (s := Finset.univ) fun j _ => p.space j 0 j.succ).map
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : Matrix I I ℂ))).mono hr)

lemma coSpace (i) :
    Ap b r ((w t).correctedSpace (Ground.dt w t) z.1 i)
      ((u t).correctedSpace (Ground.dt u t) z.1 i) :=
  (hb.map (.proj i.succ)).sub
    ((((p.time.map (entry 0 i.succ)).add
        (.sum (s := Finset.univ) fun j _ => p.space j j.succ i.succ)).map
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : Matrix I I ℂ))).mono hr)

lemma rayRate (σ : Bool) :
    Ap b r ((w t).rayRate (Ground.dt w t) σ z) ((u t).rayRate (Ground.dt u t) σ z) := by
  have g := p.cost.mono.trans hr
  have l := p.cost.small.bound
  unfold WC.rayRate
  refine (p.lead σ).smul_e l ((Ap.sum ?_).sub ?_) g
  · exact fun i _ => ((Ap.both p.unit.1).map (ξproj i)).smul_e l (p.coSpace hb hr i) g
  · exact (p.root σ).val.smul_e l (p.coTime hb hr) g

lemma rate (s : ℝ) (σ : Bool) :
    Ap b r ((w t).rate (Ground.dt w t) s σ z) ((u t).rate (Ground.dt u t) s σ z) := by
  simp only [WC.rate, sobShift, freqRad_rate]
  exact (p.rayRate hb hr σ).add
    ((((p.radial σ).map (.lsmul ℝ ℝ (s-1/2))).map
      (.toSpanSingleton ℝ (1 : Matrix I I ℂ))).mono hr)

end Pack

end SignPerturb
end

section
open Ultra SignPerturb
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

theorem signRegionAPI : SignRegionAPI where
  limited := WC.Region.toLimited
  torAt h _ ht hp _ hr _ := h.tor_noGap ht hp (by linarith)
  waveJetOn := WC.Limited.waveJetOn'
  pathC1 := WC.Limited.pathC1'
  hyp_near h _ ht _ hs hv ha := near_hyp h ht hs hv ha
  symbol_diff {I _ _ b S u w} hu {t z} ht hz hw ha s σ := by
    intro d0 d1
    let e : Hy ℝ := d0 + d1
    let d2 : Hy ℝ := ‖(w t).b z.1 - (u t).b z.1‖
    let r : Hy ℝ := e + d2
    have de : d0 ≲[b] e := by unfold e d0 d1; ugrow []
    have je := hu.jet ht z.1
    have hd : ‖da u t z‖ ≲[b] 1 :=
      (JetAt.fderiv (k := 0) je.fst).val
    obtain ⟨hp,hl⟩ := lower hu ht (hz.2.trans
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _))))
    have p : Pack b d0 e t z w u :=
      ⟨⟨ha,de⟩,hz,hp,hl,⟨limitedA hu ht _,.rfl⟩,
        ⟨hd, show d1 ≲[b] e by unfold e d0 d1; ugrow []⟩,
        hw.mono fun h => h.differentiableAt one_ne_zero,
        je.cd.mono fun h => h.differentiableAt (by simp)⟩
    have hb : Ap b r ((w t).b z.1) ((u t).b z.1) :=
      ⟨(jetTx je).snd.fst.val, show d2 ≲[b] r by unfold r e d0 d1 d2; ugrow []⟩
    have hr : e ≲[b] r := by unfold r e d0 d1 d2; ugrow []
    exact ⟨p.hw,p.hu,p.h.val.diff.add (p.root σ).val.diff,(p.ham σ).diff,
      (p.rate hb hr s σ).diff⟩

theorem signStaticAPI [QuantAPI] [ParaPDOAPI] : SignStaticAPI := by
  have : SignSymbolAPI := signSymbolAPI
  exact @SignStaticAPI.mk this FrameCalc.frameAPI FrameCalc.compareAPI signRegionAPI

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.signStaticAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
