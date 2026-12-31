module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Machine

/-!
# Density expansion

Transfer the quasilinear source under high-frequency scaling to a plane-wave
current. Use a relation on pairs of series, graded in two ways:

* differential order: power of inverse frequency on the left, of $i$ on
  the right;
* tokens: elements of the stencil ring are restricted to the very same mask
  as the squarefree series coefficient.

Cf. the relations used in `B.EE.Rel`; here exact homogeneity in differential
order is important.

* `Rack.Band.source` compares the source to the flat current.
* `Rack.Wedge.due`, `stress` use it to treat a whole edge, given
  correct singleton expansion and a paid-for plane gap on virtual
  momenta. Compare inductively to a tree solution on the tip; replace
  its probe response by the amplitude using `B.Tree.Theory`.
* `Rack.quad` expands the two-wave stress.

All these use an abstract underlying stencil ring with tokens indexed
by the wave labels. A grade `mask I 0` expansion is to the cutoff of
that ring, with the freedom to add a stencil term (with those tokens)
times $\tau$ to the explicit leading term; see `Taylor.Price`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc
open scoped Matrix
open Oven Place Family
open Place.Glass

variable [FrameTheory] {F : Family} {σ : Type} [Finite σ]

namespace Family

abbrev Pack (F : Family) (σ : Type) := ∀ z : Zoom, F.Case z → Pnt → Series σ KC
abbrev Tray (F : Family) (σ : Type) := ∀ z : Zoom, F.Case z → Pnt → Tree.M (Series σ KC)
abbrev TrayD (F : Family) (σ : Type) :=
  ∀ z : Zoom, F.Case z → Pnt → Fin 4 → Tree.M (Series σ KC)
abbrev TrayDD (F : Family) (σ : Type) :=
  ∀ z : Zoom, F.Case z → Pnt → Fin 4 → Fin 4 → Tree.M (Series σ KC)

end Family

namespace Rack

def Blend (R : Rack F σ) (N : ℕ) (I : Finset σ) (r : ℕ) (a b : F.Pack σ) : Prop :=
  ∀ J, J ⊆ I →
    R.Diff (.mask J 0)
      (fun z i x => F.t N z i x ^ r * a z i x (MI.mark J))
      (fun z i x => KC.I ^ r * b z i x (MI.mark J))

variable {R : Rack F σ} {N : ℕ} {I : Finset σ}

namespace Blend

variable {r s : ℕ} {a b c d : F.Pack σ}

section
omit [Finite σ]

theorem zero : R.Blend N I r (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  intro J _
  simp only [Series.zero_apply,mul_zero]
  exact Diff.zero

theorem add (h : R.Blend N I r a b) (g : R.Blend N I r c d) :
    R.Blend N I r (fun z i x => a z i x + c z i x) (fun z i x => b z i x + d z i x) := by
  intro J e
  simp only [Series.add_apply,mul_add]
  exact (h J e).add (g J e)

theorem neg (h : R.Blend N I r a b) :
    R.Blend N I r (fun z i x => -a z i x) (fun z i x => -b z i x) := by
  intro J e
  simp only [Series.neg_apply,mul_neg]
  exact (h J e).neg

theorem sub (h : R.Blend N I r a b) (g : R.Blend N I r c d) :
    R.Blend N I r (fun z i x => a z i x - c z i x) (fun z i x => b z i x - d z i x) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type} [Fintype ι] {a b : ι → F.Pack σ}
    (h : ∀ j, R.Blend N I r (a j) (b j)) :
    R.Blend N I r (fun z i x => ∑ j, a j z i x) (fun z i x => ∑ j, b j z i x) := by
  classical
  generalize (Finset.univ : Finset ι) = l
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j l e ih =>
    simp only [Finset.sum_insert e]
    exact (h j).add ih

private theorem addall {ι : Type} (l : Finset ι) {a b : ι → F.Gas} {s : Grade F σ}
    (h : ∀ j ∈ l, R.Diff s (a j) (b j)) :
    R.Diff s (fun z i x => ∑ j ∈ l, a j z i x) (fun z i x => ∑ j ∈ l, b j z i x) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Diff.zero
  | @insert j l e ih =>
    simp only [Finset.sum_insert e]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun k g => h k (Finset.mem_insert_of_mem g))
end

theorem mul (h : R.Blend N I r a b) (g : R.Blend N I s c d) :
    R.Blend N I (r+s) (fun z i x => a z i x * c z i x) (fun z i x => b z i x * d z i x) := by
  classical
  intro J e
  simp only [Series.mul_mark,pow_add,Finset.mul_sum]
  refine addall _ fun L hL => ?_
  have sL := Finset.mem_powerset.mp hL
  have f := (h L (sL.trans e)).mul (g (J\L) (Finset.sdiff_subset.trans e))
    (by rw [Finset.coe_sdiff]; exact Set.disjoint_sdiff_right)
  rw [← Finset.coe_union,Finset.union_sdiff_of_subset sL] at f
  exact f.congr (.of_all fun _ _ _ _ => mul_mul_mul_comm ..)
    (.of_all fun _ _ _ _ => mul_mul_mul_comm ..)

theorem const {a b : F.Gas}
    (h : R.Base (fun z i x => F.t N z i x ^ r * a z i x)
      (fun z i x => KC.I ^ r * b z i x)) :
    R.Blend N I r (fun z i x => Series.C (a z i x)) (fun z i x => Series.C (b z i x)) := by
  classical
  intro J e
  by_cases m : MI.mark J = 0
  · have : J = ∅ := MI.mark_inj.mp (m.trans MI.mark_empty.symm)
    simp only [Series.C_apply,ite_eq_left MI.mark_empty,this,Finset.coe_empty]
    exact h
  · simp only [Series.C_apply,ite_eq_right m,mul_zero]
    exact Diff.zero

theorem const0 {a b : F.Gas} (h : R.Base a b) :
    R.Blend N I 0 (fun z i x => Series.C (a z i x)) (fun z i x => Series.C (b z i x)) :=
  const (by simpa only [pow_zero,one_mul])

theorem one : R.Blend N I 0 (fun _ _ _ => 1) (fun _ _ _ => 1) := by
  simpa only [map_one] using (const0 (a:=fun _ _ _ => 1) (b:=fun _ _ _ => 1)
    (R:=R) (N:=N) (I:=I) Diff.one)

theorem half : R.Blend N I 0 (fun _ _ _ => EE.half) (fun _ _ _ => EE.half) := by
  simpa only [EE.map_half] using (const0 (R:=R) (N:=N) (I:=I) Diff.half)

theorem prod {ι : Type} [Fintype ι] {a b : ι → F.Pack σ}
    (h : ∀ j, R.Blend N I 0 (a j) (b j)) :
    R.Blend N I 0 (fun z i x => ∏ j, a j z i x) (fun z i x => ∏ j, b j z i x) := by
  classical
  generalize (Finset.univ : Finset ι) = l
  induction l using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert j l e ih =>
    simp only [Finset.prod_insert e]
    exact (h j).mul ih

theorem sign (h : R.Blend N I 0 a b) (u : ℤˣ) :
    R.Blend N I 0 (fun z i x => u • a z i x) (fun z i x => u • b z i x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa
  · simpa using h.neg

theorem inv1 (h : R.Blend N I 0 a b) :
    R.Blend N I 0 (fun z i x => Series.inv1 (a z i x)) (fun z i x => Series.inv1 (b z i x)) := by
  have f n : R.Blend N I 0 (fun z i x => Series.inv1It n (a z i x))
      (fun z i x => Series.inv1It n (b z i x)) := by
    induction n with
    | zero => simp only [Series.inv1It]; exact one
    | succ _ ih => simp only [Series.inv1It]; exact one.sub (h.mul ih)
  exact fun J => f (MI.mark J).size J

theorem sqrt1 (h : R.Blend N I 0 a b) :
    R.Blend N I 0 (fun z i x => Series.sqrt1 EE.half (a z i x))
      (fun z i x => Series.sqrt1 EE.half (b z i x)) := by
  have f n : R.Blend N I 0 (fun z i x => Series.sqrt1Tail n EE.half (a z i x))
      (fun z i x => Series.sqrt1Tail n EE.half (b z i x)) := by
    induction n with
    | zero => simp only [Series.sqrt1Tail]; exact zero
    | succ _ ih => simp only [Series.sqrt1Tail]; exact half.mul (h.sub (ih.mul ih))
  simp only [Series.sqrt1]
  exact one.add fun J => f (MI.mark J).size J

end Blend

def Melt (R : Rack F σ) (N : ℕ) (I : Finset σ) (r : ℕ) (a b : F.Tray σ) : Prop :=
  ∀ j k, R.Blend N I r (fun z i x => a z i x j k) (fun z i x => b z i x j k)

namespace Melt

variable {a b : F.Tray σ}

theorem det (h : R.Melt N I 0 a b) :
    R.Blend N I 0 (fun z i x => (a z i x).det) (fun z i x => (b z i x).det) := by
  simp only [Matrix.det_apply]
  exact Blend.sum fun _ => Blend.sign (Blend.prod fun _ => h _ _) _

theorem adj (h : R.Melt N I 0 a b) :
    R.Melt N I 0 (fun z i x => (a z i x).adjugate) (fun z i x => (b z i x).adjugate) := by
  intro j k
  simp only [Matrix.adjugate_apply]
  refine det fun l m => ?_
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact Blend.one
  · exact Blend.zero
  · exact h l m

variable {di di' : F.Pack σ}

theorem inv (h : R.Melt N I 0 a b) (hd : R.Blend N I 0 di di') :
    R.Melt N I 0 (fun z i x => Series.invM (di z i x) (a z i x))
      (fun z i x => Series.invM (di' z i x) (b z i x)) :=
  fun j k => (hd.mul ((hd.mul h.det).sub .one).inv1).mul (h.adj j k)

theorem vol (h : R.Melt N I 0 a b) (hd : R.Blend N I 0 di di') :
    R.Blend N I 0 (fun z i x => Series.volM EE.half (di z i x) 1 (a z i x))
      (fun z i x => Series.volM EE.half (di' z i x) 1 (b z i x)) :=
  Blend.one.mul ((hd.mul h.det).sub .one).sqrt1

variable {r s : ℕ} {u u' : F.Tray σ} {dg dg' : F.TrayD σ} {ddg ddg' : F.TrayDD σ}

theorem mul (h : R.Melt N I r a b) (k : R.Melt N I s u u') :
    R.Melt N I (r+s) (fun z i x => a z i x * u z i x) (fun z i x => b z i x * u' z i x) := by
  intro j l
  simp only [Matrix.mul_apply]
  exact Blend.sum fun m => (h j m).mul (k m l)

omit [Finite σ] in
theorem neg (h : R.Melt N I r a b) :
    R.Melt N I r (fun z i x => -a z i x) (fun z i x => -b z i x) :=
  fun j k => (h j k).neg

theorem christ (hu : R.Melt N I r u u')
    (hd : ∀ l, R.Melt N I s (fun z i x => dg z i x l) (fun z i x => dg' z i x l)) (j k l) :
    R.Blend N I (0+(r+s))
      (fun z i x => EE.christ (u z i x) (dg z i x) j k l)
      (fun z i x => EE.christ (u' z i x) (dg' z i x) j k l) := by
  simp only [EE.christ]
  exact Blend.half.mul (Blend.sum fun m =>
    (hu j m).mul (((hd k l m).add (hd l k m)).sub (hd m k l)))

variable (hu : R.Melt N I 0 u u')
    (hd : ∀ l, R.Melt N I 1 (fun z i x => dg z i x l) (fun z i x => dg' z i x l))
    (hdd : ∀ l m, R.Melt N I 2 (fun z i x => ddg z i x l m) (fun z i x => ddg' z i x l m))

include hu hd hdd

theorem ricci :
    R.Melt N I 2 (fun z i x => EE.ricci (u z i x) (dg z i x) (ddg z i x))
      (fun z i x => EE.ricci (u' z i x) (dg' z i x) (ddg' z i x)) := by
  have d j k l m : R.Blend N I 2
      (fun z i x => EE.dChrist (u z i x) (dg z i x) (ddg z i x) j k l m)
      (fun z i x => EE.dChrist (u' z i x) (dg' z i x) (ddg' z i x) j k l m) :=
    (hu.christ (dg:=fun z i x => ddg z i x j) (dg':=fun z i x => ddg' z i x j)
      (hdd j) k l m).add ((((hu.mul (hd j)).mul hu).neg).christ hd k l m)
  have c := hu.christ hd
  intro j l
  simp only [EE.ricci, EE.contract, Matrix.of_apply, EE.riemannUp, Pi.add_apply, EE.wedge]
  exact Blend.sum fun m =>
    ((d m m l j).sub (d l m m j)).add
      (Blend.sum fun k => ((c m m k).mul (c k l j)).sub ((c m l k).mul (c k m j)))

theorem density {μ μ' Λ Λ' : F.Pack σ} (hg : R.Melt N I 0 a b)
    (hμ : R.Blend N I 0 μ μ') (hΛ : R.Blend N I 2 Λ Λ') :
    R.Melt N I 2
      (fun z i x => EE.density (Λ z i x) (μ z i x) (a z i x) (u z i x) (dg z i x) (ddg z i x))
      (fun z i x => EE.density (Λ' z i x) (μ' z i x) (b z i x) (u' z i x) (dg' z i x) (ddg' z i x)) := by
  have r := hu.ricci hd hdd
  have e : R.Melt N I 2
      (fun z i x => EE.einstein (Λ z i x) (a z i x) (u z i x) (dg z i x) (ddg z i x))
      (fun z i x => EE.einstein (Λ' z i x) (b z i x) (u' z i x) (dg' z i x) (ddg' z i x)) := by
    intro j k
    simp only [EE.einstein, EE.scalar, EE.pair, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (r j k).add ((hΛ.sub (Blend.half.mul
      (Blend.sum fun l => .sum fun m => (hu l m).mul (r l m)))).mul (hg j k))
  have t : R.Blend N I 0 (fun _ _ _ => 2) (fun _ _ _ => 2) := by
    simp only [← one_add_one_eq_two]
    exact Blend.one.add .one
  exact fun j k => (t.mul hμ).mul ((hu.mul e).mul hu j k)

end Melt
end Rack

/-! ## Labels and momenta -/

namespace Family

abbrev Notes (F : Family) (σ : Type) := ∀ z : Zoom, F.Case z → σ → Freq
abbrev Tune (F : Family) (σ : Type) := ∀ z : Zoom, F.Case z → σ → SW.Vec KC
abbrev Chart (F : Family) (σ : Type) := Finset σ → F.Breeze

variable (F)

def solo (p : F.Notes σ) (a : σ) : F.Signal := fun z i => p z i a

def note (k : F.Tune σ) (a : σ) : F.Pitch := fun z i => k z i a

def total (p : F.Notes σ) (I : Finset σ) : F.Signal :=
  fun z i => ∑ j ∈ I, p z i j

def moment (k : F.Tune σ) (I : Finset σ) : F.Pitch :=
  fun z i => Tree.mom (k z i) I

def density (N : ℕ) (p : F.Notes σ) (y : F.Chart σ) (I : Finset σ) : F.Breeze :=
  fun z i x => F.t N z i x ^ 2 •
    (F.scene i).density (p z i) (fun J => y J z i) I x

/-- The normalized source (strict subsets only). -/
def source (N : ℕ) (p : F.Notes σ) (y : F.Chart σ) (I : Finset σ) : F.Breeze :=
  fun z i x => F.t N z i x ^ 2 •
    (F.scene i).src (p z i) (fun J => y J z i) I x

def current (k : F.Tune σ) (y : F.Chart σ) (I : Finset σ) : F.Breeze :=
  fun z i x => Tree.current (k z i) (fun J => y J z i x) I

/-- Series from the coefficient fields. -/
def series (y : F.Chart σ) : F.Tray σ :=
  fun z i x => Tree.series (fun J => y J z i x)

def seriesD (p : F.Notes σ) (y : F.Chart σ) : F.TrayD σ :=
  fun z i x j => F.series (fun J => F.der (F.total p J) j (y J)) z i x

def seriesDD (p : F.Notes σ) (y : F.Chart σ) : F.TrayDD σ :=
  fun z i x j l => F.series
    (fun J => F.der (F.total p J) j (F.der (F.total p J) l (y J))) z i x

def tuneD (k : F.Tune σ) (y : F.Chart σ) : F.TrayD σ :=
  fun z i x => (Tree.planeD (k z i)).dm (F.series y z i x)

def tuneDD (k : F.Tune σ) (y : F.Chart σ) : F.TrayDD σ :=
  fun z i x => (Tree.planeD (k z i)).ddm (F.series y z i x)

omit [Finite σ] in
theorem series_at (y : F.Chart σ) (z : Zoom) (i) (x) (j l) (I) :
    F.series y z i x j l (MI.mark I) = y I z i x j l :=
  congrArg (fun a : SW.Mat KC => a j l) (Series.squarefree_mark (fun J => y J z i x) I)

end Family

namespace Rack

structure Band (R : Rack F σ) (N : ℕ) (p : F.Notes σ) (k : F.Tune σ) : Prop where
  cv : R.Canvas
  pos : 0 < N
  solo (a : σ) : R.Heard N (F.solo p a) (F.note k a)

structure Recipe (R : Rack F σ) (N : ℕ) (p : F.Notes σ) (k : F.Tune σ)
    (I : Finset σ) (y y' : F.Chart σ) : Prop extends Band R N p k where
  head : y ∅ = F.g
  flat : y' ∅ = F.flat
  fields (J) : J ⊆ I → R.DiffM (.mask J 0) (y J) (y' J)

variable {R : Rack F σ} {N : ℕ} {p : F.Notes σ} {k : F.Tune σ}
  {I : Finset σ} {y y' : F.Chart σ}

omit [Finite σ] in
theorem Band.total (b : R.Band N p k) (J) :
    R.Heard N (F.total p J) (F.moment k J) := by
  intro j
  simp only [normalized,chord,Family.total,moment,Tree.mom,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Function.comp_apply,KC.ofK_sum,Finset.mul_sum]
  exact Diff.sum J fun a => b.solo a j

namespace Recipe

variable (h : R.Recipe N p k I y y')
include h

omit [Finite σ] in
theorem series : R.Melt N I 0 (F.series y) (F.series y') := by
  intro j l J e
  simp only [series_at,pow_zero,one_mul]
  exact h.fields J e j l

variable [ArcTheory]

theorem first (j) : R.Melt N I 1
    (fun z i x => F.seriesD p y z i x j)
    (fun z i x => F.tuneD k y' z i x j) := by
  intro l m J e
  simp only [seriesD,tuneD,series_at,EE.CoordD.dm,Matrix.map_apply,Tree.planeD_apply,
    pow_one,← mul_assoc]
  exact ((h.fields J e).absolute.first (h.toBand.total J) h.pos j).get l m

theorem second (a b) : R.Melt N I 2
    (fun z i x => F.seriesDD p y z i x a b)
    (fun z i x => F.tuneDD k y' z i x a b) := by
  intro l m J e
  simp only [seriesDD,tuneDD,series_at,EE.CoordD.ddm,EE.CoordD.dm,Matrix.map_apply,
    Tree.planeD_apply]
  have f := (h.fields J e).absolute.first (h.toBand.total J) h.pos b
  refine ((f.first (h.toBand.total J) h.pos a).get l m).congr
    (f.get.left.regular.warm.at.mp fun z i x g => ?_) (Area.of_all fun z i x _ => ?_)
  · have n := (F.scene i).der_scale (F.total p J z i)
      (F.der (F.total p J) b (y J) z i) a (F.t_ne N i x) g
    dsimp only
    change F.t N z i x * (F.scene i).der _ _ (F.t N z i x • F.der (F.total p J) b (y J) z i) x l m = _
    rw [← n, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, pow_two]
    rfl
  · simp only [highOne,moment,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
    ring

theorem di : R.Blend N I 0
    (fun z i x => Tree.di (fun J => y J z i x))
    (fun z i x => Tree.di (fun J => y' J z i x)) := by
  simp only [Tree.di,h.head,h.flat]
  exact Blend.const0 (h.cv.metric.volSq.reciprocal.neg.congr
    (Area.of_all fun _ _ _ _ => show -(-_)⁻¹ = _ by rw [inv_neg, neg_neg])
    (Area.of_all fun _ _ _ _ => show -1 = plane.det⁻¹ by rw [det_plane, inv_neg, inv_one]))

omit [ArcTheory] in
theorem lambda : R.Blend N I 2
    (fun z i x => Series.C (F.Λ z i x)) (fun _ _ _ => 0) := by
  have d : R.Base (fun z i x => F.t N z i x ^ 2 * F.Λ z i x) (fun _ _ _ => KC.I ^ 2 * 0) :=
    (((t h.pos).pow 2).act h.cv.lambda).congr Joint.refl
      (Area.of_all fun _ _ _ _ => show _ * 0 = KC.I ^ 2 * 0 by rw [mul_zero,mul_zero])
  simpa only [map_zero] using (Blend.const (I:=I) d)

omit h [ArcTheory] [Finite σ] in
private theorem unbox {a b : F.Tray σ} {μ : F.Gas}
    (f : R.Melt N I 2 a b) (v : R.Base μ 1) :
    R.DiffM (.mask I 0)
      (fun z i x => F.t N z i x ^ 2 • μ z i x • Series.mat (a z i x) (MI.mark I))
      (fun z i x => -Series.mat (b z i x) (MI.mark I)) := by
  intro j l
  refine (v.act (f j l I (fun _ w => w))).congr
    (Area.of_all fun _ _ _ _ => mul_left_comm _ _ _) (Area.of_all fun z i x _ => ?_)
  change 1 * (KC.I ^ 2 * _) = _
  rw [one_mul,pow_two,KC.I_mul_I,neg_one_mul]
  rfl

theorem density [ElemTheory] :
    R.DiffM (.mask I 0) (F.density N p y I) (F.current k y' I) := by
  exact unbox (Melt.density (h.series.inv h.di) h.first h.second h.series
    (h.series.vol h.di) h.lambda) h.cv.volume

end Recipe
end Rack

namespace Family
variable (F)

open scoped Classical in
/-- Insert the background and keep strict subsets. The conditional is
placed to elaborate against `Patch.src`. -/
def strict (I : Finset σ) (y : F.Chart σ) : F.Chart σ :=
  fun J z i => if J = ∅ then F.g z i else if J ⊂ I then y J z i else 0

end Family

namespace Rack
namespace Band

open scoped Classical
variable {R : Rack F σ} {N : ℕ} {p : F.Notes σ} {k : F.Tune σ}
  {I : Finset σ} {y y' : F.Chart σ}
  [ArcTheory] [ElemTheory]

theorem source (b : R.Band N p k)
    (e : y' ∅ = F.flat) (top : y' I = 0)
    (f : ∀ J, J ⊂ I → J.Nonempty → R.DiffM (.mask J 0) (y J) (y' J)) :
    R.DiffM (.mask I 0) (F.source N p y I) (F.current k y' I) := by
  refine Recipe.density (y:=F.strict I y) ⟨b, by unfold Family.strict; simp, e, ?_⟩
  intro J g
  unfold Family.strict
  by_cases m : J = ∅
  · subst J
    simp only [ite_true, Finset.coe_empty, e]
    exact b.cv.metric
  by_cases l : J = I
  · subst J
    simp only [ite_eq_right m,ite_eq_right (lt_irrefl I),top]
    exact fun _ _ => Diff.zero
  · have s := lt_of_le_of_ne g l
    simp only [ite_eq_right m,ite_eq_left s]
    exact f J s (Finset.nonempty_iff_ne_empty.mpr m)

theorem source_good (b : R.Band N p k) (hne : I.Nonempty)
    (f : ∀ J, J ⊂ I → J.Nonempty → R.GoodM (.mask J 0) (y J)) :
    R.GoodM (.mask I 0) (F.source N p y I) := by
  let y' : F.Chart σ := fun J => if J = ∅ then F.flat else if J ⊂ I then y J else 0
  refine (b.source (y':=y') (ite_eq_left rfl) (by simp [y',hne.ne_empty]) ?_).left
  intro J e m
  simp only [y',ite_eq_right m.ne_empty,ite_eq_left e]
  exact fun j k => Diff.same (f J e m j k)

end Band
end Rack
end

/-! ## Wedge interaction

Compare the strict subsets for one missing leg to a flat tree.
Open response: leading term is the action, by the tree theory.
Full stress: needs only bounds through all missing terms; one extra
power of inverse frequency.
-/

open ZoomCalc
open scoped Matrix
open Oven Place Family Place.Glass

namespace Rail
variable [Zoom] (l : Rail)

/-- A polarized plane input. -/
def input (a : Fin 2) (f : KC) := f • l.H a

theorem pitch_neg : l.pitch true = -l.pitch false := by simp [pitch,weighted,sign]

theorem pitch_null (back) : SW.sq plane (l.pitch back) = 0 := by
  rw [pitch,sq_scale,l.P_null,mul_zero]

theorem write_single (a f) : l.write (Pi.single a f) = l.input a f := by
  simp [write,input,SW.writeTT,Pi.single_apply,ite_smul]

variable [SW.Theory]

theorem tt_input (a f back) : SW.TT plane (l.pitch back) axis (l.input a f) := by
  rw [← write_single]
  exact tt_scale (l.frame.tt_writeTT _) _

theorem polar (a f back) : Tree.Polar plane (l.pitch back) (l.input a f) := by
  obtain ⟨⟨u,_⟩,v,w⟩ := l.tt_input a f back
  refine ⟨?_,u,?_,?_⟩
  · rw [Tree.sq,Tree.dot,inv_plane]; exact l.pitch_null back
  · rwa [inv_plane]
  · rwa [inv_plane]

theorem symbol (a f back) :
    EE.symbol plane plane⁻¹ (l.pitch back) (l.input a f) = 0 := by
  rw [inv_plane,symbol_tt (l.tt_input ..),l.pitch_null,zero_smul]

end Rail

theorem plane_metric [Zoom] : EE.IsMetric (plane : SW.Mat KC) :=
  ⟨plane_symm,by rw [det_plane]; simp⟩

/-! ### Flat comparison lemmas -/

section
variable [Zoom] {σ : Type} [Fintype σ]

def wire (k : σ → SW.Vec KC) (J : Finset σ) := virtualAxis (Tree.mom k J)

def brush (k : σ → SW.Vec KC) (h : σ → SW.Mat KC) (L : Finset σ) :=
  Tree.build plane k h {J | J ⊂ L} (wire k)

variable {k : σ → SW.Vec KC} {h : σ → SW.Mat KC}
  {I L : Finset σ} [Tree.Theory] [SW.Theory]

theorem brush_step
    (inp : Tree.Inputs plane k h I) (mem : I ⊂ L)
    (hard : Tree.Hard plane k I {J | J ⊂ L})
    (g : Gap (Tree.mom k I)) (v : 2 ≤ I.card)
    {Z : Finset σ → SW.Mat KC}
    (top : Z I = 0) (low : ∀ J, J ⊂ I → brush k h L J = Z J) :
    -virtual (Tree.mom k I) (Tree.current k Z I) = brush k h L I := by
  have ne := Finset.card_pos.mp (show 0 < I.card by omega)
  have y : Tree.FieldOK (brush k h L) I := inp.inputFacts.field _ _
  have z : Tree.FieldOK Z I := by
    refine ⟨?_, fun J e => ?_⟩
    · rw [← low _ (Finset.empty_ssubset.mpr ne)]
      exact y.metric
    · rcases lt_or_eq_of_le e with l | rfl
      · rw [← low _ l]; exact y.symm J e
      · rw [top]; exact Matrix.isSymm_zero
  have solved : Tree.current k (brush k h L) I = 0 :=
    inp.inputFacts.solve (fun _ _ e g => lt_of_le_of_lt e g) hard _ I
      (fun _ a => a) mem
  have slice : SW.Slice axis (brush k h L I) := by
    refine ⟨y.symm _ (fun _ a => a),?_⟩
    have d := inp.inputFacts.slice {J | J ⊂ L} (wire k) v g.setup.gauge
    dsimp [wire,virtualAxis] at d
    rw [Matrix.mulVec_smul] at d
    exact (smul_eq_zero.mp d).resolve_left (inv_ne_zero g.long)
  have a := (y.fieldFacts k).change_top ne z low
  rw [solved,zero_sub,top,sub_zero,show brush k h L ∅ = plane from Tree.build_empty ..,
    inv_plane] at a
  rw [virtual, ← (SW.lin_virtual ..).map_neg, a]
  exact g.inverse slice

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def rest (a : σ) := Finset.univ.erase a

theorem a_not (a : σ) : a ∉ rest a := Finset.notMem_erase _ _

theorem rest_card (a : σ) : (rest a).card + 1 = Fintype.card σ := by
  rw [rest, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]

omit [DecidableEq σ] in
/-- The virtual channel sizes. -/
def Inner (I : Finset σ) := 2 ≤ I.card ∧ I.card + 2 ≤ Fintype.card σ

theorem inner {I : Finset σ} {a : σ} (h : I ⊂ rest a) (g : 2 ≤ I.card) : Inner I :=
  ⟨g, by rw [← rest_card a]; exact Nat.add_le_add_right (Finset.card_lt_card h) 1⟩

variable [Zoom]

omit [Fintype σ] in
private theorem multi_prod {f : (σ → SW.Mat KC) → KC} {L : Finset σ}
    (h : Tree.Multi KC L f) (y : σ → SW.Mat KC) (g : σ → KC) (I : Finset σ) (e : I ⊆ L) :
    f (fun j => if j ∈ I then g j • y j else y j) = f y * ∏ j ∈ I, g j := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I n ih =>
    rw [Finset.prod_insert n,mul_left_comm, ← ih ((Finset.subset_insert ..).trans e)]
    let u j := if j ∈ I then g j • y j else y j
    change _ = g a • f u
    rw [← add_zero (g a • _), ← zero_smul KC (f u)]
    refine h.lin (e (Finset.mem_insert_self a I)) (by simp [u,n]) ?_
    intro j _ ja
    simp [u,ja]

variable [Tree.Theory]

theorem tip_value {k : σ → SW.Vec KC} {y h : σ → SW.Mat KC} (f : σ → KC)
    (sh : Tree.Shell plane k h Finset.univ) (n : 3 ≤ Fintype.card σ)
    {a} (same : h a = y a) (other : ∀ j, j ≠ a → h j = f j • y j) :
    EE.pair (y a) (Tree.current k (brush k h (rest a)) (rest a)) =
      Tree.amp plane k y Finset.univ * ∏ j ∈ rest a, f j := by
  rw [← same]
  refine ((sh.shellFacts n).tip (Finset.mem_univ a) (wire k)).trans ?_
  have e : h = fun j => if j ∈ rest a then f j • y j else y j := by
    funext j
    by_cases c : j = a
    · simp [c, same,a_not]
    · simp [rest,c,other j c]
  rw [e]
  exact multi_prod (Tree.treeFacts ..).multi_amp y f _ (Finset.subset_univ _)

omit [Tree.Theory] [DecidableEq σ] in
theorem brush_top (k : σ → SW.Vec KC) (h) (L : Finset σ) (n : 2 ≤ L.card) :
    brush k h L L = 0 := by
  rw [brush,Tree.build_eq, ite_eq_right (Finset.card_pos.mp (by omega)).ne_empty, ite_eq_right (by omega),
    ite_eq_right (by exact lt_irrefl L)]

end

/-! ### Wedge setup -/

variable [FrameTheory] {F : Family} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

namespace Route
variable (l : Route F N)

def input (a : Fin 2) (f : F.Gas) : F.Breeze :=
  fun z i x => (l.rail z i).input a (f z i x)

end Route

structure Spine (F : Family) (σ : Type) (N : ℕ) where
  leg : σ → Route F N

namespace Spine

variable (s : Spine F σ N)

def p : F.Notes σ := fun z i j => (s.leg j).p z i

def k : F.Tune σ := fun z i j => (s.leg j).pitch false z i

def pol (w : σ → Fin 2) (z : Zoom) (i) (j : σ) :=
  ((s.leg j).rail z i).H (w j)

def payout (w : σ → Fin 2) (a : σ) (f : σ → F.Gas) : F.Gas :=
  fun z i x => Tree.amp plane (s.k z i) (s.pol w z i) Finset.univ *
    ∏ j ∈ rest a, f j z i x

def seed (w : σ → Fin 2) (a : σ) (f : σ → F.Gas) (z : Zoom) (i) (x) (j : σ) :=
  ((s.leg j).rail z i).input (w j) (if j = a then 1 else f j z i x)

def forest (w : σ → Fin 2) (a : σ) (f : σ → F.Gas) : F.Chart σ :=
  fun J z i x => brush (s.k z i) (s.seed w a f z i x) (rest a) J

def pnl (y : F.Chart σ) (I : Finset σ) : F.Breeze :=
  F.sumSource N (F.total s.p I) (y I) (F.source N s.p y I)

def due (y : F.Chart σ) (a : σ) (b : Fin 2) : F.Gas :=
  fun z i x => F.t N z i x ^ 2 *
    (F.scene i).test (s.p z i a) ((F.scene i).pnl (s.p z i) (fun J => y J z i) (rest a)) x b

def stress (y : F.Chart σ) : F.Breeze :=
  fun z i x => F.t N z i x ^ 3 •
    (F.scene i).src (s.p z i) (fun J => y J z i) Finset.univ x

variable {s} {w : σ → Fin 2} {a : σ} {f : σ → F.Gas}

omit [Fintype σ] in
theorem seed_same (z : Zoom) (i) (x) :
    s.seed w a f z i x a = s.pol w z i a := by simp [seed,pol,Rail.input]

theorem sing {j} (ne : j ≠ a) :
    s.forest w a f {j} = (s.leg j).input (w j) (f j) := by
  funext z i x
  rw [forest,brush,Tree.build_singleton,seed,ite_eq_right ne]
  rfl

theorem head : s.forest w a f ∅ = F.flat := by
  funext z i x
  exact Tree.build_empty ..

omit [DecidableEq σ] in
theorem scale (y : F.Chart σ) (I) (z : Zoom) (i) (x) :
    s.pnl y I z i x =
      F.t N z i x ^ 2 • (F.scene i).pnl (s.p z i) (fun J => y J z i) I x := (smul_add ..).symm

omit [Fintype σ] in
theorem inputs [SW.Theory] (z : Zoom) (i) (x) (I : Finset σ) :
    Tree.Inputs plane (s.k z i) (s.seed w a f z i x) I :=
  ⟨plane_metric, fun j _ => (((s.leg j).rail z i).tt_input _ _ false).slice.1,
    fun j _ => ((s.leg j).rail z i).symbol _ _ false⟩

end Spine

namespace Rack

structure Separation (R : Rack F σ) (k : F.Pitch) : Prop where
  gap (z : Zoom) (i) : Gap (k z i)
  long : R.Shade fun z i _ => (k z i 0)⁻¹
  square : R.Shade fun z i _ => (SW.sq plane (k z i))⁻¹

structure BoundSpine (R : Rack F σ) (s : Spine F σ N) : Prop where
  n : 3 ≤ Fintype.card σ
  mounted (j) : R.Mounted (s.leg j)
  conserved : F.moment s.k Finset.univ = 0
  sep (I) : Inner I → R.Separation (F.moment s.k I)

variable {R : Rack F σ} {s : Spine F σ N}

namespace BoundSpine

variable (h : R.BoundSpine s)
include h

theorem size (a : σ) : 2 ≤ (rest a).card := by have := rest_card a; have := h.n; omega

omit [DecidableEq σ] in
theorem band : R.Band N s.p s.k := by
  obtain ⟨a⟩ : Nonempty σ := Fintype.card_pos_iff.mp (by have := h.n; omega)
  exact ⟨(h.mounted a).toCanvas, (s.leg a).pos, fun j => (h.mounted j).heard⟩

theorem heard (a : σ) : R.HeardLeg (s.leg a) true (F.total s.p (rest a)) := by
  have e : (s.leg a).pitch true = F.moment s.k (rest a) := by
    funext z i
    rw [Route.pitch, Rail.pitch_neg, eq_comm, ← add_eq_zero_iff_eq_neg]
    change ∑ j ∈ _, s.k z i j + s.k z i a = 0
    rw [rest,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact congrFun (congrFun h.conserved z) i
  unfold HeardLeg; rw [e]; exact h.band.total _

section
omit [DecidableEq σ]

theorem virtual {I : Finset σ} (e : Inner I) :
    R.Virtual N (F.total s.p I) (F.moment s.k I) :=
  ⟨h.band.pos,h.band.cv,h.band.total I,(h.sep I e).gap,(h.sep I e).long,(h.sep I e).square⟩

theorem hard {I : Finset σ} (e : Inner I) (z : Zoom) (i) :
    Tree.sq plane (Tree.mom (s.k z i) I) ≠ 0 := by
  rw [Tree.sq,Tree.dot,inv_plane]
  exact ((h.sep _ e).gap z i).square

end

variable [SW.Theory] [Tree.Theory]
variable (w : σ → Fin 2) (a : σ) (f : σ → F.Gas)

theorem tip (z : Zoom) (i) (x) :
    (s.leg a).probeFlat (F.current s.k (s.forest w a f) (rest a)) z i x (w a)
      = s.payout w a f z i x := by
  dsimp only [Route.probeFlat,current,Spine.forest,Spine.payout]
  exact tip_value (y:=s.pol w z i) (k:=s.k z i) (a:=a) (fun j => f j z i x)
    (h:=s.seed w a f z i x)
    ⟨Spine.inputs z i x _,congrFun (congrFun h.conserved z) i,
      fun _ _ c n => h.hard ⟨n,c.2⟩ z i⟩
    h.n (Spine.seed_same ..) (fun j ne => by rw [Spine.seed,ite_eq_right ne]; rfl)

theorem shift {I : Finset σ} (e : I ⊂ rest a) (n : 2 ≤ I.card) (q : F.Chart σ)
    (top : q I = 0) (low : ∀ J, J ⊂ I → s.forest w a f J = q J) :
    -F.off (F.moment s.k I) (F.current s.k q I) = s.forest w a f I := by
  funext z i x
  dsimp only [Pi.neg_apply,off,moment,current,Spine.forest]
  refine brush_step (Spine.inputs z i x I) e
    (fun _ _ c v => h.hard (inner c v) z i)
    ((h.sep I (inner e n)).gap z i) n ?_ ?_
  · rw [top]; rfl
  · exact fun J d => congrFun (congrFun (congrFun (low J d) z) i) x

end BoundSpine

structure Wedge (R : Rack F σ) (s : Spine F σ N) (w : σ → Fin 2) (f : σ → F.Gas)
    (a : σ) (y : F.Chart σ) : Prop extends BoundSpine R s where
  receipt (z : Zoom) (i) : (F.scene i).Open (F.w i) (s.p z i) a (fun J => y J z i)
  leads (j) : j ≠ a → R.DiffM (.mask {j} 0) (y {j}) ((s.leg j).input (w j) (f j))

namespace Wedge
variable {w : σ → Fin 2} {a : σ} {f : σ → F.Gas} {y : F.Chart σ}
    (h : R.Wedge s w f a y)
include h

theorem forced {I} (e : I ⊂ rest a) (n : 2 ≤ I.card) :
    F.Forced N (F.total s.p I) (y I) (F.source N s.p y I) := by
  refine ⟨Ev.all fun z i =>
    (h.receipt z i).control I (fun m => a_not a (e.1 m)) n, Area.of_all fun z i x hx => ?_⟩
  change SW.test axis axis (s.pnl y I z i x) = 0
  rw [Spine.scale,(SW.lin_test ..).map_smul,(h.receipt z i).virtual I e n x hx,smul_zero]

theorem missing :
    (s.leg a).Missing (F.total s.p (rest a)) (y (rest a)) (F.source N s.p y (rest a)) := by
  refine ⟨Ev.all fun z i =>
    (h.receipt z i).control _ (a_not a) (h.toBoundSpine.size a),
    Area.of_all fun z i => (h.receipt z i).lab,
    Area.of_all fun z i x hx => ?_⟩
  change _ • SW.complement _ _ _ (s.pnl y _ z i x) = 0
  rw [Spine.scale,(SW.lin_complement ..).map_smul]
  have e := (h.receipt z i).missing x hx
  exact smul_eq_zero_of_right _ (smul_eq_zero_of_right _ e)

variable [ArcTheory] [ElemTheory] [Tree.Theory] [SW.Theory]

theorem fields (I) (e : I ⊂ rest a) (ne : I.Nonempty) :
    R.DiffM (.mask I 0) (y I) (s.forest w a f I) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases c : I.card = 1
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp c
      have n := (Finset.mem_erase.mp (e.1 (Finset.mem_singleton_self j))).1
      rw [Spine.sing n,Finset.coe_singleton]
      exact h.leads j n
    have n : 2 ≤ I.card := by have := Finset.card_pos.mpr ne; omega
    let q : F.Chart σ := fun J => if J = I then 0 else s.forest w a f J
    have top : q I = 0 := ite_eq_left rfl
    have low J (d : J ⊂ I) : s.forest w a f J = q J := (ite_eq_right (ne_of_lt d)).symm
    rw [← h.toBoundSpine.shift w a f e n q top low]
    apply (h.toBoundSpine.virtual (inner e n)).field (h.forced e n)
    refine h.toBoundSpine.band.source ?_ top ?_
    · rw [← low _ (Finset.empty_ssubset.mpr ne),Spine.head]
    · intro J d m
      rw [← low J d]
      exact ih J d (lt_trans d e) m

theorem source :
    R.DiffM (.mask (rest a) 0) (F.source N s.p y (rest a))
      (F.current s.k (s.forest w a f) (rest a)) := by
  refine h.toBoundSpine.band.source Spine.head ?_ h.fields
  funext z i x
  exact brush_top _ _ _ (h.toBoundSpine.size a)

theorem good (I) (e : I ⊆ rest a) (ne : I.Nonempty) :
    R.GoodM (.mask I 0) (y I) := by
  rcases lt_or_eq_of_le e with d | rfl
  · exact (h.fields _ d ne).left
  · exact (h.missing.field (h.mounted _) (h.toBoundSpine.heard a) h.source).left

theorem due :
    R.Diff (.mask (rest a) 0) (s.due y a (w a)) (s.payout w a f) := by
  refine (h.missing.output (h.mounted _) (h.toBoundSpine.heard a) h.source (w a)).congr
    (Area.of_all fun z i x _ => ?_) (Area.of_all fun z i x _ => h.toBoundSpine.tip w a f z i x)
  change EE.pair _ (s.pnl y (rest a) z i x) = _
  rw [Spine.scale,EE.pair_smul]
  rfl

omit h in
theorem stress [Nonempty σ] (h : ∀ a, R.Wedge s w f a y) :
    R.DiffM (.mask Set.univ 0) (s.stress y) 0 := by
  obtain ⟨a⟩ := ‹Nonempty σ›
  have b := (h a).toBoundSpine.band
  have d : R.GoodM (.mask Set.univ 0) (F.source N s.p y Finset.univ) := by
    rw [← Finset.coe_univ]
    refine b.source_good Finset.univ_nonempty fun J e m => ?_
    obtain ⟨j,_,n⟩ := (Finset.ssubset_iff_of_subset e.1).mp e
    exact (h j).good J (Finset.subset_erase.mpr ⟨e.1,n⟩) m
  intro j l
  refine ((t b.pos).act (d.same j l)).congr (Area.of_all fun z i x _ => ?_)
    (Area.of_all fun _ _ _ _ => zero_mul _)
  change F.t N z i x * (F.t N z i x ^ 2 * _) = F.t N z i x ^ 3 * _
  rw [← mul_assoc, ← pow_succ']

end Wedge
end Rack

/-! ## Two-wave (prescribed debt) stress -/

namespace Rail

omit [FrameTheory]
variable [Zoom] (l : Rail)

def twin (a b : Fin 2) (f g : KC) (I : Finset Bool) : SW.Mat KC :=
  if I = ∅ then plane
  else if I = {false} then l.input a f
  else if I = {true} then l.input b g
  else 0

theorem twin_l (a b f g) : l.twin a b f g {false} = l.input a f := by simp [twin]

theorem twin_r (a b f g) : l.twin a b f g {true} = l.input b g := by simp [twin]

def force (a b : Fin 2) (f g : KC) : SW.Mat KC :=
  if a = b then (-2 * l.W ^ 2 * f * g) • Matrix.vecMulVec l.Kvec l.Kvec else 0

variable [SW.Theory]

theorem pairing (a b f g) :
    EE.pair (EE.raise plane (l.input a f)) (l.input b g) =
      if a = b then 2 * f * g else 0 := by
  rw [← l.write_single b, input, EE.raise_smul, EE.smul_pair, l.read_write_pair,
    Pi.single_apply]
  split <;> ring

theorem current_twin [Tree.Theory] (a b f g) :
    Tree.current l.pitch (l.twin a b f g) Finset.univ = l.force a b f g := by
  have e : l.twin a b f g ∅ = plane := ite_eq_left rfl
  have ok : Tree.FieldOK (l.twin a b f g) Finset.univ := by
    refine ⟨by rw [e]; exact plane_metric, fun I _ => ?_⟩
    rw [twin]
    split_ifs
    · exact plane_symm
    · exact (l.polar _ _ false).symm
    · exact (l.polar _ _ false).symm
    · exact Matrix.isSymm_zero
  rw [(ok.fieldFacts l.pitch).opposite (by decide) (by decide) l.pitch_neg]
  · rw [e,twin_l,twin_r,inv_plane,l.pairing,pitch,Matrix.mulVec_smul,l.plane_p,force]
    simp only [weighted,sign,Bool.cond_false,one_mul]
    split
    · refine Matrix.ext fun j k => ?_
      simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
      ring
    · rw [neg_zero,zero_smul]
  · rw [e,twin_l]; exact l.polar ..
  · rw [e,twin_r]; exact l.polar ..

end Rail

namespace Family

def single (F : Family) (a : Fin 2) (f : F.Gas) : F.Spin :=
  fun z i x => Pi.single a (f z i x)

end Family

namespace Route
variable (l : Route F N)

theorem write_single (a f) : l.writeFlat (F.single a f) = l.input a f := by
  funext z i x
  exact Rail.write_single ..

def force (a b : Fin 2) (f g : F.Gas) : F.Breeze :=
  fun z i x => (l.rail z i).force a b (f z i x) (g z i x)

def twin (a b : Fin 2) (f g : F.Gas) : F.Chart Bool :=
  fun J z i x => (l.rail z i).twin a b (f z i x) (g z i x) J

def both : F.Notes Bool := fun z i u => if u then l.opp z i else l.p z i

def antipodes : F.Tune Bool := fun z i => (l.rail z i).pitch

def either (y v : F.Breeze) : F.Chart Bool :=
  fun J z i => if false ∈ J then y z i else v z i

/-- The quadratic normalized stress. -/
def quad (y v : F.Breeze) : F.Breeze :=
  fun z i x => F.t N z i x ^ 2 •
    (F.scene i).quad (l.p z i) (l.opp z i) (y z i) (v z i) x

end Route

namespace Rack

theorem Good.single {T : Type} {R : Rack F T} {s : Grade F T} {f}
    (h : R.Good s f) (a) : R.GoodV s (F.single a f) := by
  intro j
  simp only [Family.single, Pi.single_apply]
  split
  · exact h
  · exact Good.zero

theorem quad [ArcTheory] [ElemTheory] [SW.Theory] [Tree.Theory]
    {R : Rack F Bool} {l : Route F N} (m : R.Mounted l) (o : R.Slow F.offset)
    {y v a b f g}
    (hf : R.DiffM (.mask {false} 0) y (l.input a f))
    (hg : R.DiffM (.mask {true} 0) v (l.input b g)) :
    R.DiffM (.mask Set.univ 0) (l.quad y v) (l.force a b f g) := by
  have e : F.current l.antipodes (l.twin a b f g) Finset.univ = l.force a b f g := by
    funext z i x
    exact Rail.current_twin ..
  have band : R.Band N l.both l.antipodes :=
    ⟨m.toCanvas,l.pos, by rintro (_|_); exact m.heard; exact (m.backward o).heard⟩
  rw [← e, ← Finset.coe_univ]
  refine band.source (y:=Route.either y v) ?_ ?_ ?_
  · rfl
  · rfl
  · intro J d h
    have n := Finset.card_lt_card d
    simp only [Finset.card_univ,Fintype.card_bool] at n
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show J.card = 1 by
      have := Finset.card_pos.mpr h; omega)
    rw [Finset.coe_singleton]
    cases j
    · exact hf
    · exact hg

end Rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
