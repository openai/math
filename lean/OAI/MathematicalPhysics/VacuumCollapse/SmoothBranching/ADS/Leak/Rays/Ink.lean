module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Homogeneous symbol toolkit for ray estimates

We construct global symbols out of pairs, one smooth completion on
each side of the wall. They match at the wall, and agree exactly
across the two completions in a low-temporal-frequency cone.

Here is basic infrastructure used in these constructions.

* `Spot` refers to the variables at which we evaluate such a symbol:
  a side, a base point and a covector.
* `Law` packages the structural properties at nonzero covectors.
  `Ink` adds jet estimates for unit covectors.
* We need arithmetic and matrix operations, through a modified
  Cholesky procedure (`Ink.factor`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra RM Action Years Matrix WGeo.Ray
open Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

structure Spot where
  side : Bool
  p : ESU
  ζ : V 4

abbrev Panel (E : Type) := Spot → E

namespace Spot

def valid (x : Spot) : Prop := x.ζ ≠ 0

def unit (x : Spot) : Prop := rad x.ζ = 1

def lives (x : Spot) : Prop := onSide x.side x.p

def dil (x : Spot) (r : ℝ) : Spot := { x with ζ := r • x.ζ }

def shift [Period] (x : Spot) : Spot := { x with p := ESU.shift Period.len x.p }

def seam (x : Spot) : Prop := ESU.z x.p = 0 ∨ |x.ζ 0| ≤ ‖x.ζ‖/100

def along (x : Spot) (s : Bool) : Spot := { x with side := s }

/-- Alternatives in the structural properties. -/
inductive Link [Period] (x : Spot) : Spot → ℝ → Prop
| dil (r : ℝ) (h : 0 < r) : Link x (x.dil r) r
| shift : Link x x.shift 1
| seam (s : Bool) (h : x.seam) : Link x (x.along s) 1

theorem unit.valid {x : Spot} (h : x.unit) : x.valid := by
  unfold Spot.valid
  exact rad_eq_zero.not.mp (h ▸ one_ne_zero)

theorem Link.valid [Period] {x y : Spot} {r : ℝ} (h : Link x y r) (hx : x.valid) : y.valid := by
  cases h with
  | dil r hr => exact smul_ne_zero hr.ne' hx
  | _ => exact hx

theorem Link.pos [Period] {x y : Spot} {r : ℝ} (h : Link x y r) : 0 < r := by
  cases h <;> first | assumption | exact zero_lt_one

end Spot

abbrev Deck := (ℝ × V 4) × V 4

def place (x : Spot) : Deck := ((x.p.1, x.p.2.1), x.ζ)

def readSpot (s : Bool) (z : Deck) : Spot := ⟨s, (z.1.1, unit z.1.2), z.2⟩

@[simp] theorem readSpot_place (x : Spot) : readSpot x.side (place x) = x := by
  simp [place, readSpot]

variable {E F G : Type}

def look (s : Bool) (f : Panel E) : Deck → E := fun z => f (readSpot s z)

@[simp] theorem look_place (x : Spot) (f : Panel E) : look x.side f (place x) = f x := by
  simp [look]

section Law

variable [Period] [AddCommMonoid E] [Module ℝ E]

def Law (m : ℤ) (f : Panel E) : Prop :=
  ∀ ⦃x y : Spot⦄ ⦃r : ℝ⦄, x.valid → x.Link y r → f y = (r ^ m) • f x

namespace Law

variable {m : ℤ} {f : Panel E}

theorem dil (hf : Law m f) {x : Spot} (hx : x.valid) {r : ℝ} (hr : 0 < r) :
    f (x.dil r) = (r ^ m) • f x :=
  hf hx (.dil _ hr)

theorem shift (hf : Law m f) {x : Spot} (hx : x.valid) :
    f x.shift = f x := by simpa using hf hx .shift

theorem seam (hf : Law m f) {x : Spot} (hx : x.valid) (hs : x.seam) (s : Bool) :
    f (x.along s) = f x := by simpa using hf hx (.seam s hs)

end Law
end Law

/-! ## The symbol class -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Ink [HPeriod] (b : Budget) (A : Hy ℝ) (m : ℤ) (f : Hy (Panel E)) : Prop where
  law : Ev (Law m f)
  jet (x : Hy Spot) (hx : Ev x.unit) :
    AllJetAt b A (look x.side f) (place x)

namespace Ink

variable [HPeriod] {b : Budget} {A B : Hy ℝ} {m n : ℤ} {f g : Hy (Panel E)}

theorem val (h : Ink b A m f) (x : Hy Spot) (hx : Ev x.unit) : ‖f x‖ ≲[b] A := by
  simpa only [look_place] using (h.jet x hx).val

theorem mono (h : Ink b A m f) (hb : A ≲[b] B) : Ink b B m f :=
  ⟨h.law, fun x hx => (h.jet x hx).mono hb⟩

theorem larger (h : Ink b A m f) {c : Budget} (hb : b ≤ c) : Ink c A m f :=
  ⟨h.law, fun x hx => (h.jet x hx).mono_budget hb⟩

theorem congr (h : Ink b A m f) (he : Ev (∀ x : Spot, x.valid → f x = g x)) :
    Ink b A m g where
  law := by
    filter_upwards [h.law, he] with _ h he
    intro x y r hx hxy
    rw [← he _ hx, ← he _ (hxy.valid hx), h hx hxy]
  jet x hx := (h.jet x hx).congr (by
    filter_upwards [hx, he] with _ hx he
    have hc : ContinuousAt Prod.snd (place x) := continuous_snd.continuousAt
    filter_upwards [hc.eventually_ne hx.valid] with y hy
    exact (he (readSpot x.side y) hy).symm)

theorem zero : Ink b A m (fun _ => (0 : E)) :=
  ⟨.of_forall <| by intro x y r _ _; simp, fun _ _ => .zero⟩

theorem const {v : Hy E} (hv : ‖v‖ ≲[b] A) : Ink b A 0 (fun _ => v) :=
  ⟨.of_forall <| by intro x y r _ _; simp, fun _ _ => .const hv⟩

theorem fixed (v : E) : Ink b 1 0 (fun _ => v) := .const (.const _)

theorem scalar {v : Hy ℝ} (hv : v ≲[b] A) : Ink b A 0 (fun _ => v) :=
  .const (by ugrow [hv])

theorem add (hf : Ink b A m f) (hg : Ink b A m g) :
    Ink b A m (fun x => f x + g x) where
  law := by
    filter_upwards [hf.law, hg.law] with _ hf hg
    intro x y r hx hxy
    simp only [hf hx hxy, hg hx hxy, smul_add]
  jet x hx := (hf.jet x hx).add (hg.jet x hx)

theorem neg (hf : Ink b A m f) : Ink b A m (fun x => -f x) where
  law := by
    filter_upwards [hf.law] with _ hf
    intro x y r hx hxy
    simp only [hf hx hxy, smul_neg]
  jet x hx := (hf.jet x hx).neg

theorem sub (hf : Ink b A m f) (hg : Ink b A m g) :
    Ink b A m (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem map (hf : Ink b A m f) (L : E →L[ℝ] F) :
    Ink b A m (fun x => L (f x)) where
  law := by
    filter_upwards [hf.law] with _ hf
    intro x y r hx hxy
    simp only [hf hx hxy, map_smul]
  jet x hx := (hf.jet x hx).map L

theorem bilinear {g : Hy (Panel F)} (hf : Ink b A m f) (hg : Ink b B n g)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Ink b (A * B) (m+n) (fun x => L (f x) (g x)) where
  law := by
    filter_upwards [hf.law, hg.law] with _ hf hg
    intro x y r hx hxy
    simp only
    rw [hf hx hxy, hg hx hxy, map_smul L, _root_.smul_apply, map_smul,
      smul_smul, zpow_add₀ hxy.pos.ne']
  jet x hx := (hf.jet x hx).bilinear L (hg.jet x hx)

theorem bilinear_one {g : Hy (Panel F)} (hf : Ink b A m f) (hg : Ink b 1 n g)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Ink b A (m+n) (fun x => L (f x) (g x)) :=
  (hf.bilinear hg L).mono (by ugrow [])

theorem smul {f : Hy (Panel ℝ)} (hf : Ink b A m f) (hg : Ink b 1 n g) :
    Ink b A (m+n) (fun x => f x • g x) :=
  hf.bilinear_one hg (.lsmul ℝ ℝ)

theorem mul {f g : Hy (Panel ℝ)} (hf : Ink b A m f) (hg : Ink b 1 n g) :
    Ink b A (m+n) (fun x => f x * g x) :=
  hf.smul hg

theorem sum {ι : Type} {s : Finset ι} {f : Hy (ι → Panel E)}
    (hf : ∀ i ∈ s, Ink b A m (f i)) :
    Ink b A m (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem apply {f : Hy (Panel (ι → E))} (hf : Ink b A m f) (i : ι) :
    Ink b A m (fun x => f x i) :=
  hf.map (.proj i)

theorem pi {f : Hy (Panel (ι → E))} (hf : ∀ i, Ink b A m (fun x => f x i)) :
    Ink b A m f where
  law := by
    have : Ev (∀ i, Law m (fun x => f x i)) :=
      Filter.eventually_all.mpr (fun i => (hf i).law)
    filter_upwards [this] with _ h
    intro x y r hx hxy
    exact funext fun i => h i hx hxy
  jet x hx := AllJetAt.pi fun i => (hf i).jet x hx

theorem entry {f : Hy (Panel (Matrix ι κ ℝ))} (hf : Ink b A m f) (i : ι) (j : κ) :
    Ink b A m (fun x => f x i j) :=
  (Ink.apply (f := f) hf i).apply j

theorem matrix {f : Hy (Panel (Matrix ι κ ℝ))}
    (hf : ∀ i j, Ink b A m (fun x => f x i j)) :
    Ink b A m f :=
  pi (f := f) fun i => pi (hf i)

theorem transpose {f : Hy (Panel (Matrix ι κ ℝ))} (hf : Ink b A m f) :
    Ink b A m (fun x => (f x)ᵀ) :=
  matrix fun i j => hf.entry j i

theorem outer {f : Hy (Panel (ι → ℝ))} {g : Hy (Panel (κ → ℝ))}
    (hf : Ink b A m f) (hg : Ink b 1 n g) :
    Ink b A (m+n) (fun x => vecMulVec (f x) (g x)) :=
  matrix fun i j => (hf.apply i).mul (hg.apply j)

theorem dot {f g : Hy (Panel (ι → ℝ))} (hf : Ink b A m f) (hg : Ink b 1 n g) :
    Ink b A (m+n) (fun x => f x ⬝ᵥ g x) :=
  sum fun i _ => (hf.apply i).mul (hg.apply i)

theorem mulVec {f : Hy (Panel (Matrix ι κ ℝ))} {g : Hy (Panel (κ → ℝ))}
    (hf : Ink b A m f) (hg : Ink b 1 n g) :
    Ink b A (m+n) (fun x => (f x) *ᵥ g x) :=
  pi fun i => sum fun j _ => (hf.entry i j).mul (hg.apply j)

theorem mm {f : Hy (Panel (Matrix ι κ ℝ))} {g : Hy (Panel (Matrix κ μ ℝ))}
    (hf : Ink b A m f) (hg : Ink b 1 n g) :
    Ink b A (m+n) (fun x => f x * g x) :=
  matrix fun i j => sum fun k _ => (hf.entry i k).mul (hg.entry k j)

/-! ## Inverse and square root -/

theorem inv {f : Hy (Panel ℝ)} (hf : Ink b 1 m f)
    (hn : ∀ x : Hy Spot, Ev x.unit → 1 ≲[b] f x) :
    Ink b 1 (-m) (fun x => (f x)⁻¹) where
  law := by
    filter_upwards [hf.law] with _ h
    intro x y r hx hxy
    simp only [h hx hxy, smul_eq_mul, mul_inv, zpow_neg]
  jet x hx := by
    have hk : 1 ≲[b] ‖look x.side f (place x)‖ := by
      simp only [look_place]
      ugrow [hn x hx]
    exact ((hf.jet x hx).jAt.inv (hk.nz (.of_forall one_ne_zero)) hk).jet.mono (by ugrow [])

end Ink

theorem jet_sqrt {b : Budget} {f : Hy (E → ℝ)} {x : Hy E}
    (hf : AllJetAt b 1 f x) (h : 1 ≲[b] f x) (hp : Ev (0 < f x)) :
    AllJetAt b 1 (fun y => Real.sqrt (f y)) x := by
  have hq : AllJetAt b 1 (fun y => f y / f x) x := by jgrow [hf,h]
  have hd : AllJetAt b 1 Real.sqrt (f x / f x) :=
    .of_compact (isCompact_singleton (x := (1:ℝ)))
      (by rintro _ rfl; fun_prop (disch := norm_num))
      (hp.mono fun h => div_self h.ne')
  have hc : AllJetAt b 1 (fun _ => Real.sqrt (f x)) x :=
    .const (by ugrow [hf.val])
  refine (((hq.comp_left hd).mul hc).mono (by ugrow [])).congr ?_
  filter_upwards [hp] with _ h
  exact Eventually.of_forall fun y => by
    simp only
    rw [← Real.sqrt_mul' _ h.le, div_mul_cancel₀ _ h.ne']

namespace Ink

variable [HPeriod] {b : Budget}

theorem sqrt {m : ℤ} {f : Hy (Panel ℝ)} (hf : Ink b 1 (m+m) f)
    (hn : ∀ x : Hy Spot, Ev x.unit → 1 ≲[b] f x ∧ Ev (0 < f x)) :
    Ink b 1 m (fun x => Real.sqrt (f x)) where
  law := by
    filter_upwards [hf.law] with _ h
    intro x y r hx hxy
    simp only [h hx hxy, smul_eq_mul, zpow_add₀ hxy.pos.ne']
    have hp : 0 < r ^ m := zpow_pos hxy.pos m
    rw [← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
  jet x hx :=
    jet_sqrt (f := look x.side f) (hf.jet x hx)
      (by simpa only [look_place] using (hn x hx).1)
      (by simpa only [look_place] using (hn x hx).2)

theorem transition {f : Hy (Panel ℝ)} (hf : Ink b 1 0 f) :
    Ink b 1 0 (fun x => Real.smoothTransition (f x)) where
  law := by
    filter_upwards [hf.law] with _ h
    intro x y r hx hxy
    simpa using congrArg Real.smoothTransition (h hx hxy)
  jet x hx := by
    refine (hf.jet x hx).comp_left (g := Real.smoothTransition) ?_
    simp only [look_place]
    rcases ev_or.mp (.of_forall (lt_or_ge (f x) 0)) with h|h
    · refine AllJetAt.zero.congr ?_
      filter_upwards [h] with _ h
      filter_upwards [gt_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rcases ev_or.mp (.of_forall (lt_or_ge 1 (f x))) with h'|h'
    · refine (AllJetAt.const (c := 1) (.const _)).congr ?_
      filter_upwards [h'] with _ h'
      filter_upwards [lt_mem_nhds h'] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    exact .of_compact isCompact_Icc
      (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) (h.and h')

end Ink

/-- Regularized pivot. -/
def clip (δ a : ℝ) : ℝ :=
  let θ := Real.smoothTransition (2 * δ⁻¹ * a - 1)
  θ * a + (1 - θ) * δ

theorem clip_eq {δ a : ℝ} (h : 0 < δ) (ha : δ ≤ a) : clip δ a = a := by
  have hl := mul_le_mul_of_nonneg_left ha (inv_pos.mpr h).le
  rw [inv_mul_cancel₀ h.ne'] at hl
  have hs : 1 ≤ 2 * δ⁻¹ * a - 1 := by
    rw [mul_assoc]
    linarith only [hl]
  simp [clip, Real.smoothTransition.one_of_one_le hs]

theorem clip_lo {δ : ℝ} (h : 0 < δ) (a : ℝ) : δ / 2 ≤ clip δ a := by
  rcases le_total a (δ/2) with h' | h'
  · have hl := mul_le_mul_of_nonneg_left h' (inv_pos.mpr h).le
    rw [← mul_div_assoc, inv_mul_cancel₀ h.ne'] at hl
    have hs : 2 * δ⁻¹ * a - 1 ≤ 0 := by
      rw [mul_assoc]
      linarith only [hl]
    simpa [clip, Real.smoothTransition.zero_of_nonpos hs] using half_le_self h.le
  · let θ := Real.smoothTransition (2 * δ⁻¹ * a - 1)
    calc
      _ = θ * (δ / 2) + (1 - θ) * (δ / 2) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left h' (Real.smoothTransition.nonneg _))
        (mul_le_mul_of_nonneg_left (half_le_self h.le)
          (sub_nonneg.mpr (Real.smoothTransition.le_one _)))

namespace Ink

variable [HPeriod] {b : Budget}

theorem pivot {f : Hy (Panel ℝ)} (hf : Ink b 1 0 f) {δ : Hy ℝ}
    (hd : δ ≐[b] 1) (hp : Ev (0 < δ)) :
    Ink b 1 0 (fun x => (Real.sqrt (clip δ (f x)))⁻¹) := by
  have ht : Ink b 1 0 (fun x => Real.smoothTransition (2 * δ⁻¹ * f x - 1)) :=
    ((Ink.mul (.scalar (by ugrow [hd])) hf).sub (.fixed 1)).transition
  have hc : Ink b 1 0 (fun x => clip δ (f x)) :=
    (ht.mul hf).add (((fixed 1).sub ht).mul (.scalar hd.1))
  have hh (x : Hy Spot) : 1 ≲[b] clip δ (f x) ∧ Ev (0 < clip δ (f x)) := by
    have hl : Ev (δ / 2 ≤ clip δ (f x)) := hp.mono fun h => clip_lo h _
    refine ⟨by ugrow [hd,hp,hl], ?_⟩
    filter_upwards [hl,hp] with _ hl hp
    exact (half_pos hp).trans_le hl
  exact (hc.sqrt (m := 0) (fun x _ => hh x)).inv fun x _ => by ugrow [(hh x).1,(hh x).2]

end Ink

/-! ## A regularized Gram procedure

We apply Gram-Schmidt in the form given by a matrix symbol. For a matrix
above a prescribed positivity margin the output gives a true orthonormal
basis. Otherwise, there is graceful degradation: we don't get the basis
property, but retain smooth symbol estimates because of the clip on each
pivot. There are no choices based on how fast a matrix degenerates.
-/

variable {ι : Type} [Fintype ι]

structure Lower (δ : ℝ) (M : Matrix ι ι ℝ) : Prop where
  symm : Mᵀ = M
  bound (v : ι → ℝ) : δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v

theorem transpose_form (M : Matrix ι ι ℝ) (v w : ι → ℝ) :
    v ⬝ᵥ Mᵀ *ᵥ w = w ⬝ᵥ M *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

namespace Gram

variable [DecidableEq ι]

private abbrev BasisRows (ι : Type) := ι → ι → ℝ

private structure Ortho (s : Finset ι) (M : Matrix ι ι ℝ) (v : BasisRows ι) : Prop where
  supp (i : ι) : i ∈ s → ∀ j ∉ s, v i j = 0
  gram (i j : ι) : i ∈ s → j ∈ s → v i ⬝ᵥ M *ᵥ v j = if i = j then 1 else 0

private abbrev e (i : ι) : ι → ℝ := Pi.single i 1

private def diff (s : Finset ι) (M : Matrix ι ι ℝ) (v : BasisRows ι) (i : ι) : ι → ℝ :=
  e i - ∑ j ∈ s, (v j ⬝ᵥ M *ᵥ e i) • v j

private def normalize (δ : ℝ) (M : Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  (Real.sqrt (clip δ (u ⬝ᵥ M *ᵥ u)))⁻¹ • u

omit [DecidableEq ι] in
private theorem normalize_eq {δ : ℝ} {i : ι} {u : ι → ℝ} {M : Matrix ι ι ℝ}
    (hd : 0 < δ) (L : Lower δ M) (hu : u i = 1) :
    normalize δ M u ⬝ᵥ M *ᵥ normalize δ M u = 1 := by
  have h1 : 1 ≤ u ⬝ᵥ u := by
    simpa only [hu, one_mul, dotProduct] using (Finset.single_le_sum
      (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i))
  have hl : δ ≤ u ⬝ᵥ M *ᵥ u :=
    (le_mul_of_one_le_right hd.le h1).trans (L.bound u)
  have hp := hd.trans_le hl
  unfold normalize
  rw [clip_eq hd hl, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul,
    ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem step {s : Finset ι} {i : ι} {δ : ℝ} {M : Matrix ι ι ℝ} {v : BasisRows ι}
    (hi : i ∉ s) (hd : 0 < δ) (L : Lower δ M) (V : Ortho s M v) :
    Ortho (insert i s) M (fun j =>
      if j = i then normalize δ M (diff s M v i) else v j) := by
  have tail (j : ι) (hj : j ∉ s) : diff s M v i j = e i j := by
    simp only [diff, Pi.sub_apply, Finset.sum_apply]
    apply sub_eq_self.mpr
    exact Finset.sum_eq_zero fun k hk => by rw [Pi.smul_apply, V.supp k hk j hj, smul_zero]
  have old (k : ι) (hk : k ≠ i) : k ∈ insert i s → k ∈ s := by simp [hk]
  have perp (j : ι) (hj : j ∈ s) : v j ⬝ᵥ M *ᵥ normalize δ M (diff s M v i) = 0 := by
    have h : v j ⬝ᵥ M *ᵥ diff s M v i = 0 := by
      rw [diff, mulVec_sub, mulVec_sum, dotProduct_sub, dotProduct_sum,
        Finset.sum_eq_single_of_mem j hj]
      · rw [mulVec_smul, dotProduct_smul, V.gram _ _ hj hj, ite_eq_left rfl, smul_eq_mul, mul_one,
          sub_self]
      · intro k hk hkj
        rw [mulVec_smul, dotProduct_smul, V.gram _ _ hj hk, ite_eq_right (Ne.symm hkj), smul_zero]
    rw [normalize, mulVec_smul, dotProduct_smul, h, smul_zero]
  constructor
  · intro j hj k hk
    obtain ⟨kn, ko⟩ : k ≠ i ∧ k ∉ s := by simpa using hk
    split
    · rw [normalize, Pi.smul_apply, tail k ko, e, Pi.single_eq_of_ne kn, smul_zero]
    · exact V.supp _ (old _ ‹_› hj) k ko
  · intro j k hj hk
    split
    · subst j
      split
      · subst k
        rw [ite_eq_left rfl]
        exact normalize_eq hd L (i := i) ((tail i hi).trans (Pi.single_eq_same ..))
      · rename_i ne
        rw [ite_eq_right (Ne.symm ne), ← transpose_form, L.symm]
        exact perp _ (old _ ne hk)
    · rename_i ne
      split
      · subst k
        rw [ite_eq_right ne]
        exact perp _ (old _ ne hj)
      · exact V.gram _ _ (old _ ne hj) (old _ ‹_› hk)

private theorem build [HPeriod] {b : Budget} {δ : Hy ℝ} {M : Hy (Panel (Matrix ι ι ℝ))}
    (hd : δ ≐[b] 1) (hp : Ev (0 < δ)) (hM : Ink b 1 0 M) (s : Finset ι) :
    ∃ v : Hy (Panel (BasisRows ι)), Ink b 1 0 v ∧
      Ev (∀ x, Lower δ (M x) → Ortho s (M x) (v x)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_, .zero, .of_forall ?_⟩
    intro _ x _
    exact ⟨by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,V⟩ := ih
    let w : Hy (Panel (ι → ℝ)) := fun x => diff s (M x) (v x) i
    have hw : Ink b 1 0 w := (Ink.fixed (e i)).sub
      (.sum fun j _ => ((hv.apply j).dot (hM.mulVec (.fixed (e i)))).smul (hv.apply j))
    refine ⟨fun x j => if j = i then normalize δ (M x) (w x) else v x j, ?_, ?_⟩
    · refine .pi fun j => ?_
      by_cases eq : j = i
      · simp only [ite_eq_left eq]
        exact ((hw.dot (hM.mulVec hw)).pivot hd hp).smul hw
      · simpa only [ite_eq_right eq] using hv.apply j
    · filter_upwards [V,hp] with _ V hp
      intro x L
      exact step hi hp L (V x L)

private theorem unitary [HPeriod] {b : Budget} {δ : Hy ℝ} {M : Hy (Panel (Matrix ι ι ℝ))}
    (hd : δ ≐[b] 1) (hp : Ev (0 < δ)) (hM : Ink b 1 0 M) :
    ∃ T : Hy (Panel (Matrix ι ι ℝ)), Ink b 1 0 T ∧
      Ev (∀ x, Lower δ (M x) → T x * (M x * (T x)ᵀ) = 1) := by
  obtain ⟨T,hT,V⟩ := build hd hp hM Finset.univ
  refine ⟨fun x => of (T x), hT, ?_⟩
  filter_upwards [V] with _ V
  intro x L
  ext i j
  rw [one_apply]
  exact (V x L).gram _ _ (Finset.mem_univ i) (Finset.mem_univ j)

end Gram

namespace Ink

variable [DecidableEq ι] [HPeriod] {b : Budget} {δ : Hy ℝ} {M : Hy (Panel (Matrix ι ι ℝ))}

theorem factor (hM : Ink b 1 0 M) (hd : δ ≐[b] 1) (hp : Ev (0 < δ)) :
    ∃ F : Hy (Panel (Matrix ι ι ℝ)), Ink b 1 0 F ∧
      Ev (∀ x, Lower δ (M x) → (F x)ᵀ * F x = M x) := by
  obtain ⟨T,hT,V⟩ := Gram.unitary hd hp hM
  refine ⟨_, hT.mm hM, ?_⟩
  filter_upwards [V] with _ V
  intro x L
  rw [transpose_mul, L.symm, ← mul_assoc, _root_.mul_eq_one_comm.mp (V x L), one_mul]

theorem inverse (hM : Ink b 1 0 M) (hd : δ ≐[b] 1) (hp : Ev (0 < δ)) :
    ∃ B : Hy (Panel (Matrix ι ι ℝ)), Ink b 1 0 B ∧
      Ev (∀ x, Lower δ (M x) → M x * B x = 1) := by
  obtain ⟨T,hT,V⟩ := Gram.unitary hd hp hM
  refine ⟨_, hT.transpose.mm hT, ?_⟩
  filter_upwards [V] with _ V
  intro x L
  simpa only [mul_assoc] using _root_.mul_eq_one_comm.mp (V x L)

end Ink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
