module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas.Square
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GScale

/-!
# Integrated lattice potential

Reflecting proof; equilibrium lattice solver.

Stereographic version of integrating the resolvent equation.
Fidelity: trace the (complex) log potential from the bulk to a neighborhood
of the source site; its radial derivative is a resolvent difference
which, by the square equation, has known leading (diagonal)
part plus an integrable remainder. We add a primitive of the negative
leading part (computed explicitly). Its bulk value accounts exactly
for the adjustment in `pot`. Its value near the source is estimable like
the local potential itself. This gives a local representation up to an
integral, with strictly integrable tails. We do the estimates by MVT.

Here we derive the formula; then estimate.

Coordinates tangentially centered at the site. Height h>0,
stereographic: bulk h=1/k (center of disc), site h=0.
Real-imaginary split below; in complex notation put
D_j=s_j + i h a_j where off-site s=1, a=k cot angle, and
on-site s=0, a=1. m_j = i a_j / D_j and u_j = s_j / D_j = 1-h m_j.
Then off the partner diagonal,
m_j m_l - k² u_j u_l = -i cot(j, l) (m_j-m_l);
here and throughout, cot(j, l) includes k.
Double-integrating against site masses leaves only the
diagonal by equilibrium. On the left of this integrated identity
we center the total m by its background π/(1+kh);
on the right is the diagonal called J.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Work throughout with a common stack of contracts for these internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Vapor Loom

variable [Request] [Design] [Block] [Loom] [GenericTheory] [SiteTheory]

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

open scoped ZoomCalc.GScale KArith
attribute [local irreducible] HasDifZ

section
variable (x σ : Vec) (i : Site)

def a (j : Site) := if j = i then 1 else -cot x i j
def b (j : Site) : K := if j = i then 0 else 1
/-- Squared absolute value of the denominator. -/
def den (h : K) (j : Site) := b i j ^ 2 + (h * a x i j)^2
def p (j : Site) := a x i j ^ 2 + (k x * b i j)^2

def L (h : K) (j : Site) := h * a x i j ^ 2 / den x i h j
def M (h : K) (j : Site) := b i j * a x i j / den x i h j
def weight (h : K) (j : Site) := σ j ^ 2 * p x i j / den x i h j

def dr (h : K) (j : Site) :=
  weight x σ i h j * (((h*a x i j)^2 - b i j ^ 2) / den x i h j)
def di (h : K) (j : Site) :=
  weight x σ i h j * ((2 * (h*a x i j) * b i j) / den x i h j)

def Jr (h : K) := mass (dr x σ i h)
def Ji (h : K) := mass (di x σ i h)
def bg (h : K) := K.pi / (1+k x*h)
def D (h : K) := mass (fun j => σ j * L x i h j) - bg x h
def E (h : K) := mass (fun j => σ j * M x i h j)

def factor (h : K) := 1 - (k x*h)^2

def germ (h : K) (j : Site) := σ j * (den x i h j).log / 2
/-- Adjusted radial potential. -/
def R (h : K) :=
  mass (germ x σ i h) - mass σ * (1+k x*h).log +
    mass (fun j => h * weight x σ i h j) / (2*K.pi)
def flux (h : K) := factor x h * (E x σ i h ^ 2 - D x σ i h ^ 2) / (2*K.pi)

end

variable {x σ : Vec} {h : K}

lemma den_pos (hh : 0 < h) (x : Vec) (i j : Site) : 0 < den x i h j := by
  unfold den b a
  split <;> gscale [hh]

private def scar (x : Vec) (i j l : Site) :=
  a x i j * a x i l + k x ^ 2 * b i j * b i l +
    cot x j l * (a x i j * b i l - a x i l * b i j)

private lemma clean (g : Box x) (i j l : Site) (hjl : j ≠ l) :
    scar x i j l = 0 := by
  unfold scar a b
  split
  · subst j
    rw [ite_eq_right hjl.symm]
    simp [hjl.symm]
  split
  · subst l
    karith [cot_skew x i j]
  · rename_i hj hl
    karith [g.triple (Ne.symm hj) (Ne.symm hl) hjl]

private lemma scar_self (x : Vec) (i j : Site) : scar x i j j = p x i j := by
  unfold scar p; karith

private lemma pair_r (hh : 0 < h) (x : Vec) (i j l : Site) :
    factor x h * (L x i h j * L x i h l - M x i h j * M x i h l)
      + k x ^ 2 * (h * (L x i h j + L x i h l) - 1)
      - cot x j l * (M x i h j - M x i h l) =
    scar x i j l * ((h*a x i j)*(h*a x i l)-b i j*b i l) /
      den x i h j / den x i h l := by
  unfold factor L M scar
  field_simp [(den_pos hh x i j).ne', (den_pos hh x i l).ne']
  unfold den
  karith

private lemma pair_i (hh : 0 < h) (x : Vec) (i j l : Site) :
    factor x h * (L x i h j * M x i h l + M x i h j * L x i h l)
      + k x ^ 2 * h * (M x i h j + M x i h l)
      + cot x j l * (L x i h j - L x i h l) =
    scar x i j l * ((h*a x i j)*b i l+(h*a x i l)*b i j) /
      den x i h j / den x i h l := by
  unfold factor L M scar
  field_simp [(den_pos hh x i j).ne', (den_pos hh x i l).ne']
  unfold den
  karith

section
variable {X S : Type} [Reps X S] (U : Set X) (h : X → K) (j : X → Site)
structure Lifted (x σ : Vec) (i : Site) : Prop where
  l : LiftsOn (fun z => L x i (h z) (j z)) U
  m : LiftsOn (fun z => M x i (h z) (j z)) U
  w : LiftsOn (fun z => weight x σ i (h z) (j z)) U
  r : LiftsOn (fun z => dr x σ i (h z) (j z)) U
  t : LiftsOn (fun z => di x σ i (h z) (j z)) U
  g : LiftsOn (fun z => germ x σ i (h z) (j z)) U

variable {U h j}
lemma lifted (r : Root x σ 0) (lh : LiftsOn h U) (pos : ∀ z ∈ U, 0 < h z)
    (lj : LiftsOn j U) (i : Site) : Lifted U h j x σ i := by
  have e := lj.site_eq (.const i)
  have aa : LiftsOn (fun z => a x i (j z)) U :=
    e.if_then_else (.const _) (r.toBox.lift_cot (.const i) lj).neg
  have bb : LiftsOn (fun z => b i (j z)) U := e.if_then_else (.const _) (.const _)
  have c := lh.mul aa
  have d : LiftsOn (fun z => den x i (h z) (j z)) U := (bb.pow _).add (c.pow _)
  have d0 : ∀ z ∈ U, den x i (h z) (j z) ≠ 0 := fun z hz => (den_pos (pos z hz) ..).ne'
  have s := lj.post r.load.lifts
  have w : LiftsOn (fun z => weight x σ i (h z) (j z)) U :=
    ((s.pow _).mul ((aa.pow _).add (((LiftsOn.const _).mul bb).pow _))).div d d0
  exact ⟨(lh.mul (aa.pow _)).div d d0, (bb.mul aa).div d d0, w,
    w.mul (((c.pow _).sub (bb.pow _)).div d d0),
    w.mul ((((LiftsOn.const _).mul c).mul bb).div d d0),
    (s.mul (d.log d0)).div (.const _) (by intros; norm_num)⟩
end

lemma lift_rows (r : Root x σ 0) (hh : 0 < h) (i : Site) :
    Lifted Set.univ (fun _ => h) id x σ i :=
  lifted r (.const _) (fun _ _ => hh) .id _

private lemma cancellation (r : Root x σ 0) {v : Vec} (lv : Lifts v) {d : Vec} {f : Site → Site → K}
    (eqn : ∀ j l, f j l + σ j * v j * (σ l * cot x j l)
      + σ l * v l * (σ j * cot x l j) = if l = j then d j else 0) :
    double f = mass d := by
  have z : double (fun j l => σ j * v j * (σ l * cot x j l)) = 0 := by
    unfold double
    refine (m_congr (g := fun _ => 0) ?_).trans (by rw [m_const, mul_zero])
    intro j
    rw [m_mul]
    change _ * B x σ j = _
    rw [r.force]
    exact mul_zero _
  have s : double (fun j l => σ l * v l * (σ j * cot x l j)) = 0 :=
    (swap (fun j l => σ j * v j * (σ l * cot x j l))
      (((LiftsOn.id.fst.post r.load.lifts).mul (LiftsOn.id.fst.post lv)).mul
        ((LiftsOn.id.snd.post r.load.lifts).mul (r.toBox.lift_cot LiftsOn.id.fst LiftsOn.id.snd)))).trans z
  have e := congrArg double (funext fun j => funext (eqn j))
  unfold double at z s e
  simpa only [m_add, m_spike, z, s, add_zero] using! e

lemma equation_raw_r (r : Root x σ 0) (hh : 0 < h) (i : Site) :
    let l := mass (fun j => σ j * L x i h j)
    factor x h * (l*l - E x σ i h * E x σ i h) +
      k x ^ 2 * (h * (l * mass σ + mass σ * l) - mass σ * mass σ) = Jr x σ i h := by
  let v (j : Site) := σ j * L x i h j
  let w (j : Site) := σ j * M x i h j
  have e : double (fun j l => factor x h * (v j * v l - w j * w l) +
      k x ^ 2 * (h * (v j * σ l + σ j * v l) - σ j * σ l)) = Jr x σ i h := by
    refine cancellation r (v := fun j => -M x i h j) (lift_rows r hh i).m.neg ?_
    intro j l
    rw [cot_skew x j l]
    unfold v w
    have e := pair_r hh x i j l
    split
    · subst l
      rw [scar_self] at e
      unfold dr weight
      karith [e * (σ j * σ j)]
    · rename_i n
      rw [clean r.toBox _ _ _ (Ne.symm n)] at e
      karith [e * (σ j * σ l)]
  simpa only [double, m_add, m_sub, m_mul, m_mulR] using! e

lemma equation_raw_i (r : Root x σ 0) (hh : 0 < h) (i : Site) :
    let l := mass (fun j => σ j * L x i h j)
    let m := E x σ i h
    factor x h * (l*m + m*l) + k x ^ 2 * h * (m * mass σ + mass σ * m) = Ji x σ i h := by
  let v (j : Site) := σ j * L x i h j
  let w (j : Site) := σ j * M x i h j
  have e : double (fun j l => factor x h * (v j * w l + w j * v l) +
      k x ^ 2 * h * (w j * σ l + σ j * w l)) = Ji x σ i h := by
    refine cancellation r (v := L x i h) (lift_rows r hh i).l ?_
    intro j l
    rw [cot_skew x j l]
    unfold v w
    have e := pair_i hh x i j l
    split
    · subst l
      rw [scar_self] at e
      unfold di weight
      karith [e * (σ j * σ j)]
    · rename_i n
      rw [clean r.toBox _ _ _ (Ne.symm n)] at e
      karith [e * (σ j * σ l)]
  simpa only [double, m_add, m_mul, m_mulR] using! e

lemma period (r : Root x σ 0) : k x * mass σ = K.pi := by
  rw [← r.length]; exact r.period

lemma safe (g : Box x) (hh : 0 < h) : 0 < 1+k x*h := by gscale [g.k_pos, hh]

def branch (x σ : Vec) (i : Site) (h : K) :=
  2 * K.pi + factor x h * D x σ i h

lemma equation_r (r : Root x σ 0) (hh : 0 < h) (i : Site) :
    branch x σ i h * D x σ i h - factor x h * E x σ i h ^ 2 = Jr x σ i h := by
  rw [← equation_raw_r r hh i]
  unfold branch D factor bg
  rw [← period r]
  field_simp [(safe r.toBox hh).ne']
  karith

lemma equation_i (r : Root x σ 0) (hh : 0 < h) (i : Site) :
    branch x σ i h * E x σ i h + factor x h * E x σ i h * D x σ i h = Ji x σ i h := by
  rw [← equation_raw_i r hh i]
  unfold branch D factor bg
  rw [← period r]
  field_simp [(safe r.toBox hh).ne']
  karith

lemma branch_ge (r : Root x σ 0) (hh : 0 < h) (f : factor x h ∈ Set.Icc 0 1) (i : Site) :
    1 ≤ branch x σ i h := by
  have v : 0 ≤ mass (fun j => σ j * L x i h j) :=
    m_nn (r.load.lifts.mul (lift_rows r hh i).l) (fun j => by
      unfold L; gscale [r.load.range j, hh, den_pos hh x i j])
  have b : -D x σ i h ≤ K.pi := by
    have : bg x h ≤ K.pi := by unfold bg; gscale [circle, r.k_pos, hh]
    unfold D
    karith [v, this]
  have : factor x h * -D x σ i h ≤ K.pi := by gscale [circle, f, b]
  unfold branch
  karith [circle.1, this]

lemma retarget {f : K → K} {u v : K} (d : HasDifZ f h 1 u) (eq : u = v) : HasDifZ f h 1 v :=
  eq ▸ d

lemma dif_den (x : Vec) (i j : Site) :
    HasDifZ (fun t => den x i t j) h 1 (2*h*a x i j ^ 2) :=
  retarget ((HasDifZ.const _).add ((HasDifZ.id.mul (.const _)).pow _)) (by dsimp; karith)

lemma dif_germ (hh : 0 < h) (x σ : Vec) (i j : Site) :
    HasDifZ (fun t => germ x σ i t j) h 1 (σ j * L x i h j) :=
  retarget (((HasDifZ.const _).mul ((dif_den x i j).log (den_pos hh ..).ne')).div (.const 2) (by norm_num))
    (by dsimp [L]; karith)

lemma dif_weight (hh : 0 < h) (x σ : Vec) (i j : Site) :
    HasDifZ (fun t => t * weight x σ i t j) h 1 (-dr x σ i h j) := by
  refine retarget (HasDifZ.id.mul ((HasDifZ.const _).div (dif_den x i j) (den_pos hh ..).ne')) ?_
  dsimp [dr, weight]
  field_simp [(den_pos hh x i j).ne']
  unfold den
  karith

lemma lift_R (r : Root x σ 0) (i : Site) : LiftsOn (R x σ i) (Set.Ioi 0) := by
  have l := lifted (U := {z : K × Site | 0 < z.1}) r LiftsOn.id.fst (fun _ h => h) LiftsOn.id.snd i
  exact ((liftsOn_siteZ l.g).sub ((LiftsOn.const _).mul
    (((LiftsOn.const 1).add ((LiftsOn.const _).mul .id)).log (fun _ h => (safe r.toBox h).ne')))).add
    ((liftsOn_siteZ (f := fun t j => t * weight x σ i t j) (LiftsOn.id.fst.mul l.w)).div
      (.const _) (fun _ _ => ne_of_gt (by gscale [circle])))

lemma dif_R (r : Root x σ 0) (hh : 1 ≤ h) (i : Site) :
    HasDifZ (R x σ i) h 1 (flux x σ i h) := by
  have hp : 0 < h := by gscale [hh]
  have near : NearZ h (Set.Ioi 0) := by
    refine ⟨0, fun y (hy : High 0 (y-h)) => ?_⟩
    have : -1 < y-h := by zprice +sign [hy]
    exact Set.mem_Ioi.mpr (by karith [this, hh])
  have l := lifted (U := Set.Ioi 0 ×ˢ siteZ.set) r LiftsOn.id.fst (fun _ h => h.1) LiftsOn.id.snd i
  have c : HasDifZ (fun t => mass (germ x σ i t)) h 1 (mass (fun j => σ j * L x i h j)) :=
    hasDifZ_integralZ (g := fun t j => σ j * L x i t j) near l.g
      ((LiftsOn.id.snd.post r.load.lifts).mul l.l) (fun _ ht _ _ => dif_germ ht _ _ _ _)
  have w : HasDifZ (fun t => mass (fun j => t*weight x σ i t j)) h 1 (-Jr x σ i h) := by
    rw [Jr, ← m_neg]
    exact hasDifZ_integralZ (g := fun t j => -dr x σ i t j) near (LiftsOn.id.fst.mul l.w) l.r.neg
      (fun _ ht _ _ => dif_weight ht _ _ _ _)
  have d : HasDifZ (fun t => mass σ * (1 + k x*t).log) h 1 (bg x h) := by
    refine retarget ((HasDifZ.const _).mul
      (((HasDifZ.const 1).add ((HasDifZ.const (k x)).mul .id)).log (safe r.toBox hp).ne')) ?_
    dsimp [bg]
    rw [← period r]
    karith
  have pi : K.pi ≠ 0 := ne_of_gt (by gscale [circle])
  refine retarget ((c.sub d).add (w.div (.const (2*K.pi)) (mul_ne_zero (by norm_num) pi))) ?_
  dsimp [flux]
  change D x σ i h + _ = _
  rw [← equation_r r hp]
  unfold branch
  field_simp
  karith

def bulk (x : Vec) := 1 / k x

lemma bulk_den (g : Box x) (i j : Site) :
    p x i j = k x ^ 2 * den x i (bulk x) j := by
  unfold bulk den p
  field_simp [g.k_pos.ne']
  karith

lemma bulk_germ (g : Box x) (σ : Vec) (i j : Site) :
    germ x σ i (bulk x) j =
      σ j * (2:K).log - σ j * kernel x i j -
      (if j = i then σ i * (2*k x).log else 0) := by
  unfold germ kernel
  have c : (2:K) ≠ 0 := by norm_num
  split
  · subst j
    simp [den, b, a, K.log_pow, K.log_mul c g.k_pos.ne', bulk]; karith
  rename_i hj
  have e := bulk_den g i j
  simp [p, b, a, hj] at e
  have u : den x i (bulk x) j * (Q x i - Q x j).sin^2 = 1 := by
    rw [← sq_abs (K.sin _), g.abs_sine]
    apply mul_left_cancel₀ (pow_ne_zero 2 g.k_pos.ne')
    rw [← mul_assoc, ← e, g.square_mul (Ne.symm hj), mul_one]
  have z := congrArg K.log u
  rw [K.log_mul (left_ne_zero_of_mul_eq_one u) (right_ne_zero_of_mul_eq_one u), K.log_pow, K.log_one] at z
  rw [K.log_mul c (g.regular (Ne.symm hj))]
  karith [z * (σ j / 2)]

lemma end_value (r : Root x σ 0) (i : Site) :
    R x σ i (bulk x) = P x σ i := by
  have z := r.k_pos
  have e : 1 + k x * bulk x = 2 := by unfold bulk; field_simp; karith
  have w : mass (fun j => bulk x * weight x σ i (bulk x) j) / (2*K.pi) = adjust σ := by
    have q (j : Site) : bulk x * weight x σ i (bulk x) j = k x * σ j ^ 2 := by
      have d := den_pos (show 0 < bulk x by unfold bulk; gscale [z]) x i j
      rw [weight, bulk_den r.toBox]
      unfold bulk at *
      field_simp
    rw [m_congr q, m_mul, ← period r]
    change _ = mass _ / _
    field_simp [r.load.total_pos.ne']
  rw [R, P, e, w, m_congr (bulk_germ r.toBox σ i), m_sub, m_sub, m_mulR, m_spike]
  karith

/-! ## Kernel estimates

The same locality weight as in T. Writing n for 1 plus step distance:
each diagonal term is bounded by C/(n+h)²; we allow its variation to
pick up δ√n. After summing, size C/h, variation Cδ/√h. -/

abbrev Y : K := 1e60
abbrev zone (x : Vec) := Set.Icc Y (bulk x)

lemma zone_high (hh : h ∈ zone x) : Y ≤ h := hh.1

lemma top (g : Box x) : bulk x ∈ zone x :=
  ⟨by unfold bulk; gscale [g.k_range, huge], le_rfl⟩

lemma bottom (g : Box x) : Y ∈ zone x := ⟨le_rfl, (top g).1⟩

lemma kh_le (g : Box x) (hh : h ∈ zone x) : k x*h ≤ 1 := by
  gscale [show h ≤ 1 / k x from hh.2, g.k_pos]

lemma factor_range (g : Box x) (hh : h ∈ zone x) :
    factor x h ∈ Set.Icc 0 1 := by
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (sq_nonneg _)⟩
  gscale [kh_le g hh, zone_high hh, g.k_pos]

lemma zone_le (g : Box x) (hh : h ∈ zone x) : h ≤ N := by
  gscale [kh_le g hh, g.k_range, zone_high hh, huge]

lemma p_lower (g : Box x) (i j : Site) : 1 / (10*n i j ^ 2) ≤ p x i j := by
  unfold p a b
  split
  · gscale [n_range i j]
  · rename_i hj
    rw [neg_sq, mul_one]
    unfold n
    gscale [g.square_mul (Ne.symm hj), g.sine_range i j, i.steps_nonneg j, g.k_pos]

lemma den_one (x : Vec) (hh : 1 ≤ h) (i j : Site) : 1 ≤ den x i h j := by
  unfold den a b
  split <;> gscale [hh]

lemma den_lower (g : Box x) (hh : h ∈ zone x) (i j : Site) :
    ((n i j + h) / n i j)^2 / 100 ≤ den x i h j := by
  have e : den x i h j = h^2 * p x i j + factor x h * b i j ^ 2 := by
    unfold den p factor; karith
  gscale [e, p_lower g i j, n_range i j, zone_high hh, factor_range g hh,
    den_one x (show 1 ≤ h by gscale [zone_high hh]) i j]

variable {y τ : Vec} {δ : K} {i : Site}

/-- Comparison at rest. -/
structure Pair (x σ y τ : Vec) (i : Site) (δ : K) : Prop where
  fst : Root x σ 0
  snd : Root y τ 0
  near : Match σ 0 τ 0 i δ

def sway (δ u : K) := 1e20 * δ * u.sqrt

namespace Pair
variable (r : Pair x σ y τ i δ)
include r
lemma swap : Pair y τ x σ i δ := ⟨r.snd, r.fst, r.near.symm⟩
lemma drift : Drift x y i δ := fixed_drift r.near r.fst r.snd
lemma nn : 0 ≤ δ := r.near.nonneg
lemma sway_nn (u : K) : 0 ≤ sway δ u := by unfold sway; gscale [r.nn]

lemma masses (j : Site) : Duo (sway δ (n i j)) 10 (σ j) (τ j) :=
  r.near.mass_pair j (by unfold sway; gscale [r.nn, w_n i j])

lemma freq {u : K} (hu : u ∈ Set.Icc 1 (2*N)) :
    Duo (sway δ u) (20/u) (k x) (k y) :=
  ⟨r.sway_nn _,
    by gscale [r.fst.k_range, hu, huge],
    by gscale [r.snd.k_range, hu, huge],
    by unfold sway; gscale [r.nn, r.drift.frequency, hu, huge]⟩

lemma poles (j : Site) : Duo (sway δ (n i j)) (10/n i j) (a x i j) (a y i j) := by
  unfold a
  split
  · subst j
    exact (Duo.const (r.sway_nn _) _).mono (by simp [n])
  exact Duo.neg ⟨r.sway_nn _, r.fst.cot_bound .., r.snd.cot_bound ..,
    by unfold sway; gscale [r.nn, r.drift.cot_change j, n_range i j]⟩

lemma bits (j : Site) : Duo (sway δ (n i j)) 1 (b i j) (b i j) :=
  (Duo.const (r.sway_nn _) _).mono (by unfold b; split <;> gscale)

lemma powers (j : Site) :
    Duo (sway δ (n i j)) (1e4/n i j ^ 2) (p x i j) (p y i j) :=
  ((r.poles j).sq.add ((r.freq (n_range i j)).mul (r.bits j)).sq).mono (by gscale [n_range i j])

lemma denoms (j : Site) (hh : 1 ≤ h) :
    Duo (sway δ (n i j)) (1e4*((n i j+h)/n i j)^2) (den x i h j) (den y i h j) :=
  ((r.bits j).sq.add ((r.poles j).scale h).sq).mono (by gscale [hh, n_range i j])

section
variable (hx : h ∈ zone x) (hy : h ∈ zone y)
include hx hy

lemma inv_den (j : Site) :
    Duo (sway δ (n i j)) (1e8*(n i j/(n i j+h))^2) (den x i h j)⁻¹ (den y i h j)⁻¹ := by
  have u := den_lower r.fst.toBox hx i j
  have v := den_lower r.snd.toBox hy i j
  have q := zone_high hx
  have n0 := n_range i j
  refine ⟨r.sway_nn _, by gscale [u, q, n0], by gscale [v, q, n0], ?_⟩
  rw [abs_sub_comm, inv_sub_inv (ne_of_gt (by gscale [v, q, n0])) (ne_of_gt (by gscale [u, q, n0]))]
  gscale [u, v, q, n0, (r.denoms j (by gscale [q] : 1 ≤ h)).delta, r.sway_nn (n i j)]

lemma weights (j : Site) :
    Duo (sway δ (n i j)) (1e16/(n i j+h)^2) (weight x σ i h j) (weight y τ i h j) := by
  unfold weight
  simp only [div_eq_mul_inv]
  exact (((r.masses j).sq.mul (r.powers j)).mul (r.inv_den hx hy j)).mono
    (by gscale [zone_high hx, n_range i j])

lemma diag_r (j : Site) :
    Duo (sway δ (n i j)) (1e30/(n i j+h)^2) (dr x σ i h j) (dr y τ i h j) := by
  unfold dr
  simp only [div_eq_mul_inv]
  exact ((r.weights hx hy j).mul
    ((((r.poles j).scale h).sq.sub (r.bits j).sq).mul (r.inv_den hx hy j))).mono
      (by gscale [zone_high hx, n_range i j])

lemma diag_i (j : Site) :
    Duo (sway δ (n i j)) (1e30/(n i j+h)^2) (di x σ i h j) (di y τ i h j) := by
  unfold di
  simp only [div_eq_mul_inv]
  exact ((r.weights hx hy j).mul
    (((((r.poles j).scale h).scale 2).mul (r.bits j)).mul (r.inv_den hx hy j))).mono
      (by gscale [zone_high hx, n_range i j])

end
end Pair

private lemma collect {C : K} {f g : Vec} (nn : 0 ≤ δ) (hc : 0 ≤ C) (hh : 0 ≤ h)
    (lf : Lifts f) (lg : Lifts g)
    (v : ∀ j, Duo (sway δ (n i j)) (C/(n i j+h)^2) (f j) (g j)) :
    Duo (sway δ (1+h)) (100*C/(1+h)) (mass f) (mass g) := by
  have cmp (j : Site) : 1+h ≤ n i j + h := by karith [(n_range i j).1]
  have aux {u : Vec} (l : Lifts u) (b : ∀ j, |u j| ≤ C/(n i j+h)^2) :
      |mass u| ≤ 100*C/(1+h) :=
    (decay_abs (i := i) (C := C/(1+h).sqrt) hh (by gscale [hc, hh]) l
      (fun j => by gscale [hc, hh, b j, cmp j])).trans (by gscale [hc, hh])
  refine ⟨by unfold sway; gscale [nn], aux lf (fun j => (v j).left), aux lg (fun j => (v j).right), ?_⟩
  unfold sway
  rw [← m_sub]
  refine (decay_abs (i := i) (C := 1e20*δ*C) hh (by gscale [nn, hc]) (lf.sub lg) ?_).trans (by gscale [hh, hc, nn])
  intro j
  have z := (v j).delta
  unfold sway at z
  gscale [n_range i j, z, nn, hc, hh]

private lemma invert {a b d e u : K} (ha : 1 ≤ a) (hu : 0 ≤ u)
    (p : |a*d - b*e| ≤ u) (q : |a*e + b*d| ≤ u) :
    |d| ≤ 10*u ∧ |e| ≤ 10*u := by
  have z : (a^2+b^2)*(d^2+e^2) = (a*d-b*e)^2+(a*e+b*d)^2 := by karith
  constructor <;> gscale [z, ha, hu, p, q]

private structure Model (f d e j l : K) : Prop where
  real : (2*K.pi+f*d)*d - f*e^2 = j
  imag : (2*K.pi+f*d)*e + f*e*d = l
  root : 1 ≤ 2*K.pi+f*d

private lemma Model.size {f d e j l u : K} (m : Model f d e j l)
    (hu : 0 ≤ u) (hj : |j| ≤ u) (hl : |l| ≤ u) :
    |d| ≤ 10*u ∧ |e| ≤ 10*u :=
  invert (b := f*e) m.root hu (by rwa [mul_assoc f, ← sq, m.real]) (by rwa [m.imag])

private lemma Model.diff {f d e j l g d' e' j' l' v u : K}
    (m : Model f d e j l) (p : Model g d' e' j' l')
    (cf : Duo v 1e4 f g) (hu : u ∈ Set.Icc 0 1e-10)
    (cj : Duo v u j j') (cl : Duo v u l l') :
    Duo v (100*u) d d' ∧ Duo v (100*u) e e' := by
  obtain ⟨hd, he⟩ := m.size hu.1 cj.left cl.left
  obtain ⟨hd', he'⟩ := p.size hu.1 cj.right cl.right
  let a := 2*K.pi + f*(d+d')
  let b := f*(e+e')
  have ha : 1 ≤ a := by
    have q : |f*(d+d')| ≤ 1 := by gscale [cf.left, hu, hd, hd']
    unfold a; karith [circle.1, (abs_le.mp q).1]
  have s : |a*(d-d') - b*(e-e')| ≤ 10*v*u := by
    have z : a*(d-d') - b*(e-e') = j-j' - (f-g)*(d'^2-e'^2) := by
      unfold a b; rw [← m.real, ← p.real]; karith
    rw [z]
    gscale [cj.delta, cf.delta, cf.nn, hu, hd', he']
  have t : |a*(e-e') + b*(d-d')| ≤ 10*v*u := by
    have z : a*(e-e') + b*(d-d') = l-l' - (f-g)*(2*d'*e') := by
      unfold a b; rw [← m.imag, ← p.imag]; karith
    rw [z]
    gscale [cl.delta, cf.delta, cf.nn, hu, hd', he']
  obtain ⟨z, w⟩ := invert ha (by gscale [cf.nn, hu] : 0 ≤ 10*v*u) s t
  refine ⟨⟨cf.nn, ?_, ?_, ?_⟩, ⟨cf.nn, ?_, ?_, ?_⟩⟩
  all_goals gscale [hu, cf.nn, hd, he, hd', he', z, w]

private lemma model (r : Root x σ 0) (hx : h ∈ zone x) (i : Site) :
    Model (factor x h) (D x σ i h) (E x σ i h) (Jr x σ i h) (Ji x σ i h) := by
  have q : 0 < h := by gscale [zone_high hx]
  exact ⟨equation_r r q i, equation_i r q i, branch_ge r q (factor_range r.toBox hx) i⟩

lemma Pair.flux_bound (r : Pair x σ y τ i δ) (hx : h ∈ zone x) (hy : h ∈ zone y) :
    Duo (sway δ (1+h)) (1e80/h^2) (flux x σ i h) (flux y τ i h) := by
  have q := zone_high hx
  have p : 0 < h := by gscale [q]
  have f : Duo (sway δ (1+h)) 1e4 (factor x h) (factor y h) := by
    have u : 1+h ∈ Set.Icc 1 (2*N) := by
      constructor <;> karith [zone_le r.fst.toBox hx, one_le, p]
    exact ((Duo.const (r.sway_nn _) _).sub
      (((r.freq u).mul (Duo.const (r.sway_nn _) h)).sq)).mono (by gscale [q])
  obtain ⟨d, e⟩ := Model.diff (model r.fst hx i) (model r.snd hy i) f
    (by constructor <;> gscale [q] : 100*1e30/(1+h) ∈ Set.Icc (0:K) 1e-10)
    (collect r.nn (by norm_num) p.le (lift_rows r.fst p i).r (lift_rows r.snd p i).r (r.diag_r hx hy))
    (collect r.nn (by norm_num) p.le (lift_rows r.fst p i).t (lift_rows r.snd p i).t (r.diag_i hx hy))
  simp only [flux, div_eq_mul_inv]
  exact ((f.mul (e.sq.sub d.sq)).mul (Duo.const f.nn _)).mono (by gscale [q, circle])

/-! ## Local value -/

private lemma log_slope {x y : K} (hy : 1 ≤ y) (h : y ≤ x) :
    ∃ s ∈ Set.Icc (1 / x) 1, x.log - y.log = s*(x-y) := by
  rcases h.eq_or_lt with e|e
  · subst y
    exact ⟨1, ⟨by gscale [hy], le_rfl⟩, by karith⟩
  have p (z : K) (l : y ≤ z) : z ≠ 0 := ne_of_gt (by gscale [l, hy])
  obtain ⟨z, ⟨u, v⟩, w⟩ := mean_valueZ (f' := fun z => 1/z) e
    (LiftsOn.id.log (fun z hz => p z hz.1)) (fun z hz => HasDifZ.id.log (p z hz.1.le))
  exact ⟨1/z, ⟨by gscale [u, v, hy], by gscale [u, hy]⟩, w⟩

private lemma log_lip {x y : K} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x.log - y.log| ≤ |x-y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge h)
  obtain ⟨s, l, e⟩ := log_slope hy h
  rw [e]
  gscale [l, hx]

def ell (x : K) := (1+x).log/x

lemma ell_range {x : K} (hx : 0 < x) : ell x ∈ Set.Icc (1/(1+x)) 1 := by
  obtain ⟨s, l, e⟩ := log_slope le_rfl (by gscale [hx] : 1 ≤ 1+x)
  simp at e
  rwa [ell, e, mul_div_cancel_right₀ _ hx.ne']

lemma ell_lip {x y : K} (hx : 0 < x) (hy : 0 < y) :
    |ell x - ell y| ≤ |x-y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge h)
  have hy' : 1 ≤ 1+y := by gscale [hy]
  have e : 1+y ≤ 1+x := by karith [h]
  obtain ⟨s, l, q⟩ := log_slope hy' e
  have a : 1/(1+x) ≤ ell y := by gscale [ell_range hy, hy', e]
  have b : 1-x ≤ 1/(1+x) := by
    rw [le_div_iff₀ (by gscale [hx])]
    karith [sq_nonneg x]
  have d : |s - ell y| ≤ x := by
    rw [abs_le]
    constructor <;> karith [a, (ell_range hy).2, l.1, l.2, b]
  have w : x * (ell x - ell y) = (x-y) * (s - ell y) := by
    unfold ell
    rw [sub_eq_iff_eq_add.mp q]
    field_simp; karith
  gscale [d, hx, w]

lemma Pair.germs (r : Pair x σ y τ i δ) (j : Site) :
    Duo (sway δ (n i j)) (1e130 / (n i j+0)^2) (germ x σ i Y j) (germ y τ i Y j) := by
  have a := den_one x (by gscale : 1 ≤ Y) i j
  have b' := den_one y (by gscale : 1 ≤ Y) i j
  have c : |b i j ^ 2 - 1| ≤ 1/n i j ^ 2 := by
    unfold b
    split
    · subst j; simp [n]
    · norm_num; gscale [n_range i j]
  have d : Duo (sway δ (n i j)) (1e126 / n i j ^ 2) (den x i Y j - 1) (den y i Y j - 1) := by
    unfold den
    rw [add_sub_right_comm, add_sub_right_comm (b i j ^ 2) ((Y * Lens.a y i j)^2)]
    exact ((Duo.const (r.sway_nn _) _).add ((r.poles j).scale Y).sq).mono (by gscale [n_range i j, c])
  have z : Duo (sway δ (n i j)) (1e126 / n i j ^ 2) (den x i Y j).log (den y i Y j).log :=
    ⟨d.nn, by simpa using (log_lip a le_rfl).trans d.left,
      by simpa using (log_lip b' le_rfl).trans d.right,
      (log_lip a b').trans (by simpa using d.delta)⟩
  rw [add_zero]
  simp only [germ, div_eq_mul_inv]
  exact (((r.masses j).mul z).mul (Duo.const d.nn _)).mono (by gscale [n_range i j])

lemma background (r : Root x σ 0) :
    mass σ * (1+k x*Y).log = (K.pi*Y) * ell (k x*Y) := by
  rw [← period r, ell]
  have q : Y ≠ 0 := by norm_num [Y]
  field_simp [r.k_pos.ne']

lemma Pair.source (r : Pair x σ y τ i δ) :
    Duo (sway δ (1+0)) 1e140 (R x σ i Y) (R y τ i Y) := by
  have p : 0 < k x*Y := by gscale [r.fst.k_pos]
  have q : 0 < k y*Y := by gscale [r.snd.k_pos]
  have e : Duo (sway δ (1+0)) 1 (ell (k x*Y)) (ell (k y*Y)) :=
    ⟨r.sway_nn _, by gscale [p, ell_range p], by gscale [q, ell_range q],
      (ell_lip p q).trans (by
        rw [← sub_mul]; unfold sway; gscale [r.drift.frequency, r.nn, huge])⟩
  have l := lift_rows r.fst (by gscale : 0 < Y) i
  have m := lift_rows r.snd (by gscale : 0 < Y) i
  have g := collect r.nn (by norm_num) le_rfl l.g m.g r.germs
  have w := collect (C := 1e16) r.nn (by norm_num) le_rfl l.w m.w (fun j =>
    (r.weights (bottom r.fst.toBox) (bottom r.snd.toBox) j).mono
      (by rw [add_zero]; gscale [n_range i j]))
  rw [R, R, background r.fst, background r.snd, m_mul Y, m_mul Y, div_eq_mul_inv, div_eq_mul_inv]
  exact ((g.sub (e.scale _)).add ((w.scale Y).mul (Duo.const e.nn _))).mono (by gscale [circle])

/-! ## Integrating -/

private lemma trace {C b : K} {f g : K → K} (hb : Y ≤ b) (hc : 0 ≤ C)
    (l : LiftsOn f (Set.Ioi 0))
    (d : ∀ h ∈ Set.Icc Y b, HasDifZ f h 1 (g h))
    (v : ∀ h ∈ Set.Icc Y b, |g h| ≤ C / h.sqrt^3) :
    |f b - f Y| ≤ C := by
  rcases hb.eq_or_lt with e|e
  · subst b; simpa
  have p {t : K} (h : Y ≤ t) : 0 < t := by gscale [h]
  let q (t : K) := 2*C / t.sqrt
  have lq : LiftsOn q (Set.Icc Y b) :=
    (LiftsOn.const _).div LiftsOn.id.sqrt (fun _ h => ne_of_gt (by gscale [h.1]))
  have dq (t : K) (ht : Y ≤ t) : HasDifZ q t 1 (-(C/t.sqrt^3)) := by
    have z : 0 < t.sqrt := by gscale [ht]
    refine retarget ((HasDifZ.const _).div (HasDifZ.id.sqrt (p ht)) z.ne') ?_
    field_simp; karith
  have one {f g : K → K} (l : LiftsOn f (Set.Ioi 0))
      (d : ∀ h ∈ Set.Icc Y b, HasDifZ f h 1 (g h))
      (v : ∀ h ∈ Set.Icc Y b, |g h| ≤ C / h.sqrt^3) : f b - f Y ≤ C := by
    obtain ⟨t, ht, u⟩ := mean_valueZ (f' := fun t => g t + -(C/t.sqrt^3)) e
      ((l.mono (fun _ h => p h.1)).add lq)
      (fun t h => (d t ⟨h.1.le, h.2.le⟩).add (dq t h.1.le))
    have z : f b + q b - (f Y + q Y) ≤ 0 := u.trans_le
      (mul_nonpos_of_nonpos_of_nonneg
        (by karith [(abs_le.mp (v t ⟨ht.1.le, ht.2.le⟩)).2]) (sub_nonneg.mpr hb))
    have s : q Y ≤ C := by unfold q; gscale [hc]
    have w : 0 ≤ q b := by unfold q; gscale [hc, hb]
    karith [s, w, z]
  refine abs_le'.mpr ⟨one l d v, ?_⟩
  rw [neg_sub']
  exact one (g := fun t => -g t) l.neg (fun t h => (d t h).neg) (fun t h => by simpa using v t h)

lemma self (r : Root x σ 0) (i : Site) : Pair x σ x σ i 0 :=
  ⟨r, r, .refl r.load i le_rfl⟩

lemma bounded (r : Root x σ 0) (i : Site) : |P x σ i| ≤ 1e150 := by
  have s := self r i
  have d := trace (C := 1e80) (top r.toBox).1 (by gscale) (lift_R r i)
    (fun t h => dif_R r (by gscale [h.1]) i)
    (fun t h => (s.flux_bound h h).left.trans (by gscale [h.1]))
  rw [← end_value r i, ← sub_add_cancel (R x σ i (bulk x)) (R x σ i Y)]
  gscale [d, s.source.left]

lemma Pair.discrepancy (r : Pair x σ y τ i δ) (h : bulk x ≤ bulk y) :
    |R y τ i (bulk y) - R y τ i (bulk x)| ≤ 1e80*δ := by
  have u := (top r.fst.toBox).1
  rcases h.eq_or_lt with e|e
  · rw [e, sub_self, abs_zero]; gscale [r.nn]
  obtain ⟨t, ht, w⟩ := mean_valueZ e
    ((lift_R r.snd i).mono (fun _ hz => Set.mem_Ioi.mpr (by gscale [hz.1, u])))
    (fun t ht => dif_R r.snd (by gscale [u, ht.1]) i)
  have v : t ∈ zone y := ⟨u.trans ht.1.le, ht.2.le⟩
  rw [w, bulk, bulk, div_sub_div _ _ r.snd.k_pos.ne' r.fst.k_pos.ne', one_mul, mul_one]
  gscale [((self r.snd i).flux_bound v v).left, show 1/k x < t from ht.1,
    r.fst.k_range, r.snd.k_range, r.drift.frequency, r.nn, huge]

lemma Pair.potential (r : Pair x σ y τ i δ) :
    |P x σ i - P y τ i| ≤ 1e170*δ := by
  wlog h : bulk x ≤ bulk y generalizing x σ y τ
  · rw [abs_sub_comm]; exact this r.swap (le_of_not_ge h)
  have t : |(R x σ i (bulk x) - R y τ i (bulk x)) - (R x σ i Y - R y τ i Y)| ≤ 1e110*δ :=
    trace (g := fun t => flux x σ i t - flux y τ i t)
      (top r.fst.toBox).1 (by gscale [r.nn])
      ((lift_R r.fst i).sub (lift_R r.snd i))
      (fun t ht => by
        have p : 1 ≤ t := by gscale [ht.1]
        exact (dif_R r.fst p i).sub (dif_R r.snd p i))
      (fun t ht => (r.flux_bound ht ⟨ht.1, ht.2.trans h⟩).finish (by unfold sway; gscale [ht.1, r.nn]))
  have z := r.source.delta
  unfold sway at z
  rw [← end_value r.fst, ← end_value r.snd,
    ← sub_sub_sub_cancel_right _ _ (R y τ i (bulk x)),
    ← sub_add_cancel (R x σ i (bulk x) - R y τ i (bulk x)) (R x σ i Y - R y τ i Y)]
  gscale [t, z, r.discrepancy h, r.nn]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas.Lens
