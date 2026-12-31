module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist.FreqMantle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.FluxTheory

/-!
# Frame calculus and seeds of a wave packet

This is part of the periodic free-wave packet construction in ADS
(`isynth` manuscript, packet estimate). We still work abstractly:
in the second half we obtain a regular seed from boundary-compatible
Weyl data with certain energy relations, and bound the seed. The main
hypothesis will take the form `Lifted`. See also `Mantle` for the patch
gauge construction in isolation. We use exact temporal inversion
throughout, not an asymptotic parametrix.

## Frame calculus in the zoom field

Regularity and order bookkeeping for the pointwise frame operations
in the packet construction. We work with mixed parameters:

* `RegularZ`: for a field, or a varying field jointly
* `LiftsOn` only in some parameters can be handled by setting discrete
  instances on their domain type
* `Arc` only in some parameter can be handled using the `Token` domain.

Thus lemmas about `RegularZ` below are also useful for lifts without a
parameter width, for varying profiles along arcs that needn't be liftable
as families, and for conormal arc estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

open Filter

variable {X R : Type} [Reps X R] {S : Set X}

def Token := K
def tok (a : K) : Token := a
def Token.val (a : Token) : K := a
def tokens : Set Token := {a | a.val ∈ delta}

variable {r : ℝ}

instance : KClose Token where
  kClose _ x y := (x ∈ tokens ↔ y ∈ tokens)
  refl _ _ := .rfl
  symm := Iff.symm
  trans := Iff.trans
  mono h _ := h

instance : Arcs Token where
  arc f := delta.EqOn f tok ∨ ∃ a, delta.EqOn f (fun _ => a)
  const a := .inr ⟨a, fun _ _ => rfl⟩
  congr h e := h.imp (fun h => e.symm.trans h)
    (fun ⟨a,h⟩ => ⟨a,e.symm.trans h⟩)

section
open Ultra

instance : Reps Token Token where
  Reads a x := Ev (a = x)
  exists_reads a := ⟨fun [_] => a, ev_const.mpr rfl⟩
  unique ha hb := ev_const.mp (by
    filter_upwards [ha,hb] with _ h g; exact h.trans g.symm)
  congr ha h := by
    filter_upwards [ha,h] with _ h g; exact h.trans g

theorem tok_mem {a : K} (ha : a ∈ delta) : tok a ∈ tokens := ha

@[simp] theorem thick_tokens : kThick r tokens = tokens :=
  Set.Subset.antisymm (fun _ ⟨_, h, _, _, e⟩ => e.mpr h) subset_kThick

theorem tokens_lifts (f : Token → X) : LiftsOn f Set.univ := by
  choose g hg using fun a => exists_reads (f a)
  refine ⟨fun [_] a => g a, fun {a} _ {_} h => (hg a).congr ?_⟩
  change Ev (_ = _) at h
  filter_upwards [h] with _ e; rw [e]

theorem tokens_lifts_joint {Y P : Type} [Reps Y P] {f : Token × X → Y}
    (h : ∀ a ∈ tokens, LiftsOn (fun x => f (a,x)) S) :
    LiftsOn f (tokens ×ˢ S) := by
  classical
  choose g hg using h
  let G : Token → Hy (R → P) :=
    fun a => if ha : a ∈ tokens then g a ha else g _ (tok_mem zero_mem_delta)
  refine ⟨fun [_] z => G z.1 z.2, ?_⟩
  intro z hz x hx
  refine (hg z.1 hz.1 hz.2 hx.snd).congr ?_
  have h₁ := hx.fst
  change Ev (_ = _) at h₁
  filter_upwards [h₁] with _ e
  rw [← e]
  unfold G
  rw [dite_eq_left hz.1]
end

theorem token_regular [Arcs X] {f : K → X} (h : Arc f) (r) :
    RegularZ r (fun a : Token => f a.val) tokens where
  lifts := (tokens_lifts _).mono (Set.subset_univ _)
  hol _ _ _ hp _ := by
    rcases hp with e | ⟨a,e⟩
    · exact h.congr fun _ hx => by rw [e hx]; rfl
    · exact (Arc.const (f a.val)).congr fun _ hx => by rw [e hx]

theorem token_arc [Arcs X] {f : Token → X}
    (h : RegularZ r f tokens) : Arc (fun a => f (tok a)) :=
  h.hol _ (tok_mem zero_mem_delta) (.inl fun _ _ => rfl) fun _ hx =>
    ⟨_,lt_add_one _, iff_of_true (tok_mem hx) (tok_mem zero_mem_delta)⟩

abbrev isolated (X : Type) : KClose X where
  kClose _ := Eq
  refl _ _ := rfl
  symm := Eq.symm
  trans := Eq.trans
  mono h _ := h

abbrev discrete (X : Type) : Arcs X where
  arc _ := True
  const _ := trivial
  congr _ _ := trivial

section
attribute [local instance] isolated discrete

theorem isolated_ball {x y : X} (h : y ∈ kBall r x) : y = x :=
  h.elim fun _ e => e.2

theorem isolated_thick : kThick r S = S :=
  Set.Subset.antisymm
    (fun _ ⟨_, h, e⟩ => isolated_ball e ▸ h) subset_kThick

-- The local instances must not leak to Y; use an explicit instance
-- for paths on X in the theorem statement.

end

theorem discrete_regular {Y P : Type} [Reps Y P] [Arcs Y] {f : X → Y}
    (h : LiftsOn f S) (r) :
    letI := isolated X
    letI := discrete X
    RegularZ r f S := by
  let := isolated X
  let := discrete X
  refine ⟨by rwa [isolated_thick], ?_⟩
  exact fun x _ _ _ hp => (Arc.const (f x)).congr fun _ ha =>
    by rw [isolated_ball (hp ha)]

/-! ## Pointwise frame syntax -/

open Matrix
variable [KClose X] [Arcs X]

section
variable {E P : Type} [Reps E P] [Arcs E]
  {m n l : Type}

theorem r_trans {f : X → Matrix m n E} (hf : RegularZ r f S) :
    RegularZ r (fun x => (f x)ᵀ) S := .matrix fun i j => hf.entry j i

theorem r_cons {k : ℕ} {f : X → E} {v : X → Fin k → E}
    (hf : RegularZ r f S) (hv : RegularZ r v S) :
    RegularZ r (fun x => Fin.cons (α := fun _ => E) (f x) (v x)) S :=
  .pi fun i => Fin.cases hf (fun j => hv.apply j) i

theorem r_pair {f g : X → E} {v : X → V3 E}
    (hf : RegularZ r f S) (hg : RegularZ r g S) (hv : RegularZ r v S) :
    RegularZ r (fun x => Hyp.pair (f x) (g x) (v x)) S :=
  r_cons hf (r_cons hg hv)

variable [Ring E] [Algebra K E] [Prices E] [Cart E] [AddCommGroup P] [Module ℝ P] [RepsCart E P]

theorem r_mm [Fintype n] {A : X → Matrix m n E} {B : X → Matrix n l E}
    (h : RegularZ r A S) (k : RegularZ r B S) :
    RegularZ r (fun x => A x * B x) S := by
  refine .matrix fun i j => ?_
  simp only [mul_apply]
  exact .sum fun _ _ => (h.entry ..).mul (k.entry ..)

theorem r_mv [Fintype n] {A : X → Matrix m n E} {v : X → n → E}
    (h : RegularZ r A S) (k : RegularZ r v S) :
    RegularZ r (fun x => A x *ᵥ v x) S := by
  refine .pi fun i => ?_
  simp only [mulVec, dotProduct]
  exact .sum fun _ _ => (h.entry ..).mul (k.apply _)

theorem r_vv {v : X → m → E} {w : X → n → E}
    (h : RegularZ r v S) (k : RegularZ r w S) :
    RegularZ r (fun x => vecMulVec (v x) (w x)) S :=
  .matrix fun i j => (h.apply i).mul (k.apply j)

theorem r_border {B : X → M3 E} (h : RegularZ r B S) :
    RegularZ r (fun x => Collar.border (B x)) S := by
  refine .matrix ?_
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact .const 1
  · exact .const 0
  · exact .const 0
  · exact h.entry ..

theorem r_zmat {A : X → Matrix m n K} (h : RegularZ r A S) :
    RegularZ r (fun x => (A x).map (algebraMap K KC)) S :=
  .matrix fun i j => (h.entry i j).ofK

theorem r_zvec {v : X → n → K} (h : RegularZ r v S) :
    RegularZ r (fun x => algebraMap K KC ∘ v x) S :=
  .pi fun j => (h.apply j).ofK

end

/-- Parameterized point, regular and moving slowly on unit scales. -/
structure Road (r : ℝ) (y : X → KV 4) (S : Set X) : Prop where
  reg : RegularZ r y S
  price : ∀ a ∈ kThick r S, Price 0 (tail (y a))
  slow : ∀ a ∈ S, Set.MapsTo y (kBall r a) (kBall 0 (y a))

theorem denom_price {v : V3 K} (h : Price 0 v) : ExactPrice 0 (1 + v ⬝ᵥ v) := by
  zprice +sign [h, show 0 ≤ v ⬝ᵥ v from Finset.sum_nonneg fun _ _ => mul_self_nonneg _]

theorem factor_price {v : V3 K} (h : Price 0 v) : ExactPrice 0 (Collar.factor v) := by
  unfold Collar.factor
  zprice [denom_price h]

namespace Road

theorem deck_id (hr : 0 ≤ r) : Road r id deck where
  reg := .id'
  price _ h := deck_price (deck_thick hr ▸ h)
  slow _ _ _ h := kBall_anti hr h

theorem deck_snd (hr : 0 ≤ r) : Road r Prod.snd (S ×ˢ deck) where
  reg := RegularZ.id'.snd
  price _ h := by
    rw [kThick_prod, deck_thick hr] at h
    exact deck_price h.2
  slow _ _ _ h := kBall_anti hr (mem_kBall_prod.mp h).2

variable {y : X → KV 4} (t : Road r y S)
include t

theorem sp : RegularZ r (fun x => tail (y x)) S :=
  .pi fun i => t.reg.apply i.succ

theorem fac : RegularZ r (fun x => Collar.factor (tail (y x))) S := by
  unfold Collar.factor dotProduct
  refine .div (.const _) (.add (.const _) ?_) (fun a ha => denom_price (t.price a ha))
  exact .sum fun i _ => (t.sp.apply i).mul (t.sp.apply i)

theorem facInv : RegularZ r (fun x => (Collar.factor (tail (y x)))⁻¹) S :=
  t.fac.inv fun a ha => factor_price (t.price a ha)

theorem boundary : RegularZ r (fun x => z (y x)) S :=
  t.fac.sub (.const 1)

theorem axes : RegularZ r (fun x => Hyp.axes (y x)) S :=
  .add (t.boundary.smul (.const 1))
    (t.fac.smul ((r_vv t.sp t.sp).add (by
      refine .matrix fun i j => ?_
      simp only [Hyp.crossMat, of_apply, Collar.spin]
      split_ifs <;>
        exact .sub ((t.sp.apply _).mul (.const _)) ((t.sp.apply _).mul (.const _)))))

theorem frame : RegularZ r (fun x => Hyp.frame (y x)) S :=
  r_border (t.facInv.smul (r_trans t.axes))

theorem coframe : RegularZ r (fun x => Hyp.coframe (y x)) S :=
  r_border (t.fac.smul t.axes)

theorem spatial : RegularZ r (fun x => Hyp.spatial (y x)) S :=
  t.fac.smul t.sp

theorem v : RegularZ r (fun x => Hyp.v (y x)) S :=
  r_cons (.const 0) ((t.fac.pow _).neg.smul t.sp)

theorem sharp : RegularZ r (fun x => Hyp.vsharp (y x)) S :=
  r_cons (.const 0) t.sp.neg

theorem clock {f : K → K} (h : RegularZ 0 f Set.univ) :
    RegularZ r (fun x => f (y x 0)) S :=
  h.comp (t.reg.apply 0) (fun _ _ => trivial)
    fun a ha b hb => by
      have g : High 0 (y b - y a) := t.slow a ha hb
      exact g.apply 0

theorem n : RegularZ r (fun x => Hyp.n (y x)) S :=
  r_pair (t.clock regularZ_cos) (t.clock regularZ_sin) t.spatial

theorem dn : RegularZ r (fun x => Hyp.dn (y x)) S := by
  refine .matrix fun a i => ?_
  let b : KV 4 := Pi.single i 1
  exact (r_pair
    ((t.clock regularZ_sin).neg.mul (.const (b 0)))
    ((t.clock regularZ_cos).mul (.const (b 0)))
    ((t.fac.smul (.const (tail b))).add ((t.v.apply i).smul t.sp))).apply a

theorem g : RegularZ r (fun x => Collar.g (y x)) S := by
  refine .matrix fun i j => ?_
  simp only [Collar.g, diagonal_apply]
  split_ifs
  · exact .const _
  · exact t.fac.pow _
  · exact .const _

end Road

theorem factor_ne (v : V3 K) : Collar.factor v ≠ 0 := by
  have : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  unfold Collar.factor
  positivity

theorem base_inv (E : Type) [Field E] [Algebra K E] (x : KV 4) :
    (FG.base E x)⁻¹ =
      (diagonal fun i => if i = 0 then -1 else (Collar.factor (tail x))⁻¹ ^ 2).map
        (algebraMap K E) := by
  apply inv_eq_left_inv
  rw [FG.base, ← Matrix.map_mul, Collar.g, diagonal_mul_diagonal]
  have e : (fun i : Fin 4 =>
      (if i = 0 then -1 else (Collar.factor (tail x))⁻¹ ^ 2) *
      (if i = 0 then -1 else Collar.factor (tail x) ^ 2)) = fun _ => 1 := by
    ext i
    split
    · simp
    · rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (factor_ne _))]
  rw [e, diagonal_one]
  exact Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

theorem g_inv (x : KV 4) : (Collar.g x)⁻¹ =
    diagonal fun i => if i = 0 then -1 else (Collar.factor (tail x))⁻¹ ^ 2 :=
  base_inv K x

theorem base_invc (x : KV 4) :
    (FG.base KC x)⁻¹ = ((Collar.g x)⁻¹).map (algebraMap K KC) := by
  rw [base_inv, g_inv]

theorem full_zero (x : KV 4) (W : R4 KC) : full x 0 W = WCart.disk x W := by
  have e : sch x (0 : M4 KC) = 0 := by simp [sch, EE.pair]
  have j : ricBlock x (0 : M4 KC) = 0 := by
    funext i j k l
    simp [ricBlock, e]
  simp [full, j]

theorem r_pull {A : X → M4 KC} {W : X → R4 KC}
    (h : RegularZ r A S) (k : RegularZ r W S) :
    RegularZ r (fun x => WCart.pull (A x) (W x)) S := by
  refine .pi fun i => .pi fun j => .pi fun l => .pi fun m => ?_
  unfold WCart.pull
  refine .sum fun a _ => .sum fun b _ => .sum fun c _ => .sum fun d _ => ?_
  exact ((((h.entry a i).mul (h.entry b j)).mul (h.entry c l)).mul
    (h.entry d m)).mul ((((k.apply a).apply b).apply c).apply d)

namespace Road
variable {y : X → KV 4} (t : Road r y S)
include t

theorem gInv : RegularZ r (fun x => (Collar.g (y x))⁻¹) S := by
  refine .matrix fun i j => ?_
  simp only [g_inv, diagonal_apply]
  split_ifs
  · exact .const _
  · exact t.facInv.pow _
  · exact .const _

theorem baseInv : RegularZ r (fun x => (FG.base KC (y x))⁻¹) S := by
  simp only [base_invc]
  exact r_zmat t.gInv

theorem disk {W : X → R4 KC} (h : RegularZ r W S) :
    RegularZ r (fun x => WCart.disk (y x) (W x)) S :=
  r_pull (r_zmat t.coframe) h

theorem push {A : X → M4 KC} (h : RegularZ r A S) :
    RegularZ r (fun x => WCart.push (y x) (A x)) S := by
  have e : RegularZ r (fun _ => Hyp.eta (F := KC)) S := .const _
  have p := r_mv e (r_zvec t.n)
  have q := r_mm (r_mm e (r_zmat t.dn)) t.baseInv
  have v := ((t.boundary.ofK.mul (.const (2 : KC)⁻¹)).smul' q).sub
    (r_vv p (r_zvec t.sharp))
  have b := r_mm (r_mm v h) (r_trans q)
  simp only [WCart.push, div_eq_mul_inv]
  exact b.sub (r_trans b)

theorem flux {W : X → R4 KC} (h : RegularZ r W S) :
    RegularZ r (fun x => fluxAt (y x) 0 (W x)) S := by
  refine .matrix fun k l => ?_
  simp only [fluxAt, full_zero, of_apply]
  exact t.push (.matrix fun i j => ((((t.disk h).apply i).apply j).apply k).apply l)

theorem pitch {b : X → Ambient} (h : RegularZ r b S) :
    RegularZ r (fun x => WCart.pitch (y x) (b x)) S :=
  r_mv (r_trans (r_zmat t.dn)) (r_mv h (r_zvec t.n))

theorem seed {a : X → Form1 KC} (h : RegularZ r a S) :
    RegularZ r (fun x => seedAt (y x) (a x)) S :=
  .matrix fun i j => ((t.pitch (h.apply i)).apply j).add ((t.pitch (h.apply j)).apply i)

end Road

theorem token_road {y : K → KV 4} (h : Arc y) (g : Price 0 (tail (y 0)))
    (d : ∀ a ∈ delta, High 0 (y a - y 0)) (r) :
    Road r (fun a : Token => y a.val) tokens where
  reg := token_regular h r
  price a ha := by
    rw [thick_tokens] at ha
    rw [← sub_add_cancel (y a.val) (y 0)]
    exact (d _ ha).price.ksp.add g
  slow a ha b hb := by
    obtain ⟨_,_,e⟩ := hb
    exact kBall_trans (d b.val (e.mpr ha)) (kBall_symm (d a.val ha))

/-! ## Order of frame coefficients -/

variable {p : ℝ}

section
variable {E m n : Type} [Prices E]

theorem p_cons {k : ℕ} {x : E} {v : Fin k → E} (h : Price p x) (g : Price p v) :
    Price p (Fin.cons (α := fun _ => E) x v) :=
  fun i => Fin.cases h (fun j => g j) i

theorem p_pair {x y : E} {v : V3 E} (h : Price p x) (k : Price p y) (g : Price p v) :
    Price p (Hyp.pair x y v) := p_cons h (p_cons k g)

theorem p_zvec {v : n → K} (h : Price p v) : Price p (algebraMap K KC ∘ v) :=
  fun i => (h.apply i).ofK

theorem p_zmat {A : Matrix m n K} (h : Price p A) :
    Price p (A.map (algebraMap K KC)) :=
  fun i j => (h.entry i j).ofK

variable [CommRing E] [PriceMul E] [PriceGroup E] [PriceOne E]

theorem p_border {B : M3 E} (h : Price 0 B) : Price 0 (Collar.border B) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact Price.one
  · exact Price.zero
  · exact Price.zero
  · exact h ..

theorem p_diag [DecidableEq n] {v : n → E} (h : Price p v) :
    Price p (diagonal v) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h i
  · exact Price.zero

theorem p_vv {u : m → E} {v : n → E} (h : Price 0 u) (k : Price 0 v) :
    Price 0 (vecMulVec u v) := by
  intro i j
  change Price 0 (u i * v j)
  simpa using (h.apply i).mul (k.apply j)

theorem p_eta : Price 0 (Hyp.eta (F := E)) :=
  p_diag (p_pair Price.one.neg Price.one.neg (fun _ => Price.one))

theorem p_eta4 : Price 0 (Hyp.η4 (F := E)) :=
  p_diag (p_cons Price.one.neg (fun _ => Price.one))

theorem p_single [DecidableEq n] (i : n) : Price 0 (Pi.single i 1 : n → E) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

end

theorem p_crossMat {v : V3 K} (h : Price 0 v) : Price 0 (Hyp.crossMat v) := by
  intro i j
  change Price 0 (Collar.spin v _ _)
  generalize hw : (Pi.single j 1 : V3 K) = w
  have k : Price 0 w := hw ▸ p_single _
  unfold Collar.spin
  split_ifs <;> zprice [h, k]

section
variable {y : KV 4} (h : Price 0 (tail y))
include h

theorem p_z : Price 0 (z y) :=
  (factor_price h).price.sub .one

theorem p_axes : Price 0 (Hyp.axes y) := by
  have g : Price 0 (Collar.nn (tail y)) := p_vv h h
  unfold Hyp.axes
  zprice [p_z h, factor_price h, g, p_crossMat h]

theorem p_frame : Price 0 (Hyp.frame y) := by
  apply p_border
  zprice [factor_price h, p_axes h]

theorem p_coframe : Price 0 (Hyp.coframe y) := by
  apply p_border
  zprice [factor_price h, p_axes h]

theorem p_spatial : Price 0 (Hyp.spatial y) := by
  unfold Hyp.spatial
  zprice [factor_price h, h]

theorem p_v : Price 0 (Hyp.v y) := by
  apply p_cons Price.zero
  zprice [factor_price h, h]

theorem p_sharp : Price 0 (Hyp.vsharp y) := p_cons Price.zero h.neg

theorem p_n : Price 0 (Hyp.n y) := by
  simp only [Hyp.n, cos_zoom, sin_zoom]
  exact p_pair (by zprice []) (by zprice []) (p_spatial h)

private theorem p_dn_aux {b : KV 4} (k : Price 0 b) (i : Fin 4) :
    Price 0 (Hyp.pair (-K.sin (y 0) * b 0) (K.cos (y 0) * b 0)
      (Collar.factor (tail y) • tail b + Hyp.v y i • tail y)) := by
  have g : Price 0 (tail b) := k.ksp
  apply p_pair (by zprice [k]) (by zprice [k])
  zprice [factor_price h, h, g, (p_v h).apply i]

theorem p_dn : Price 0 (Hyp.dn y) :=
  fun a i => p_dn_aux h (p_single i) i a

theorem p_g : Price 0 (Collar.g y) := by
  apply p_diag
  refine show ∀ i, Price 0 _ from ?_
  intro i
  split <;> zprice [factor_price h]

theorem p_gInv : Price 0 (Collar.g y)⁻¹ := by
  rw [g_inv]
  apply p_diag
  refine show ∀ i, Price 0 _ from ?_
  intro i
  split <;> zprice [factor_price h]

theorem p_baseInv : Price 0 (FG.base KC y)⁻¹ := by
  rw [base_invc]
  exact p_zmat (p_gInv h)

theorem p_pitch {b : Ambient} (k : Price p b) : Price p (pitch y b) := by
  unfold pitch
  zprice [p_zmat (p_dn h), k, p_zvec (p_n h)]

theorem p_push {A : M4 KC} (k : Price p A) : Price p (WCart.push y A) := by
  have e := p_eta (E := KC)
  have n : Price 0 (Hyp.eta *ᵥ (algebraMap K KC ∘ Hyp.n y)) := by
    zprice [e, p_zvec (p_n h)]
  have u : Price 0
      (Hyp.eta (F := KC) * (Hyp.dn y).map (algebraMap K KC) * (FG.base KC y)⁻¹) := by
    zprice [e, p_zmat (p_dn h), p_baseInv h]
  have cz : Price 0 (algebraMap K KC (z y)) := (p_z h).ofK
  simp only [WCart.push]
  zprice [cz, u, p_vv n (p_zvec (p_sharp h)), k]

end

theorem p_pull {A : M4 KC} (h : Price 0 A) {W : R4 KC} (k : Price p W) :
    Price p (WCart.pull A W) := by
  intro i j l m
  change Price p (WCart.pull A W i j l m)
  unfold WCart.pull
  refine .sum fun a _ => .sum fun b _ => .sum fun c _ => .sum fun d _ => ?_
  zprice [h, (((k.apply a).apply b).apply c).apply d]

theorem p_disk {y : KV 4} (h : Price 0 (tail y)) {W : R4 KC} (k : Price p W) :
    Price p (WCart.disk y W) := p_pull (p_zmat (p_coframe h)) k

theorem p_flux {y : KV 4} (h : Price 0 (tail y)) {W : R4 KC} (k : Price p W) :
    Price p (fluxAt y 0 W) := by
  simp only [fluxAt, full_zero]
  exact fun i j => p_push h (fun a b => p_disk h k a b i j)

theorem p_biv {a b : V3 KC} (h : Price p a) (k : Price p b) :
    Price p (biv a b) := by
  refine show ∀ i j, Price p (biv a b i j) from ?_
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [biv, Fin.cases_zero, Fin.cases_succ]
  · exact .zero
  · exact h _
  · exact (h.apply _).neg
  · split_ifs <;> zprice [k]

theorem p_pack {e b : M3 KC} (h : Price p e) (k : Price p b) :
    Price p (WCart.pack e b) :=
  fun i j l m => p_biv
    (fun a => p_biv (h a) (k a) l m)
    (fun a => p_biv (k a) (Price.neg (h a)) l m) i j

theorem p_both {C D : M3 KC} (h : Price p C) (k : Price p D) :
    Price p (both KC.I C D) := by
  apply p_pack <;> zprice [h, k]

/-! ## Gain in taking the compact seed

`pitch y` applied to horizontal flux at y is zero. Applied to the
infinitesimal time rotation of that flux it picks off curvature
times z. Near the wall we will also need these estimates with
the evaluation point displaced (in the patch integral).
-/

section
variable {A B : Type} [Reps A B] [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] {f : KV 4 → A}

/-- Schwarz estimate on the deck. -/
theorem slide_price (hf : RegularZ 0 f deck)
    (hp : ∀ y ∈ deck, Price p (f y)) {x y : KV 4} (hx : x ∈ deck)
    (hr : 0 < r) (hd : Price r (y - x)) :
    Price (p + r) (f y - f x) := by
  have h : Hol f (disc 0 x) := hf.hol x hx
  simpa using h.price_sub_disc (fun _ h => hp _ (deck_close hx h))
    (hd.high hr) mem_disc_self hd

end

abbrev cc := algebraMap K KC
abbrev cap (x : KV 4) := cc ∘ Hyp.n x
abbrev rod (x : KV 4) := (Hyp.dn x).map cc
abbrev sky (x : KV 4) (W : R4 KC) := fluxAt x 0 W

variable [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]

theorem taylor_cap {x y : KV 4} (hx : x ∈ deck) (hr : 0 < r) (hd : Price r (y - x)) :
    Price (2*r) (cap y - cap x - rod x *ᵥ (cc ∘ (y-x))) := by
  have a : Hol Hyp.n (disc 0 x) := (Road.deck_id le_rfl).n.hol x hx
  have b : nice Hyp.n x := ⟨_, a⟩
  have e (v) : difZ Hyp.n x v = Hyp.dn x *ᵥ v := by
    rw [difZ_eq_sum_D b, ← Hyp.jac_n]
    funext i
    rw [Finset.sum_apply]
    unfold mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    exact congrArg (v j * ·) ((Hyp.nice_n x).difZ_D j i)
  have t := a.price_sub_difZ_disc
    (fun _ h => p_n (deck_price (deck_close hx h))) (hd.high hr) hd
  rw [zero_add, sub_zero, e] at t
  intro i
  have h := (p_zvec t).apply i
  simp only [Function.comp_apply, Pi.sub_apply, map_sub, RingHom.map_mulVec] at h
  exact h

theorem pitch_zero {W} (hw : IsW W) (x : KV 4) (i j) :
    pitch x (sky x W i j) = 0 := by
  unfold pitch sky
  rw [(fluxAt_valid x 0 hw).2.1, mulVec_zero]

/-- Near the wall pitch of a nearby flux gains two orders.
Indeed, its first order term carries a factor z. -/
theorem pitch_near {x y : KV 4} (hx : x ∈ deck) (hr : 0 < r)
    (hd : Price r (y - x)) (hz : Price r (z x)) {W}
    (hw : IsW W) (k : Price p W) (i j) :
    Price (p + 2*r) (pitch y (sky x W i j)) := by
  have s := deck_price hx
  have t := deck_price (deck_close hx (hd.high hr))
  let F := sky x W i j
  let v := cc ∘ (y-x)
  let b := cap y - cap x - rod x *ᵥ v
  have hf : Price p F := (p_flux s k).entry i j
  have hv : Price r v := p_zvec hd
  have hb : Price (2*r) b := taylor_cap hx hr hd
  have px : Price 0 (rod x) := p_zmat (p_dn s)
  have py : Price 0 (rod y) := p_zmat (p_dn t)
  have pr : Price r (rod y - rod x) := by
    have g := slide_price (r_zmat (Road.deck_id le_rfl).dn)
      (fun _ h => p_zmat (p_dn (deck_price h))) hx hr hd
    rwa [zero_add] at g
  have e := fluxAt_valid x 0 hw
  have hzero : F *ᵥ cap x = 0 := e.2.1 i j
  have gain : Price (r + p) ((rod x)ᵀ * F * rod x) := by
    have ee := e.2.2 i j
    simp only [full_zero] at ee
    change (rod x)ᵀ * F * rod x = _ at ee
    rw [ee]
    exact hz.smul fun a c => p_disk s k a c i j
  change Price _ ((rod y)ᵀ *ᵥ (F *ᵥ cap y))
  rw [show cap y = cap x + (b + _) from
        (by rw [show b + rod x *ᵥ v = _ from sub_add_cancel .., add_sub_cancel]),
    mulVec_add, hzero, zero_add, mulVec_add, mulVec_add]
  refine .add (by zprice [py, hf, hb]) ?_
  rw [← sub_add_cancel (rod y) (rod x), transpose_add, add_mulVec]
  refine .add (by zprice [pr, hf, px, hv]) ?_
  rw [mulVec_mulVec, mulVec_mulVec]
  zprice [gain, hv]

/-- Infinitesimal time rotation J. Spins ambient two-forms by
S ↦ J S − S J (absolute matrix indices). This is the geometric
term to add when differentiating frame data in the Cartan flux. -/
def wheel : Ambient := single 1 0 1 - single 0 1 1

def crank : Ambient →ₗ[KC] Ambient where
  toFun S := wheel * S - S * wheel
  map_add' := by intros; rw [mul_add, add_mul]; abel
  map_smul' := by intros; simp [smul_sub]

theorem crank_def (S) : crank S = wheel * S - S * wheel := rfl

theorem wheel_skew : wheelᵀ = -wheel := by simp [wheel]

theorem wheel_price : Price 0 wheel := by
  intro i j
  simp only [wheel, Matrix.sub_apply, single, of_apply]
  split_ifs <;> zprice []

theorem crank_price {S} (h : Price p S) : Price p (crank S) := by
  rw [crank_def]
  zprice [wheel_price, h]

theorem crank_skew {S} (h : Skew S) : Skew (crank S) := by
  unfold Skew
  rw [crank_def, transpose_sub, transpose_mul, transpose_mul, h, wheel_skew]
  simp

theorem wheel_cube : wheel * wheel * wheel = -wheel := by
  simp [wheel, Matrix.mul_sub, Matrix.sub_mul, single_mul_single_same,
    single_mul_single_of_ne]
  abel

private theorem wheel_pair {S} (h : Skew S) :
    wheel * S * wheel = S 0 1 • wheel := by
  have e (i j) : S i j = -S j i := congrFun (congrArg (fun M : Ambient => M j) h) i
  have d (i) : S i i = 0 := by linear_combination (e i i) / 2
  simp [wheel, Matrix.mul_sub, Matrix.sub_mul, single_mul_mul_single,
    smul_sub, smul_single, d, e 1 0]
  rw [← single_neg, ← sub_eq_add_neg]

theorem crank_cube {S} (h : Skew S) :
    crank (crank (crank S)) = -crank S := by
  calc
    _ = wheel * wheel * wheel * S - S * (wheel * wheel * wheel)
          - 3 • crank (wheel * S * wheel) := by
      simp only [crank_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    _ = _ := by rw [wheel_pair h, wheel_cube, map_smul, crank_def, crank_def]; simp; abel

theorem wheel_cap (x : KV 4) :
    wheel *ᵥ cap x = rod x *ᵥ (Pi.single 0 1) := by
  rw [wheel, sub_mulVec, single_mulVec_eq, single_mulVec_eq]
  rw [mulVec_single_one]
  have e : tail (Pi.single 0 1 : KV 4) = 0 := by ext; simp [tail]
  have g : Hyp.v x 0 = 0 := rfl
  funext i
  simp [rod, Hyp.dn, e, g]
  induction i using Fin.cases
  · change _ = cc (-Circle.sin (x 0))
    simp
    rfl
  · rename_i i
    induction i using Fin.cases
    · change _ = cc (Circle.cos (x 0))
      simp
      rfl
    · change _ = cc 0
      simp [Pi.single_apply]
      intro h
      exact absurd (Fin.succ_injective _ (show _ = (0 : Fin 4).succ from h))
        (Fin.succ_ne_zero _)

theorem pitch_crank {W} (hw : IsW W) (x : KV 4) (i j a) :
    pitch x (crank (sky x W i j)) a = -(z x • WCart.disk x W a 0 i j) := by
  have e := fluxAt_valid x 0 hw
  have hz : sky x W i j *ᵥ cap x = 0 := e.2.1 i j
  have et := e.2.2 i j
  simp only [full_zero] at et
  change (rod x)ᵀ * sky x W i j * rod x = _ at et
  change ((rod x)ᵀ *ᵥ (crank _ *ᵥ cap x)) a = _
  rw [crank_def, sub_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_sub,
    ← mulVec_mulVec, wheel_cap, mulVec_neg, mulVec_mulVec, mulVec_mulVec, et,
    mulVec_single_one]
  rfl

/-- Twice electric block, in disk coordinates (both indices lowered). -/
def flash (x : KV 4) (W : R4 KC) : M4 KC :=
  let A := (Hyp.coframe x).map cc
  Aᵀ * (2 • of fun i j => W 0 i 0 j) * A

theorem flash_symm {W} (hw : IsW W) (x : KV 4) : (flash x W).IsSymm := by
  have e : (of fun i j => W 0 i 0 j).IsSymm := by
    unfold Matrix.IsSymm
    exact Matrix.ext fun i j => hw.swap 0 j 0 i
  unfold Matrix.IsSymm flash
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_smul, e, Matrix.mul_assoc]

theorem cfrm_zero (x : KV 4) (i) :
    (Hyp.coframe x).map cc i 0 = if i = 0 then 1 else 0 := by
  induction i using Fin.cases
  · exact _root_.map_one cc
  · rw [ite_eq_right (Fin.succ_ne_zero _)]; exact _root_.map_zero cc

theorem disk_elec_neg {W} (hw : IsW W) (x : KV 4) (i j) :
    flash x W i j = 2 * -WCart.disk x W i 0 0 j := by
  simp only [WCart.disk, WCart.pull, cfrm_zero, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  simp only [flash, Matrix.mul_assoc, mul_apply, transpose_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_apply, of_apply, two_smul, hw.skew₁ 0 a]
  unfold cc
  ring

theorem p_flash {x : KV 4} (h : Price 0 (tail x)) {W} (k : Price p W) :
    Price p (flash x W) := by
  have e : Price p (of fun i j => W 0 i 0 j) := fun i j => k 0 i 0 j
  simp only [flash, two_smul, cc]
  generalize (of fun i j => W 0 i 0 j) = A at *
  zprice [e, p_zmat (p_coframe h)]

theorem seed_plain {W} (hw : IsW W) (x : KV 4) :
    seedAt x (sky x W 0) = 0 := by
  ext i j : 1
  simp [seedAt, pitch_zero hw]

theorem seed_crank {W} (hw : IsW W) (x : KV 4) :
    seedAt x (fun i => crank (sky x W 0 i)) = z x • flash x W := by
  ext i j : 1
  simp only [seedAt, of_apply, Matrix.smul_apply, pitch_crank hw, ← smul_neg, ← smul_add]
  congr 1
  linear_combination -(disk_elec_neg hw x j i) / 2 - (disk_elec_neg hw x i j) / 2
    + ((flash_symm hw x).apply i j) / 2

theorem pitch_crank_near {x y : KV 4} (hx : x ∈ deck) (hr : 0 < r)
    (hd : Price r (y - x)) (hz : Price r (z x)) {W}
    (hw : IsW W) (k : Price p W) (i j) :
    Price (r+p) (pitch y (crank (sky x W i j))) := by
  have g := deck_price hx
  have hb := crank_price ((p_flux g k).entry i j)
  have h0 : Price (r+p) (pitch x (crank (sky x W i j))) := by
    refine show ∀ a, Price (r+p) _ from ?_
    intro a
    rw [pitch_crank hw]
    exact (hz.smul (Price.apply (p_disk g k a 0 i) j)).neg
  have h := slide_price
    ((Road.deck_id le_rfl).pitch (.const (crank (sky x W i j))))
    (fun _ h => p_pitch (deck_price h) hb) hx hr hd
  rw [add_comm] at h
  rw [← sub_add_cancel (pitch y _) (pitch x _)]
  exact h.add h0

theorem p_seed {x : KV 4} (h : Price 0 (tail x)) {a : Form1 KC}
    (k : Price p a) : Price p (seedAt x a) :=
  fun i j => ((p_pitch h (k.apply i)).apply j).add ((p_pitch h (k.apply j)).apply i)

theorem seed_symm (x : KV 4) (a : Form1 KC) : (seedAt x a).IsSymm :=
  Matrix.ext fun _ _ => add_comm _ _

/-- `pitch` as a linear map. -/
def horn (x : KV 4) : Ambient →ₗ[KC] V4 KC where
  toFun := pitch x
  map_add' := by intros; simp [pitch, add_mulVec, mulVec_add]
  map_smul' := by intros; simp [pitch, smul_mulVec, mulVec_smul]

/-! ## Time rotation

We want a *frame* time primitive, but our actual primitive lives in the
ambient space. Differentiating the ambient coefficient introduces a
commutator with J (and so the needed energy inverses also involve small
constant shifts). Here we establish this derivative rule with no
regularity assumptions other than the one derivative of frame data.
-/

abbrev roll (t : K) := (Hyp.rot t (1 : M3 K)).map cc

theorem transform_one (t : K) (x : KV 4) :
    Hyp.transform t 1 x = x + slide t := by
  unfold Hyp.transform
  rw [one_mulVec]
  funext i
  induction i using Fin.cases
  · rfl
  · exact (add_zero _).symm

theorem frm_one (x : KV 4) : Hyp.frameRot 1 x = 1 := by
  rw [Hyp.frameRot, transform_one, slide_zero, add_zero, Collar.border_one, mul_one,
    Hyp.co_frame]

theorem cc_one (m) : (1 : KMat m m).map cc = 1 :=
  Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

theorem pull2_one (B : Ambient) (F : Form2 KC) (i j) :
    pull2 1 B F i j = Bᵀ * F i j * B := by
  simp [pull2, eval2, Matrix.one_apply]

theorem slide_sky (x : KV 4) (t) (W) (i j) :
    sky (x + slide t) W i j =
    (roll (-t))ᵀ * sky x W i j * roll (-t) := by
  have e : x + slide t + slide (-t) = x := by
    rw [add_assoc]
    change x + (ktx t 0 + ktx (-t) 0) = _
    rw [← ktx_add, add_neg_cancel, add_zero, ktx_zero_zero, add_zero]
  have h := fluxAt_pull (-t) (x + slide t) 0 W (R := 1) (by simp)
  dsimp only at h
  rw [transform_one, e, Collar.border_one, frm_one, cc_one, WCart.pull_one,
      mul_zero, zero_mul] at h
  unfold sky
  rw [h, pull2_one]

def band : Ambient := single 0 0 1 + single 1 1 1

theorem roll_eq (t : K) :
    roll t = 1 + (K.cos t - 1) • band + K.sin t • wheel := by
  ext i j : 1
  simp only [roll, band, wheel, Hyp.rot, Matrix.add_apply, Matrix.smul_apply, map_apply,
    of_apply, cos_zoom, sin_zoom]
  have cases5 (a : Fin 5) : a = 0 ∨ a = (0 : Fin 4).succ ∨ ∃ b : Fin 3, a = b.succ.succ :=
    Fin.cases (.inl rfl) (Fin.cases (.inr (.inl rfl)) (fun b => .inr (.inr ⟨b,rfl⟩))) a
  have ne (k : Fin 3) : k.succ.succ ≠ 1 :=
    fun e => Fin.succ_ne_zero k (Fin.succ_injective _ e)
  rcases cases5 i with rfl|rfl|⟨i,rfl⟩ <;> rcases cases5 j with rfl|rfl|⟨j,rfl⟩ <;>
    simp only [Hyp.pair, put, Fin.cons_zero, Fin.cons_succ] <;>
    simp [Matrix.one_apply, single, Algebra.smul_def, cc, ne,
      eq_comm (a := (0 : Fin 5)), (ne _).symm]

theorem roll_zero : roll 0 = 1 := by simp [roll_eq]

theorem roll_dif : HasDifZ (fun t => roll (-t)) 0 1 (-wheel) := by
  simp only [roll_eq]
  have h := (HasDifZ.id (x := (0 : K)) (v := 1)).neg
  have c := ((h.cos.sub (.const 1)).smul (.const band))
  simpa using ((HasDifZ.const (1 : Ambient)).add c).add (h.sin.smul (.const wheel))

def skyLin (x : KV 4) : R4 KC →ₗ[KC] Form2 KC where
  toFun := sky x
  map_add' a b := by simpa [sky] using fluxAt_add x 0 0 a b
  map_smul' c a := by simpa [sky] using fluxAt_smul x c 0 a

def rayLin (x : KV 4) (i j : Fin 4) : R4 KC →ₗ[KC] Ambient where
  toFun W := skyLin x W i j
  map_add' a b := by rw [_root_.map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

theorem sky_dif {W : K → R4 KC} {V} (h : HasDifZ W 0 1 V) (x : KV 4) (i j) :
    HasDifZ (fun t => sky (x + slide t) (W t) i j) 0 1
      (sky x V i j + crank (sky x (W 0) i j)) := by
  have ht : HasDifZ (fun t => (roll (-t))ᵀ) 0 1 (-wheel)ᵀ :=
    by
      have d := roll_dif.linear (transposeLinearEquiv _ _ K KC).toLinearMap
      exact d
  have g : HasDifZ (fun t => sky x (W t) i j) 0 1 (sky x V i j) :=
    by
      have d := h.linear ((rayLin x i j).restrictScalars K)
      exact d
  have d := (ht.mul g).mul roll_dif
  simp only [slide_sky, crank_def]
  refine d.congr_value ?_
  simp [roll_zero, wheel_skew]
  abel

/-! ## Two chiral blocks -/

abbrev twin := both KC.I
abbrev panes := M3 KC × M3 KC

def twinLin : panes →ₗ[KC] R4 KC where
  toFun x := twin x.1 x.2
  map_add' _ _ := both_add ..
  map_smul' _ _ := both_smul ..

theorem r_twin {f g : X → M3 KC} (h : RegularZ r f S) (k : RegularZ r g S) :
    RegularZ r (fun x => twin (f x) (g x)) S := by
  have d := (h.pair k).linear (twinLin.restrictScalars K)
  exact d

def panel : M3 KC →ₗ[KC] M4 KC where
  toFun := Collar.block 0 0 0
  map_add' a b := by
    ext i j : 1
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · rfl
  map_smul' c a := by
    ext i j : 1
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (mul_zero c).symm
    · exact (mul_zero c).symm
    · exact (mul_zero c).symm
    · rfl

theorem p_panel {C} (h : Price p C) : Price p (panel C) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact Price.zero
  · exact Price.zero
  · exact Price.zero
  · exact h ..

theorem flash_twin (x : KV 4) (C D) :
    flash x (twin C D) =
      ((Hyp.coframe x).map cc)ᵀ * panel (C+D) * (Hyp.coframe x).map cc := by
  have e : (of fun i j => twin C D 0 i 0 j) =
      panel ((2 : KC)⁻¹ • (C+D)) := by
    ext i j : 1
    induction i using Fin.cases <;> induction j using Fin.cases <;> rfl
  unfold flash
  rw [e, map_smul, two_smul, ← add_smul, show (2 : KC)⁻¹ + _ = 1 by norm_num, one_smul]

end

/-!
# From chiral data to the seed metric

First we suppose there's a good primitive of the flux (`Anchorage`).
This produces a regular normal-gauge seed, solving both the field equation
and prescribed curvature. Next we construct explicit time primitives
using the energy derivative rule. The flux primitive is then given as in
`Mantle`; uniqueness/gauge coherence isn't needed.

This file is for fixed data; we only need family arguments for regularity
(which follows from the fixed formula).
-/

open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

open Matrix Filter

variable {r : ℝ}

structure Sail (r : ℝ) (W : KV 4 → R4 KC) : Prop where
  nonneg : 0 ≤ r
  reg : RegularZ r W deck
  periodic (x) : W (x + slide τ) = W x
  alg (x) : IsW (W x)
  mirror (x : KV 4) (hz : z x = 0) : Reflects (cc ∘ tail x) (W x)
  pos (x) (hx : x ∈ kTube) : ChiralEq KC.I 0 W x
  neg (x) (hx : x ∈ kTube) : ChiralEq (-KC.I) 0 W x

abbrev rain (W : KV 4 → R4 KC) : Orb := flux 0 W

variable {W : KV 4 → R4 KC} {x : KV 4}

variable [Collar.Theory]

theorem tube_z : x ∈ kTube ↔ 0 ≤ z x := kTube_iff x

theorem side_tube : ∀ᶠ y in FG.side x, y ∈ kTube :=
  FG.side_pos.mono fun _ h => tube_z.mpr h.le

theorem rim_z (t : K) {w : KV 3} (hw : w ⬝ᵥ w = 1) : z (ktx t w) = 0 := by
  change Collar.factor w - 1 = 0
  rw [Collar.factor, hw]
  norm_num

private theorem nil_symm : FG.SymSide (0 : Disk K KC) x :=
  ⟨fun _ _ => nice_const 0, Eventually.of_forall fun _ => transpose_zero⟩

private theorem nil_div : WAction.divC z (FG.base KC) 0 x = 0 := by
  funext i
  simp [WAction.divC, EE.pair, EE.Spot.divCov, EE.divCov, EE.nabla, EE.Spot.dm, D_const]

private theorem roll_tau : roll (-τ) = 1 := by
  simp [roll_eq, τ, two_mul, K.cos_add, K.sin_add]

theorem Sail.nice (h : Sail r W) (hx : x ∈ deck) : niceR W x :=
  fun i j k l => hol_mem ((((h.reg.apply i).apply j).apply k).apply l) hx

theorem Sail.vessel (h : Sail r W) : Vessel r (rain W) where
  reg := (Road.deck_id h.nonneg).flux h.reg
  periodic {x} _ := by
    change sky (x+_) (W _) = sky x (W x)
    ext i j : 1
    rw [h.periodic, slide_sky, roll_tau, transpose_one, one_mul, mul_one]
  skew {x} _ := (fluxAt_valid x 0 (h.alg x)).1
  tangential t w hw v hv := by
    have z0 := rim_z t hw
    exact trace_tangential (fluxAt_trace 0 z0 (h.alg _) (h.mirror _ z0)) v hv
  closed hx :=
    closed_flux (tube_z.mp hx) nil_symm (Eventually.of_forall fun _ => nil_div)
      (h.nice (subset_kThick hx)) (Eventually.of_forall h.alg) KC.I_sq
      (side_tube.mono h.pos) (side_tube.mono h.neg)

section
variable {a : KV 4 → Form1 KC}

private theorem anch_nice (g : Anchorage r (rain W) a) (hx : x ∈ deck) : nice1 a x :=
  fun i j k => hol_mem ((g.reg.apply i).entry j k) hx

theorem seed_eq (h : Sail r W) (g : Anchorage r (rain W) a) (hx : x ∈ kTube) :
    WAction.dB z (FG.base KC) (seed a) x = 0 ∧
    curvature (seed a) x = z x • WCart.disk x (W x) := by
  simpa only [Pi.zero_apply, smul_zero] using
    seed_solves (tube_z.mp hx) (anch_nice g (subset_kThick hx)) nil_symm
      (h.nice (subset_kThick hx)) (side_tube.mono fun _ e => g.skew (subset_kThick e))
      (Eventually.of_forall h.alg) (side_tube.mono fun _ e => g.eqn e)

theorem seed_wall (g : Anchorage r (rain W) a) (t : K) {w} (hw : w ⬝ᵥ w = 1) :
    seed a (ktx t w) = 0 := by
  simp [seed, g.wall t hw]

end

/-! ## Radial gauge

The radial segment used to propagate the gauge is price-open tiny.
All coefficients are analytic across its endpoint. We can therefore
propagate the obstruction by its scalar derivative from its wall value.
We track the uniform size of the radial neighborhood (the same cost r)
because we will also need to aggregate metrics.
-/

theorem const_disc {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] {f : K → A} {s t : K} (h : Hol f (disc r s))
    (e : ∀ᶠ z in nhdsZ s, difZ f z 1 = 0) (ht : t ∈ disc r s) : f t = f s := by
  have d := (h.hol_difZ_const (.disc ..) 1).eqOn_disc_of_eventuallyEq (.const 0) e
  let g (a : K) := s + a * mon r
  have m : Set.MapsTo g delta (disc r s) := by
    intro a ha
    unfold g
    change High r _
    rw [add_sub_cancel_left]
    zprice [ha]
  have hg : Arc g := .add (.const _) (.mul .id (.const _))
  have dh (z) (hz : z ∈ delta) : difZ (fun a => f (g a)) z 1 = 0 := by
    have hf : HolAt f (g z) := ⟨_, h.center (m hz)⟩
    rw [(hf.hasDifZ_comp ((hg.atZ hz).hasDifZ 1)).difZ, hf.difZ_eq_smul,
        show difZ f (g z) 1 = 0 from d (m hz), smul_zero]
  have ha : (t-s) / mon r ∈ delta := by zprice [ht]
  simpa [g, div_mul_cancel₀ _ (mon_pos r).ne'] using (h hg m).eq_of_difZ_zero dh ha

theorem z_wallDist (y : KV 4) :
    z y * (1 + tail y ⬝ᵥ tail y) = -wallDist y := by
  have h : 0 ≤ tail y ⬝ᵥ tail y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  unfold z Collar.factor wallDist
  rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
  ring

theorem high_z_iff (hx : x ∈ deck) :
    High r (z x) ↔ High r (wallDist x) := by
  zprice [z_wallDist x, denom_price (deck_price hx)]

theorem high_z_rad (hx : x ∈ deck) (hz : High r (z x)) :
    High r (krad (tail x) - 1) := by
  have e : (krad (tail x)-1)*(krad (tail x)+1) = wallDist x := by
    rw [wallDist, ← krad_sq]; ring
  zprice +sign [e, krad_nonneg (tail x), (high_z_iff hx).mp hz]

theorem high_z_eventually (hx : x ∈ deck) (hz : High r (z x)) :
    ∀ᶠ y in hood x, High r (z y) := by
  have e : ∀ᶠ y in hood x, High r (y-x) := ⟨r, fun _ h => h⟩
  filter_upwards [e, deck_mem hx] with y hy h
  rw [high_z_iff h, ← sub_add_cancel (wallDist y) (wallDist x)]
  exact (high_wallDist hx h hy).add ((high_z_iff hx).mp hz)

section
variable {a : KV 4 → Form1 KC} {w : KV 3} {s : K}

theorem radial_streak (hx : x ∈ deck) (hz : High r (z x)) :
    ∃ t w s, w ⬝ᵥ w = 1 ∧ High r (s-1) ∧ x = streak t w s := by
  refine ⟨x 0, _, _, (KSph.toSph (tail x)).property, high_z_rad hx hz, ?_⟩
  rw [streak, KSph.krad_smul_toSph]
  exact (Collar.put_tail _).symm

theorem anch_rad (g : Anchorage r (rain W) a) (hx : x ∈ deck) (hz : High r (z x)) :
    Radial a x := by
  obtain ⟨t,w,s,hw,hs,rfl⟩ := radial_streak hx hz
  exact g.radial t hw hs

private theorem unit_price (hw : w ⬝ᵥ w = 1) :
    Price 0 w :=
  price_kTube (wall_tube 0 hw)

private theorem streak_disc (t) (hw : w ⬝ᵥ w = 1) :
    Set.MapsTo (streak t w) (disc r 1) (disc r (ktx t w)) := by
  intro s hs
  rw [show ktx t w = streak t w 1 from by simp [streak]]
  change High r _
  rw [streak_sub]
  have h : Price 0 (ktx 0 w) := p_cons Price.zero (unit_price hw)
  zprice [hs, h]

private theorem streak_reg {t : K} {w : KV 3} :
    RegularZ r (streak t w) {1} :=
  r_cons (.const _) (RegularZ.id'.smul (.const _))

private theorem skew_hol (hr : 0 ≤ r) (g : Anchorage r (rain W) a)
    (t) (hw : w ⬝ᵥ w = 1) (v) :
    Hol (skewConst a t w v) (disc r 1) := by
  have m : Set.MapsTo (streak t w) {1} deck :=
    Set.mapsTo_singleton.mpr (streak_deck t hw mem_disc_self)
  have d : ∀ s ∈ ({1} : Set K), Set.MapsTo (streak t w) (kBall r s)
      (kBall r (streak t w s)) := by
    rintro _ rfl
    rw [show streak t w 1 = ktx t w from by simp [streak]]
    exact streak_disc t hw
  have ha := g.reg.comp streak_reg m d
  have hn := r_zvec ((Road.deck_id hr).n.comp streak_reg m d)
  have hA : RegularZ r
      (fun s => eval1 (a (streak t w s)) (streak (v 0) (tail v) s)) {1} := by
    unfold eval1
    exact .sum fun i _ => (streak_reg.apply i).smul (ha.apply i)
  have hs : RegularZ r (skewConst a t w v) {1} := by
    unfold skewConst dotProduct
    exact .sum fun i _ => (RegularZ.const _).mul ((r_mv hA hn).apply i)
  exact hs.hol 1 rfl

private theorem streak_pos (hr : 0 ≤ r) (hs : High r (s-1)) : 0 < s := by
  have : |s-1| < 1 := by zprice +sign [hr, hs]
  exact sub_lt_sub_iff_right 1 |>.mp (by simpa using (abs_lt.mp this).1)

private theorem streak_in (t) (hw : w ⬝ᵥ w = 1) (h₀ : 0 < s) (h₁ : s ≤ 1) :
    streak t w s ∈ kTube := by
  change (s • w) ⬝ᵥ (s • w) ≤ 1
  rw [smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, mul_one]
  exact (mul_le_of_le_one_left h₀.le h₁).trans h₁

private theorem skew_deriv_nil (h : Sail r W) (g : Anchorage r (rain W) a)
    (t) (hw : w ⬝ᵥ w = 1) (hs : High r (s-1)) (h₁ : s < 1) (v) :
    difZ (skewConst a t w v) s 1 = 0 := by
  have h₀ := streak_pos h.nonneg hs
  have hx := streak_in t hw h₀ h₁.le
  have hy : streak t w s ∈ deck := subset_kThick hx
  have hz : High r (z (streak t w s)) := by
    rw [high_z_iff hy]
    have hm := high_wallDist (subset_kThick (wall_tube t hw)) hy (streak_disc t hw hs)
    rwa [show wallDist (ktx t w) = 0 by exact sub_eq_zero.mpr hw, sub_zero] at hm
  have rad : ∀ᶠ y in hood (streak t w s), Radial a y := by
    filter_upwards [deck_mem hy, high_z_eventually hy hz] with y
    exact anch_rad g
  have ho : Horizontal (streak t w s) (d1 a (streak t w s)) := by
    rw [g.eqn hx]
    exact (fluxAt_valid _ _ (h.alg _)).2.1
  rw [← dot_zoom]
  exact skewConst_deriv h₀ h₁ hw (anch_nice g hy) (g.skew hy) ho rad v

private theorem skew_nil (h : Sail r W) (g : Anchorage r (rain W) a)
    (t) (hw : w ⬝ᵥ w = 1) (hs : High r (s-1)) (v) :
    skewConst a t w v s = 0 := by
  let b := 1 - mon (r+1)
  have hb : b ∈ disc r 1 := by
    change High _ (_ - _)
    unfold b
    rw [sub_right_comm, sub_self]
    zprice []
  have d : ∀ᶠ q in nhdsZ b, difZ (skewConst a t w v) q 1 = 0 := by
    refine ⟨r+1, ?_⟩
    intro q hq
    change High (r+1) (q-b) at hq
    have lt : q-b < mon (r+1) := by zprice +sign [hq]
    apply skew_deriv_nil h g t hw (disc_subset hb (by zprice [hq])) _ v
    unfold b at lt
    rwa [sub_lt_iff_lt_add, add_sub_cancel] at lt
  have hd := (skew_hol h.nonneg g t hw v).center hb
  have h1 : (1:K) ∈ disc r b := kBall_symm hb
  rw [const_disc hd d (disc_subset h1 hs), ← const_disc hd d h1]
  have e : a (put t w) = 0 := g.wall t hw
  simp [skewConst, e, eval1]

theorem seed_rad (h : Sail r W) (g : Anchorage r (rain W) a)
    (hx : x ∈ deck) (hz : High r (z x)) :
    FG.RadialVar (seed a) x := by
  obtain ⟨t,w,s,hw,hs,rfl⟩ := radial_streak hx hz
  exact seed_radial (streak_pos h.nonneg hs) hw (g.radial t hw hs) (skew_nil h g t hw hs)

end

/-- The metric specification to use before taking real parts. -/
structure Hull (r : ℝ) (W : KV 4 → R4 KC) (h : Disk K KC) : Prop where
  reg : RegularZ r h deck
  symm (x : KV 4) : (h x).IsSymm
  eqn {x : KV 4} (hx : x ∈ kTube) : WAction.dB z (FG.base KC) h x = 0
  weyl {x : KV 4} (hx : x ∈ kTube) : curvature h x = z x • WCart.disk x (W x)
  wall (t) {w} (hw : w ⬝ᵥ w = 1) : h (ktx t w) = 0
  rad {x : KV 4} (hx : x ∈ deck) (hz : High r (z x)) : FG.RadialVar h x

theorem hull_seed (h : Sail r W) {a} (g : Anchorage r (rain W) a) :
    Hull r W (seed a) where
  reg := (Road.deck_id h.nonneg).seed g.reg
  symm _ := seed_symm ..
  eqn hx := (seed_eq h g hx).1
  weyl hx := (seed_eq h g hx).2
  wall := seed_wall g
  rad := seed_rad h g

abbrev draft (u : K) (W : KV 4 → R4 KC) : Disk K KC :=
  seed (gaugeWave u (rain W))

variable {U : ℝ} {u : K}

section
open Hyp (transform frameRot)
variable {t : K} {Q : M3 K} {V : KV 4 → R4 KC}

theorem p_orth (hQ : Qᵀ * Q = 1) : Price 0 Q :=
  fun i j =>
    have h : Q.col j ⬝ᵥ Q.col j = 1 :=
      show (Qᵀ * Q) j j = 1 by simp [hQ]
    unit_price h i

theorem tube_transform (t : K) (hQ : Qᵀ * Q = 1) (hx : x ∈ kTube) :
    transform t Q x ∈ kTube := by
  change tail _ ⬝ᵥ tail _ ≤ 1
  rw [tail_transform, orth_dot hQ]
  exact hx

theorem deck_transform (t : K) (hQ : Qᵀ * Q = 1) (hx : x ∈ deck) :
    transform t Q x ∈ deck := by
  obtain ⟨y,hy,h⟩ := hx
  refine ⟨_, tube_transform t hQ hy, ?_⟩
  change High 0 (x-y) at h
  change High 0 _
  rw [transform_affine, transform_affine, add_sub_add_right_eq_sub, ← mulVec_sub]
  zprice [p_border (p_orth hQ), h]

theorem draft_transform (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    (hQ : Qᵀ * Q = 1) (c : KC) (g : Sail r V)
    (e : ∀ y, W y = c • WCart.pull ((frameRot Q y).map cc) (V (transform t Q y)))
    (hx : x ∈ deck) :
    draft u W x = c • ((rim Q)ᵀ * draft u V (transform t Q x) * rim Q) := by
  have h (y) :
      rain W y = c • pull2 (rim Q) ((Hyp.rot t Q).map cc) (rain V (transform t Q y)) := by
    have p := fluxAt_pull t y 0 (V (transform t Q y)) hQ
    simp only [mul_zero, zero_mul] at p
    change skyLin y (W y) = _
    rw [e, map_smul]
    exact congrArg (c • ·) p
  have a := gauge_covariant hU hu hr hQ c _ g.vessel.reg h (deck_transform t hQ hx)
  have b := seedAt_pull t x (gaugeWave u (rain V) (transform t Q x)) hQ
  unfold draft seed
  rw [a, seedAt_smul]
  exact congrArg (c • ·) b

theorem draft_slide (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    (c : KC) (g : Sail r V)
    (e : ∀ y, W y = c • V (y + slide t))
    (hx : x ∈ deck) :
    draft u W x = c • draft u V (x + slide t) := by
  rw [draft_transform (t := t) hU hu hr (Q := 1) (by simp) c g _ hx, transform_one,
      rim, Collar.border_one, cc_one, transpose_one, one_mul, mul_one]
  intro y
  rw [e, frm_one, cc_one, WCart.pull_one, transform_one]

end

theorem d0_nil {b : KV 4 → Ambient} (h : b =ᶠ[hood x] 0) : d0 b x = 0 := by
  funext i
  rw [d0_eq ((HolAt.const 0).congr h.symm), difZ_congr h]
  exact difZ_const _ _ _

theorem time_rain_zero (e : ∀ t, W (x + slide t) = 0) :
    timePrim (rain W) x = 0 := by
  simp only [timePrim]
  refine (integralZ_congr (g := fun _ => 0) ?_).trans (by simp)
  intro t _
  change (t/τ) • sky (x + slide t) (W _) 0 = 0
  rw [e, sky, fluxAt_zero]
  exact smul_zero _

theorem draft_zero (u : K) : draft u 0 = 0 := by
  have ht : timePrim (rain 0) = 0 := by
    funext y
    exact time_rain_zero (fun _ => rfl)
  have hp : patchPotential u 0 = 0 := by
    funext y
    simp [patchPotential, eval1]
  funext y
  simp [draft, seed, gaugeWave, ht, hp, d0_nil (EventuallyEq.refl (hood y) 0)]

theorem price_z_iff (hx : x ∈ deck) :
    Price U (z x) ↔ Price U (wallDist x) := by
  zprice [z_wallDist x, denom_price (deck_price hx)]

theorem gauge_open (hu : ExactPrice U u)
    (hx : x ∈ deck) (hz : ¬ Price U (z x)) (F : Orb) :
    gaugeWave u F x = timePrim F x := by
  have h : patchPotential u (timePrim F) =ᶠ[hood x] 0 := by
    have e : ∀ᶠ y in hood x, High U (y-x) := ⟨U,fun _ h => h⟩
    filter_upwards [deck_mem hx,e] with y hy hd
    rw [price_z_iff hx] at hz
    have h := patch_zero hu (y := y) (by zprice [hz, high_wallDist hx hy hd])
    simp [patchPotential, h, eval1]
  rw [gaugeWave, Pi.sub_apply, d0_nil h, sub_zero]

theorem draft_center (hU : 0 < U) (hu : ExactPrice U u)
    (hx : x ∈ deck) (h : High 0 (tail x)) (e : ∀ t, W (x + slide t) = 0) :
    draft u W x = 0 := by
  have hz : ¬ Price U (z x) := by
    rw [price_z_iff hx]
    unfold wallDist
    zprice [hU,h]
  simp [draft, seed, gauge_open hu hx hz, time_rain_zero e]

/-! ## Exact primitive

`F` is the ambient flux of the given Weyl data, and we want G with
∂ₜG = F. We also want to retain closedness and the tangential and skew
properties, to be able to produce an `Anchorage`.

Think of ∂ₜ as the energy operator in frame components (with eigenvalues
very large imaginary numbers). On conversion to the flux there is a
correction D = `crank`, the infinitesimal ambient rotation. We can obtain
G exactly using three more profiles, thanks to D³ = −D. Writing v = iu,
suppose in frame data

  v ∂ₜ a = w,    v ∂ₜ b = a + u² c,    v ∂ₜ c = b.

Then, writing A, B, C for their respective fluxes,

  G = v A + u² D B − v u² D² C.

The profiles come from resolvents at the three frequencies (0 and ±1).
This exact formula is convenient for both estimates and support.

Thus F has mean zero. Doing this on A, B, C too shows G has mean zero;
now `timePrim` reads out G, by IBP. This is convenient e.g. for symmetry
arguments (no need to verify symmetries of a, b, c!).
-/

abbrev Weave := KV 4 → R4 KC
abbrev volt (u : K) := KC.I * cc u
abbrev watt (u : K) := cc u ^ 2

theorem volt_sq (u) : volt u ^ 2 = -watt u := by
  rw [volt, mul_pow, KC.I_sq, neg_one_mul]

theorem volt_ne (hu : u ≠ 0) : volt u ≠ 0 := by
  unfold volt
  exact mul_ne_zero (by zprice []) (cc.injective.ne hu |>.trans_eq cc.map_zero)

def Rising (u : K) (a w : Weave) : Prop :=
  ∀ x ∈ deck, HasDifZ (fun t => a (x + slide t)) 0 1 ((volt u)⁻¹ • w x)

structure Ladder (r : ℝ) (u : K) (w a b c : Weave) : Prop where
  ne : u ≠ 0
  sail : Sail r w
  sa : Sail r a
  sb : Sail r b
  sc : Sail r c
  wa : Rising u a w
  wb : Rising u b (a + watt u • c)
  wc : Rising u c b

def mix (u : K) (a b c : Ambient) : Ambient :=
  volt u • a + watt u • crank b + (-(volt u * watt u)) • crank (crank c)

def splice (u : K) (a b c : Weave) : Orb :=
  fun x => of fun i j => mix u (rain a x i j) (rain b x i j) (rain c x i j)

def Free (w : Weave) : Prop := MeanFree (rain w)

structure Lifted (r : ℝ) (u : K) (w a b c : Weave) : Prop extends Ladder r u w a b c where
  fa : Free a
  fb : Free b
  fc : Free c

private abbrev boost (z : KC) (L : Ambient →ₗ[KC] Ambient) :=
  (z • L).restrictScalars K

private theorem skew_scale (z : KC) {a : Ambient} (h : Skew a) : Skew (z • a) := by
  unfold Skew
  rw [transpose_smul, h, smul_neg]

variable {w a b c : Weave}

private theorem splice_eq (u) (a b c) :
    splice u a b c = spout (boost (volt u) .id) (rain a) +
      spout (boost (watt u) crank) (rain b) +
      spout (boost (-(volt u * watt u)) (crank.comp crank)) (rain c) := rfl

theorem Ladder.vessel (h : Ladder r u w a b c) :
    Vessel r (splice u a b c) := by
  rw [splice_eq]
  exact .add (.add
    (h.sa.vessel.map _ (fun _ s => skew_scale (volt u) s))
    (h.sb.vessel.map _ (fun _ s => skew_scale (watt u) (crank_skew s))))
    (h.sc.vessel.map _ (fun _ s => skew_scale _ (crank_skew (crank_skew s))))

theorem Lifted.mean (h : Lifted r u w a b c) :
    MeanFree (splice u a b c) := by
  rw [splice_eq]
  exact .add (.add (MeanFree.map h.fa _) (MeanFree.map h.fb _)) (MeanFree.map h.fc _)

theorem rain_smul (z : KC) (a : Weave) (x) :
    rain (z • a) x = z • rain a x :=
  map_smul (skyLin x) z (a x)

theorem rain_add (a b : Weave) (x) :
    rain (a + b) x = rain a x + rain b x :=
  _root_.map_add (skyLin x) (a x) (b x)

theorem Rising.rain_dif (h : Rising u a w) (hx : x ∈ deck) (i j) :
    HasDifZ (fun t => rain a (x + slide t) i j) 0 1
      ((volt u)⁻¹ • rain w x i j + crank (rain a x i j)) := by
  have d := sky_dif (h x hx) x i j
  rw [slide_zero, add_zero] at d
  have e : sky x ((volt u)⁻¹ • w x) = (volt u)⁻¹ • rain w x := rain_smul ..
  rw [e] at d
  exact d

private theorem mix_dif {f g k : K → Ambient} {A B C}
    (hf : HasDifZ f 0 1 A) (hg : HasDifZ g 0 1 B) (hk : HasDifZ k 0 1 C) (u) :
    HasDifZ (fun t => mix u (f t) (g t) (k t)) 0 1 (mix u A B C) := by
  have p := hf.linear (boost (volt u) .id)
  have q := hg.linear (boost (watt u) crank)
  have s := hk.linear (boost (-(volt u * watt u)) (crank.comp crank))
  have d := (p.add q).add s
  exact d

private theorem mix_cancel (hu : u ≠ 0) {W A B C : Ambient} (s : Skew C) :
    mix u
      ((volt u)⁻¹ • W + crank A)
      ((volt u)⁻¹ • (A + watt u • C) + crank B)
      ((volt u)⁻¹ • B + crank C) = W := by
  rw [mix, ← neg_neg (watt u), ← volt_sq]
  generalize h : volt u = v
  have hv := h ▸ volt_ne hu
  simp only [map_add, map_smul, crank_cube s]
  match_scalars <;> field_simp <;> ring

theorem Ladder.rock (h : Ladder r u w a b c) :
    Rock r (rain w) (splice u a b c) where
  target := h.sail.vessel
  prim := h.vessel
  eqn {x} hx i j := by
    have d := mix_dif (h.wa.rain_dif hx i j) (h.wb.rain_dif hx i j)
      (h.wc.rain_dif hx i j) u
    rw [rain_add, rain_smul, Matrix.add_apply, Matrix.smul_apply,
        mix_cancel h.ne ((h.sc.vessel.skew hx).1 i j)] at d
    have e := read_deriv (fun y => splice u a b c y i j) x 0
    rw [slide_zero, add_zero] at e
    rw [d0_eq (h.vessel.hol hx i j), ← e]
    exact d.difZ

theorem Ladder.free (h : Ladder r u w a b c) : Free w :=
  h.rock.free

theorem Lifted.time (h : Lifted r u w a b c) (hx : x ∈ deck) :
    timePrim (rain w) x = splice u a b c x 0 :=
  h.toLadder.rock.time h.mean hx

theorem Lifted.hull (h : Lifted r u w a b c) (hU : 0 < U)
    (hu : ExactPrice U u) (hr : U ≤ r) :
    Hull r w (draft u w) :=
  hull_seed h.sail (h.toLadder.rock.anchor h.mean hU hu hr)

/-! ## Bare leading term

On the deck before patching, the metric depends only on pointwise values
of profiles b, c. Its leading term is fairly small despite the size of
the time primitive; this is important both for the plane-wave
approximation and for conormality.
-/

def eddy (x : KV 4) (C : R4 KC) : Form1 KC :=
  fun i => crank (crank (sky x C 0 i))

def beacon (u : K) (x : KV 4) (B : R4 KC) :=
  watt u • z x • flash x B

def bare (u : K) (x : KV 4) (B C : R4 KC) :=
  beacon u x B + (-(volt u * watt u)) • seedAt x (eddy x C)

theorem Lifted.bare_eq (h : Lifted r u w a b c) (hx : x ∈ deck) :
    seedAt x (timePrim (rain w) x) = bare u x (b x) (c x) := by
  rw [h.time hx]
  change seedAt x
    (volt u • sky x (a x) 0 + watt u • (fun i => crank (sky x (b x) 0 i)) +
      (-(volt u * watt u)) • eddy x (c x)) = _
  rw [seedAt_add, seedAt_add, seedAt_smul, seedAt_smul, seedAt_smul,
    seed_plain (h.sa.alg x), smul_zero, zero_add, seed_crank (h.sb.alg x)]
  rfl

theorem Lifted.bare_open (h : Lifted r u w a b c) (hu : ExactPrice U u)
    (hx : x ∈ deck) (hz : ¬ Price U (z x)) :
    draft u w x = bare u x (b x) (c x) := by
  rw [draft, seed, gauge_open hu hx hz, h.bare_eq hx]

section
variable {X R : Type} [Reps X R] [KClose X] [Arcs X] {S : Set X} {y : X → KV 4}

theorem Road.flash_reg (t : Road r y S) {B : X → R4 KC} (k : RegularZ r B S) :
    RegularZ r (fun x => flash (y x) (B x)) S := by
  have q : RegularZ r (fun x => of fun i j => B x 0 i 0 j) S :=
    .matrix fun i j => (((k.apply 0).apply i).apply 0).apply j
  simp only [flash, two_smul]
  have g := r_zmat t.coframe
  exact r_mm (r_mm (r_trans g) (q.add q)) g

theorem Road.bare_reg (t : Road r y S) {B C : X → R4 KC}
    (b : RegularZ r B S) (c : RegularZ r C S) (u) :
    RegularZ r (fun x => bare u (y x) (B x) (C x)) S := by
  have q : RegularZ r (fun x => eddy (y x) (C x)) S := by
    refine .pi fun i => ?_
    have d := ((t.flux c).entry 0 i).linear ((crank.comp crank).restrictScalars K)
    exact d
  exact .add ((RegularZ.const (watt u)).smul' (t.boundary.smul (t.flash_reg b)))
    ((RegularZ.const (-(volt u * watt u))).smul' (t.seed q))

/-- Regularity of a family of seeds needs only regularity of the input. -/
theorem draft_family {u : X → K} {w : X → Weave} (hr : 0 ≤ r)
    (hu : Steady r u S) (g : Family r S w) :
    Family r S (fun x => draft (u x) (w x)) := by
  have t := Road.deck_snd (S := S) hr
  have f : Family r S (fun x => rain (w x)) := t.flux g
  have d := t.seed (hu.reg_gauge f)
  exact d

end

variable {p Z : ℝ}
variable {B C : R4 KC}

theorem p_volt (hu : ExactPrice U u) : Price U (volt u) := by
  change Price U (KC.I * (u:KC))
  zprice [hu]

theorem p_watt (hu : ExactPrice U u) : Price (2*U) (watt u) := by
  change Price _ ((u:KC)^2)
  zprice [hu]

theorem p_eddy (hx : x ∈ deck) (k : Price p C) : Price p (eddy x C) :=
  fun i => crank_price (crank_price ((p_flux (deck_price hx) k).entry 0 i))

theorem p_beacon (hx : x ∈ deck) (hu : ExactPrice U u)
    (hz : Price Z (z x)) (k : Price p B) :
    Price (2*U+Z+p) (beacon u x B) := by
  rw [add_assoc]
  exact (p_watt hu).smul (hz.smul (p_flash (deck_price hx) k))

theorem p_bare_tail (hx : x ∈ deck) (hu : ExactPrice U u)
    (B) (k : Price p C) :
    Price (3*U+p) (bare u x B C - beacon u x B) := by
  rw [bare, add_sub_cancel_left]
  zprice [p_volt hu, p_watt hu, p_seed (deck_price hx) (p_eddy hx k)]

/-! ## Local cost of patching

Without the patch we already have the right bound, even at the wall.
To see that the seed of the gauge correction is not too costly, one
might follow a metric-level gauge vector field. Here we reason entirely
on the Cartan side. We estimate pitch of *nearby* temporal primitive
values. This gain persists after integrating and differentiating.
-/

private abbrev ear (x) := (horn x).restrictScalars K

private theorem patch_est (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    {f : KV 4 → Form1 KC} (hf : RegularZ r f deck) (hx : x ∈ deck)
    (g : ∀ y, Price U (y-x) → ∀ i, Price p (ear x (f y i)))
    (y) (hy : y ∈ disc r x) :
    Price (U+p) (ear x (patchPotential u f y)) := by
  let v := patchDelta u y
  have hy' : Price U (y-x) := by zprice [hy, hr]
  have hv : Price U v := price_patch hU hu (deck_close hx (hy'.high hU))
  have hp (s) (hs : s ∈ (boxZ (0:K) 1).set) : Price U (y-s • v-x) := by
    rw [sub_right_comm]; zprice [price_unit hs, hv, hy']
  have l : LiftsOn (fun s => f (y-s • v)) (boxZ (0:K) 1).set :=
    hf.liftsOn.comp ((LiftsOn.const _).sub (LiftsOn.id.smul (.const _)))
      (fun s hs => deck_close hx ((hp s hs).high hU))
  have mass : Price 0 (boxZ (0:K) 1).mass := by rw [boxZ_mass_k, sub_zero]; exact .one
  simp only [patchPotential, map_integralZ]
  rw [← zero_add (U+p)]
  refine price_integralZ_finite mass ?_ ?_
  · have d := (l.linear (act v)).linear (ear x)
    exact d
  intro s hs
  rw [eval1, map_sum]
  refine .sum fun i _ => ?_
  rw [map_smul]
  exact (hv.apply i).smul (g _ (hp s hs) i)

theorem Sail.draft_est (h : Sail r w) (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    (hx : x ∈ deck) (g : ∀ y, Price U (y-x) → ∀ i,
      Price p (pitch x (timePrim (rain w) y i))) :
    Price (U + p - r) (draft u w x) := by
  let f := timePrim (rain w)
  have hf := reg_time (Family.fixed h.vessel.reg)
  have hh := Family.out ((steady_const hU hu hr).reg_potential hf)
  have l : Hol (fun y => ear x (patchPotential u f y)) (disc r x) :=
    (hh.linear (ear x)).hol x hx
  have s (i) : Price (U + p - r) (ear x (d0 (patchPotential u f) x i)) := by
    have d := hol_mem hh hx
    rw [d0_eq d, ← d.difZ_linear]
    simpa using l.price_difZ_disc (patch_est hU hu hr (Family.out hf) hx g)
      mem_disc_self (p_single i)
  have q (i) : Price (U + p - r) (ear x (gaugeWave u (rain w) x i)) := by
    rw [gaugeWave, Pi.sub_apply, Pi.sub_apply, map_sub]
    exact ((g x (by zprice []) i).mono (by price [hr])).sub (s i)
  exact fun i j => ((q i).apply j).add ((q j).apply i)

theorem z_neighbor (hx : x ∈ deck) {y} (hU : 0 < U) (hd : Price U (y-x))
    (hz : Price U (z x)) : Price U (z y) := by
  have d := slide_price (Road.deck_id le_rfl).boundary
    (fun _ h => p_z (deck_price h)) hx hU hd
  rw [zero_add] at d
  rw [← sub_add_cancel (z y) (z x)]
  exact d.add hz

/-- Estimate of the seed near the wall. -/
theorem Lifted.draft_near (h : Lifted r u w a b c)
    (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    (hx : x ∈ deck) (hz : Price U (z x))
    (k : ∀ y, Price U (y-x) → Price p (a y) ∧ Price p (b y) ∧ Price p (c y)) :
    Price (3*U+p-(r-U)) (draft u w x) := by
  rw [show 3*U+p-(r-U) = U+(3*U+p)-r by ring]
  apply h.sail.draft_est hU hu hr hx
  intro y hd i
  have hy := deck_close hx (hd.high hU)
  rw [h.time hy]
  obtain ⟨ha,hb,hc⟩ := k y hd
  have zy := z_neighbor hx hU hd hz
  have hyx : Price U (x-y) := by zprice [hd]
  have qa := pitch_near hy hU hyx zy (h.sa.alg y) ha 0 i
  have qb := pitch_crank_near hy hU hyx zy (h.sb.alg y) hb 0 i
  have qc := p_pitch (deck_price hx) ((p_eddy hy hc).apply i)
  change Price _ (horn x (mix u _ _ _))
  rw [mix, map_add, map_add, map_smul, map_smul, map_smul]
  apply Price.add
  · exact (((p_volt hu).smul qa).mono (by price [])).add
      (((p_watt hu).smul qb).mono (by price []))
  · exact ((((p_volt hu).mul (p_watt hu)).neg).smul qc).mono (by price [])

/-- The local approximation error has an extra gain away from the wall. -/
theorem Lifted.draft_tail (h : Lifted r u w a b c)
    (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    (hx : x ∈ deck)
    (k : ∀ y, Price U (y-x) → Price p (a y) ∧ Price p (b y) ∧ Price p (c y)) :
    Price (3*U+p-(r-U)) (draft u w x - beacon u x (b x)) := by
  obtain ⟨_,hb,hc⟩ := k x (by zprice [])
  by_cases hz : Price U (z x)
  · exact (h.draft_near hU hu hr hx hz k).sub
      ((p_beacon hx hu hz hb).mono (by price [hr]))
  · rw [h.bare_open hu hx hz]
    exact (p_bare_tail hx hu _ hc).mono (by price [hr])

theorem Lifted.draft_bound (h : Lifted r u w a b c)
    (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r)
    (hx : x ∈ deck) (hZ : Z ≤ U) (hz : Price Z (z x))
    (k : ∀ y, Price U (y-x) → Price p (a y) ∧ Price p (b y) ∧ Price p (c y)) :
    Price (2*U+Z+p-(r-U)) (draft u w x) := by
  zprice [h.draft_tail hU hu hr hx k, p_beacon hx hu hz (k x (by zprice [])).2.1,
    hZ, hr]

/-- Off nearby fronts, the seed vanishes identically. -/
theorem Lifted.draft_support (h : Lifted r u w a b c)
    (hU : 0 < U) (hu : ExactPrice U u) (hr : U ≤ r) (hx : x ∈ deck)
    (k : ∀ y, Price U (y-x) → a y = 0 ∧ b y = 0 ∧ c y = 0) :
    draft u w =ᶠ[hood x] 0 := by
  refine ⟨U, fun y hy => ?_⟩
  change High U (y-x) at hy
  have d := deck_close hx (show High 0 (y-x) from by zprice [hU,hy])
  refine zero_of_price fun q =>
    (h.draft_bound (p := q+r) hU hu hr d hU.le (p_z (deck_price d)) ?_).mono
      (by price [hU])
  intro z hz
  obtain ⟨e,f,g⟩ := k z (hz.sub_trans hy.price)
  rw [e, f, g]
  exact ⟨.zero, .zero, .zero⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist
