module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Coeff

/-!
# Local calculus of the action variations

Smoothness, multilinearity, derivatives in one parameter, symmetries and
conversions for the Einstein operators from `Action.Core`. This file
applies the algebra from `Action.Algebra` to the base local calculus.
In particular, differentiating in a parameter works pointwise using
the relation between a family and its evaluation with first derivative
in the dual numbers.

Here `g` is compact (except in the unweighted Green current `green`
where it is physical), `μ` its compact volume density. In most
identities here `μ` can be completely arbitrary. For differentiation
identities, `μ` needs to have the right variation as we vary `g`,
but this requirement is entirely pointwise in space. For `N` and `B`
one can just use the zero density throughout.

Many lemmas are provided for all three operators at once, using `Kind`.
E.g., for symmetry of the second variation of `N`, unfold `d2N` and
use `d2T_comm`. There are specialized lemmas too; in particular the
`_slot` lemmas for linearity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Cal Ext
open Ext.EE (duo duoM duoV)
open Ext.EE.Spot
open scoped Matrix DualNumber

attribute [local instance] Raw.dualRing Raw.dualAlg

variable {ι : Type}

namespace Raw

/-! ## Applying the polynomials pointwise -/

section

variable {X R α β : Type}

def stackM (A : X → Matrix α β R) : Matrix α β (X → R) :=
  Matrix.of fun i j x => A x i j

def stackV (a : X → α → R) : α → X → R :=
  fun i x => a x i

def stackJet (h : X → MJ ι R) : MJ ι (X → R) :=
  (stackM (fun x => (h x).1), fun i => stackM fun x => (h x).2.1 i,
    fun i j => stackM fun x => (h x).2.2 i j)

def stackState (s : X → State ι R) : State ι (X → R) :=
  (stackJet fun x => (s x).1, stackM fun x => (s x).2.1, fun x => (s x).2.2)

variable [CommRing R]

theorem stack_weight (z : X → R) (dz : X → ι → R) (ddz : X → Matrix ι ι R)
    (h : X → MJ ι R) :
    stackJet (fun x => weight (z x) (dz x) (ddz x) (h x)) =
      weight z (stackV dz) (stackM ddz) (stackJet h) := rfl

private theorem stackM_of_eval {A : X → Matrix α β R} {B : Matrix α β (X → R)}
    (h : ∀ x, B.map (Pi.evalRingHom (fun _ : X => R) x) = A x) :
    stackM A = B :=
  Matrix.ext fun i j => funext fun x => congrArg (fun C => C i j) (h x).symm

private theorem stackV_of_eval {a : X → α → R} {b : α → X → R}
    (h : ∀ x, Pi.evalRingHom (fun _ : X => R) x ∘ b = a x) :
    stackV a = b :=
  funext fun i => funext fun x => congrFun (h x).symm i

variable [Algebra ℚ R] [Fintype ι] (o : Kind) (s : X → State ι R)

theorem stack_T : stackM (fun x => T o (s x)) = T o (stackState s) :=
  stackM_of_eval fun _ => map_T _ o (stackState s)

theorem stack_dT (h : X → MJ ι R) :
    stackM (fun x => dT o (s x) (h x)) =
      dT o (stackState s) (stackJet h) :=
  stackM_of_eval fun _ => map_dT _ o (stackState s) (stackJet h)

theorem stack_d2T (h k : X → MJ ι R) :
    stackM (fun x => d2T o (s x) (h x) (k x)) =
      d2T o (stackState s) (stackJet h) (stackJet k) :=
  stackM_of_eval fun _ => map_d2T _ o (stackState s) (stackJet h) (stackJet k)

theorem stack_d3T (h k l : X → MJ ι R) :
    stackM (fun x => d3T o (s x) (h x) (k x) (l x)) =
      d3T o (stackState s) (stackJet h) (stackJet k) (stackJet l) :=
  stackM_of_eval fun _ => map_d3T _ o (stackState s) (stackJet h) (stackJet k) (stackJet l)

theorem stack_J (h : X → MJ ι R) :
    stackV (fun x => J (s x) (h x)) =
      J (stackState s) (stackJet h) :=
  stackV_of_eval fun _ => map_J _ (stackState s) (stackJet h)

theorem stack_dJ (h k : X → MJ ι R) :
    stackV (fun x => dJ (s x) (h x) (k x)) =
      dJ (stackState s) (stackJet h) (stackJet k) :=
  stackV_of_eval fun _ => map_dJ _ (stackState s) (stackJet h) (stackJet k)

theorem stack_W (h k : X → MJ ι R) :
    stackV (fun x => W (s x) (h x) (k x)) =
      W (stackState s) (stackJet h) (stackJet k) :=
  stackV_of_eval fun _ => map_W _ (stackState s) (stackJet h) (stackJet k)

theorem stack_dW (l h k : X → MJ ι R) :
    stackV (fun x => dW (s x) (l x) (h x) (k x)) =
      dW (stackState s) (stackJet l) (stackJet h) (stackJet k) :=
  stackV_of_eval fun _ => map_dW _ (stackState s) (stackJet l) (stackJet h) (stackJet k)

theorem stack_d2W (l m h k : X → MJ ι R) :
    stackV (fun x => d2W (s x) (l x) (m x) (h x) (k x)) =
      d2W (stackState s) (stackJet l) (stackJet m) (stackJet h) (stackJet k) :=
  stackV_of_eval fun _ => map_d2W _ (stackState s)
    (stackJet l) (stackJet m) (stackJet h) (stackJet k)

end

end Raw

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]

namespace Raw

/-! ### Smoothness -/

variable {κ : Type} [Fintype κ] [DecidableEq κ] {x : κ → F}
variable [Streets F] [Spots F F] [Laws F E]

/-- Relation expressing smoothness (on the left, ignoring the right). -/
def niceRel (x : κ → F) : EE.Rel ((κ → F) → E) ((κ → F) → E) where
  r _ f _ := nice f x
  mono h _ := h
  add := Laws.add
  mul := Laws.mul
  neg h := h.neg
  zero := nice_const 0
  one := nice_const 1
  half := nice_const EE.half

abbrev NiceJet (h : (κ → F) → MJ ι E) (x : κ → F) : Prop :=
  (niceRel x).jet 0 0 (stackJet h) (stackJet h)

abbrev NiceState (s : (κ → F) → State ι E) (x : κ → F) : Prop :=
  (niceRel x).state 0 0 (stackState s) (stackState s)

private theorem relM {g : (κ → F) → Matrix ι ι E}
    (h : (niceRel x).mat 0 (stackM g) (stackM g)) : niceM g x := h

private theorem relV {g : (κ → F) → ι → E}
    (h : (niceRel x).vec 0 (stackV g) (stackV g)) : niceV g x := h

variable {s : (κ → F) → State ι E} {h k l m : (κ → F) → MJ ι E}

theorem nice_weight {z : (κ → F) → E} {dz : (κ → F) → ι → E}
    {ddz : (κ → F) → Matrix ι ι E}
    (hz : nice z x) (hd : niceV dz x) (hdd : niceM ddz x) (hh : NiceJet h x) :
    NiceJet (fun y => weight (z y) (dz y) (ddz y) (h y)) x := by
  rw [NiceJet, stack_weight]
  exact (niceRel x).weight (d := 0) (p := 0) (q := 0) hz hd hdd hh

variable [Fintype ι] (o : Kind) (hs : NiceState s x)
include hs

theorem nice_T :
    niceM (fun y => T o (s y)) x := by
  apply relM
  rw [stack_T]
  exact (niceRel x).T o hs

theorem nice_dT (hh : NiceJet h x) :
    niceM (fun y => dT o (s y) (h y)) x := by
  apply relM
  rw [stack_dT]
  exact (niceRel x).dT o hs hh

theorem nice_d2T (hh : NiceJet h x) (hk : NiceJet k x) :
    niceM (fun y => d2T o (s y) (h y) (k y)) x := by
  apply relM
  rw [stack_d2T]
  exact (niceRel x).d2T o hs hh hk

theorem nice_d3T (hh : NiceJet h x) (hk : NiceJet k x) (hl : NiceJet l x) :
    niceM (fun y => d3T o (s y) (h y) (k y) (l y)) x := by
  apply relM
  rw [stack_d3T]
  exact (niceRel x).d3T o hs hh hk hl

theorem nice_J (hh : NiceJet h x) :
    niceV (fun y => J (s y) (h y)) x := by
  apply relV
  rw [stack_J]
  exact (niceRel x).J hs hh

theorem nice_dJ (hh : NiceJet h x) (hk : NiceJet k x) :
    niceV (fun y => dJ (s y) (h y) (k y)) x := by
  apply relV
  rw [stack_dJ]
  exact (niceRel x).dJ hs hh hk

theorem nice_W (hh : NiceJet h x) (hk : NiceJet k x) :
    niceV (fun y => W (s y) (h y) (k y)) x := by
  apply relV
  rw [stack_W]
  exact (niceRel x).W hs hh hk

theorem nice_dW (hl : NiceJet l x) (hh : NiceJet h x) (hk : NiceJet k x) :
    niceV (fun y => dW (s y) (l y) (h y) (k y)) x := by
  apply relV
  rw [stack_dW]
  exact (niceRel x).dW hs hl hh hk

theorem nice_d2W (hl : NiceJet l x) (hm : NiceJet m x) (hh : NiceJet h x) (hk : NiceJet k x) :
    niceV (fun y => d2W (s y) (l y) (m y) (h y) (k y)) x := by
  apply relV
  rw [stack_d2W]
  exact (niceRel x).d2W hs hl hm hh hk

end Raw

variable [Fintype ι] [DecidableEq ι]

/-! ## Algebraic symmetries and conversion -/

section

variable (o : Kind) (z : (ι → F) → F) (μ : (ι → F) → E)
variable (g : Tensor ι F E)

theorem d2T_comm (h k : Tensor ι F E) :
    d2T o z μ g h k = d2T o z μ g k h := by
  unfold d2T
  exact funext fun _ => Raw.d2T_comm ..

theorem d3T_comm12 (h k l : Tensor ι F E) :
    d3T o z μ g h k l = d3T o z μ g k h l := by
  unfold d3T
  exact funext fun _ => Raw.d3T_comm12 ..

theorem d3T_comm23 (h k l : Tensor ι F E) :
    d3T o z μ g h k l = d3T o z μ g h l k := by
  unfold d3T
  exact funext fun _ => Raw.d3T_comm23 ..

theorem d2W_comm12 (l m h k : Tensor ι F E) :
    d2W z μ g l m h k = d2W z μ g m l h k := by
  unfold d2W
  exact funext fun _ => Raw.d2W_comm12 ..

theorem W_skew (h k : Tensor ι F E) :
    W z μ g h k = -W z μ g k h := by
  unfold W
  funext x
  rw [Pi.neg_apply]
  exact Raw.W_skew ..

theorem dW_skew (l h k : Tensor ι F E) :
    dW z μ g l h k = -dW z μ g l k h := by
  unfold dW
  funext x
  rw [Pi.neg_apply]
  exact Raw.dW_skew ..

theorem d2W_skew (l m h k : Tensor ι F E) :
    d2W z μ g l m h k = -d2W z μ g l m k h := by
  unfold d2W
  funext x
  rw [Pi.neg_apply]
  exact Raw.d2W_skew ..

omit [Field F] [Algebra F E] in
theorem green_skew (h k : Tensor ι F E) :
    green μ g h k = -green μ g k h := by
  unfold green
  funext x
  rw [Pi.neg_apply]
  exact Raw.W_skew ..

/-- Second coefficient with metric coefficient `c`. -/
def p2T (h k c : Tensor ι F E) (x : ι → F) : Matrix ι ι E :=
  d2T o z μ g h k x + dT o z μ g c x

/-- Third coefficient (except the term from the third-order metric).
Here `a` is opposite `h`, etc.; see `Raw.p3T`. -/
def p3T (h k l a b c : Tensor ι F E) (x : ι → F) : Matrix ι ι E :=
  d3T o z μ g h k l x + d2T o z μ g h a x + d2T o z μ g k b x + d2T o z μ g l c x

abbrev p2N := p2T .ric z 0 g
abbrev p3N := p3T .ric z 0 g

abbrev p2B := p2T .ein z 0 g
abbrev p3B := p3T .ein z 0 g

abbrev p2S := p2T .den z μ g
abbrev p3S := p3T .den z μ g

/- Reduction lemmas. These are all definitional, but the lemmas can
help to avoid the cost of checking definitional equality. -/

theorem T_ric : T .ric z μ g = N z g := rfl

theorem dT_ric : dT .ric z μ g = dN z g := rfl

theorem d2T_ric : d2T .ric z μ g = d2N z g := rfl

theorem d3T_ric : d3T .ric z μ g = d3N z g := rfl

theorem p2T_ric :
    p2T .ric z μ g = p2N z g := by
  unfold p2T
  rw [d2T_ric, dT_ric]
  rfl

theorem p3T_ric :
    p3T .ric z μ g = p3N z g := by
  unfold p3T
  rw [d3T_ric, d2T_ric]
  rfl

theorem T_ein : T .ein z μ g = B z g := rfl

theorem dT_ein : dT .ein z μ g = dB z g := rfl

theorem d2T_ein : d2T .ein z μ g = d2B z g := rfl

theorem d3T_ein : d3T .ein z μ g = d3B z g := rfl

theorem p2T_ein :
    p2T .ein z μ g = p2B z g := by
  unfold p2T
  rw [d2T_ein, dT_ein]
  rfl

theorem p3T_ein :
    p3T .ein z μ g = p3B z g := by
  unfold p3T
  rw [d3T_ein, d2T_ein]
  rfl

theorem convertOut_apply (A : Matrix ι ι E) (x : ι → F) :
    Raw.convertOut o (data z μ g x) A =
      let e := EE.rev (g x) (g x)⁻¹ A
      match o with
      | .ric => A
      | .ein => e
      | .den => (2 * μ x) • EE.raise (g x)⁻¹ e := by
  cases o <;> rfl

end

section

variable (o : Kind) (z : (ι → F) → F) (μ : (ι → F) → E)
variable {g : Tensor ι F E} {x : ι → F}
variable (hd : Fintype.card ι = 4) (hg : EE.IsMetric (g x))

include hg

omit [Algebra ℚ E] in
theorem sound_data : Raw.Sound (data z μ g x) :=
  ⟨hg, rfl⟩

omit hg in
theorem p2T_raw (h k c : Tensor ι F E) :
    p2T o z μ g h k c x =
      Raw.p2T o (data z μ g x) (wjet z h x) (wjet z k x) (wjet z c x) := rfl

omit hg in
theorem p3T_raw (h k l a b c : Tensor ι F E) :
    p3T o z μ g h k l a b c x =
      Raw.p3T o (data z μ g x) (wjet z h x) (wjet z k x) (wjet z l x)
        (wjet z a x) (wjet z b x) (wjet z c x) := rfl

include hd

theorem convert_T :
    T o z μ g x = Raw.convertOut o (data z μ g x) (N z g x) := by
  rw [← T_ric z μ]
  unfold T
  exact (sound_data z μ hg).convert_T hd o

theorem B_rev :
    B z g x = EE.rev (g x) (g x)⁻¹ (N z g x) := by
  unfold B
  rw [convert_T _ _ _ hd hg]
  rfl

variable {h k l a b c : Tensor ι F E}
variable (hh : (h x).IsSymm) (hk : (k x).IsSymm) (hl : (l x).IsSymm)
variable (ha : (a x).IsSymm) (hb : (b x).IsSymm) (hc : (c x).IsSymm)
variable (h0 : N z g x = 0) (h1 : dN z g h x = 0)
variable (h2 : dN z g k x = 0) (h3 : dN z g l x = 0)

include hh h0

theorem convert_dT :
    dT o z μ g h x = Raw.convertOut o (data z μ g x) (dN z g h x) := by
  rw [← T_ric z μ] at h0
  rw [← dT_ric z μ]
  unfold dT
  exact (sound_data z μ hg).convert_dT hd o hh h0

include hk hc h1 h2

theorem convert_p2T :
    p2T o z μ g h k c x = Raw.convertOut o (data z μ g x) (p2N z g h k c x) := by
  rw [← T_ric z μ] at h0
  rw [← dT_ric z μ] at h1 h2
  rw [← p2T_ric z μ, p2T_raw, p2T_raw]
  exact (sound_data z μ hg).convert_p2T hd o hh hk hc h0 h1 h2

include hl ha hb h3

theorem convert_p3T (h12 : p2N z g h k c x = 0)
    (h13 : p2N z g h l b x = 0) (h23 : p2N z g k l a x = 0) :
    p3T o z μ g h k l a b c x = Raw.convertOut o (data z μ g x) (p3N z g h k l a b c x) := by
  rw [← T_ric z μ] at h0
  rw [← dT_ric z μ] at h1 h2 h3
  rw [← p2T_ric z μ, p2T_raw] at h12 h13 h23
  rw [← p3T_ric z μ, p3T_raw, p3T_raw]
  exact (sound_data z μ hg).convert_p3T hd o hh hk hl ha hb hc h0 h1 h2 h3 h12 h13 h23

end

variable [Streets F]

/-! ## Multilinearity on smooth variations -/

section

variable {A : Type} [AddCommGroup A] [Module E A]

/-- Linear dependence of `p h` on a variation field `h` near `x`. -/
structure Slot (x : ι → F) (p : Tensor ι F E → A) : Prop where
  congr {h k} : niceM h x → h =ᶠ[hood x] k → p h = p k
  add {h k} : niceM h x → niceM k x → p (h + k) = p h + p k
  smul (a : E) {h} : niceM h x → p (a • h) = a • p h

namespace Slot

variable {x : ι → F} {p : Tensor ι F E → A}

omit [Field F] [Algebra F E] [Algebra ℚ E]

theorem comp {C : Type} [AddCommGroup C] [Module E C] {f : A → C}
    (hp : Slot x p) (hf : IsLinearMap E f) :
    Slot x (fun h => f (p h)) where
  congr hh e := congrArg f (hp.congr hh e)
  add hh hk := (congrArg f (hp.add hh hk)).trans (hf.map_add ..)
  smul a _ hh := (congrArg f (hp.smul a hh)).trans (hf.map_smul ..)

theorem neg {h} (hp : Slot x p) (hh : niceM h x) : p (-h) = -p h := by
  simpa only [neg_one_smul] using hp.smul (-1) hh

end Slot

namespace Slot

omit [Algebra ℚ E]

variable {x : ι → F} {p : Tensor ι F E → A}

theorem smul_base [Module F A] [IsScalarTower F E A] (hp : Slot x p) (a : F)
    {h} (hh : niceM h x) : p (a • h) = a • p h := by
  simpa only [algebraMap_smul] using hp.smul (algebraMap F E a) hh

variable [Spots F F] [Laws F E]

theorem zero (hp : Slot x p) : p 0 = 0 := by
  simpa only [zero_smul] using hp.smul 0 (niceM.const 0)

theorem sub (hp : Slot x p) {h k} (hh : niceM h x) (hk : niceM k x) : p (h - k) = p h - p k := by
  rw [sub_eq_add_neg, hp.add hh (show niceM (-k) x from hk.neg), hp.neg hk, sub_eq_add_neg]

theorem sum {α : Type} (hp : Slot x p) (s : Finset α) (u : α → Tensor ι F E)
    (hu : ∀ i, niceM (u i) x) : p (∑ i ∈ s, u i) = ∑ i ∈ s, p (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hp.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hp.add (hu i), ih]
    intro j k
    simp only [Finset.sum_apply, Matrix.sum_apply]
    exact nice_sum fun i => hu i j k

end Slot

end

variable [Spots F F] [Laws F E]

section

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]
variable (o : Kind) (z : (ι → F) → F) (μ : (ι → F) → E)
variable (g : Tensor ι F E) (x : ι → F)

omit [Algebra ℚ E] in
theorem jet_slot : Slot x (fun h : Tensor ι F E => jet h x) where
  congr hh e := Prod.ext (by have h := hood_self e; exact h)
    (Prod.ext (dm_congr hh e) (ddm_congr hh e))
  add hh hk := Prod.ext rfl (Prod.ext (dm_add hh hk) (ddm_add hh hk))
  smul a _ hh := Prod.ext rfl (Prod.ext (dm_const_smul a hh) (ddm_const_smul a hh))

omit [Algebra ℚ E] in
theorem wjet_slot : Slot x (fun h : Tensor ι F E => wjet z h x) :=
  (jet_slot x).comp (Raw.weight_linear _ _ _)

theorem dT_slot :
    Slot x (fun h => dT o z μ g h x) := by
  unfold dT
  exact (wjet_slot (E := E) z x).comp (Raw.dT_linear (R := E) ..)

theorem d2T_slot1 (k : Tensor ι F E) :
    Slot x (fun h => d2T o z μ g h k x) := by
  unfold d2T
  exact (wjet_slot (E := E) z x).comp (Raw.d2T_linear1 (R := E) ..)

theorem d2T_slot2 (h : Tensor ι F E) :
    Slot x (fun k => d2T o z μ g h k x) := by
  unfold d2T
  exact (wjet_slot (E := E) z x).comp (Raw.d2T_linear2 (R := E) ..)

theorem d3T_slot1 (k l : Tensor ι F E) :
    Slot x (fun h => d3T o z μ g h k l x) := by
  unfold d3T
  exact (wjet_slot (E := E) z x).comp (Raw.d3T_linear1 (R := E) ..)

theorem d3T_slot2 (h l : Tensor ι F E) :
    Slot x (fun k => d3T o z μ g h k l x) := by
  unfold d3T
  exact (wjet_slot (E := E) z x).comp (Raw.d3T_linear2 (R := E) ..)

theorem d3T_slot3 (h k : Tensor ι F E) :
    Slot x (fun l => d3T o z μ g h k l x) := by
  unfold d3T
  exact (wjet_slot (E := E) z x).comp (Raw.d3T_linear3 (R := E) ..)

theorem J_slot :
    Slot x (fun h => J z μ g h x) := by
  unfold J
  exact (wjet_slot (E := E) z x).comp (Raw.J_linear (R := E) ..)

theorem dJ_slot1 (k : Tensor ι F E) :
    Slot x (fun h => dJ z μ g h k x) := by
  unfold dJ
  exact (wjet_slot (E := E) z x).comp (Raw.dJ_linear1 (R := E) ..)

theorem dJ_slot2 (h : Tensor ι F E) :
    Slot x (fun k => dJ z μ g h k x) := by
  unfold dJ
  exact (wjet_slot (E := E) z x).comp (Raw.dJ_linear2 (R := E) ..)

theorem W_slot1 (k : Tensor ι F E) :
    Slot x (fun h => W z μ g h k x) := by
  unfold W
  exact (wjet_slot (E := E) z x).comp (Raw.W_linear1 (R := E) ..)

theorem W_slot2 (h : Tensor ι F E) :
    Slot x (fun k => W z μ g h k x) := by
  unfold W
  exact (wjet_slot (E := E) z x).comp (Raw.W_linear2 (R := E) ..)

theorem dW_slot1 (h k : Tensor ι F E) :
    Slot x (fun l => dW z μ g l h k x) := by
  unfold dW
  exact (wjet_slot (E := E) z x).comp (Raw.dW_linear1 (R := E) ..)

theorem dW_slot2 (l k : Tensor ι F E) :
    Slot x (fun h => dW z μ g l h k x) := by
  unfold dW
  exact (wjet_slot (E := E) z x).comp (Raw.dW_linear2 (R := E) ..)

theorem dW_slot3 (l h : Tensor ι F E) :
    Slot x (fun k => dW z μ g l h k x) := by
  unfold dW
  exact (wjet_slot (E := E) z x).comp (Raw.dW_linear3 (R := E) ..)

theorem d2W_slot1 (m h k : Tensor ι F E) :
    Slot x (fun l => d2W z μ g l m h k x) := by
  unfold d2W
  exact (wjet_slot (E := E) z x).comp (Raw.d2W_linear1 (R := E) ..)

theorem d2W_slot2 (l h k : Tensor ι F E) :
    Slot x (fun m => d2W z μ g l m h k x) := by
  unfold d2W
  exact (wjet_slot (E := E) z x).comp (Raw.d2W_linear2 (R := E) ..)

theorem d2W_slot3 (l m k : Tensor ι F E) :
    Slot x (fun h => d2W z μ g l m h k x) := by
  unfold d2W
  exact (wjet_slot (E := E) z x).comp (Raw.d2W_linear3 (R := E) ..)

theorem d2W_slot4 (l m h : Tensor ι F E) :
    Slot x (fun k => d2W z μ g l m h k x) := by
  unfold d2W
  exact (wjet_slot (E := E) z x).comp (Raw.d2W_linear4 (R := E) ..)

theorem green_slot1 (k : Tensor ι F E) :
    Slot x (fun h => green μ g h k x) := by
  unfold green
  exact (jet_slot (E := E) x).comp (Raw.W_linear1 (R := E) ..)

theorem green_slot2 (h : Tensor ι F E) :
    Slot x (fun k => green μ g h k x) := by
  unfold green
  exact (jet_slot (E := E) x).comp (Raw.W_linear2 (R := E) ..)

/- Aliases for rewriting directly, e.g.,
`rw [(dN_slot z g x).add hh hk]`. -/

theorem dN_slot : Slot x (fun h => dN z g h x) :=
  dT_slot .ric z 0 g x

theorem d2N_slot1 (k : Tensor ι F E) : Slot x (fun h => d2N z g h k x) :=
  d2T_slot1 .ric z 0 g x k

theorem d2N_slot2 (h : Tensor ι F E) : Slot x (fun k => d2N z g h k x) :=
  d2T_slot2 .ric z 0 g x h

theorem d3N_slot1 (k l : Tensor ι F E) : Slot x (fun h => d3N z g h k l x) :=
  d3T_slot1 .ric z 0 g x k l

theorem d3N_slot2 (h l : Tensor ι F E) : Slot x (fun k => d3N z g h k l x) :=
  d3T_slot2 .ric z 0 g x h l

theorem d3N_slot3 (h k : Tensor ι F E) : Slot x (fun l => d3N z g h k l x) :=
  d3T_slot3 .ric z 0 g x h k

theorem dB_slot : Slot x (fun h => dB z g h x) :=
  dT_slot .ein z 0 g x

theorem d2B_slot1 (k : Tensor ι F E) : Slot x (fun h => d2B z g h k x) :=
  d2T_slot1 .ein z 0 g x k

theorem d2B_slot2 (h : Tensor ι F E) : Slot x (fun k => d2B z g h k x) :=
  d2T_slot2 .ein z 0 g x h

theorem d3B_slot1 (k l : Tensor ι F E) : Slot x (fun h => d3B z g h k l x) :=
  d3T_slot1 .ein z 0 g x k l

theorem d3B_slot2 (h l : Tensor ι F E) : Slot x (fun k => d3B z g h k l x) :=
  d3T_slot2 .ein z 0 g x h l

theorem d3B_slot3 (h k : Tensor ι F E) : Slot x (fun l => d3B z g h k l x) :=
  d3T_slot3 .ein z 0 g x h k

theorem dS_slot : Slot x (fun h => dS z μ g h x) :=
  dT_slot .den z μ g x

theorem d2S_slot1 (k : Tensor ι F E) : Slot x (fun h => d2S z μ g h k x) :=
  d2T_slot1 .den z μ g x k

theorem d2S_slot2 (h : Tensor ι F E) : Slot x (fun k => d2S z μ g h k x) :=
  d2T_slot2 .den z μ g x h

theorem d3S_slot1 (k l : Tensor ι F E) : Slot x (fun h => d3S z μ g h k l x) :=
  d3T_slot1 .den z μ g x k l

theorem d3S_slot2 (h l : Tensor ι F E) : Slot x (fun k => d3S z μ g h k l x) :=
  d3T_slot2 .den z μ g x h l

theorem d3S_slot3 (h k : Tensor ι F E) : Slot x (fun l => d3S z μ g h k l x) :=
  d3T_slot3 .den z μ g x h k

end

/-! ## Smoothness of the operators -/

section

variable {z : (ι → F) → F} {μ : (ι → F) → E}
variable {g h k l m : Tensor ι F E} {x : ι → F}

theorem nice_jet (hg : niceM g x) : Raw.NiceJet (jet g) x :=
  ⟨hg, nice_dm hg, nice_ddm hg⟩

omit [Algebra ℚ E] in
theorem nice_dz (hz : nice z x) : niceV (dz E z) x :=
  fun i => (nice_map hz).diff i

omit [Algebra ℚ E] in
theorem nice_ddz (hz : nice z x) : niceM (ddz E z) x :=
  fun i j => ((nice_map hz).diff j).diff i

theorem nice_wjet (hz : nice z x) (hg : niceM g x) : Raw.NiceJet (wjet z g) x :=
  Raw.nice_weight (nice_map hz) (nice_dz hz) (nice_ddz hz) (nice_jet hg)

variable (o : Kind) (hz : nice z x) (hμ : nice μ x) (hg : niceM g x) (hd : (g x).det ≠ 0)
include hμ hg hd

theorem nice_green (hh : niceM h x) (hk : niceM k x) :
    niceV (green μ g h k) x :=
  Raw.nice_W (s := fun y => (jet g y, (g y)⁻¹, μ y))
    ⟨nice_jet hg, hg.inv hd, hμ⟩ (nice_jet hh) (nice_jet hk)

include hz

theorem nice_data : Raw.NiceState (data z μ g) x :=
  ⟨nice_wjet hz hg, hg.inv hd, hμ⟩

theorem nice_T :
    niceM (T o z μ g) x :=
  Raw.nice_T o (nice_data hz hμ hg hd)

theorem nice_dT (hh : niceM h x) :
    niceM (dT o z μ g h) x :=
  Raw.nice_dT o (nice_data hz hμ hg hd) (nice_wjet hz hh)

theorem nice_d2T (hh : niceM h x) (hk : niceM k x) :
    niceM (d2T o z μ g h k) x :=
  Raw.nice_d2T o (nice_data hz hμ hg hd)
    (nice_wjet hz hh) (nice_wjet hz hk)

theorem nice_d3T (hh : niceM h x) (hk : niceM k x) (hl : niceM l x) :
    niceM (d3T o z μ g h k l) x :=
  Raw.nice_d3T o (nice_data hz hμ hg hd)
    (nice_wjet hz hh) (nice_wjet hz hk) (nice_wjet hz hl)

theorem nice_J (hh : niceM h x) :
    niceV (J z μ g h) x :=
  Raw.nice_J (nice_data hz hμ hg hd) (nice_wjet hz hh)

theorem nice_dJ (hh : niceM h x) (hk : niceM k x) :
    niceV (dJ z μ g h k) x :=
  Raw.nice_dJ (nice_data hz hμ hg hd)
    (nice_wjet hz hh) (nice_wjet hz hk)

theorem nice_W (hh : niceM h x) (hk : niceM k x) :
    niceV (W z μ g h k) x :=
  Raw.nice_W (nice_data hz hμ hg hd)
    (nice_wjet hz hh) (nice_wjet hz hk)

theorem nice_dW (hl : niceM l x) (hh : niceM h x) (hk : niceM k x) :
    niceV (dW z μ g l h k) x :=
  Raw.nice_dW (nice_data hz hμ hg hd)
    (nice_wjet hz hl) (nice_wjet hz hh) (nice_wjet hz hk)

theorem nice_d2W (hl : niceM l x) (hm : niceM m x) (hh : niceM h x) (hk : niceM k x) :
    niceV (d2W z μ g l m h k) x :=
  Raw.nice_d2W (nice_data hz hμ hg hd)
    (nice_wjet hz hl) (nice_wjet hz hm) (nice_wjet hz hh) (nice_wjet hz hk)

omit hμ

theorem nice_N :
    niceM (N z g) x :=
  nice_T (μ := 0) .ric hz (nice_const 0) hg hd

theorem nice_dN (hh : niceM h x) :
    niceM (dN z g h) x :=
  nice_dT (μ := 0) .ric hz (nice_const 0) hg hd hh

theorem nice_d2N (hh : niceM h x) (hk : niceM k x) :
    niceM (d2N z g h k) x :=
  nice_d2T (μ := 0) .ric hz (nice_const 0) hg hd hh hk

theorem nice_d3N (hh : niceM h x) (hk : niceM k x) (hl : niceM l x) :
    niceM (d3N z g h k l) x :=
  nice_d3T (μ := 0) .ric hz (nice_const 0) hg hd hh hk hl

theorem nice_B :
    niceM (B z g) x :=
  nice_T (μ := 0) .ein hz (nice_const 0) hg hd

theorem nice_dB (hh : niceM h x) :
    niceM (dB z g h) x :=
  nice_dT (μ := 0) .ein hz (nice_const 0) hg hd hh

theorem nice_d2B (hh : niceM h x) (hk : niceM k x) :
    niceM (d2B z g h k) x :=
  nice_d2T (μ := 0) .ein hz (nice_const 0) hg hd hh hk

theorem nice_d3B (hh : niceM h x) (hk : niceM k x) (hl : niceM l x) :
    niceM (d3B z g h k l) x :=
  nice_d3T (μ := 0) .ein hz (nice_const 0) hg hd hh hk hl

end

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

section

omit [Algebra ℚ E]

variable {z z' : (ι → F) → F} {μ μ' : (ι → F) → E}
variable {g g' : Tensor ι F E} {x : ι → F}

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem dz_congr (hz : nice z x) (ez : z =ᶠ[hood x] z') :
    dz E z x = dz E z' x :=
  funext fun i => D_congr (nice_map hz) (ez.mono fun _ h => congrArg (algebraMap F E) h) i

theorem ddz_congr (hz : nice z x) (ez : z =ᶠ[hood x] z') :
    ddz E z x = ddz E z' x := by
  ext i j
  have hn : nice (fun y => algebraMap F E (z y)) x := nice_map hz
  apply D_congr (hn.diff j)
  exact (hn.eventually.and (hood_hood ez)).mono fun _ ⟨h, e⟩ =>
    D_congr h (e.mono fun _ h => congrArg (algebraMap F E) h) j

theorem wjet_congr (hz : nice z x) (hg : niceM g x)
    (ez : z =ᶠ[hood x] z') (eg : g =ᶠ[hood x] g') :
    wjet z g x = wjet z' g' x := by
  rw [wjet, hood_self ez, dz_congr hz ez, ddz_congr hz ez, (jet_slot x).congr hg eg]
  rfl

theorem data_congr (hz : nice z x) (hg : niceM g x)
    (ez : z =ᶠ[hood x] z') (eg : g =ᶠ[hood x] g') (eμ : μ x = μ' x) :
    data z μ g x = data z' μ' g' x := by
  rw [data, wjet_congr hz hg ez eg, hood_self eg, eμ]
  rfl

theorem data_congr' (z : (ι → F) → F) (hg : niceM g x)
    (eg : g =ᶠ[hood x] g') (eμ : μ x = μ' x) :
    data z μ g x = data z μ' g' x := by
  rw [data, (wjet_slot z x).congr hg eg, hood_self eg, eμ]
  rfl

omit [Field E] [Algebra F E] [Laws F E] in
theorem SymAt.isSymm (hg : SymAt g x) : (g x).IsSymm :=
  hood_self (p := fun y => (g y).IsSymm) hg.symm

theorem SymAt.eventually (hg : SymAt g x) : ∀ᶠ y in hood x, SymAt g y :=
  (hg.nice.eventually.and (hood_hood hg.symm)).mono fun _ h => ⟨h.1, h.2⟩

end

/-! ## Metric variations along paths -/

/-- Parameter derivative of a tensor field. -/
def vel (g : F → Tensor ι F E) (t : F) : Tensor ι F E :=
  fun y => dotM (fun s => g s y) t

/-- Conditions for differentiating at `t` on the metric path.
No symmetry required. -/
structure MovesAt (g : F → Tensor ι F E) (μ : F → (ι → F) → E) (t : F) (x : ι → F) :
    Prop where
  nice : niceJointM g t x
  det : (g t x).det ≠ 0
  niceVol : niceAt (fun s => μ s x) t
  velVol : dot (fun s => μ s x) t = Raw.dvol (μ t x) (g t x)⁻¹ (vel g t x)

namespace Raw

omit [LinearOrder F] [IsStrictOrderedRing F] [City F]

/-- Relate a path to its value-and-derivative. -/
def dotRel (t : F) : EE.Rel (F → E) E[ε] where
  r _ f y := niceAt f t ∧ duo (f t) (dot f t) = y
  mono h _ := h
  add := by
    rintro _ f g _ _ ⟨hf, rfl⟩ ⟨hg, rfl⟩
    exact ⟨hf.add hg, congrArg (duo _) (dot_add hf hg)⟩
  mul := by
    rintro _ _ f g _ _ ⟨hf, rfl⟩ ⟨hg, rfl⟩
    exact ⟨hf.mul hg, congrArg (duo _) ((dot_mul hf hg).trans (add_comm ..))⟩
  neg := by
    rintro _ f _ ⟨hf, rfl⟩
    exact ⟨hf.neg, congrArg (duo _) (dot_neg hf)⟩
  zero := ⟨niceAt.const 0, congrArg (duo _) (dot_const 0)⟩
  one := ⟨niceAt.const 1, congrArg (duo _) (dot_const 1)⟩
  half := ⟨niceAt.const EE.half, congrArg (duo _) (dot_const EE.half)⟩

theorem dotRel_const (c : E) (t : F) :
    (dotRel t).r 0 (fun _ => c) (duo c 0) :=
  ⟨niceAt.const _, congrArg (duo _) (dot_const c)⟩

variable {t : F} {α β : Type}

theorem dotRel_dotM {f : F → Matrix α β E} (hf : niceAtM f t) :
    (dotRel t).mat 0 (stackM f) (duoM (f t) (dotM f t)) :=
  fun i j => ⟨hf i j, rfl⟩

theorem dotRel_mat {f : F → Matrix α β E} {a b : Matrix α β E}
    (h : (dotRel t).mat 0 (stackM f) (duoM a b)) :
    dotM f t = b :=
  Matrix.ext fun i j => congrArg TrivSqZeroExt.snd (h i j).2

theorem dotRel_vec {f : F → α → E} {a b : α → E}
    (h : (dotRel t).vec 0 (stackV f) (duoV a b)) :
    dotV f t = b :=
  funext fun i => congrArg TrivSqZeroExt.snd (h i).2

end Raw

section

variable [Laws F F]

variable (o : Kind) (z : (ι → F) → F) {t : F} {x : ι → F}
variable {μ : F → (ι → F) → E} {g h k l : F → Tensor ι F E}

open Raw (stackJet stackState dotRel duoJ)

omit [Algebra ℚ E] in
theorem dot_DD {f : F → (ι → F) → E} (hf : niceJoint f t x) (i j : ι) :
    dot (fun s => D i (D j (f s)) x) t =
      D i (D j (fun y => dot (fun s => f s y) t)) x := by
  rw [dot_D (hf.diff j)]
  exact D_congr (hf.diff j).diffTime.space
    ((hoodJoint_space.eventually hf.eventually).mono fun _ h => dot_D h j) i

theorem dotRel_jet (hh : niceJointM h t x) :
    (dotRel t).jet 0 0 (stackJet fun s => jet (h s) x)
      (duoJ (jet (h t) x) (jet (vel h t) x)) :=
  ⟨fun i j => ⟨(hh i j).time, rfl⟩,
    fun i j k => ⟨((hh j k).diff i).time, congrArg (duo _) (dot_D (hh j k) i)⟩,
    fun i j k l => ⟨(((hh k l).diff j).diff i).time, congrArg (duo _) (dot_DD (hh k l) i j)⟩⟩

theorem dotRel_wjet (hh : niceJointM h t x) :
    (dotRel t).jet 0 0 (stackJet fun s => wjet z (h s) x)
      (duoJ (wjet z (h t) x) (wjet z (vel h t) x)) := by
  unfold wjet
  rw [Raw.stack_weight, ← Raw.weight_duo]
  refine (dotRel t).weight (p := 0) (q := 0) ?_ ?_ ?_ (dotRel_jet hh)
  · exact Raw.dotRel_const _ _
  · exact fun i => Raw.dotRel_const _ _
  · exact fun i j => Raw.dotRel_const _ _

theorem MovesAt.rel (hg : MovesAt g μ t x) :
    (dotRel t).state 0 0 (stackState fun s => data z (μ s) (g s) x)
      (Raw.tangent (data z (μ t) (g t) x) (wjet z (vel g t) x)) := by
  refine ⟨dotRel_wjet z hg.nice, ?_, hg.niceVol, congrArg (duo _) hg.velVol⟩
  have hi := Raw.dotRel_dotM (hg.nice.time.inv hg.det)
  rw [dotM_inv hg.nice.time hg.det] at hi
  exact hi

variable (hg : MovesAt g μ t x)
include hg

theorem dotM_T :
    dotM (fun s => T o z (μ s) (g s) x) t =
      dT o z (μ t) (g t) (vel g t) x := by
  have e := (dotRel t).T o (hg.rel z)
  rw [Raw.T_tangent, ← Raw.stack_T] at e
  unfold T dT
  exact Raw.dotRel_mat e

theorem dotM_dT (hh : niceJointM h t x) :
    dotM (fun s => dT o z (μ s) (g s) (h s) x) t =
      d2T o z (μ t) (g t) (vel g t) (h t) x +
      dT o z (μ t) (g t) (vel h t) x := by
  have e := (dotRel t).dT o (hg.rel z) (dotRel_wjet z hh)
  rw [Raw.dT_tangent, ← Raw.stack_dT] at e
  unfold dT d2T
  exact Raw.dotRel_mat e

theorem dotM_d2T (hh : niceJointM h t x) (hk : niceJointM k t x) :
    dotM (fun s => d2T o z (μ s) (g s) (h s) (k s) x) t =
      d3T o z (μ t) (g t) (vel g t) (h t) (k t) x +
      d2T o z (μ t) (g t) (vel h t) (k t) x +
      d2T o z (μ t) (g t) (h t) (vel k t) x := by
  have e := (dotRel t).d2T o (hg.rel z)
    (dotRel_wjet z hh) (dotRel_wjet z hk)
  rw [Raw.d2T_tangent, ← Raw.stack_d2T] at e
  unfold d2T d3T
  exact Raw.dotRel_mat e

theorem dotV_J (hh : niceJointM h t x) :
    dotV (fun s => J z (μ s) (g s) (h s) x) t =
      dJ z (μ t) (g t) (vel g t) (h t) x +
      J z (μ t) (g t) (vel h t) x := by
  have e := (dotRel t).J (hg.rel z) (dotRel_wjet z hh)
  rw [Raw.J_tangent, ← Raw.stack_J] at e
  unfold J dJ
  exact Raw.dotRel_vec e

theorem dotV_W (hh : niceJointM h t x) (hk : niceJointM k t x) :
    dotV (fun s => W z (μ s) (g s) (h s) (k s) x) t =
      dW z (μ t) (g t) (vel g t) (h t) (k t) x +
      W z (μ t) (g t) (vel h t) (k t) x +
      W z (μ t) (g t) (h t) (vel k t) x := by
  have e := (dotRel t).W (hg.rel z)
    (dotRel_wjet z hh) (dotRel_wjet z hk)
  rw [Raw.W_tangent, ← Raw.stack_W] at e
  unfold W dW
  exact Raw.dotRel_vec e

theorem dotV_dW (hl : niceJointM l t x) (hh : niceJointM h t x) (hk : niceJointM k t x) :
    dotV (fun s => dW z (μ s) (g s) (l s) (h s) (k s) x) t =
      d2W z (μ t) (g t) (vel g t) (l t) (h t) (k t) x +
      dW z (μ t) (g t) (vel l t) (h t) (k t) x +
      dW z (μ t) (g t) (l t) (vel h t) (k t) x +
      dW z (μ t) (g t) (l t) (h t) (vel k t) x := by
  have e := (dotRel t).dW (hg.rel z)
    (dotRel_wjet z hl) (dotRel_wjet z hh) (dotRel_wjet z hk)
  rw [Raw.dW_tangent, ← Raw.stack_dW] at e
  unfold dW d2W
  exact Raw.dotRel_vec e

omit hg

variable (hn : niceJointM g t x) (hd : (g t x).det ≠ 0)
include hn hd

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] in
theorem moves_zero : MovesAt g 0 t x := by
  refine ⟨hn, hd, niceAt.const _, ?_⟩
  simp only [Pi.zero_apply, dot_const, Raw.dvol, mul_zero, zero_mul]

theorem dotM_N :
    dotM (fun s => N z (g s) x) t =
      dN z (g t) (vel g t) x := by
  exact dotM_T .ric z (moves_zero hn hd)

theorem dotM_dN (hh : niceJointM h t x) :
    dotM (fun s => dN z (g s) (h s) x) t =
      d2N z (g t) (vel g t) (h t) x +
      dN z (g t) (vel h t) x := by
  exact dotM_dT .ric z (moves_zero hn hd) hh

theorem dotM_d2N (hh : niceJointM h t x) (hk : niceJointM k t x) :
    dotM (fun s => d2N z (g s) (h s) (k s) x) t =
      d3N z (g t) (vel g t) (h t) (k t) x +
      d2N z (g t) (vel h t) (k t) x +
      d2N z (g t) (h t) (vel k t) x := by
  exact dotM_d2T .ric z (moves_zero hn hd) hh hk

theorem dotM_B :
    dotM (fun s => B z (g s) x) t =
      dB z (g t) (vel g t) x := by
  exact dotM_T .ein z (moves_zero hn hd)

theorem dotM_dB (hh : niceJointM h t x) :
    dotM (fun s => dB z (g s) (h s) x) t =
      d2B z (g t) (vel g t) (h t) x +
      dB z (g t) (vel h t) x := by
  exact dotM_dT .ein z (moves_zero hn hd) hh

theorem dotM_d2B (hh : niceJointM h t x) (hk : niceJointM k t x) :
    dotM (fun s => d2B z (g s) (h s) (k s) x) t =
      d3B z (g t) (vel g t) (h t) (k t) x +
      d2B z (g t) (vel h t) (k t) x +
      d2B z (g t) (h t) (vel k t) x := by
  exact dotM_d2T .ein z (moves_zero hn hd) hh hk

end

section

variable [Laws F F]

variable {t : F} {x : ι → F} {z : (ι → F) → F} {μ : F → (ι → F) → E}
variable {g h k l m : F → Tensor ι F E}

omit [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]
    [Fintype ι] [DecidableEq ι] in
theorem vel_const (q : Tensor ι F E) : vel (fun _ => q) t = 0 :=
  funext fun _ => dotM_const _

theorem niceJoint_jet (hg : niceJointM g t x) :
    Raw.NiceJet (joint (fun s => jet (g s))) (stamp t x) :=
  ⟨hg, fun i j k => (hg j k).diff i, fun i j k l => ((hg k l).diff j).diff i⟩

theorem niceJoint_wjet (hz : nice z x) (hg : niceJointM g t x) :
    Raw.NiceJet (joint (fun s => wjet z (g s))) (stamp t x) :=
  Raw.nice_weight (z := fun p => algebraMap F E (z (rest p)))
    (dz := fun p => dz E z (rest p)) (ddz := fun p => ddz E z (rest p))
    ((nice_map hz).toJoint (t := t))
    ((nice_dz hz).toJoint (t := t))
    ((nice_ddz hz).toJoint (t := t))
    (niceJoint_jet hg)

variable (o : Kind) (hz : nice z x) (hμ : niceJoint μ t x)
variable (hg : niceJointM g t x) (hd : (g t x).det ≠ 0)
include hz hμ hg hd

theorem niceJoint_data :
    Raw.NiceState (joint (fun s => data z (μ s) (g s))) (stamp t x) :=
  ⟨niceJoint_wjet hz hg,
    niceM.inv (f := joint g) (x := stamp t x) hg hd,
    hμ⟩

theorem niceJoint_T :
    niceJointM (fun s => T o z (μ s) (g s)) t x := by
  unfold T
  exact Raw.nice_T o (niceJoint_data hz hμ hg hd)

theorem niceJoint_dT (hh : niceJointM h t x) :
    niceJointM (fun s => dT o z (μ s) (g s) (h s)) t x := by
  unfold dT
  exact Raw.nice_dT o (niceJoint_data hz hμ hg hd) (niceJoint_wjet hz hh)

theorem niceJoint_d2T (hh : niceJointM h t x) (hk : niceJointM k t x) :
    niceJointM (fun s => d2T o z (μ s) (g s) (h s) (k s)) t x := by
  unfold d2T
  exact Raw.nice_d2T o (niceJoint_data hz hμ hg hd)
    (niceJoint_wjet hz hh) (niceJoint_wjet hz hk)

theorem niceJoint_d3T (hh : niceJointM h t x) (hk : niceJointM k t x)
    (hl : niceJointM l t x) :
    niceJointM (fun s => d3T o z (μ s) (g s) (h s) (k s) (l s)) t x := by
  unfold d3T
  exact Raw.nice_d3T o (niceJoint_data hz hμ hg hd)
    (niceJoint_wjet hz hh) (niceJoint_wjet hz hk) (niceJoint_wjet hz hl)

theorem niceJoint_J (hh : niceJointM h t x) :
    niceJointV (fun s => J z (μ s) (g s) (h s)) t x := by
  unfold J
  exact Raw.nice_J (niceJoint_data hz hμ hg hd) (niceJoint_wjet hz hh)

theorem niceJoint_dJ (hh : niceJointM h t x) (hk : niceJointM k t x) :
    niceJointV (fun s => dJ z (μ s) (g s) (h s) (k s)) t x := by
  unfold dJ
  exact Raw.nice_dJ (niceJoint_data hz hμ hg hd)
    (niceJoint_wjet hz hh) (niceJoint_wjet hz hk)

theorem niceJoint_W (hh : niceJointM h t x) (hk : niceJointM k t x) :
    niceJointV (fun s => W z (μ s) (g s) (h s) (k s)) t x := by
  unfold W
  exact Raw.nice_W (niceJoint_data hz hμ hg hd)
    (niceJoint_wjet hz hh) (niceJoint_wjet hz hk)

theorem niceJoint_dW (hl : niceJointM l t x) (hh : niceJointM h t x)
    (hk : niceJointM k t x) :
    niceJointV (fun s => dW z (μ s) (g s) (l s) (h s) (k s)) t x := by
  unfold dW
  exact Raw.nice_dW (niceJoint_data hz hμ hg hd)
    (niceJoint_wjet hz hl) (niceJoint_wjet hz hh) (niceJoint_wjet hz hk)

theorem niceJoint_d2W (hl : niceJointM l t x) (hm : niceJointM m t x)
    (hh : niceJointM h t x) (hk : niceJointM k t x) :
    niceJointV (fun s => d2W z (μ s) (g s) (l s) (m s) (h s) (k s)) t x := by
  unfold d2W
  exact Raw.nice_d2W (niceJoint_data hz hμ hg hd)
    (niceJoint_wjet hz hl) (niceJoint_wjet hz hm) (niceJoint_wjet hz hh) (niceJoint_wjet hz hk)

end

/-! ### Real volume -/

section

variable {t : F}

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem dot_det {g : F → Matrix ι ι E} (hg : niceAtM g t) (hd : (g t).det ≠ 0) :
    dot (fun s => (g s).det) t = (g t).det * ((g t)⁻¹ * dotM g t).trace := by
  have he : (Raw.stackM g).det = fun s => (g s).det :=
    funext fun s => (Pi.evalRingHom (fun _ : F => E) s).map_det (Raw.stackM g)
  have h := (Raw.dotRel t).det (Raw.dotRel_dotM hg)
  rw [EE.det_duoM hd.isUnit, he] at h
  exact congrArg TrivSqZeroExt.snd h.2

variable [Laws F F] [Algebra ℚ F]

omit [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E] [Laws F E]

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ F] in
theorem dot_rt {f : F → F} (hf : niceAt f t) (h : f t ≠ 0) :
    dot (fun s => rt (f s)) t = rt (f t) * dot f t / (2 * f t) :=
  D_rt hf.toNice h ()

theorem moves_vol {x : ι → F} {g : F → Tensor ι F F}
    (hg : niceJointM g t x) (hd : (g t x).det ≠ 0) :
    MovesAt g (fun s => vol (g s)) t x := by
  have hn : niceAt (fun s => (g s x).det) t :=
    niceM.det (f := fun s : Unit → F => g (s ()) x) hg.time
  refine ⟨hg, hd, nice_rt hn.toNice hd, ?_⟩
  unfold vol Raw.dvol vel
  rw [dot_rt hn hd, dot_det hg.time hd, div_eq_iff (mul_ne_zero two_ne_zero hd)]
  calc
    _ = 2 * (EE.half : F) * (rt (g t x).det * ((g t x).det *
        ((g t x)⁻¹ * dotM (fun s => g s x) t).trace)) := by rw [EE.two_mul_half, one_mul]
    _ = _ := by ring

end

/-! ## Taylor coefficients through cubic order -/

section

variable [Laws F F]
variable (o : Kind) {z : (ι → F) → F} {μ : F → (ι → F) → E}
variable {g : F → Tensor ι F E} {t : F} {x : ι → F}

/-- Taylor coefficient of a tensor family. -/
def cf (n : ℕ) (g : F → Tensor ι F E) (t : F) : Tensor ι F E :=
  fun y => coeffM n (fun s => g s y) t

section

omit [Field F] [Algebra F E] [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F] [Laws F F] [Laws F E]
  [Fintype ι] [DecidableEq ι]

private theorem coeffM_dot2 (u : F → Matrix ι ι E) :
    coeffM 2 u t = (2 : E)⁻¹ • dotM (dotM u) t := by
  ext i j
  simp only [coeffM_apply, coeff, Nat.factorial, Nat.mul_one,
    div_eq_mul_inv, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

private theorem coeffM_dot3 (u : F → Matrix ι ι E) :
    coeffM 3 u t = (6 : E)⁻¹ • dotM (dotM (dotM u)) t := by
  ext i j
  simp only [coeffM_apply, coeff, show Nat.factorial 3 = 6 from rfl, Nat.cast_ofNat,
    div_eq_mul_inv, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

theorem cf_one : cf 1 g t = vel g t :=
  funext fun _ => coeffM_one _ _

theorem cf_two : cf 2 g t = (2 : E)⁻¹ • vel (vel g) t :=
  funext fun _ => coeffM_dot2 _

theorem cf_three : cf 3 g t = (6 : E)⁻¹ • vel (vel (vel g)) t :=
  funext fun _ => coeffM_dot3 _

end

theorem coeffM_one_T (hg : MovesAt g μ t x) :
    coeffM 1 (fun s => T o z (μ s) (g s) x) t =
      dT o z (μ t) (g t) (cf 1 g t) x := by
  rw [coeffM_one, cf_one, dotM_T _ _ hg]

variable (hz : nice z x) (hμ : niceJoint μ t x) (hm : ∀ᶠ s in hoodAt t, MovesAt g μ s x)
include hz hμ hm

theorem dotM2_T :
    dotM (dotM (fun s => T o z (μ s) (g s) x)) t =
      d2T o z (μ t) (g t) (vel g t) (vel g t) x +
      dT o z (μ t) (g t) (vel (vel g) t) x := by
  have hg := hoodAt_self hm
  have hv : niceJointM (vel g) t x := hg.nice.diffTime
  have hn := (niceJoint_dT o hz hμ hg.nice hg.det hv).time
  rw [← dotM_dT o z hg hv]
  exact (dotM_congr hn (hm.mono fun _ h => (dotM_T o z h).symm)).symm

theorem dotM3_T :
    dotM (dotM (dotM (fun s => T o z (μ s) (g s) x))) t =
      d3T o z (μ t) (g t) (vel g t) (vel g t) (vel g t) x +
      (3 : E) • d2T o z (μ t) (g t) (vel g t) (vel (vel g) t) x +
      dT o z (μ t) (g t) (vel (vel (vel g)) t) x := by
  have hg := hoodAt_self hm
  have hv : niceJointM (vel g) t x := hg.nice.diffTime
  have hv₂ : niceJointM (vel (vel g)) t x := hv.diffTime
  have hn := (niceJoint_d2T o hz hμ hg.nice hg.det hv hv).time
  have hn' := (niceJoint_dT o hz hμ hg.nice hg.det hv₂).time
  refine Eq.trans (dotM_congr (hn.add hn') ?_).symm ?_
  · exact ((hoodJoint_time.eventually hμ.eventually).and (hoodAt_hoodAt hm)).mono
      fun s h => (dotM2_T o hz h.1 h.2).symm
  · rw [dotM_add hn hn', dotM_d2T o z hg hv hv, dotM_dT o z hg hv₂,
      d2T_comm _ _ _ _ (vel (vel g) t) (vel g t),
      show (3 : E) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
    abel

theorem coeffM_two_T :
    coeffM 2 (fun s => T o z (μ s) (g s) x) t =
      (2 : E)⁻¹ • d2T o z (μ t) (g t) (cf 1 g t) (cf 1 g t) x +
      dT o z (μ t) (g t) (cf 2 g t) x := by
  have hv : niceM (vel (vel g) t) x := (hoodAt_self hm).nice.diffTime.diffTime.space
  rw [cf_one, cf_two, (dT_slot ..).smul _ hv, coeffM_dot2, dotM2_T o hz hμ hm, smul_add]

theorem coeffM_three_T :
    coeffM 3 (fun s => T o z (μ s) (g s) x) t =
      (6 : E)⁻¹ • d3T o z (μ t) (g t) (cf 1 g t) (cf 1 g t) (cf 1 g t) x +
      d2T o z (μ t) (g t) (cf 1 g t) (cf 2 g t) x +
      dT o z (μ t) (g t) (cf 3 g t) x := by
  have hv : niceJointM (vel (vel g)) t x := (hoodAt_self hm).nice.diffTime.diffTime
  have hw : niceM (vel (vel (vel g)) t) x := hv.diffTime.space
  let := Algebra.charZero_of_charZero F E
  rw [cf_one, cf_two, cf_three, (d2T_slot2 ..).smul _ hv.space, (dT_slot ..).smul _ hw,
    coeffM_dot3, dotM3_T o hz hμ hm, smul_add, smul_add, smul_smul,
    show (6 : E)⁻¹ * 3 = 2⁻¹ by norm_num]

end

section

variable [Laws F F] {t : F} {x : ι → F}

omit [Algebra ℚ E] in
private theorem ev_path {g : F → Tensor ι F E}
    (hg : niceJointM g t x) (hd : (g t x).det ≠ 0) :
    ∀ᶠ s in hoodAt t, niceJointM g s x ∧ (g s x).det ≠ 0 := by
  have hn : niceAt (fun s => (g s x).det) t :=
    niceM.det (f := fun s : Unit → F => g (s ()) x) hg.time
  exact (hoodJoint_time.eventually hg.eventually).and (hn.eventually_ne hd)

theorem eventually_moves_zero {g : F → Tensor ι F E}
    (hg : niceJointM g t x) (hd : (g t x).det ≠ 0) :
    ∀ᶠ s in hoodAt t, MovesAt g 0 s x :=
  (ev_path hg hd).mono fun _ h => moves_zero h.1 h.2

variable {g : F → Tensor ι F F}

theorem eventually_moves_vol [Algebra ℚ F]
    (hg : niceJointM g t x) (hd : (g t x).det ≠ 0) :
    ∀ᶠ s in hoodAt t, MovesAt g (fun p => vol (g p)) s x :=
  (ev_path hg hd).mono fun _ h => moves_vol h.1 h.2

theorem niceJoint_vol (hg : niceJointM g t x) (hd : (g t x).det ≠ 0) :
    niceJoint (fun p => vol (g p)) t x :=
  nice_rt (niceM.det (f := joint g) (x := stamp t x) hg) hd

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction
