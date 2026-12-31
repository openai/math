module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore

/-!
# Algebra of the compact Einstein variations

Naturality, multilinearity, symmetry of mixed derivatives. Also
formulas through cubic order and conversion between equations.

We use that the formulas are polynomial in their entries (including
the inverse metric as an input), hence they
commute with ring maps between ℚ-algebras. In fact we track a little
more: filtered relations on the entries, with costs for each
differentiation, state factor, and variation.

For symmetry of higher variations one can just swap the infinitesimal
parameters, a ring map. Similarly, linearity has to do with maps
collapsing two infinitesimals to multiples of one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ext WAction
open Ext.EE (Rel duo duoV duoM)
open scoped Matrix DualNumber

variable {ι R U : Type} [CommRing R] [Algebra ℚ R] [CommRing U] [Algebra ℚ U]

namespace WAction.Raw

-- For three levels of dual numbers the following two instance
-- aliases are handy; otherwise instance search can run into limits.

abbrev dualRing (R : Type) [CommRing R] : CommRing R[ε] := inferInstance

abbrev dualAlg (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ R[ε] := inferInstance

end WAction.Raw

attribute [local instance] Raw.dualRing Raw.dualAlg

namespace Ext.EE.Rel

/-! ## Naturality and costs -/

variable (P : Rel R U) {d p q r : ℕ}

/-- The dual-number relation charging an extra `w` for a variation. -/
def dualFee (w : ℕ) : Rel R[ε] U[ε] where
  r i x y := P.r i x.fst y.fst ∧ P.r (i + w) x.snd y.snd
  mono h hi := ⟨P.mono h.1 hi, P.mono h.2 (by omega)⟩
  add h k := ⟨P.add h.1 k.1, P.add h.2 k.2⟩
  mul h k := ⟨P.mul h.1 k.1,
    P.add (P.mono (P.mul h.1 k.2) (by omega)) (P.mono (P.mul h.2 k.1) (by omega))⟩
  neg h := ⟨P.neg h.1, P.neg h.2⟩
  zero := ⟨P.zero, P.mono P.zero (by omega)⟩
  one := ⟨P.one, P.mono P.zero (by omega)⟩
  half := ⟨P.half, P.mono P.zero (by omega)⟩

/-- Jets related at fee `p` and differentiation fee `d`. -/
structure jet (d p : ℕ) (h : Raw.MJ ι R) (h' : Raw.MJ ι U) : Prop where
  val : P.mat p h.1 h'.1
  first : ∀ i, P.mat (p + d) (h.2.1 i) (h'.2.1 i)
  second : ∀ i j, P.mat (p + 2*d) (h.2.2 i j) (h'.2.2 i j)

structure state (d p : ℕ) (s : Raw.State ι R) (s' : Raw.State ι U) : Prop where
  jet : P.jet d p s.1 s'.1
  inv : P.mat p s.2.1 s'.2.1
  vol : P.r p s.2.2 s'.2.2

variable {s : Raw.State ι R} {s' : Raw.State ι U}
variable {h k l m : Raw.MJ ι R} {h' k' l' m' : Raw.MJ ι U}

theorem duoJ (w : ℕ) (hh : P.jet d p h h') (hk : P.jet d q k k') (hle : q ≤ p + w) :
    (P.dualFee w).jet d p (Raw.duoJ h k) (Raw.duoJ h' k') :=
  ⟨fun i j => ⟨hh.val i j, P.mono (hk.val i j) hle⟩,
   fun i j k => ⟨hh.first i j k, P.mono (hk.first i j k) (by omega)⟩,
   fun i j k l => ⟨hh.second i j k l, P.mono (hk.second i j k l) (by omega)⟩⟩

theorem jet_zero : P.jet d p (0 : Raw.MJ ι R) 0 :=
  ⟨fun _ _ => P.mono P.zero (by omega), fun _ _ _ => P.mono P.zero (by omega),
    fun _ _ _ _ => P.mono P.zero (by omega)⟩

theorem constJ (w : ℕ) (hh : P.jet d p h h') :
    (P.dualFee w).jet d p (Raw.constJ h) (Raw.constJ h') :=
  P.duoJ w hh P.jet_zero le_rfl

theorem three : P.r 0 3 3 := by simpa using P.natCast 3

theorem weight {z : R} {dz : ι → R} {ddz : Matrix ι ι R}
    {z' : U} {dz' : ι → U} {ddz' : Matrix ι ι U}
    (hz : P.r q z z') (hdz : P.vec (q + d) dz dz') (hddz : P.mat (q + 2*d) ddz ddz')
    (hh : P.jet d p h h') :
    P.jet d (p + 2*q) (Raw.weight z dz ddz h) (Raw.weight z' dz' ddz' h') := by
  refine ⟨P.mono_mat hh.val (by omega), fun i => ?_, fun i j => ?_⟩
  · exact P.sub_mat (P.mono_mat (P.smul_mat hz (hh.first i)) (by omega))
      (P.mono_mat (P.smul_mat (P.mul_left P.two (hdz i)) hh.val) (by omega))
  · have hz2 : P.r (q + q) (z^2) (z'^2) := by simpa only [pow_two] using P.mul hz hz
    have h6 : P.r 0 6 6 := by simpa using P.natCast 6
    refine P.add_mat (P.sub_mat
      (P.mono_mat (P.smul_mat hz2 (hh.second i j)) (by omega)) ?_)
      (P.mono_mat (P.smul_mat (P.mul (P.mul_left h6 (hdz i)) (hdz j)) hh.val) (by omega))
    exact P.mono_mat (P.smul_mat (P.mul_left P.two hz)
      (P.add_mat (P.add_mat (P.smul_mat (hddz i j) hh.val)
        (P.mono_mat (P.smul_mat (hdz j) (hh.first i)) (by omega)))
        (P.mono_mat (P.smul_mat (hdz i) (hh.first j)) (by omega)))) (by omega)

variable [Fintype ι]

theorem dvol {a h : Matrix ι ι R} {a' h' : Matrix ι ι U} {μ : R} {μ' : U}
    (hv : P.r p μ μ') (ha : P.mat p a a') (hh : P.mat q h h') :
    P.r (p + (p + q)) (Raw.dvol μ a h) (Raw.dvol μ' a' h') :=
  P.mul (P.mul_left P.half hv) (P.sum fun i => P.mul_mat ha hh i i)

theorem tangentState (hs : P.state d p s s') (hh : P.jet d q h h') :
    (P.dualFee (p+q)).state d p (Raw.tangent s h) (Raw.tangent s' h') :=
  ⟨P.duoJ _ hs.jet hh (by omega),
   fun i j => ⟨hs.inv i j, P.mono (P.linInv hs.inv hh.val i j) (by omega)⟩,
   ⟨hs.vol, P.dvol hs.vol hs.inv hh.val⟩⟩

theorem linChrist_fee (hs : P.state d p s s') {h : Matrix ι ι R} {h' : Matrix ι ι U}
    {dh : ι → Matrix ι ι R} {dh' : ι → Matrix ι ι U}
    (hh : P.mat q h h') (hd : ∀ i, P.mat (q + d) (dh i) (dh' i)) (i j k : ι) :
    P.r (3*p + q + d) (EE.linChrist s.2.1 s.1.2.1 h dh i j k)
      (EE.linChrist s'.2.1 s'.1.2.1 h' dh' i j k) :=
  P.add (P.mono (P.christ hs.inv hd i j k) (by omega))
    (P.mono (P.christ (P.linInv hs.inv hh) hs.jet.first i j k) (by omega))

theorem riemannUp_fee (hs : P.state d p s s') (i j k l : ι) :
    P.r (4*p + 2*d) (EE.riemannUp s.2.1 s.1.2.1 s.1.2.2 i j k l)
      (EE.riemannUp s'.2.1 s'.1.2.1 s'.1.2.2 i j k l) := by
  have hc := P.christ hs.inv hs.jet.first
  refine P.add (P.curl (fun a b c d => ?_) i j k l) (P.mono (P.wedge hc hc i j k l) (by omega))
  exact P.mono (P.linChrist_fee hs (hs.jet.first a)
    (fun t => P.mono_mat (hs.jet.second a t) (by omega)) b c d) (by omega)

theorem T (o : Kind) (hs : P.state d p s s') :
    P.mat (9*p + 2*d) (Raw.T o s) (Raw.T o s') := by
  have hr := P.contract (P.riemannUp_fee hs)
  have he : P.mat (6*p + 2*d) (Raw.T .ein s) (Raw.T .ein s') :=
    P.add_mat (P.mono_mat hr (by omega))
      (P.mono_mat (P.smul_mat
        (P.sub (P.mono (P.neg P.three) (by omega)) (P.mul_left P.half (P.pair hs.inv hr)))
        hs.jet.val) (by omega))
  cases o with
  | ric =>
    exact P.add_mat (P.mono_mat hr (by omega))
      (P.mono_mat (P.smul_mat P.three hs.jet.val) (by omega))
  | ein => exact P.mono_mat he (by omega)
  | den => exact P.mono_mat (P.smul_mat (P.mul_left P.two hs.vol) (P.raise hs.inv he)) (by omega)

theorem J (hs : P.state d p s s') (hh : P.jet d q h h') :
    P.vec (5*p + d + q) (Raw.J s h) (Raw.J s' h') :=
  let hc := P.linChrist_fee hs hh.val hh.first
  fun i => P.mono (P.mul (P.mul_left (P.neg P.two) hs.vol)
    (P.sum fun _ => P.sum fun _ =>
      P.sub (P.mul (hs.inv ..) (hc ..)) (P.mul (hs.inv ..) (hc ..)))) (by omega)

variable {u v : ℕ}
variable (o : Kind) (hs : P.state d p s s')
include hs

theorem dT (hh : P.jet d q h h') :
    P.mat (10*p + 2*d + q) (Raw.dT o s h) (Raw.dT o s' h') := fun i j =>
  P.mono (((P.dualFee _).T o (P.tangentState hs hh) i j).2) (by omega)

theorem d2T (hh : P.jet d q h h') (hk : P.jet d r k k') :
    P.mat (11*p + 2*d + q + r) (Raw.d2T o s h k) (Raw.d2T o s' h' k') := fun i j =>
  P.mono (((P.dualFee _).dT o (P.tangentState hs hh)
    (P.constJ _ hk) i j).2) (by omega)

theorem d3T (hh : P.jet d q h h') (hk : P.jet d r k k')
    (hl : P.jet d u l l') :
    P.mat (12*p + 2*d + q + r + u) (Raw.d3T o s h k l) (Raw.d3T o s' h' k' l') := fun i j =>
  P.mono (((P.dualFee _).d2T o (P.tangentState hs hh)
    (P.constJ _ hk) (P.constJ _ hl) i j).2) (by omega)

theorem dJ (hh : P.jet d q h h') (hk : P.jet d r k k') :
    P.vec (6*p + d + q + r) (Raw.dJ s h k) (Raw.dJ s' h' k') := fun i =>
  P.mono (((P.dualFee _).J (P.tangentState hs hh)
    (P.constJ _ hk) i).2) (by omega)

theorem W (hh : P.jet d q h h') (hk : P.jet d r k k') :
    P.vec (6*p + d + q + r) (Raw.W s h k) (Raw.W s' h' k') := fun i =>
  P.sub (P.dJ hs hh hk i) (P.mono (P.dJ hs hk hh i) (by omega))

theorem dW (hl : P.jet d u l l') (hh : P.jet d q h h')
    (hk : P.jet d r k k') :
    P.vec (7*p + d + u + q + r) (Raw.dW s l h k) (Raw.dW s' l' h' k') := fun i =>
  P.mono (((P.dualFee _).W (P.tangentState hs hl)
    (P.constJ _ hh) (P.constJ _ hk) i).2) (by omega)

theorem d2W (hl : P.jet d u l l') (hm : P.jet d v m m')
    (hh : P.jet d q h h') (hk : P.jet d r k k') :
    P.vec (8*p + d + u + v + q + r) (Raw.d2W s l m h k) (Raw.d2W s' l' m' h' k') := fun i =>
  P.mono (((P.dualFee _).dW (P.tangentState hs hl)
    (P.constJ _ hm) (P.constJ _ hh) (P.constJ _ hk) i).2) (by omega)

end Ext.EE.Rel

namespace WAction.Raw

/-! ## Naturality under ring homomorphisms -/

section

variable {X Y : Type}

def mapJet (f : X → Y) (h : MJ ι X) : MJ ι Y :=
  (h.1.map f, fun i => (h.2.1 i).map f, fun i j => (h.2.2 i j).map f)

def mapState (f : X → Y) (s : State ι X) : State ι Y :=
  (mapJet f s.1, s.2.1.map f, f s.2.2)

end

section

variable {A : Type} [FunLike A R U] [RingHomClass A R U] (f : A)

theorem graph_jet (h : MJ ι R) :
    (Rel.graph f).jet 0 0 h (mapJet f h) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem graph_state (s : State ι R) :
    (Rel.graph f).state 0 0 s (mapState f s) :=
  ⟨graph_jet f s.1, fun _ _ => rfl, rfl⟩

theorem mapJet_weight (z : R) (dz : ι → R) (ddz : Matrix ι ι R) (h : MJ ι R) :
    mapJet f (weight z dz ddz h) = weight (f z) (f ∘ dz) (ddz.map f) (mapJet f h) := by
  have hw := (Rel.graph f).weight (q := 0) (z := z) (z' := f z)
    (dz := dz) (dz' := f ∘ dz) (ddz := ddz) (ddz' := ddz.map f)
    rfl (fun _ => rfl) (fun _ _ => rfl) (graph_jet f h)
  exact Prod.ext (Matrix.ext hw.val) (Prod.ext (funext fun i => Matrix.ext (hw.first i))
    (funext fun i => funext fun j => Matrix.ext (hw.second i j)))

variable [Fintype ι] (o : Kind) (s : State ι R)

theorem map_T :
    (T o s).map f = T o (mapState f s) :=
  Matrix.ext ((Rel.graph f).T o (graph_state f s))

theorem map_dT (h : MJ ι R) :
    (dT o s h).map f = dT o (mapState f s) (mapJet f h) :=
  Matrix.ext ((Rel.graph f).dT o (graph_state f s) (graph_jet f h))

theorem map_d2T (h k : MJ ι R) :
    (d2T o s h k).map f =
      d2T o (mapState f s) (mapJet f h) (mapJet f k) :=
  Matrix.ext ((Rel.graph f).d2T o (graph_state f s)
    (graph_jet f h) (graph_jet f k))

theorem map_d3T (h k l : MJ ι R) :
    (d3T o s h k l).map f =
      d3T o (mapState f s) (mapJet f h) (mapJet f k) (mapJet f l) :=
  Matrix.ext ((Rel.graph f).d3T o (graph_state f s)
    (graph_jet f h) (graph_jet f k) (graph_jet f l))

theorem map_J (h : MJ ι R) :
    f ∘ J s h = J (mapState f s) (mapJet f h) :=
  funext ((Rel.graph f).J (graph_state f s) (graph_jet f h))

theorem map_dJ (h k : MJ ι R) :
    f ∘ dJ s h k =
      dJ (mapState f s) (mapJet f h) (mapJet f k) :=
  funext ((Rel.graph f).dJ (graph_state f s)
    (graph_jet f h) (graph_jet f k))

theorem map_W (h k : MJ ι R) :
    f ∘ W s h k =
      W (mapState f s) (mapJet f h) (mapJet f k) :=
  funext ((Rel.graph f).W (graph_state f s)
    (graph_jet f h) (graph_jet f k))

theorem map_dW (l h k : MJ ι R) :
    f ∘ dW s l h k =
      dW (mapState f s) (mapJet f l) (mapJet f h) (mapJet f k) :=
  funext ((Rel.graph f).dW (graph_state f s)
    (graph_jet f l) (graph_jet f h) (graph_jet f k))

theorem map_d2W (l m h k : MJ ι R) :
    f ∘ d2W s l m h k =
      d2W (mapState f s) (mapJet f l) (mapJet f m) (mapJet f h) (mapJet f k) :=
  funext ((Rel.graph f).d2W (graph_state f s)
    (graph_jet f l) (graph_jet f m) (graph_jet f h) (graph_jet f k))

end

/-! ## Two parameters -/

section

omit [Algebra ℚ R]

/-- Interchange the two nilpotent variables. -/
def swap : R[ε][ε] →+* R[ε][ε] where
  toFun x := duo (duo x.fst.fst x.snd.fst) (duo x.fst.snd x.snd.snd)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    simp only [EE.duo_mul, EE.duo_add, TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
    rw [add_add_add_comm]

/-- Send the two nilpotent variables to multiples of `ε`. -/
def mix (a b : R) : R[ε][ε] →+* R[ε] where
  toFun x := duo x.fst.fst (a * x.fst.snd + b * x.snd.fst)
  map_zero' := by simp; rfl
  map_one' := by simp; rfl
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, EE.duo_add]
    congr 1
    ring
  map_mul' x y := by
    simp only [EE.duo_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_add]
    congr 1
    ring

theorem swap_const (h : MJ ι R) :
    mapJet swap (constJ (constJ h)) = constJ (constJ h) := rfl

theorem mix_const (a b : R) (h : MJ ι R) :
    mapJet (mix a b) (constJ (constJ h)) = constJ h := by
  have e (x : R) : mix a b (duo (duo x 0) 0) = duo x 0 := by
    change duo x (a * 0 + b * 0) = duo x 0
    simp
  exact Prod.ext (Matrix.ext fun i j => e _) (Prod.ext
    (funext fun i => Matrix.ext fun _ _ => e _)
    (funext fun i => funext fun j => Matrix.ext fun _ _ => e _))

variable {M : Type} [AddCommMonoid M] [Module R M]

/-- If `f` admits two-parameter analogues compatible with `mix`,
its linear coefficient varies linearly. -/
theorem linear_mix (f : M → R[ε])
    (hf : ∀ x y, ∃ z, ∀ a b : R, mix a b z = f (a • x + b • y)) :
    IsLinearMap R (fun x => (f x).snd) := by
  have h (x y : M) (a b : R) : (f (a • x + b • y)).snd = a * (f x).snd + b * (f y).snd := by
    obtain ⟨z, hz⟩ := hf x y
    have h (c d : R) : c * z.fst.snd + d * z.snd.fst = (f (c • x + d • y)).snd :=
      congrArg TrivSqZeroExt.snd (hz c d)
    have h₁ := h 1 0
    have h₂ := h 0 1
    simp only [one_mul, zero_mul, one_smul, zero_smul, add_zero, zero_add] at h₁ h₂
    rw [← h, h₁, h₂]
  exact ⟨fun x y => by simpa using h x y 1 1, fun c x => by simpa using h x 0 c 0⟩

end

section

variable [Fintype ι]

theorem dvol_eq {u : Matrix ι ι R} (hu : u.IsSymm) (μ : R) (h : Matrix ι ι R) :
    dvol μ u h = EE.linVol μ u h := by
  rw [dvol, EE.linVol, EE.pair_eq_trace_of_isSymm hu]

section

variable (μ : R) (u h k : Matrix ι ι R)

omit [Algebra ℚ R] in
theorem linInv_mix (a b : R) :
    EE.linInv u (a • h + b • k) = a • EE.linInv u h + b • EE.linInv u k := by
  simp [EE.linInv, EE.raise, Matrix.add_mul, Matrix.mul_add]
  exact add_comm _ _

theorem dvol_mix (a b : R) :
    dvol μ u (a • h + b • k) = a * dvol μ u h + b * dvol μ u k := by
  simp only [dvol, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul]
  ring

private def inv2 : Matrix ι ι R :=
  u * h * u * k * u + u * k * u * h * u

omit [Algebra ℚ R] in
private theorem linInv_dual :
    EE.linInv (duoM u (EE.linInv u h)) (duoM k 0) =
      duoM (EE.linInv u k) (inv2 u h k) := by
  rw [EE.linInv, EE.raise, EE.duoM_mul, EE.duoM_mul, EE.duoM_neg]
  simp only [inv2, EE.linInv, EE.raise, Matrix.mul_zero, zero_add, Matrix.neg_mul,
    Matrix.mul_neg, neg_add_rev, neg_neg, Matrix.mul_assoc]

private def vol2 : R :=
  EE.half * μ * (-(u * h * u * k).trace + EE.half * (u * h).trace * (u * k).trace)

private theorem vol2_comm : vol2 μ u h k = vol2 μ u k h := by
  unfold vol2
  rw [Matrix.mul_assoc (u*h), Matrix.mul_assoc (u*k), Matrix.trace_mul_comm (u*h)]
  ring

private theorem dvol_dual :
    dvol (duo μ (dvol μ u h)) (duoM u (EE.linInv u h)) (duoM k 0) =
      duo (dvol μ u k) (vol2 μ u h k) := by
  rw [dvol, EE.half_duo, EE.duoM_mul, EE.trace_duoM, EE.duo_mul, EE.duo_mul]
  unfold dvol vol2
  congr 1
  simp only [Matrix.mul_zero, zero_add, EE.linInv, EE.raise, Matrix.neg_mul, Matrix.trace_neg]
  ring

end

variable (s : State ι R) (h k : MJ ι R)

private theorem double_tangent :
    tangent (tangent s h) (constJ k) =
      (duoJ (duoJ s.1 h) (constJ k),
       duoM (duoM s.2.1 (EE.linInv s.2.1 h.1))
         (duoM (EE.linInv s.2.1 k.1) (inv2 s.2.1 h.1 k.1)),
       duo (duo s.2.2 (dvol s.2.2 s.2.1 h.1))
         (duo (dvol s.2.2 s.2.1 k.1) (vol2 s.2.2 s.2.1 h.1 k.1))) := by
  simp only [tangent, constJ, duoJ, Prod.fst_zero, linInv_dual, dvol_dual]

theorem swap_tangent :
    mapState swap (tangent (tangent s h) (constJ k)) = tangent (tangent s k) (constJ h) := by
  have e : inv2 s.2.1 h.1 k.1 = inv2 s.2.1 k.1 h.1 := add_comm _ _
  rw [double_tangent, double_tangent, e, vol2_comm]
  rfl

theorem mix_tangent (a b : R) :
    mapState (mix a b) (tangent (tangent s h) (constJ k)) = tangent s (a • h + b • k) := by
  rw [double_tangent, tangent]
  simp only [Prod.fst_add, Prod.smul_fst, linInv_mix, dvol_mix]
  rfl

end

section

variable [Fintype ι] (o : Kind) (s : State ι R)

omit [Fintype ι] [Algebra ℚ R] in
private theorem swap_mat {x y : Matrix ι ι R[ε][ε]} (e : x.map swap = y) :
    (x.map TrivSqZeroExt.snd).map TrivSqZeroExt.snd =
      (y.map TrivSqZeroExt.snd).map TrivSqZeroExt.snd := by subst y; rfl

theorem d2T_comm (h k : MJ ι R) :
    d2T o s h k = d2T o s k h := by
  have e := map_T swap o (tangent (tangent s h) (constJ k))
  rw [swap_tangent] at e
  unfold d2T dT
  exact swap_mat e

theorem d3T_comm12 (h k l : MJ ι R) :
    d3T o s h k l = d3T o s k h l := by
  have e := map_dT swap o (tangent (tangent s h) (constJ k)) (constJ (constJ l))
  rw [swap_tangent, swap_const] at e
  unfold d3T d2T
  exact swap_mat e

theorem d3T_comm23 (h k l : MJ ι R) :
    d3T o s h k l = d3T o s h l k := by
  unfold d3T
  rw [d2T_comm]

omit [Fintype ι] [Algebra ℚ R] in
private theorem swap_proj {x y : ι → R[ε][ε]} (e : swap ∘ x = y) :
    (fun i => (x i).snd.snd) = (fun i => (y i).snd.snd) :=
  congrArg (fun x i => (x i).snd.snd) e

theorem d2W_comm12 (l m h k : MJ ι R) :
    d2W s l m h k = d2W s m l h k := by
  have e := map_W swap (tangent (tangent s l) (constJ m)) (constJ (constJ h)) (constJ (constJ k))
  rw [swap_tangent, swap_const, swap_const] at e
  unfold d2W dW
  exact swap_proj e

theorem W_skew (h k : MJ ι R) : W s h k = -W s k h :=
  (neg_sub _ _).symm

theorem dW_skew (l h k : MJ ι R) : dW s l h k = -dW s l k h := by
  unfold dW
  rw [W_skew]
  rfl

theorem d2W_skew (l m h k : MJ ι R) : d2W s l m h k = -d2W s l m k h := by
  unfold d2W
  rw [dW_skew]
  rfl

theorem dW_cyclic (l h k : MJ ι R) :
    dW s l h k + dW s h k l + dW s k l h = 0 := by
  let t (a b c : MJ ι R) := fun i => (dJ (tangent s a) (constJ b) (constJ c) i).snd
  have eq (a b c : MJ ι R) : dW s a b c = t a b c - t a c b := rfl
  have comm (a b c : MJ ι R) : t a b c = t b a c := by
    have e := map_J swap (tangent (tangent s a) (constJ b)) (constJ (constJ c))
    rw [swap_tangent, swap_const] at e
    unfold t dJ
    exact swap_proj e
  rw [eq, eq, eq, comm h l, comm k l, comm k h]
  abel

theorem d2W_cyclic (l m h k : MJ ι R) :
    d2W s l m h k + d2W s l h k m + d2W s l k m h = 0 := by
  funext i
  simp only [d2W, Pi.add_apply, ← TrivSqZeroExt.snd_add]
  have e := congrFun (dW_cyclic (tangent s l) (constJ m) (constJ h) (constJ k)) i
  rw [Pi.add_apply, Pi.add_apply] at e
  rw [e]
  rfl

end

/-! ## Multilinearity -/

section

omit [Algebra ℚ R]

theorem weight_linear (z : R) (dz : ι → R) (ddz : Matrix ι ι R) :
    IsLinearMap R (weight z dz ddz) := by
  constructor
  · intro h k
    ext <;> simp only [weight, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
  · intro r h
    ext <;> simp only [weight, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem duoJ_add (h k l m : MJ ι R) : duoJ h k + duoJ l m = duoJ (h + l) (k + m) := rfl

theorem duoJ_smul (a b : R) (h k : MJ ι R) :
    duo a b • duoJ h k = duoJ (a • h) (a • k + b • h) := rfl

theorem constJ_add (h k : MJ ι R) : constJ (h + k) = constJ h + constJ k := by
  rw [constJ, constJ, constJ, duoJ_add, add_zero]

theorem constJ_smul (a : R) (h : MJ ι R) :
    constJ (a • h) = duo a 0 • constJ h := by
  rw [constJ, constJ, duoJ_smul, zero_smul, add_zero, smul_zero]

theorem duoJ_eps (h k : MJ ι R) : duoJ h k = constJ h + (ε : R[ε]) • constJ k := by
  rw [constJ, constJ, show (ε : R[ε]) = duo 0 1 from rfl, duoJ_smul, duoJ_add]
  simp

private theorem linear_tail_mat {f : MJ ι R[ε] → Matrix ι ι R[ε]} (hf : IsLinearMap R[ε] f) :
    IsLinearMap R (fun h => (f (constJ h)).map TrivSqZeroExt.snd) := by
  constructor
  · intro h k
    rw [constJ_add, hf.map_add]
    rfl
  · intro a h
    rw [constJ_smul, hf.map_smul]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, DualNumber.snd_mul, EE.duo_fst,
      EE.duo_snd, zero_mul, add_zero]

private theorem linear_tail_vec {f : MJ ι R[ε] → ι → R[ε]} (hf : IsLinearMap R[ε] f) :
    IsLinearMap R (fun h i => (f (constJ h) i).snd) := by
  constructor
  · intro h k
    rw [constJ_add, hf.map_add]
    rfl
  · intro a h
    rw [constJ_smul, hf.map_smul]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, DualNumber.snd_mul, EE.duo_fst, EE.duo_snd,
      zero_mul, add_zero]

private theorem linear_mat {f : MJ ι R → Matrix ι ι R}
    (hf : ∀ i j, IsLinearMap R (fun h => f h i j)) : IsLinearMap R f :=
  ⟨fun h k => Matrix.ext fun i j => (hf i j).map_add h k,
    fun a h => Matrix.ext fun i j => (hf i j).map_smul a h⟩

private theorem linear_vec {f : MJ ι R → ι → R}
    (hf : ∀ i, IsLinearMap R (fun h => f h i)) : IsLinearMap R f :=
  ⟨fun h k => funext fun i => (hf i).map_add h k,
    fun a h => funext fun i => (hf i).map_smul a h⟩

section

variable {M N : Type} [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

private theorem linear_add {f g : M → N} (hf : IsLinearMap R f) (hg : IsLinearMap R g) :
    IsLinearMap R (fun x => f x + g x) :=
  (hf.mk' _ + hg.mk' _).isLinear

private theorem linear_sub {f g : M → N} (hf : IsLinearMap R f) (hg : IsLinearMap R g) :
    IsLinearMap R (fun x => f x - g x) :=
  (hf.mk' _ - hg.mk' _).isLinear

private theorem linear_neg {f : M → N} (hf : IsLinearMap R f) :
    IsLinearMap R (fun x => -f x) :=
  (-(hf.mk' _)).isLinear

private theorem linear_mul (a : R) {f : M → R} (hf : IsLinearMap R f) :
    IsLinearMap R (fun x => a * f x) :=
  (a • hf.mk' _).isLinear

private theorem linear_mul' (a : R) {f : M → R} (hf : IsLinearMap R f) :
    IsLinearMap R (fun x => f x * a) := by simpa only [mul_comm a] using linear_mul a hf

private theorem linear_sum [Fintype ι] {f : M → ι → N}
    (hf : ∀ i, IsLinearMap R (fun x => f x i)) :
    IsLinearMap R (fun x => ∑ i, f x i) := by
  constructor
  · intro x y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hf i).map_add x y
  · intro a x
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (hf i).map_smul a x

end

end

section

variable [Fintype ι] (o : Kind) (s : State ι R)

theorem J_linear : IsLinearMap R (J s) := by
  have h₁ (i j : ι) : IsLinearMap R (fun h : MJ ι R => h.1 i j) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ (i j k : ι) : IsLinearMap R (fun h : MJ ι R => h.2.1 i j k) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hi (i j : ι) : IsLinearMap R (fun h : MJ ι R => EE.linInv s.2.1 h.1 i j) := by
    simp only [EE.linInv, EE.raise, Matrix.neg_apply, Matrix.mul_apply]
    exact linear_neg (linear_sum fun _ => linear_mul' _
      (linear_sum fun _ => linear_mul _ (h₁ ..)))
  have hc (i j k : ι) :
      IsLinearMap R (fun h : MJ ι R => EE.linChrist s.2.1 s.1.2.1 h.1 h.2.1 i j k) := by
    simp only [EE.linChrist, EE.christ, Pi.add_apply]
    exact linear_add (linear_mul _ (linear_sum fun _ =>
      linear_mul _ (linear_sub (linear_add (h₂ ..) (h₂ ..)) (h₂ ..))))
      (linear_mul _ (linear_sum fun _ => linear_mul' _ (hi ..)))
  refine linear_vec fun i => ?_
  unfold J EE.boundary
  exact linear_mul _ (linear_sum fun _ => linear_sum fun _ =>
    linear_sub (linear_mul _ (hc ..)) (linear_mul _ (hc ..)))

theorem dT_linear : IsLinearMap R (fun h => dT o s h) := by
  refine linear_mat fun i j => ?_
  unfold dT
  simp only [Matrix.map_apply]
  refine linear_mix _ (fun x y => ⟨T o (tangent (tangent s x) (constJ y)) i j, ?_⟩)
  intro a b
  have e := map_T (mix a b) o (tangent (tangent s x) (constJ y))
  rw [mix_tangent] at e
  exact congrArg (fun A => A i j) e

theorem d2T_linear2 (h : MJ ι R) : IsLinearMap R (fun k => d2T o s h k) := by
  unfold d2T
  exact linear_tail_mat (dT_linear o (tangent s h))

theorem d2T_linear1 (k : MJ ι R) : IsLinearMap R (fun h => d2T o s h k) := by
  have e : (fun h => d2T o s h k) =
      (fun h => d2T o s k h) := funext fun _ => d2T_comm ..
  rw [e]
  exact d2T_linear2 o s k

theorem d3T_linear3 (h k : MJ ι R) : IsLinearMap R (fun l => d3T o s h k l) := by
  unfold d3T
  exact linear_tail_mat (d2T_linear2 o (tangent s h) (constJ k))

theorem d3T_linear2 (h l : MJ ι R) : IsLinearMap R (fun k => d3T o s h k l) := by
  unfold d3T
  exact linear_tail_mat (d2T_linear1 o (tangent s h) (constJ l))

theorem d3T_linear1 (k l : MJ ι R) : IsLinearMap R (fun h => d3T o s h k l) := by
  have e : (fun h => d3T o s h k l) =
      (fun h => d3T o s k h l) := funext fun _ => d3T_comm12 ..
  rw [e]
  exact d3T_linear2 o s k l

theorem dJ_linear2 (h : MJ ι R) : IsLinearMap R (fun k => dJ s h k) := by
  unfold dJ
  exact linear_tail_vec (J_linear (tangent s h))

theorem dJ_linear1 (k : MJ ι R) : IsLinearMap R (fun h => dJ s h k) := by
  refine linear_vec fun i => ?_
  unfold dJ
  refine linear_mix _ (fun x y => ⟨J (tangent (tangent s x) (constJ y)) (constJ (constJ k)) i, ?_⟩)
  intro a b
  have e := map_J (mix a b) (tangent (tangent s x) (constJ y)) (constJ (constJ k))
  rw [mix_tangent, mix_const] at e
  exact congrFun e i

theorem W_linear2 (h : MJ ι R) : IsLinearMap R (fun k => W s h k) := by
  exact linear_sub (dJ_linear2 s h) (dJ_linear1 s h)

theorem W_linear1 (k : MJ ι R) : IsLinearMap R (fun h => W s h k) := by
  exact linear_sub (dJ_linear1 s k) (dJ_linear2 s k)

theorem dW_linear3 (l h : MJ ι R) : IsLinearMap R (fun k => dW s l h k) := by
  unfold dW
  exact linear_tail_vec (W_linear2 (tangent s l) (constJ h))

theorem dW_linear2 (l k : MJ ι R) : IsLinearMap R (fun h => dW s l h k) := by
  unfold dW
  exact linear_tail_vec (W_linear1 (tangent s l) (constJ k))

theorem dW_linear1 (h k : MJ ι R) : IsLinearMap R (fun l => dW s l h k) := by
  refine linear_vec fun i => ?_
  unfold dW
  refine linear_mix _ (fun x y => ⟨W (tangent (tangent s x) (constJ y))
    (constJ (constJ h)) (constJ (constJ k)) i, ?_⟩)
  intro a b
  have e := map_W (mix a b) (tangent (tangent s x) (constJ y))
    (constJ (constJ h)) (constJ (constJ k))
  rw [mix_tangent, mix_const, mix_const] at e
  exact congrFun e i

theorem d2W_linear4 (l m h : MJ ι R) : IsLinearMap R (fun k => d2W s l m h k) := by
  unfold d2W
  exact linear_tail_vec (dW_linear3 (tangent s l) (constJ m) (constJ h))

theorem d2W_linear3 (l m k : MJ ι R) : IsLinearMap R (fun h => d2W s l m h k) := by
  unfold d2W
  exact linear_tail_vec (dW_linear2 (tangent s l) (constJ m) (constJ k))

theorem d2W_linear2 (l h k : MJ ι R) : IsLinearMap R (fun m => d2W s l m h k) := by
  unfold d2W
  exact linear_tail_vec (dW_linear1 (tangent s l) (constJ h) (constJ k))

theorem d2W_linear1 (m h k : MJ ι R) : IsLinearMap R (fun l => d2W s l m h k) := by
  have e : (fun l => d2W s l m h k) =
      (fun l => d2W s m l h k) := funext fun _ => d2W_comm12 ..
  rw [e]
  exact d2W_linear2 s m h k

end

/-! ## Tangent formulas -/

section

omit [Algebra ℚ R]

/-- Constant term. -/
def base : R[ε] →+* R where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem start_mat {x : Matrix ι ι R[ε]} {a : Matrix ι ι R} (h : x.map base = a) :
    x = duoM a (x.map TrivSqZeroExt.snd) := by subst a; rfl

private theorem start_vec {x : ι → R[ε]} {a : ι → R} (h : base ∘ x = a) :
    x = duoV a (fun i => (x i).snd) := by subst a; rfl

private theorem eps_mul (x : R[ε]) : ε * x = duo 0 (base x) := by
  ext
  · simp
  · change 0 * x.snd + 1 * x.fst = x.fst
    simp

private theorem step_mat {f : MJ ι R[ε] → Matrix ι ι R[ε]} (hf : IsLinearMap R[ε] f)
    (h k : MJ ι R) {a b c : Matrix ι ι R}
    (hh : f (constJ h) = duoM a b) (hk : (f (constJ k)).map base = c) :
    f (duoJ h k) = duoM a (b + c) := by
  rw [duoJ_eps, hf.map_add, hf.map_smul, hh, ← hk]
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, EE.duoM_apply, Matrix.map_apply,
    eps_mul, EE.duo_add, add_zero]

private theorem step_vec {f : MJ ι R[ε] → ι → R[ε]} (hf : IsLinearMap R[ε] f)
    (h k : MJ ι R) {a b c : ι → R}
    (hh : f (constJ h) = duoV a b) (hk : base ∘ f (constJ k) = c) :
    f (duoJ h k) = duoV a (b + c) := by
  rw [duoJ_eps, hf.map_add, hf.map_smul, hh, ← hk]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, EE.duoV_apply, Function.comp_apply,
    eps_mul, EE.duo_add, add_zero]

end

section

variable [Fintype ι] (o : Kind) (s : State ι R)

theorem T_tangent (h : MJ ι R) :
    T o (tangent s h) =
      duoM (T o s) (dT o s h) := by
  unfold dT
  exact start_mat (map_T base o (tangent s h))

theorem dT_tangent_const (h k : MJ ι R) :
    dT o (tangent s h) (constJ k) =
      duoM (dT o s k) (d2T o s h k) := by
  unfold d2T
  exact start_mat (map_dT base o (tangent s h) (constJ k))

theorem dT_tangent (h k k' : MJ ι R) :
    dT o (tangent s h) (duoJ k k') =
      duoM (dT o s k) (d2T o s h k + dT o s k') := by
  refine step_mat (dT_linear o (tangent s h)) k k' ?_
    (map_dT base o (tangent s h) (constJ k'))
  exact dT_tangent_const o s h k

theorem d2T_tangent_const (h k l : MJ ι R) :
    d2T o (tangent s h) (constJ k) (constJ l) =
      duoM (d2T o s k l) (d3T o s h k l) := by
  unfold d3T
  exact start_mat (map_d2T base o (tangent s h) (constJ k) (constJ l))

theorem d2T_tangent (h k l k' l' : MJ ι R) :
    d2T o (tangent s h) (duoJ k k') (duoJ l l') =
      duoM (d2T o s k l) (d3T o s h k l + d2T o s k' l + d2T o s k l') := by
  refine step_mat (d2T_linear2 o (tangent s h) (duoJ k k')) l l' ?_
    (map_d2T base o (tangent s h) (duoJ k k') (constJ l'))
  refine step_mat (d2T_linear1 o (tangent s h) (constJ l)) k k' ?_
    (map_d2T base o (tangent s h) (constJ k') (constJ l))
  exact d2T_tangent_const o s h k l

theorem J_tangent_const (h k : MJ ι R) :
    J (tangent s h) (constJ k) =
      duoV (J s k) (dJ s h k) := by
  unfold dJ
  exact start_vec (map_J base (tangent s h) (constJ k))

theorem J_tangent (h k k' : MJ ι R) :
    J (tangent s h) (duoJ k k') =
      duoV (J s k) (dJ s h k + J s k') := by
  refine step_vec (J_linear (tangent s h)) k k' ?_
    (map_J base (tangent s h) (constJ k'))
  exact J_tangent_const s h k

theorem W_tangent_const (l h k : MJ ι R) :
    W (tangent s l) (constJ h) (constJ k) =
      duoV (W s h k) (dW s l h k) := by
  unfold dW
  exact start_vec (map_W base (tangent s l) (constJ h) (constJ k))

theorem W_tangent (l h k h' k' : MJ ι R) :
    W (tangent s l) (duoJ h h') (duoJ k k') =
      duoV (W s h k) (dW s l h k + W s h' k + W s h k') := by
  refine step_vec (W_linear2 (tangent s l) (duoJ h h')) k k' ?_
    (map_W base (tangent s l) (duoJ h h') (constJ k'))
  refine step_vec (W_linear1 (tangent s l) (constJ k)) h h' ?_
    (map_W base (tangent s l) (constJ h') (constJ k))
  exact W_tangent_const s l h k

theorem dW_tangent_const (l m h k : MJ ι R) :
    dW (tangent s l) (constJ m) (constJ h) (constJ k) =
      duoV (dW s m h k) (d2W s l m h k) := by
  unfold d2W
  exact start_vec (map_dW base (tangent s l) (constJ m) (constJ h) (constJ k))

theorem dW_tangent (l m h k m' h' k' : MJ ι R) :
    dW (tangent s l) (duoJ m m') (duoJ h h') (duoJ k k') =
      duoV (dW s m h k) (d2W s l m h k + dW s m' h k + dW s m h' k + dW s m h k') := by
  refine step_vec (dW_linear3 (tangent s l) (duoJ m m') (duoJ h h')) k k' ?_
    (map_dW base (tangent s l) (duoJ m m') (duoJ h h') (constJ k'))
  refine step_vec (dW_linear2 (tangent s l) (duoJ m m') (constJ k)) h h' ?_
    (map_dW base (tangent s l) (duoJ m m') (constJ h') (constJ k))
  refine step_vec (dW_linear1 (tangent s l) (constJ h) (constJ k)) m m' ?_
    (map_dW base (tangent s l) (constJ m') (constJ h) (constJ k))
  exact dW_tangent_const s l m h k

end

theorem weight_duo (z : R) (dz : ι → R) (ddz : Matrix ι ι R) (h k : MJ ι R) :
    weight (duo z 0) (duoV dz 0) (duoM ddz 0) (duoJ h k) =
      duoJ (weight z dz ddz h) (weight z dz ddz k) := by
  have e (v : MJ ι R) : weight (duo z 0) (duoV dz 0) (duoM ddz 0) (constJ v) =
      constJ (weight z dz ddz v) :=
    (mapJet_weight (algebraMap R R[ε]) z dz ddz v).symm
  rw [duoJ_eps, (weight_linear ..).map_add, (weight_linear ..).map_smul, e, e, ← duoJ_eps]

section

variable [Fintype ι] (s : State ι R) (h : MJ ι R)

theorem dN_eq :
    dN s h = EE.linRicci s.2.1 s.1.2.1 s.1.2.2 h.1 h.2.1 h.2.2 + (3 : R) • h.1 := by
  simp only [dN, dT, T, tangent, duoJ, EE.ricci_duo]
  rw [show (3 : R[ε]) = duo 3 0 from rfl, EE.duoM_smul, zero_smul, add_zero, EE.duoM_add]
  rfl

theorem dB_eq :
    dB s h = EE.linEinstein (-3) s.1.1 s.2.1 s.1.2.1 s.1.2.2 h.1 h.2.1 h.2.2 := by
  simp only [dB, dT, T, tangent, duoJ]
  rw [show (-3 : R[ε]) = duo (-3) 0 by
    rw [show (3 : R[ε]) = duo 3 0 from rfl, EE.duo_neg, neg_zero],
    EE.einstein_duo]
  rfl

theorem dS_eq (hu : s.2.1.IsSymm) :
    dS s h = EE.linDensity (-3) s.2.2 s.1.1 s.2.1 s.1.2.1 s.1.2.2 h.1 h.2.1 h.2.2 := by
  simp only [dS, dT, T, tangent, duoJ, dvol_eq hu]
  rw [show (-3 : R[ε]) = duo (-3) 0 by
    rw [show (3 : R[ε]) = duo 3 0 from rfl, EE.duo_neg, neg_zero],
    EE.density_duo]
  rfl

end

/-! ## Quadratic and cubic expansions -/

section

variable [Fintype ι] (o : Kind) (s : State ι R)

/-- Coefficient 12 if `h`, `k` are the metric coefficients 1, 2 and
`c` is the metric coefficient 12. -/
def p2T (h k c : MJ ι R) : Matrix ι ι R :=
  d2T o s h k + dT o s c

/-- Coefficient 123, excluding the linearized term on the metric
coefficient 123. Here `a`, `b`, `c` name the metric coefficients 23, 13,
12, respectively (opposite `h`, `k`, `l`). -/
def p3T (h k l a b c : MJ ι R) : Matrix ι ι R :=
  d3T o s h k l + d2T o s h a + d2T o s k b + d2T o s l c

theorem dT_tangent_p2 (h k c : MJ ι R) :
    dT o (tangent s h) (duoJ k c) = duoM (dT o s k) (p2T o s h k c) :=
  dT_tangent o s h k c

theorem p2T_tangent (h k l a b c f : MJ ι R) :
    p2T o (tangent s h) (duoJ k c) (duoJ l b) (duoJ a f) =
      duoM (p2T o s k l a) (p3T o s h k l a b c + dT o s f) := by
  rw [p2T, d2T_tangent, dT_tangent, EE.duoM_add, p2T, p3T, d2T_comm o s c l]
  congr 1
  abel

theorem p2T_tangent_p3 (h k l a b c : MJ ι R) :
    p2T o (tangent s h) (duoJ k c) (duoJ l b) (duoJ a 0) =
      duoM (p2T o s k l a) (p3T o s h k l a b c) := by
  rw [p2T_tangent, (dT_linear o s).map_zero, add_zero]

theorem T_second (h k c : MJ ι R) :
    T o (tangent (tangent s h) (duoJ k c)) =
      duoM (duoM (T o s) (dT o s h)) (duoM (dT o s k) (p2T o s h k c)) := by
  rw [T_tangent, T_tangent, dT_tangent, p2T]

theorem T_third (h k l a b c f : MJ ι R) :
    T o (tangent (tangent (tangent s h) (duoJ k c)) (duoJ (duoJ l b) (duoJ a f))) =
      duoM
        (duoM (duoM (T o s) (dT o s h)) (duoM (dT o s k) (p2T o s h k c)))
        (duoM (duoM (dT o s l) (p2T o s h l b))
          (duoM (p2T o s k l a) (p3T o s h k l a b c + dT o s f))) := by
  rw [T_second, T_tangent, dT_tangent, dT_tangent, p2T_tangent]
  simp only [p2T]

end

/-! ## Converting between equations -/

section

variable [Fintype ι]

/-- Convert the Ricci output to any of the three output types. -/
def convertOut (o : Kind) (s : State ι R) (A : Matrix ι ι R) : Matrix ι ι R :=
  let e := EE.rev s.1.1 s.2.1 A
  match o with
  | .ric => A
  | .ein => e
  | .den => (2 * s.2.2) • EE.raise s.2.1 e

theorem convertOut_tangent (o : Kind) (s : State ι R) (h : MJ ι R) (A : Matrix ι ι R) :
    convertOut o (tangent s h) (duoM 0 A) = duoM 0 (convertOut o s A) := by
  have hj (u : Matrix ι ι R) : EE.pair u 0 = 0 := by simp [EE.pair]
  cases o <;>
    simp only [convertOut, tangent, duoJ, EE.rev, EE.pair_duo, EE.half_duo,
      EE.duo_mul, hj, mul_zero, add_zero, EE.duoM_smul, zero_smul, zero_add,
      EE.duoM_sub, sub_self, EE.raise, EE.duoM_mul, Matrix.zero_mul,
      EE.two_duo, smul_zero]

theorem convertOut_zero (o : Kind) (s : State ι R) : convertOut o s 0 = 0 := by
  cases o <;> simp [convertOut, EE.rev, EE.pair, EE.raise]

variable [DecidableEq ι]

/-- A state carrying a metric and its inverse. -/
structure Sound (s : State ι R) : Prop where
  metric : EE.IsMetric s.1.1
  inv : s.2.1 = s.1.1⁻¹

namespace Sound

variable {s : State ι R}

/-- Perturbing in a symmetric direction preserves soundness. -/
theorem dual {h : MJ ι R} (hs : Sound s) (hh : h.1.IsSymm) : Sound (tangent s h) := by
  refine ⟨hs.metric.duo hh, ?_⟩
  simp only [tangent, duoJ, hs.inv, EE.inv_duoM hs.metric.isUnit_det]

omit [Algebra ℚ R] in
theorem pair_scale (hs : Sound s) (c : R) :
    EE.pair s.2.1 (c • s.1.1) = c * ↑(Fintype.card ι) := by
  rw [hs.inv, hs.metric.pair_inv, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ hs.metric.isUnit_det, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]

variable (hs : Sound s) (hd : Fintype.card ι = 4)
include hs hd

theorem rev_invol (A : Matrix ι ι R) :
    EE.rev s.1.1 s.2.1 (EE.rev s.1.1 s.2.1 A) = A := by
  have p (H : Matrix ι ι R) :
      EE.pair s.2.1 (A - H) = EE.pair s.2.1 A - EE.pair s.2.1 H := by
    simp [EE.pair, mul_sub, Finset.sum_sub_distrib]
  have h (x : R) : x - EE.half * x * 4 = -x := by
    have e : EE.half * x * 4 = 2 * (2 * EE.half) * x := by ring
    rw [e, EE.two_mul_half]
    ring
  rw [EE.rev, EE.rev, p, hs.pair_scale, hd, Nat.cast_ofNat, h, mul_neg, neg_smul,
    sub_neg_eq_add, sub_add_cancel]

theorem injective_rev : Function.Injective (EE.rev s.1.1 s.2.1) :=
  Function.Involutive.injective (hs.rev_invol hd)

theorem injective_convertOut {o : Kind} (hv : o = .den → IsUnit s.2.2) :
    Function.Injective (convertOut o s) := by
  cases o with
  | ric => exact fun _ _ h => h
  | ein => exact hs.injective_rev hd
  | den =>
    intro A B h
    have hu : IsUnit s.2.1 := by
      rw [hs.inv]
      exact ⟨⟨_, s.1.1, Matrix.nonsing_inv_mul _ hs.metric.isUnit_det,
        Matrix.mul_nonsing_inv _ hs.metric.isUnit_det⟩, rfl⟩
    simp only [convertOut, EE.raise, (EE.isUnit_two.mul (hv rfl)).smul_left_cancel,
      hu.mul_left_inj, hu.mul_right_inj] at h
    exact hs.injective_rev hd h

theorem B_rev : B s = EE.rev s.1.1 s.2.1 (N s) := by
  have p (A H : Matrix ι ι R) :
      EE.pair s.2.1 (A + H) = EE.pair s.2.1 A + EE.pair s.2.1 H := by
    simp [EE.pair, mul_add, Finset.sum_add_distrib]
  have h (x : R) : (-3 - EE.half * x) = 3 - EE.half * (x + 3*4) := by
    have e : EE.half * (3*4) = (2 * EE.half) * (6 : R) := by ring
    rw [mul_add, e, EE.two_mul_half]
    ring
  simp only [B, N, T, EE.rev, EE.einstein, p, hs.pair_scale, hd, Nat.cast_ofNat]
  rw [h, sub_smul, EE.scalar, ← add_sub_assoc]

theorem convert_T (o : Kind) : T o s = convertOut o s (N s) := by
  cases o with
  | ric => rfl
  | ein => exact hs.B_rev hd
  | den =>
    simp only [convertOut, ← hs.B_rev hd]
    rfl

omit hd hs [CommRing R] [Fintype ι] [DecidableEq ι] [Algebra ℚ R] in
private theorem snd {A B C D : Matrix ι ι R}
    (h : duoM A B = duoM C D) : B = D :=
  congrArg (Matrix.map · TrivSqZeroExt.snd) h

variable (o : Kind) {h k l a b c : MJ ι R}
variable (hh : h.1.IsSymm) (hk : k.1.IsSymm) (hl : l.1.IsSymm)
variable (ha : a.1.IsSymm) (hb : b.1.IsSymm) (hc : c.1.IsSymm)
variable (h0 : T .ric s = 0) (h1 : dT .ric s h = 0)
variable (h2 : dT .ric s k = 0) (h3 : dT .ric s l = 0)

include hh h0

theorem convert_dT : dT o s h = convertOut o s (dN s h) := by
  have e := (hs.dual hh).convert_T hd o
  rw [T_tangent, N, T_tangent, h0, convertOut_tangent] at e
  exact snd e

include hk hc h1 h2

theorem convert_p2T : p2T o s h k c = convertOut o s (p2T .ric s h k c) := by
  have e := (hs.dual hh).convert_dT hd o (h := duoJ k c)
    (EE.duoM_isSymm hk hc) (by rw [T_tangent, h0, h1, EE.duoM_zero])
  rw [dT_tangent_p2, dN, dT_tangent_p2, h2, convertOut_tangent] at e
  exact snd e

include hl ha hb h3

theorem convert_p3T (h12 : p2T .ric s h k c = 0)
    (h13 : p2T .ric s h l b = 0) (h23 : p2T .ric s k l a = 0) :
    p3T o s h k l a b c = convertOut o s (p3T .ric s h k l a b c) := by
  have e := (hs.dual hh).convert_p2T hd o
    (h := duoJ k c) (k := duoJ l b) (c := duoJ a 0)
    (EE.duoM_isSymm hk hc) (EE.duoM_isSymm hl hb)
    (EE.duoM_isSymm ha Matrix.isSymm_zero)
    (by rw [T_tangent, h0, h1, EE.duoM_zero])
    (by rw [dT_tangent_p2, h2, h12, EE.duoM_zero])
    (by rw [dT_tangent_p2, h3, h13, EE.duoM_zero])
  rw [p2T_tangent_p3, p2T_tangent_p3, h23, convertOut_tangent] at e
  exact snd e

end Sound

end

end WAction.Raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
