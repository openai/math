module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse.Scale

/-!
# Null profile

Stress of the plane model is null dust. We only need the assertion
in the last index: this kills the first-order Maxwell source, hence
also the electric source.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

variable [FluxTheory] [TT.KTheory] [Diamond.ZoomAPI] [InstallTheory] [WallMotionTheory]
  [DiracTheory] [WAction.Theory] [Ward.KStripTheory]
variable [EE.Theory] [Ward.CurlbackTheory] [FG.Theory]
variable [TubeTheory] [LinChangeTheory] [KPolarAPI] [PlumeTheory]

namespace Plane

section Raw

open WAction.Raw
open scoped DualNumber

variable {R ι : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]
local notation "V" => ι → R
local notation "M" => Matrix ι ι R

structure Pair (k v : V) (u : M) : Prop where
  right : u *ᵥ k = v
  left : k ᵥ* u = v
  null : k ⬝ᵥ v = 0

structure Kill (v : V) (a : M) : Prop where
  right : a *ᵥ v = 0
  left : v ᵥ* a = 0

def lay (k : V) (a : M) (i : ι) := k i • a

variable {k v : ι → R} {u a b : Matrix ι ι R}

theorem inv_kill (p : Pair k v u) (h : Kill v a) :
    Kill k (EE.linInv u a) := by
  constructor
  · rw [EE.linInv,EE.raise,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,p.right,
      ← Matrix.mulVec_mulVec,h.right,Matrix.mulVec_zero,neg_zero]
  · simp only [EE.linInv,EE.raise,Matrix.vecMul_neg,← Matrix.vecMul_vecMul,p.left,h.left,
      Matrix.zero_vecMul,neg_zero]

abbrev Gamma (k : V) (u a : M) := EE.christ u (lay k a)

def T (u a : M) : M := (EE.half : R) • (u * aᵀ)

theorem Γ (p : Pair k v u) (a : M) (i j l) :
    Gamma k u a i j l =
      k j * T u a i l + k l * T u a i j - v i * (EE.half * a j l) := by
  rw [← p.right]
  simp only [Gamma,EE.christ,lay,Matrix.smul_apply,smul_eq_mul,T,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.mulVec,dotProduct,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kT (p : Pair k v u) (h : Kill v a) (l) :
    ∑ i, k i * T u a i l = 0 := by
  have e : k ᵥ* T u a = 0 := by
    rw [T,Matrix.vecMul_smul,← Matrix.vecMul_vecMul,p.left,
      Matrix.vecMul_transpose,h.right,smul_zero]
  exact congrFun e l

theorem Tv (h : Kill v a) (u : M) (i) :
    ∑ l, T u a i l * v l = 0 := by
  have e : T u a *ᵥ v = 0 := by
    rw [T,Matrix.smul_mulVec,← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
      h.left,Matrix.mulVec_zero,smul_zero]
  exact congrFun e i

theorem vn (p : Pair k v u) : ∑ i, k i * v i = 0 := p.null

theorem va (h : Kill v a) (j) : ∑ i, v i * a i j = 0 := congrFun h.left j

theorem kΓ (p : Pair k v u) (h : Kill v a) (j l) :
    ∑ i, k i * Gamma k u a i j l = 0 := by
  calc
    _ = ∑ i, ((k i * T u a i l) * k j + (k i * T u a i j) * k l -
        (k i * v i) * (EE.half * a j l)) :=
      Finset.sum_congr rfl fun _ _ => by rw [Γ p]; ring
    _ = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.sum_mul,
        kT p h,vn p]; ring

theorem vΓ (p : Pair k v u) (h : Kill v a) (i l) :
    ∑ j, v j * Gamma k u a i j l = 0 := by
  calc
    _ = ∑ j, ((k j * v j) * T u a i l + (T u a i j * v j) * k l -
        (v j * a j l) * (EE.half * v i)) :=
      Finset.sum_congr rfl fun _ _ => by rw [Γ p]; ring
    _ = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.sum_mul,
        Tv h,vn p,va h]; ring

theorem trΓ (p : Pair k v u) (h : Kill v a) (l) :
    ∑ i, Gamma k u a i i l = (∑ i, T u a i i) * k l := by
  calc
    _ = ∑ i, (k i * T u a i l + T u a i i * k l - v i * a i l * EE.half) :=
      Finset.sum_congr rfl fun _ _ => by rw [Γ p]; ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.sum_mul,
        kT p h,va h]; ring

def cross (k : V) (u a : M) (j : ι) :=
  ∑ i, ∑ m, T u a i m * Gamma k u a m i j

theorem crossΓ (p : Pair k v u) (h : Kill v a) (j l) :
    ∑ i, ∑ m, Gamma k u a i l m * Gamma k u a m i j = cross k u a j * k l := by
  calc
    _ = ∑ i, ∑ m, ((T u a i m * Gamma k u a m i j) * k l +
        (k m * Gamma k u a m i j) * T u a i l -
        (v i * Gamma k u a m i j) * (EE.half * a l m)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Γ p]; ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.sum_mul,
        kΓ p h,zero_mul,add_zero]
      suffices ∑ i, ∑ m, v i * Gamma k u a m i j * (EE.half * a l m) = 0 by
        rw [this,sub_zero]; rfl
      rw [Finset.sum_comm]; simp [← Finset.sum_mul,vΓ p h]

theorem trace_cross (p : Pair k v u) (h : Kill v a) (j l) :
    ∑ i, ∑ m, Gamma k u a i i m * Gamma k u a m l j = 0 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,trΓ p h, mul_assoc]
  rw [← Finset.mul_sum,kΓ p h,mul_zero]

def bed (k : V) (a : M) (i j : ι) := k i • lay k a j

def dG (k : V) (u a b : M) (i j l) :=
  Gamma k u b i j l + Gamma k (EE.linInv u a) a i j l

theorem dΓ (k : V) (u a b : M) (m i j l) :
    EE.dChrist u (lay k a) (bed k b) m i j l = k m * dG k u a b i j l := by
  have e : EE.linInv u (lay k a m) = k m • EE.linInv u a := by
    rw [EE.linInv,EE.raise,lay,mul_smul_comm,smul_mul_assoc, ← smul_neg]; rfl
  simp only [EE.dChrist, EE.linChrist,e, Pi.add_apply, dG]
  rw [mul_add]
  congr 1
  all_goals
    simp only [Gamma, EE.christ,bed,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem kdG (p : Pair k v u) (h : Kill v a) (g : Kill v b) (l j) :
    ∑ i, k i * dG k u a b i l j = 0 := by
  simp only [dG,mul_add,Finset.sum_add_distrib,kΓ p g,zero_add]
  exact kΓ (v := 0) ⟨(inv_kill p h).right,(inv_kill p h).left,by simp⟩
    ⟨by simp,by simp⟩ _ _

theorem ric (p : Pair k v u) (h : Kill v a) (g : Kill v b) (j l) :
    EE.ricci u (lay k a) (bed k b) j l =
      (-(∑ i, dG k u a b i i j) - cross k u a j) * k l := by
  simp only [EE.ricci,EE.contract,Matrix.of_apply,EE.riemannUp,Pi.add_apply,EE.curl,
    EE.wedge,dΓ,Finset.sum_sub_distrib,Finset.sum_add_distrib,kdG p h g]
  rw [trace_cross p h,crossΓ p h,← Finset.mul_sum]
  ring

/-! ### Passage to the metric Hessian, with dual numbers -/

open Ext.EE (duo duoV duoM)

theorem duo_sum (a b : V) :
    ∑ i, duo (a i) (b i) = duo (∑ i, a i) (∑ i, b i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,ih,EE.duo_add,Finset.sum_insert hi,Finset.sum_insert hi]

theorem mulVec_duo (a b : M) (v : V) :
    duoM a b *ᵥ duoV v 0 = duoV (a *ᵥ v) (b *ᵥ v) := by
  funext i; simp [Matrix.mulVec,dotProduct,EE.duoV,EE.duo_mul,duo_sum]

theorem vecMul_duo (a b : M) (v : V) :
    duoV v 0 ᵥ* duoM a b = duoV (v ᵥ* a) (v ᵥ* b) := by
  funext i; simp [Matrix.vecMul,dotProduct,EE.duoV,EE.duo_mul,duo_sum]

theorem Kill.dual (h : Kill v a) (g : Kill v b) :
    Kill (duoV v 0) (duoM a b) := by
  constructor
  · rw [mulVec_duo,h.right,g.right]; rfl
  · rw [vecMul_duo,h.left,g.left]; rfl

theorem Pair.dual (p : Pair k v u) (h : Kill v a) :
    Pair (duoV k 0) (duoV v 0) (duoM u (EE.linInv u a)) := by
  constructor
  · rw [mulVec_duo,p.right,(inv_kill p h).right]
  · rw [vecMul_duo,p.left,(inv_kill p h).left]
  · simp [dotProduct,EE.duoV,EE.duo_mul,duo_sum]
    rw [vn p]; rfl

def Aligned (k v : V) (j : MJ ι R) : Prop :=
  ∃ a b : M, Kill v a ∧ Kill v b ∧ j.2.1 = lay k a ∧ j.2.2 = bed k b

theorem Kill.zero (v : V) : Kill v 0 := ⟨by simp,by simp⟩

theorem Aligned.flat (k v : V) (a : M) : Aligned k v (a,0,0) :=
  ⟨0,0,Kill.zero _,Kill.zero _,by funext; simp [lay],by funext i j; simp [bed,lay]⟩

variable {x y : MJ ι R} {s : State ι R}

theorem Aligned.dual (h : Aligned k v x) (g : Aligned k v y) :
    Aligned (duoV k 0) (duoV v 0) (duoJ x y) := by
  obtain ⟨_,_,a,b,c,d⟩ := h
  obtain ⟨_,_,e,f,g,h⟩ := g
  refine ⟨_,_,a.dual e,b.dual f,?_,?_⟩
  · funext i; simp [duoJ,c,g,lay,EE.duoV,EE.duoM_smul]
  · funext i j; simp [duoJ,d,h,bed,lay,EE.duoV,EE.duoM_smul]

structure Spray (k v : V) (x : MJ ι R) : Prop where
  value : Kill v x.1
  jet : Aligned k v x

theorem Spray.const (h : Spray k v x) :
    Spray (duoV k 0) (duoV v 0) (constJ x) :=
  ⟨h.value.dual (Kill.zero v),h.jet.dual (.flat _ _ 0)⟩

structure Jet (k v : V) (s : State ι R) : Prop where
  pair : Pair k v s.2.1
  aligned : Aligned k v s.1

theorem Jet.tan (p : Jet k v s) (h : Spray k v x) :
    Jet (duoV k 0) (duoV v 0) (tangent s x) :=
  ⟨p.pair.dual h.value,p.aligned.dual h.jet⟩

def ricOnly (s : State ι R) := EE.ricci s.2.1 s.1.2.1 s.1.2.2

theorem Jet.pure (p : Jet k v s) (i j) {l} (e : k l = 1) :
    ricOnly s i j = ricOnly s i l * k j := by
  obtain ⟨_,_,a,b,c,d⟩ := p.aligned
  rw [ricOnly,c,d,ric p.pair a b,ric p.pair a b,e,mul_one]

theorem raw_pair (i j) : Raw.d2N s x y i j =
    (ricOnly (tangent (tangent s x) (constJ y)) i j).snd.snd := by
  unfold Raw.d2N Raw.d2T Raw.dT Raw.T
  simp only [Matrix.map_apply,Matrix.add_apply,TrivSqZeroExt.snd_add]
  refine (congrArg (_ + ·) ?_).trans (add_zero _)
  rw [show (3 : R[ε][ε]) = 1 + 1 + 1 by norm_num, add_smul,add_smul,one_smul]
  simp [tangent,constJ,duoJ]

theorem raw_pure (p : Jet k v s) (h : Spray k v x) (g : Spray k v y)
    (i j) {l} (e : k l = 1) :
    Raw.d2N s x y i j = Raw.d2N s x y i l * k j := by
  rw [raw_pair,raw_pair, ((p.tan h).tan g.const).pure i j (l := l)]
  · simp [EE.duoV]
  · simp [EE.duoV,e]; rfl

end Raw

/-! ## Profile calculus -/

abbrev row := K → M4 KC

def prime (f : row) (t) := difZ f t 1
def sheet (k : V4 K) (f : row) (X : V4 K) := f (k ⬝ᵥ X)
def bar (f : row) (t) := (f t).map (starRingEnd KC)
abbrev col (v : V4 K) := inc ∘ v

structure Profile (k v : V4 K) (f : row) : Prop where
  price : Price 0 k
  regular : RegularZ 0 f {t | Price 0 t}
  kill {t} : Price 0 t → Kill (col v) (f t)

variable {k v X : V4 K} {f : row} {t : K}

theorem Profile.hol (p : Profile k v f) (ht : Price 0 t) : HolAt f t :=
  ⟨_,p.regular.hol _ ht⟩

theorem stay {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {x : A} (hx : Price 0 x) : ∀ᶠ y in nhdsZ x, Price 0 y :=
  ⟨0,fun y hy => by
    rw [← sub_add_cancel y x]
    exact Price.add (High.price hy) hx⟩

theorem Profile.diff (p : Profile k v f) : Profile k v (prime f) := by
  refine ⟨p.price,RegularZ.difZ_self p.regular (.const _),fun {t} ht => ?_⟩
  have d (L : M4 KC →ₗ[K] V4 KC) (z : ∀ s, Price 0 s → L (f s) = 0) :
      L (prime f t) = 0 := by
    have e := (((p.hol ht).hasDifZ 1).linear L).congr
      (g := fun _ => 0) ((stay ht).mono fun s => z s)
    exact e.difZ.symm.trans (HasDifZ.const _).difZ
  exact ⟨d ((Matrix.mulVecBilin K K).flip (col v)) (fun _ hs => (p.kill hs).right),
    d (Matrix.vecMulBilin K K (col v)) (fun _ hs => (p.kill hs).left)⟩

theorem Profile.other (p : Profile k v f) : Profile k v (bar f) := by
  refine ⟨p.price,.matrix fun i j => (p.regular.entry i j).conj,fun ht => ⟨?_,?_⟩⟩
  · funext i
    simpa [bar,Matrix.mulVec,dotProduct,col,inc] using
      congrArg (starRingEnd KC) (congrFun (p.kill ht).right i)
  · funext i
    simpa [bar,Matrix.vecMul,dotProduct,col,inc] using
      congrArg (starRingEnd KC) (congrFun (p.kill ht).left i)

theorem dot_d (k X : V4 K) (i) :
    HasDifZ (fun Y => k ⬝ᵥ Y) X (Pi.single i 1) (k i) := by
  rw [show k i = k ⬝ᵥ Pi.single i 1 by simp]
  exact HasDifZ.id.linear (dotProductBilin K K k)

namespace Profile

theorem dot (p : Profile k v f) (hx : Price 0 X) : Price 0 (k ⬝ᵥ X) := by zprice [p.price,hx]

theorem partial_d (p : Profile k v f) (hx : Price 0 X) (i) :
    HasDifZ (sheet k f) X (Pi.single i 1) (col k i • prime f (k ⬝ᵥ X)) := by
  have h := p.hol (p.dot hx)
  rw [col,Function.comp_apply,inc,algebraMap_smul,prime,← h.difZ_dir_smul,
    smul_eq_mul,mul_one]
  exact (dot_d k X i).comp h

theorem dm (p : Profile k v f) (hx : Price 0 X) (i) :
    EE.Spot.dm (sheet k f) X i = col k i • prime f (k ⬝ᵥ X) :=
  Matrix.ext fun a b =>
    ((p.partial_d hx i).linear (Matrix.entryLinearMap K KC a b)).difZ

theorem ddm (p : Profile k v f) (hx : Price 0 X) (i j) :
    EE.Spot.ddm (sheet k f) X i j = bed (col k) (prime (prime f) (k ⬝ᵥ X)) i j := by
  have d : HasDifZ (fun Y => EE.Spot.dm (sheet k f) Y j) X (Pi.single i 1)
      (bed (col k) (prime (prime f) (k ⬝ᵥ X)) i j) := by
    rw [bed,lay,smul_comm,col,Function.comp_apply,inc,algebraMap_smul]
    refine ((p.diff.partial_d hx i).const_smul _).congr ?_
    filter_upwards [stay hx] with Y hy
    rw [p.dm hy,col,Function.comp_apply,inc,algebraMap_smul]
    rfl
  exact Matrix.ext fun a b => (d.linear (Matrix.entryLinearMap K KC a b)).difZ

end Profile

theorem wjet_eq (g : Disk K KC) (X) : wjet 1 g X = WAction.jet g X := by
  simp [wjet,dz,ddz,D_const,Raw.weight]

theorem Profile.spray (p : Profile k v f) (hx : Price 0 X) :
    Spray (col k) (col v) (wjet 1 (sheet k f) X) := by
  rw [wjet_eq]
  have a := p.dot hx
  exact ⟨p.kill a,_,_,p.diff.kill a,p.diff.diff.kill a,
    funext (p.dm hx), funext fun _ => funext (p.ddm hx _)⟩

theorem Profile.constant (p : Profile k v f) (hx : Price 0 X)
    {Y} (hy : Price 0 Y) (e : k ⬝ᵥ X = k ⬝ᵥ Y) :
    wjet 1 (sheet k f) X = wjet 1 (sheet k f) Y := by
  rw [wjet_eq,wjet_eq]
  refine Prod.ext (congrArg f e) (Prod.ext (funext fun i => ?_)
    (funext fun i => funext fun j => ?_))
  · exact (p.dm hx _).trans (by rw [e]; exact (p.dm hy _).symm)
  · exact (p.ddm hx _ _).trans (by rw [e]; exact (p.ddm hy _ _).symm)

/-! ## Plane stress -/

structure Flat (k v : V4 K) (f : row) : Prop extends Profile k v f where
  head : k 0 = 1
  pair : Pair k v mink

def ground : Raw.State (Fin 4) KC := ((eta,0,0),eta,0)

theorem ηinv : eta⁻¹ = eta := by
  rw [eta,← Scope.eta_inc]
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul,frame_unit]; simp

theorem ground_eq (X : V4 K) : data 1 0 (fun _ => eta) X = ground := by
  rw [data,wjet_eq,ηinv]
  simp [ground,WAction.jet]
  constructor
  · funext i; ext j k : 1; simp [EE.Spot.dm,D_const]
  · funext i j; ext l k : 1; simp [EE.Spot.ddm,EE.Spot.dm,D_const]

theorem ground_jet (p : Pair k v mink) : Jet (col k) (col v) ground := by
  refine ⟨?_,.flat ..⟩
  change Pair _ _ eta
  rw [eta,← Scope.eta_inc]
  constructor
  · rw [← p.right]
    funext i; simp [Matrix.mulVec,dotProduct,col]
  · rw [← p.left]
    funext i; simp [Matrix.vecMul,dotProduct,col]
  · simpa [dotProduct,col] using congrArg inc p.null

theorem glow_eq (k : V4 K) (f) (X) :
    glow (sheet k f) X =
      -(Raw.d2N ground (wjet 1 (sheet k f) X) (wjet 1 (sheet k (bar f)) X)).map KC.re := by
  rw [glow,flare,d2N,d2T, ← eta,ground_eq]
  rfl

namespace Flat

variable (p : Flat k v f)
include p

theorem dust (hx : Price 0 X) (i j) :
    glow (sheet k f) X i j = k j * glow (sheet k f) X i 0 := by
  have h := p.toProfile
  rw [glow_eq,Matrix.neg_apply,Matrix.map_apply,
    raw_pure (ground_jet p.pair) (h.spray hx) (h.other.spray hx)
      i j (l := 0) (by simp [col,p.head])]
  simp [col]
  ring

theorem level (hx : Price 0 X) {Y} (hy : Price 0 Y) (e : k ⬝ᵥ X = k ⬝ᵥ Y) :
    glow (sheet k f) X = glow (sheet k f) Y := by
  rw [glow_eq,glow_eq,p.toProfile.constant hx hy e,p.toProfile.other.constant hx hy e]

theorem slope (hx : Price 0 X) (n : niceM (glow (sheet k f)) X) (i j) :
    D j (fun Y => glow (sheet k f) Y i 0) X =
      k j * D 0 (fun Y => glow (sheet k f) Y i 0) X := by
  let e : V4 K := Pi.single 0 1
  let a := fun Y => glow (sheet k f) Y i 0
  let L (Y : V4 K) := X + (k ⬝ᵥ Y - k ⬝ᵥ X) • e
  have l : L X = X := by simp [L]
  have d : HasDifZ L X (Pi.single j 1) (k j • e) := by
    simpa [L] using (HasDifZ.const X).add
      (((dot_d k X j).sub (.const (k ⬝ᵥ X))).smul (.const e))
  have h : HolAt a (L X) := l.symm ▸ (show HolAt a X from n i 0)
  have eq : (fun Y => a (L Y)) =ᶠ[nhdsZ X] a := by
    have ep : Price 0 e := by intro; simp [e,Pi.single_apply]; split <;> zprice []
    filter_upwards [stay hx] with Y hy
    unfold a
    rw [p.level (Y := Y) (X := L Y) _ hy]
    · simp [L,dotProduct_add,e,p.head]
    · unfold L; zprice [ep,p.price,hx,hy]
  change difZ a X _ = _
  rw [((d.comp h).congr eq).difZ,h.difZ_dir_smul,l]
  rfl

theorem plumelet_null (hx : Price 0 X) (n : niceM (glow (sheet k f)) X) (b j i) :
    plumelet b (glow (sheet k f)) j i X = 0 := by
  have e : (fun Y => glow (sheet k f) Y i j.succ) =ᶠ[hood X]
      fun Y => k j.succ * glow (sheet k f) Y i 0 :=
    (stay hx).mono fun _ h => p.dust h i j.succ
  rw [plumelet,inc,D_map (n _ _),D_map (n _ _),p.slope hx n,
    D_congr (n _ _) e, D_const_mul _ (n _ _),sub_self,mul_zero]

omit p in
private theorem d_zero {g : Scalar} (e : g =ᶠ[hood X] 0) (i) : D i g X = 0 :=
  (D_congr (nice_const _) e.symm i).symm.trans (D_const ..)

theorem quiver_null (hx : Price 0 X) (n : niceM (glow (sheet k f)) X) (b i j) :
    quiver b (glow (sheet k f)) i j X = 0 := by
  have e a : plumelet b (glow (sheet k f)) j a =ᶠ[hood X] 0 := by
    filter_upwards [stay hx,n.eventually] using fun _ h m => p.plumelet_null h m ..
  simp [quiver,d_zero (e _)]

theorem d_quiver_null (hx : Price 0 X) (n : niceM (glow (sheet k f)) X) (b i j r) :
    D r (quiver b (glow (sheet k f)) i j) X = 0 := by
  apply d_zero
  filter_upwards [stay hx,n.eventually] using fun _ h m => p.quiver_null h m ..

theorem sensor_null (hx : Price 0 X) (n : niceM (glow (sheet k f)) X) (b) (i : Sensor) :
    i.quiver b (glow (sheet k f)) X = 0 := by
  cases i with
  | eye => exact p.quiver_null hx n ..
  | hooded =>
    apply d_zero
    filter_upwards [stay hx,n.eventually] using fun _ h m => p.d_quiver_null h m ..

end Flat

end Plane

/-! ## The plane approximation in frame -/

namespace Scope
open Plane

variable {P : Port} (s : Scope P)

theorem Bp : Price 0 s.B := fun i j => (s.Ap.entry i j).ofK

def cov (k : V4 K) := s.Aᵀ *ᵥ k
def vec (k : V4 K) := mink *ᵥ s.cov k
def rotate (f : row) (t : K) := s.m⁻¹ • (s.Bᵀ * f t * s.B)

variable {k : V4 K}

theorem cov_price (h : Price 0 k) : Price 0 (s.cov k) := by
  unfold cov; zprice [s.Ap,h]

theorem cov_head : s.cov k 0 = k 0 := by
  simp [cov,A,Hyp.frame,Collar.border,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
    put,Collar.block]

theorem cov_dot (X) : s.cov k ⬝ᵥ X = k ⬝ᵥ (s.A *ᵥ X) := by
  rw [cov,Matrix.mulVec_transpose,Matrix.dotProduct_mulVec]

theorem vec_repr : s.A *ᵥ s.vec k = (kBg s.y)⁻¹ *ᵥ k := by
  rw [vec,cov,inverse_basis,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,mul_assoc]

theorem pair (h : k ⬝ᵥ ((kBg s.y)⁻¹ *ᵥ k) = 0) : Pair (s.cov k) (s.vec k) mink := by
  refine ⟨rfl,?_,?_⟩
  · rw [← Matrix.mulVec_transpose,show minkᵀ = mink by simp [mink,Hyp.η4]]; rfl
  · rw [cov_dot,vec_repr,h]

theorem transverse {f : row} {t} (h : (f t).IsSymm)
    (e : f t *ᵥ col ((kBg s.y)⁻¹ *ᵥ k) = 0) :
    Kill (col (s.vec k)) (s.rotate f t) := by
  have eq : s.B *ᵥ col (s.vec k) = col ((kBg s.y)⁻¹ *ᵥ k) := by
    rw [← vec_repr]
    funext i; simp [B,col,Matrix.mulVec,dotProduct]
  have m : s.rotate f t *ᵥ col (s.vec k) = 0 := by
    rw [rotate,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,eq,
      ← Matrix.mulVec_mulVec,e,Matrix.mulVec_zero,smul_zero]
  refine ⟨m,?_⟩
  rwa [← Matrix.mulVec_transpose,show (s.rotate f t)ᵀ = s.rotate f t by
    simp [rotate,h.eq,mul_assoc]]

def Measured := ∀ X ∈ s.set, Price (-P.fee) (s.wave X)

theorem sheet_reg (w : s.width = 0) {v f} (p : Flat k v f) :
    s.Reg (Plane.sheet k f) := by
  have d := p.price
  refine p.regular.comp (RegularZ.id'.linear (dotProductBilin K K k))
    (fun _ hx => p.toProfile.dot (by rw [← w]; exact hx)) ?_
  intro X hx Y hY
  change High 0 (k ⬝ᵥ Y - k ⬝ᵥ X)
  rw [← dotProduct_sub]
  zprice [d,P.credit,show High P.fee (Y-X) from hY]

theorem fit (w : s.width = 0) (a : s.Measured) (l : s.l = pulseScale P.U P.p)
    {c : ℝ} (m : ExactPrice c s.m) (d : s.δ ≤ 0.00001 * P.U)
    (h : NullPlane P.h s.y P.U P.p c) :
    ∃ k v f, Flat k v f ∧ s.Cast (Plane.sheet k f) := by
  obtain ⟨k,r,o,h,f,reg,u,j⟩ := h
  have p : Flat (s.cov k) (s.vec k) (s.rotate f) := {
    price := s.cov_price r
    regular := (RegularZ.const _).smul (r_mm (r_mm (.const _) reg) (.const _))
    kill := fun ht => s.transverse (u _ ht).1 (u _ ht).2
    head := s.cov_head.trans o
    pair := s.pair h }
  refine ⟨_,_,_,p,s.wave_reg,s.sheet_reg w p,
    fun hx => by simpa using a _ hx,fun {X} hx => ?_⟩
  have hx0 : Price 0 X := by rw [← w]; exact hx
  have e := j (s.A *ᵥ X) (by zprice [hx0,s.Ap])
  rw [wave,Pi.smul_apply,read,Plane.sheet,cov_dot,rotate, ← smul_sub, ← sub_mul, ← mul_sub,
    point,l]
  zprice [m,e,s.Bp,P.credit,d]

theorem muted {k v f} (p : Flat k v f) (c : s.Cast (Plane.sheet k f)) (t) (i : Sensor) :
    Price (s.δ - (4+i.order:ℕ) * P.fee) (s.unit i.order • i.grab P.color t s.y) := by
  have n : niceM (glow (Plane.sheet k f)) 0 :=
    fun _ _ => ((s.stamp_sim c).entry _ _).hol' s.zero_mem
  have e := (grab_read c (s.frozen t) i).sim.diff s.zero_mem
  rwa [p.sensor_null (by zprice []) n,sub_zero,scale,point_zero] at e

theorem blank (a : s.Measured) (d : s.δ = 0) : s.Cast 0 :=
  .drop s.wave_reg fun X hx => by simpa [d] using a X hx

end Scope

/-- The two wall-jump fields before taking traces. -/
inductive Veil : Command → Prop
  | tip (r s j) : Veil (fun H t => S r (S s (ink H t j)))
  | tip₂ (r s i j) : Veil (fun H t => S r (S s (ink₂ H t j i)))

theorem Veil.pass {g} (h : Veil g) : License 3 g := by
  cases h with
  | tip => exact ((License.ink_pass 0 _).step _).step _
  | tip₂ => exact ((License.ink₂_pass 0 _ _).step _).step _

theorem Veil.reads {P : Port} {s : Scope P} {g} (h : Veil g) {k} (c : s.Cast k) (t) :
    ∃ m, s.Reads 3 (g P.color t) m := by
  cases h with
  | tip => exact ⟨_, ((Scope.ink_read c (s.frozen t) _).step _).step _⟩
  | tip₂ => exact ⟨_, ((Scope.ink₂_read c (s.frozen t) _ _).step _).step _⟩

/-! ## Interior prices

At price $E$ in radius and $Z$ in distance from wall (both capped
by $U$). `tax` affords all losses including small inaccuracies at the
edge where we will switch to wall extension.
-/

def Port.tax (P : Port) := 10^14 * P.p

abbrev range (y : V4 K) := krad (tail y)

structure Post (P : Port) (E Z : ℝ) (y : V4 K) : Prop where
  tube : y ∈ kTube
  rad : ExactPrice E (range y + P.u)
  edge : ExactPrice Z (z y + P.u)

variable {P : Port} {E Z : ℝ} {y : V4 K}

/-- Target bounds on a post. -/
structure Forecast (P : Port) (E Z : ℝ) (y : V4 K) : Prop where
  source : Price (-P.U - 2*E - P.tax) (P.H y)
  focus (i : Sensor) (t) : Price (Z - 2*E - P.tax) (i.focus P.u P.color t y)
  veil {g} (h : Veil g) (t) : Price (P.U + Z - 2*E - P.tax) (P.u^5 • g P.color t y)

namespace Post

theorem add_info {a : K} (n : 0 ≤ a) (e : ExactPrice E (a+P.u)) :
    E ≤ P.U ∧ Price E a := by
  have b := e.price.of_le P.u_pos.le (by linarith)
  exact ⟨by zprice [P.scale,b], e.price.of_le n (by linarith [P.u_pos])⟩

variable (h : Post P E Z y)
include h

theorem deck : y ∈ Mist.deck := subset_kThick h.tube
theorem nn : 0 ≤ z y := (kTube_iff _).mp h.tube
theorem E_le : E ≤ P.U := (add_info (krad_nonneg _) h.rad).1
theorem Z_le : Z ≤ P.U := (add_info h.nn h.edge).1
theorem wall : Price Z (z y) := (add_info h.nn h.edge).2
theorem E_nn : 0 ≤ E := by zprice [h.rad,(deck_price h.deck).krad,P.scale,P.ample]
theorem Z_nn : 0 ≤ Z := by zprice [h.edge,p_z (deck_price h.deck),P.scale,P.ample]
theorem edge_of (n : Z < P.U) : ExactPrice Z (z y) := by zprice [n,h.edge,P.scale]
theorem rad_of (n : E < P.U) : ExactPrice E (range y) := by zprice [n,h.rad,P.scale]

theorem wave_price : Price (0.5*P.U + Z - E - 10^6*P.p) (P.h y) := by
  zprice [P.plume.rough _ (subset_kThick h.tube),h.rad,h.edge]

theorem persist {Y} (d : High P.U (Y-y)) (m : Y ∈ kTube) :
    Post P E Z Y := by
  obtain ⟨q,g,d⟩ := d
  have a : Price q (range Y - range y) := by
    have l : Price q (tail Y - tail y) := d.ksp
    exact l.krad_sub
  have b := p_z_sub h.deck d
  refine ⟨m, ?_, ?_⟩
  · rw [← sub_add_cancel (range Y) (range y), add_assoc]
    zprice [h.rad,h.E_le,g,a]
  · rw [← sub_add_cancel (z Y) (z y), add_assoc]
    zprice [h.edge,h.Z_le,g,b]

end Post

/-- Away enough from wall to use a scope, with chosen target gain. -/
structure Pier (P : Port) (E Z w d : ℝ) (y : V4 K) : Prop extends Post P E Z y where
  exact : ExactPrice w (z y)
  loss : w ≤ Z + 10^7*P.p
  gain : 0 ≤ d
  margin : w + d ≤ P.U + 10^7*P.p

namespace Pier

variable {w d : ℝ} (p : Pier P E Z w d y)

def spy : Scope P where
  y := y
  l := pulseScale P.U P.p
  m := mon (0.5*P.U + Z - E)
  δ := d
  width := 0
  Z := w
  lne := by unfold pulseScale; zprice []
  mne := by zprice []
  gain := p.gain
  depth := le_rfl
  z_pos := p.nn.lt_of_ne (Ne.symm p.exact.low.ne_zero)
  boundary := p.exact
  tiny := by unfold pulseScale; zprice [p.margin,P.pos]
  small := by unfold pulseScale; zprice [P.pos]

include p

theorem depth_le : Z ≤ w := by zprice [p.wall,p.exact]

theorem l_exact : ExactPrice (P.U + 10^8*P.p) p.spy.l := by
  show ExactPrice _ (mon _)
  zprice []

theorem m_exact : ExactPrice (0.5*P.U + Z - E) p.spy.m := by
  show ExactPrice _ (mon _)
  zprice []

theorem factor_low : Low (P.U + 2*E + 10^9*P.p) p.spy.factor := by
  unfold Scope.factor
  have e : ExactPrice w (z p.spy.y) := p.exact
  zprice [p.l_exact,p.m_exact,e,p.loss,P.pos]

theorem unit_low {n : ℕ} (hn : n ≤ 4) :
    Low ((n+1:ℝ)*P.U - Z + 2*E + P.fee) (p.spy.unit n) := by
  unfold Scope.unit Port.fee
  have e : ExactPrice w (z p.spy.y) := p.exact
  interval_cases n <;> zprice [p.factor_low,p.l_exact,e,p.depth_le,P.pos]

theorem measured : p.spy.Measured := by
  intro X hX
  have z : High P.U (p.spy.point X - y) := by
    rw [Scope.point,show p.spy.y = y from rfl,add_sub_cancel_left]
    zprice [p.l_exact,p.spy.Ap,show Price 0 X from hX,P.pos]
  have post := p.persist z (p.spy.tube hX)
  rw [Scope.wave,Pi.smul_apply,Scope.read]
  zprice [post.wave_price,p.m_exact,p.spy.Bp,P.rate]

theorem h_price {k} (c : p.spy.Cast k) : Price (-P.U - 2*E - P.tax) (P.H y) := by
  have h := Scope.source_bound c p.spy.zero_mem
  rw [Scope.point_zero,show p.spy.y = y from rfl] at h
  unfold Port.tax
  unfold Port.fee at h
  zprice [h,p.factor_low,P.pos]

theorem veil_price {k} (c : p.spy.Cast k) {g} (h : Veil g) (t) :
    Price (P.U + Z - 2*E - P.tax) (P.u^5 • g P.color t y) := by
  obtain ⟨m,r⟩ := h.reads c t
  have a := r.sim.bound p.spy.zero_mem
  rw [Scope.scale,Scope.point_zero,show p.spy.y = y from rfl] at a
  have b := p.unit_low (n := 3) (by decide)
  unfold Port.fee at a b
  unfold Port.tax
  zprice [a,b,P.scale,P.pos]

theorem focus_gain (i : Sensor) (t)
    (a : Price (d - (4+i.order:ℕ)*P.fee) (p.spy.unit i.order • i.grab P.color t y)) :
    Price (d + Z - 2*E - P.tax) (i.focus P.u P.color t y) := by
  rw [Sensor.focus,Sensor.zoom]
  have b := p.unit_low (n := i.order) (by cases i <;> simp [Sensor.order])
  have c : Price (d - (4+i.order:ℕ)*P.fee) (p.spy.unit i.order * i.body P.color t y) := by
    simpa [Sensor.body] using a.re
  unfold Port.fee at b c
  unfold Port.tax
  cases i <;> simp only [Sensor.order] at b c ⊢ <;> zprice [b,c,P.scale,P.pos]

theorem forecast (e : d = 0) : Forecast P E Z y := by
  have c := p.spy.blank p.measured e
  refine ⟨p.h_price c, fun i t => ?_, fun h t => p.veil_price c h t⟩
  rw [← zero_add Z]
  subst d
  apply p.focus_gain
  have a := (Scope.grab_read c (p.spy.frozen t) i).sim.bound p.spy.zero_mem
  rw [Scope.scale,Scope.point_zero] at a
  rwa [zero_sub]

end Pier

/-- Improvement in the exterior, where damping might make an appreciable
difference and the defining function has small valuation. -/
theorem Post.tail_focus (h : Post P E Z y)
    (r : E ≤ 0.99996*P.U) (w : Z ≤ 0.001*P.U) (i : Sensor) (t) :
    Price (0.00001*P.U + Z - 2*E - P.tax) (i.focus P.u P.color t y) := by
  have z := h.edge_of (by linarith [P.ample])
  have n := P.plume.outer r w h.tube (h.rad_of (by linarith [P.ample])) z
  have p : Pier P E Z Z (0.00001*P.U) y :=
    ⟨h,z,by linarith [P.pos],by linarith [P.ample],by linarith [P.pos,P.ample]⟩
  obtain ⟨_,_,_,f,c⟩ := p.spy.fit rfl p.measured rfl p.m_exact le_rfl n
  exact p.focus_gain i t (p.spy.muted f c t i)

theorem Post.forecast_in (h : Post P E Z y) (m : Low (P.U + 10^7*P.p) (z y)) :
    Forecast P E Z y := by
  obtain ⟨w,e⟩ := between h.wall m
  have g : w ≤ P.U + 10^7*P.p := by zprice [e,m]
  have b : w ≤ Z + 10^7*P.p := by
    by_cases q : Z < P.U
    · zprice [e,h.edge_of q,P.pos]
    · linarith
  exact (show Pier P E Z w 0 y from ⟨h,e,b,le_rfl,by linarith⟩).forecast rfl

/-! ## Extend through wall -/

def push (y : V4 K) (a : K) := y - a • put 0 (tail y)

theorem push_in (m : y ∈ kTube) {a : K} (n : 0 ≤ a) (b : a ≤ 1) :
    a ≤ 2 * z (push y a) := by
  have e : tail (push y a) = (1-a) • tail y := by
    rw [sub_smul,one_smul]; rfl
  have p : 0 ≤ tail y ⬝ᵥ tail y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have q : tail y ⬝ᵥ tail y ≤ 1 := by
    have k : 0 ≤ z y := (kTube_iff _).mp m
    rw [z,Collar.factor,sub_nonneg,le_div_iff₀ (by linarith)] at k
    linarith
  have r : (1-a)^2 * (tail y ⬝ᵥ tail y) ≤ 1-a :=
    (mul_le_of_le_one_right (sq_nonneg _) q).trans (by nlinarith)
  rw [z,Collar.factor,e,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← sq]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left r n]

theorem Post.test {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (h : Post P E Z y) {f : V4 K → A} {q : ℝ} (r : Hol f (kBall P.cost y))
    (b : ∀ Y, Forecast P E Z Y → Price q (f Y)) :
    Price q (f y) := by
  let a (t : K) := mon P.cost * t^2
  let g t := push y (a t)
  have v := deck_price h.deck
  have close {t} (k : High 0 t) : High P.cost (g t - y) := by
    have w : Price 0 (put 0 (tail y)) := by
      intro i
      cases i using Fin.cases
      · exact Price.zero
      · exact v _
    unfold g push a
    rw [sub_sub_cancel_left]
    zprice [w,k]
  have u : Arc g :=
    (Arc.const _).sub (((Arc.const _).mul (Arc.id.pow 2)).smul (.const _))
  obtain ⟨t,d,j⟩ := arc_exists_test (fun _ : Unit => r u (fun _ => close)) P.pos
  have s : ExactPrice (P.cost + 2*P.p) (a t) := by unfold a; zprice [d]
  have n : 0 ≤ a t := mul_nonneg (mon_pos _).le (sq_nonneg _)
  have l : a t ≤ 1 := by
    have st : High 0 (a t) := by zprice [s,P.cost_nonneg,P.pos]
    simpa [abs_of_nonneg n] using (st.abs_lt (show Low 0 (1 : K) by zprice [])).le
  have w : a t ≤ 2 * z (g t) := push_in h.tube n l
  have lo : Low (P.U + 10^7 * P.p) (z (g t)) := by
    intro no
    have o : Price (P.U + 10^7 * P.p) (2 * z (g t)) := by zprice [no]
    have e := o.of_le n w
    unfold Port.cost pulseCost at s
    zprice [s,e,P.pos]
  have post : Post P E Z (g t) :=
    h.persist ((close (by zprice [d,P.pos])).mono (by
      unfold Port.cost pulseCost; linarith [P.pos]))
      ((kTube_iff _).mpr (show 0 ≤ z (g t) by linarith))
  simpa [g,push,a] using j () q (b _ (post.forecast_in lo)) 0 Price.zero

theorem Port.focus_reg (P : Port) (i : Sensor) (t) :
    RegularZ P.cost (i.focus P.u P.color t) kTube :=
  i.focus_regular P.color_reg P.cost_nonneg _ t

theorem Post.forecast (h : Post P E Z y) : Forecast P E Z y where
  source := h.test (P.plume.source_regular.hol _ h.tube) fun _ e => e.source
  focus i t := h.test ((P.focus_reg i t).hol _ h.tube) fun _ e => e.focus i t
  veil v t :=
    h.test (((RegularZ.const _).smul (v.pass.licensed P t)).hol _ h.tube)
      fun _ e => e.veil v t

theorem Port.tax_le (P : Port) : P.tax ≤ 0.000000000001*P.U := by
  unfold tax; linarith [P.gap,P.pos]

namespace Port

variable (P : Port)

theorem post_wall (t : K) {w : KV 3} (h : w ⬝ᵥ w = 1) :
    Post P 0 P.U (ktx t w) := by
  refine ⟨wall_tube t h,?_,?_⟩
  · change ExactPrice 0 (krad w + P.u)
    rw [krad_eq_one.mpr h]
    zprice [P.scale,P.ample]
  · rw [rim_z _ h,zero_add]
    exact P.scale

theorem jump_price {g} (a : Veil g) (t n) :
    Price (-3*P.U - P.tax) (jump (g P.color t) t n) := by
  have k : n.val ⬝ᵥ n.val = 1 := n.property
  have h₁ : Post P 0 P.U (east t n) := P.post_wall _ k
  have h₂ : Post P 0 P.U (west t n) := P.post_wall _ (by simp [k])
  rw [jump]
  zprice [h₁.forecast.veil a t,h₂.forecast.veil a t,P.scale]

theorem rim_unscaled (r s i j t n) :
    Price (-3*P.U - P.tax) (rimTone P.color t r s i j n) := by
  have pn : Price 0 n.val := price_kTube (wall_tube 0 n.property)
  have e l : Price 0 (needle n l) := (pn l).ofK
  unfold rimTone pull
  apply Price.re
  zprice [e i,e (i+1),e (i+2),P.jump_price (.tip r s j) t n,
    P.jump_price (.tip₂ r s (i+2) j) t n,P.jump_price (.tip₂ r s (i+1) j) t n]

theorem rim_scaled (i : Sensor) (t n) : Price P.U (i.zoom P.u * i.rim P.color t n) := by
  cases i with
  | eye =>
    simp only [Sensor.rim,Pi.zero_apply,mul_zero]
    exact Price.zero
  | hooded r s i j =>
    rw [Sensor.zoom,Sensor.order,Sensor.rim]
    zprice [P.scale,P.rim_unscaled r s i j t n,P.tax_le,P.ample]

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
