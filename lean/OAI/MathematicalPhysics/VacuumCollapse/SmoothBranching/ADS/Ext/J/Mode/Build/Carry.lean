module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Pattern
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Conjugating slots

For junction stations (ADS jfabric, jbelt). We use nearby-frequency
shifts when following a column and its impedance. It's important to
shift (and compare backgrounds) **inside** the plane inversion
procedure, rather than estimating changes in a diagonalizer via
matrix-entry bounds. We give some shift and comparison technology
working at broad spectral width R.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KArith
open ZoomCalc
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]

variable {R : ℝ} {ξ l k : Label} {G H : Rest} {u v : MF}

/-! ## Carriers -/

def carry (ξ : Label) (u : MF) : MF :=
  fun X => ξ.carrier X • u X

def cov (ξ : Label) : K4 := ![ξ.b,ξ.q,0,ξ.ell]

theorem carrier_zero (X : K4) : Label.carrier 0 X = 1 := by
  simp [Label.carrier,Label.b,Label.q,Label.ell,KC.phase_zero]

theorem carrier_add (ξ l : Label) (X : K4) :
    (ξ+l).carrier X = ξ.carrier X * l.carrier X := by
  simp only [Label.carrier,Label.b,Label.q,Label.ell,Prod.fst_add,Prod.snd_add,← KC.phase_add]
  congr 1
  karith

theorem conj_carrier (ξ : Label) (X : K4) :
    conj (ξ.carrier X) = (-ξ).carrier X := by
  simp only [Label.carrier,Label.b,Label.q,Label.ell,Prod.fst_neg,Prod.snd_neg,KC.conj_phase]
  congr 1
  karith

theorem undo_carrier (ξ : Label) (X : K4) :
    (-ξ).carrier X * ξ.carrier X = 1 := by
  rw [← carrier_add,neg_add_cancel,carrier_zero]

theorem zero_carry (u : MF) : carry 0 u = u :=
  funext fun X => by rw [carry,carrier_zero,one_smul]

theorem carry_zero (ξ : Label) : carry ξ 0 = 0 :=
  funext fun _ => smul_zero _

theorem carry_carry (ξ l : Label) (u : MF) : carry ξ (carry l u) = carry (ξ+l) u :=
  funext fun _ => by rw [carry,carry,carry,carrier_add,mul_smul]

theorem uncarry (ξ : Label) (u : MF) : carry (-ξ) (carry ξ u) = u := by
  rw [carry_carry,neg_add_cancel,zero_carry]

theorem recarry (ξ : Label) (u : MF) : carry ξ (carry (-ξ) u) = u := by
  rw [carry_carry,add_neg_cancel,zero_carry]

theorem carry_add (ξ : Label) (u v : MF) : carry ξ (u+v) = carry ξ u + carry ξ v :=
  funext fun _ => smul_add ..

theorem carry_sub (ξ : Label) (u v : MF) : carry ξ (u-v) = carry ξ u - carry ξ v :=
  funext fun _ => smul_sub ..

theorem carry_smul (ξ : Label) (a : KC) (u : MF) : carry ξ (a • u) = a • carry ξ u :=
  funext fun X => smul_comm (ξ.carrier X) a (u X)

theorem carry_scale (ξ : Label) (a : K) (u : MF) : carry ξ (a • u) = a • carry ξ u :=
  funext fun X => smul_comm (ξ.carrier X) a (u X)

theorem carry_inj (ξ : Label) : Function.Injective (carry ξ) :=
  Function.LeftInverse.injective (uncarry ξ)

theorem carry_zero_iff : carry ξ u = 0 ↔ u = 0 := by
  rw [← carry_zero ξ, (carry_inj ξ).eq_iff,carry_zero]

theorem carry_bar (ξ : Label) (u : MF) : bar (carry ξ u) = carry (-ξ) (bar u) := by
  ext X i j : 2
  simp only [bar_apply, carry, Matrix.smul_apply,smul_eq_mul,map_mul,conj_carrier]

theorem carry_rev (ξ : Label) (u : MF) : revF (carry ξ u) = carry (-ξ) (revF u) := by
  ext X i j : 2
  have e : ξ.carrier (rev X) = (-ξ).carrier X := by
    simp [Label.carrier,rev,Label.b,Label.q,Label.ell]
  simp only [revF_apply,carry,Matrix.smul_apply,e]
  rw [smul_comm]

theorem carry_keepOff (ξ : Label) (u : MF) :
    carry ξ (keepOff 1 u) = keepOff 1 (carry ξ u) := by
  ext X i j : 2
  simp only [carry,Matrix.smul_apply,keepOff_apply]
  split
  · rw [smul_zero]
  · rfl

theorem listen_carry (ξ : Label) (u v : MF) :
    listen (carry ξ u) (carry ξ v) = listen u v := by
  simp only [listen, couple, carry_bar, carry, EE.smul_pair]
  simp only [EE.pair_smul, ← mul_assoc,
    undo_carrier, one_mul]

theorem price_carry (ξ : Label) {p} (h : Price p u) : Price p (carry ξ u) := by
  intro X
  rw [carry,Label.carrier]
  zprice [h.apply X]

theorem modulate_eq (f : Frame) (δ u) :
    f.modulate δ u = carry (f.lab (δ,0)) u :=
  f.modulate_carrier δ u

theorem reg_carry (ξ : Label) (h : Reg u) : Reg (carry ξ u) :=
  ξ.reg_carrier.smul h

theorem light_carry (ξ : Label) (h : Light u) : Light (carry ξ u) :=
  h.smul _

theorem light_carry_iff : Light (carry ξ u) ↔ Light u :=
  ⟨fun h => uncarry ξ u ▸ light_carry _ h, light_carry ξ⟩

structure Link (R : ℝ) (ξ l k : Label) : Prop where
  zero : ξ.q = 0
  price : Price (-R) ξ
  label : ξ + l = k

namespace Link

theorem refl : Link R 0 l l :=
  ⟨rfl,.zero,zero_add _⟩

variable (h : Link R ξ l k)
include h

theorem symm : Link R (-ξ) k l :=
  ⟨show -ξ.q = 0 by rw [h.zero,neg_zero],h.price.neg,
    by rw [← h.label,← add_assoc,neg_add_cancel,zero_add]⟩

theorem charge : k.q = l.q := by
  rw [← h.label]
  change ξ.q + l.q = _
  rw [h.zero,zero_add]

theorem wide (hu : Wide R l u) : Wide R k (carry ξ u) :=
  h.label ▸ hu.carrier_smul h.zero h.price.snd

theorem tile (hu : Tile R R l u) : Tile R R k (carry ξ u) :=
  ⟨h.wide hu.w,hu.sym.smul _⟩

end Link

/-! ## Carrier boost on jets -/

theorem D_carrier (ξ : Label) (i) (X) :
    Cal.D i ξ.carrier X = ξ.carrier X * KC.I * cov ξ i := by
  let L : K4 →ₗ[K] K :=
    ξ.b • LinearMap.proj 0 + ξ.q • LinearMap.proj 1 + ξ.ell • LinearMap.proj 3
  have e : L (Pi.single i 1) = cov ξ i := by
    fin_cases i <;> simp [L,cov]
  rw [← e]
  exact (HasDifZ.id.linear L).phase.difZ

theorem D_mul {f g : K4 → KC} (hf : Reg f) (hg : Reg g) (i) (X) :
    Cal.D i (fun X => f X * g X) X = Cal.D i f X * g X + f X * Cal.D i g X :=
  (hf.holAt X).difZ_mul (hg.holAt X) _

theorem D_plus {f g : K4 → KC} (hf : Reg f) (hg : Reg g) (i) (X) :
    Cal.D i (fun X => f X + g X) X = Cal.D i f X + Cal.D i g X :=
  (hf.holAt X).difZ_add (hg.holAt X) _

theorem D_const (c : KC) (i) (X : K4) :
    Cal.D i (fun _ => c) X = 0 :=
  difZ_const ..

private theorem D_wave (ξ : Label) {f : K4 → KC} (hf : Reg f) (i) :
    Cal.D i (fun X => ξ.carrier X * f X) =
    fun X => ξ.carrier X * (Cal.D i f X + KC.I * cov ξ i * f X) := by
  funext X
  rw [D_mul ξ.reg_carrier hf,D_carrier]
  karith

private theorem DD_wave (ξ : Label) {f : K4 → KC} (hf : Reg f) (i j) (X) :
    Cal.D i (Cal.D j (fun X => ξ.carrier X * f X)) X =
    ξ.carrier X * (Cal.D i (Cal.D j f) X + KC.I * cov ξ i * Cal.D j f X +
    KC.I * cov ξ j * Cal.D i f X - (cov ξ i : KC) * cov ξ j * f X) := by
  have m : Reg (fun X => KC.I * cov ξ j * f X) := (Reg.const _).mul hf
  have p : Reg (fun X => Cal.D j f X + KC.I * cov ξ j * f X) := (hf.D j).add m
  rw [D_wave ξ hf,D_wave ξ p]
  beta_reduce
  rw [D_plus (hf.D j) m,D_mul (.const _) hf,D_const]
  congr 1
  karith [KC.I_mul_I * ((cov ξ i : KC) * (cov ξ j : KC) * f X)]

def boost (ξ : Label) (u : MF) (X : K4) := boosted (cov ξ) (jet4 u X)

theorem jet_carry (ξ : Label) (hu : Reg u) (X) (a) :
    jet4 (carry ξ u) X a = ξ.carrier X * boost ξ u X a := by
  cases a with
  | v => rfl
  | d k i j => exact congrFun (D_wave ξ (hu.entry i j) k) X
  | dd k l i j => exact DD_wave ξ (hu.entry i j) k l X

theorem boost_zero {X} (h : jet4 u X = 0) (ξ a) :
    boost ξ u X a = 0 := by
  cases a <;> simp [boost,boosted,h]

theorem boost_reg (ξ : Label) (hu : Reg u) (a) :
    Reg (fun X => boost ξ u X a) := by
  have e : (fun X => boost ξ u X a) =
      (fun X => (-ξ).carrier X * jet4 (carry ξ u) X a) :=
    funext fun X => by rw [jet_carry ξ hu, ← mul_assoc,undo_carrier,one_mul]
  rw [e]
  exact (-ξ).reg_carrier.mul ((reg_carry ξ hu).jet4.apply a)

/-- Shifted linearization. -/
def push (G : Rest) (ξ : Label) (u : MF) := carry (-ξ) (G.L (carry ξ u))

theorem push_plain (G : Rest) (u) : push G 0 u = G.L u := by
  rw [push,neg_zero,zero_carry,zero_carry]

theorem carry_push (G : Rest) (ξ u) : carry ξ (push G ξ u) = G.L (carry ξ u) :=
  recarry _ _

theorem push_zero (h : G.Valid) (ξ) : push G ξ 0 = 0 := by
  rw [push,carry_zero,h.field.L_zero,carry_zero]

theorem push_sub (h : G.Valid) (ξ) (hu : Reg u) (hv : Reg v) :
    push G ξ (u-v) = push G ξ u - push G ξ v := by
  rw [push,carry_sub,h.field.L_sub (reg_carry ξ hu) (reg_carry ξ hv),carry_sub]
  rfl

def lc (G : Rest) (X : K4) (a) := Invoice.Lc a (G.base X)
def bc (G : Rest) (X : K4) (a b) := Invoice.Bc a b (G.base X)

theorem push_apply (h : G.Valid) (ξ) (hu : Reg u) (X i j) :
    push G ξ u X i j = ∑ a, lc G X a i j * boost ξ u X a := by
  rw [push,carry,Matrix.smul_apply,smul_eq_mul,h.expand_L,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [jet_carry ξ hu,mul_left_comm,← mul_assoc ((-ξ).carrier X),undo_carrier,one_mul]
  rfl

/-- Self-interaction under a carrier shift. -/
def duo (G : Rest) (ξ : Label) (u : MF) := G.D2 (carry ξ u) (bar (carry ξ u))

theorem duo_apply (G : Rest) (ξ) (hu : Reg u) (X i j) :
    duo G ξ u X i j =
      ∑ a, ∑ b, bc G X a b i j * boost ξ u X a * conj (boost ξ u X b) := by
  rw [duo,G.expand_D2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [jet4_bar ((reg_carry ξ hu).holAt X),jet_carry ξ hu,jet_carry ξ hu,
    map_mul,conj_carrier,bc]
  karith [undo_carrier ξ X * (Invoice.Bc a b (G.base X) i j * boost ξ u X a * conj (boost ξ u X b))]

/-! ## Two-price algebra -/

/-- Bounds at both samples, and extra price for the difference. -/
structure Along {A : Type} [Sub A] [Prices A] (step p : ℝ) (a b : A) : Prop where
  left : Price p a
  right : Price p b
  diff : Price (p+step) (a-b)

namespace Along

variable {s p q : ℝ}

section

variable {A : Type} [Sub A] [Prices A] {a b : A}

theorem mono (h : Along s p a b) (h' : q ≤ p) : Along s q a b :=
  ⟨h.left.mono h',h.right.mono h',h.diff.mono (by karith [h'])⟩

theorem move (h : Along s p a b) {r} (h' : r ≤ s) : Along r p a b :=
  ⟨h.left,h.right,h.diff.mono (by karith [h'])⟩

variable {ι : Type} {f g : ι → A}

theorem apply (h : Along s p f g) (i : ι) : Along s p (f i) (g i) :=
  ⟨h.left.apply i,h.right.apply i,h.diff.apply i⟩

theorem pi (h : ∀ i, Along s p (f i) (g i)) : Along s p f g :=
  ⟨fun i => (h i).left,fun i => (h i).right,fun i => (h i).diff⟩

theorem entry {f g : Matrix ι ι A} (h : Along s p f g) (i j : ι) :
    Along s p (f i j) (g i j) :=
  ⟨h.left.entry i j,h.right.entry i j,h.diff.entry i j⟩

theorem matrix {f g : Matrix ι ι A} (h : ∀ i j, Along s p (f i j) (g i j)) :
    Along s p f g :=
  ⟨fun i j => (h i j).left,fun i j => (h i j).right,fun i j => (h i j).diff⟩

variable {B : Type} [Sub B] [Prices B]

theorem fst {x y : A × B} (h : Along s p x y) : Along s p x.1 y.1 :=
  ⟨h.left.fst,h.right.fst,h.diff.fst⟩

theorem snd {x y : A × B} (h : Along s p x y) : Along s p x.2 y.2 :=
  ⟨h.left.snd,h.right.snd,h.diff.snd⟩

theorem pair (h : Along s p a b) {x y : B} (k : Along s p x y) :
    Along s p (a,x) (b,y) :=
  ⟨h.left.pair k.left,h.right.pair k.right,h.diff.pair k.diff⟩

end

section

variable {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {a b c d : A}

theorem refl (h : Price p a) : Along s p a a :=
  ⟨h,h,by rw [sub_self]; exact .zero⟩

theorem symm (h : Along s p a b) : Along s p b a :=
  ⟨h.right,h.left,h.diff.sub_symm⟩

theorem add (h : Along s p a b) (k : Along s p c d) :
    Along s p (a+c) (b+d) :=
  ⟨h.left.add k.left,h.right.add k.right,by rw [add_sub_add_comm]; exact h.diff.add k.diff⟩

theorem sub (h : Along s p a b) (k : Along s p c d) :
    Along s p (a-c) (b-d) :=
  ⟨h.left.sub k.left,h.right.sub k.right,by rw [sub_sub_sub_comm]; exact h.diff.sub k.diff⟩

theorem sum {ι : Type} [Fintype ι] {f g : ι → A}
    (h : ∀ i, Along s p (f i) (g i)) : Along s p (∑ i, f i) (∑ i, g i) :=
  ⟨Price.sum fun i _ => (h i).left,Price.sum fun i _ => (h i).right,
    by rw [← Finset.sum_sub_distrib]; exact Price.sum fun i _ => (h i).diff⟩

theorem smul {S : Type} [Ring S] [Prices S] [Module S A] [PriceSMul S A]
    {r r' : S} (h : Along s p r r') (k : Along s q a b) :
    Along s (p+q) (r • a) (r' • b) :=
  ⟨h.left.smul k.left,h.right.smul k.right,Price.sub_trans (b:=r • b)
    (by rw [← smul_sub]; exact (h.left.smul k.diff).mono (by karith))
    (by rw [← sub_smul]; exact (h.diff.smul k.right).mono (by karith))⟩

end

theorem mul {S : Type} [Ring S] [Prices S] [PriceGroup S] [PriceMul S]
    {a b c d : S} (h : Along s p a b) (k : Along s q c d) :
    Along s (p+q) (a*c) (b*d) :=
  h.smul k

theorem cast {a b : K} (h : Along s p a b) : Along s p (a : KC) (b : KC) :=
  ⟨price_ofK_iff.mpr h.left, price_ofK_iff.mpr h.right, by rw [← KC.ofK_sub,price_ofK_iff]; exact h.diff⟩

theorem star {a b : KC} (h : Along s p a b) : Along s p (conj a) (conj b) :=
  ⟨h.left.conj,h.right.conj,by rw [← map_sub]; exact h.diff.conj⟩

open Invoice

theorem coeff {d n} {x y : Base KC} (h : Along s p x y) (hp : p ≤ 0)
    {f} (hf : Coeff d n f) : Along s (n*p) (f x) (f y) :=
  ⟨hf.price hp h.left,hf.price hp h.right,
    (hf.price_sub hp h.left h.right h.diff).mono (by karith)⟩

end Along

variable {p : Plane} {w s : ℝ} {η : Label}

theorem Along.covector (h : Along s (-R) ξ η) (i) :
    Along s (-R) (cov ξ i) (cov η i) := by
  fin_cases i
  · exact h.fst.fst
  · exact h.fst.snd
  · exact .refl .zero
  · exact h.snd

namespace Span

variable (h : Span p w R R l)
include h

theorem boost_pair (hu : Wide R l u) (hv : Wide R l v)
    {r} (pu : Along s r u v) (ph : Along s (-R) ξ η) (X) (a) :
    Along s (r-4*R) (boost ξ u X a) (boost η v X a) := by
  have j : Along s (r-2*R) (jet4 u X) (jet4 v X) :=
    ⟨(h.jet hu pu.left).apply X,(h.jet hv pu.right).apply X, by
      rw [← jet4_sub (hu.reg.holAt X) (hv.reg.holAt X)]
      exact ((h.jet (hu.sub hv) pu.diff).apply X).mono (by karith)⟩
  have I : Along s 0 KC.I KC.I := .refl (by zprice [])
  have d (a) := (j.apply a).mono (show r-4*R ≤ _ by karith [h.nonneg])
  have c (i a) := ((I.mul (ph.covector i).cast).mul (j.apply a)).mono
    (show r-4*R ≤ _ by karith [h.nonneg])
  cases a with
  | v i j => exact d (.v i j)
  | d => exact (d _).add (c _ _)
  | dd i k _ _ =>
    exact (((d _).add (c _ _)).add (c _ _)).sub
      ((((ph.covector i).cast.mul (ph.covector k).cast).mul (j.apply _)).mono (by karith))

theorem price_boost (hu : Wide R l u) {r} (pu : Price r u) (ph : Price (-R) ξ) (X a) :
    Price (r-4*R) (boost ξ u X a) :=
  (h.boost_pair (s:=0) hu hu (.refl pu) (.refl ph) X a).left

theorem outside (hu : Wide R l u) {X : K4} (hx : ¬ Price (-R) (X 2)) :
    jet4 u X = 0 :=
  by_contradiction fun e => hx (h.support (hu.jet4 h.charge).within X e)

theorem duo_zero (hu : Wide R l u) {X : K4} (hx : ¬ Price (-R) (X 2)) (G ξ) :
    duo G ξ u X = 0 := by
  ext i j : 1
  simp [duo_apply G ξ hu.reg,boost_zero (h.outside hu hx)]

theorem push_out (hu : Wide R l u) {X : K4} (hx : ¬ Price (-R) (X 2)) (g : G.Valid) (ξ) :
    push G ξ u X = 0 := by
  ext i j : 1
  simp [push_apply g ξ hu.reg,boost_zero (h.outside hu hx)]

end Span

/-! ## Background comparisons -/

structure Canvas (R : ℝ) (G : Rest) : Prop extends G.Coat 0 R where
  nonneg : 0 ≤ R
  cost (X : K4) : Price (-R) (X 2) → Price (-6*R) (G.base X)

structure Match (R s : ℝ) (G H : Rest) : Prop where
  left : Canvas R G
  right : Canvas R H
  gap (X : K4) : Price (-R) (X 2) → Price (-6*R+s) (G.base X - H.base X)

theorem Canvas.tile (h : Canvas R G) (low : Low 0 l.q) (hu : Tile R R l u) :
    Tile R R l (G.L u) :=
  ⟨h.toCoat.fieldCloth.window_L hu.w (low.mono (by karith [h.nonneg])),
   h.toValid.field.sym_L hu.reg hu.sym⟩

theorem Canvas.tile_push (h : Canvas R G) (low : Low 0 l.q)
    (e : Link R ξ l k) (hu : Tile R R l u) :
    Tile R R l (push G ξ u) :=
  e.symm.tile (h.tile (by rw [e.charge]; exact low) (e.tile hu))

theorem Canvas.refl (h : Canvas R G) : Match R s G G :=
  ⟨h,h,fun _ _ => by rw [sub_self]; exact .zero⟩

namespace Match

variable (m : Match R s G H)
include m

theorem symm : Match R s H G :=
  ⟨m.right,m.left,fun X hx => (m.gap X hx).sub_symm⟩

theorem mono {d} (h : d ≤ s) : Match R d G H :=
  ⟨m.left,m.right,fun X hx => (m.gap X hx).mono (by karith [h])⟩

variable {X : K4}

theorem base (hx : Price (-R) (X 2)) :
    Along s (-6*R) (G.base X) (H.base X) :=
  ⟨m.left.cost X hx,m.right.cost X hx,m.gap X hx⟩

theorem Lcoeff (hx : Price (-R) (X 2)) (a) :
    Along s (-204*R) (lc G X a) (lc H X a) :=
  .matrix fun i j => ((m.base hx).coeff (by karith [m.left.nonneg])
    (Invoice.kernel_L a i j).recipe).mono (by push_cast; karith)

theorem Bcoeff (hx : Price (-R) (X 2)) (a b) :
    Along s (-234*R) (bc G X a b) (bc H X a b) :=
  .matrix fun i j => ((m.base hx).coeff (by karith [m.left.nonneg])
    (Invoice.kernel_B a b i j).recipe).mono (by push_cast; karith)

variable (h : Span p w R R l)
include h

theorem push_pair (hu : Wide R l u) (hv : Wide R l v)
    {r} (pu : Along s r u v) (ph : Along s (-R) ξ η) :
    Along s (r-208*R) (push G ξ u) (push H η v) := by
  refine Along.pi fun X => ?_
  by_cases hx : Price (-R) (X 2)
  · refine Along.matrix fun i j => ?_
    rw [push_apply m.left.toValid ξ hu.reg, push_apply m.right.toValid η hv.reg]
    exact Along.sum fun a =>
      (((m.Lcoeff hx a).entry i j).mul (h.boost_pair hu hv pu ph X a)).mono (by karith)
  · rw [h.push_out hu hx m.left.toValid, h.push_out hv hx m.right.toValid]
    exact .refl .zero

theorem duo_pair (hu : Wide R l u) (hv : Wide R l v)
    {r} (pu : Along s r u v) (ph : Along s (-R) ξ η) :
    Along s (2*r-242*R) (duo G ξ u) (duo H η v) := by
  refine Along.pi fun X => ?_
  by_cases hx : Price (-R) (X 2)
  · refine Along.matrix fun i j => ?_
    rw [duo_apply G ξ hu.reg, duo_apply H η hv.reg]
    exact Along.sum fun a => Along.sum fun b =>
      ((((m.Bcoeff hx a b).entry i j).mul (h.boost_pair hu hv pu ph X a)).mul
        (h.boost_pair hu hv pu ph X b).star).mono (by karith)
  · rw [h.duo_zero hu hx,h.duo_zero hv hx]
    exact .refl .zero

theorem perturb (hu : Wide R l u) {r} (pu : Price r u)
    (fee : Price (-R) ξ) (ph : Price (-R+s) ξ) :
    Price (r-208*R+s) (push H ξ u - G.L u) := by
  rw [← push_plain]
  exact (m.symm.push_pair h hu hu (.refl pu) ⟨fee,.zero, by rwa [sub_zero]⟩).diff

end Match

theorem Canvas.price_push (g : Canvas R G) (h : Span p w R R l)
    (hu : Wide R l u) {r} (pu : Price r u) (ph : Price (-R) ξ) :
    Price (r-208*R) (push G ξ u) :=
  ((g.refl (s:=0)).push_pair h hu hu (.refl pu) (.refl ph)).left

theorem Canvas.price_duo (g : Canvas R G) (h : Span p w R R l)
    (hu : Wide R l u) {r} (pu : Price r u) (ph : Price (-R) ξ) :
    Price (2*r-242*R) (duo G ξ u) :=
  ((g.refl (s:=0)).duo_pair h hu hu (.refl pu) (.refl ph)).left

/-! ## Comparing shifted solves -/

def feed (G H : Rest) (ξ : Label) (u : MF) :=
  push H ξ u - G.L u

theorem feed_sub (g : G.Valid) (h : H.Valid) (ξ) (hu : Reg u) (hv : Reg v) :
    feed G H ξ (u-v) = feed G H ξ u - feed G H ξ v := by
  rw [feed,push_sub h ξ hu hv,g.field.L_sub hu hv]
  exact sub_sub_sub_comm ..

theorem feed_plain (G H : Rest) : feed G H 0 = diff G H :=
  funext fun _ => by rw [feed,push_plain]; rfl

variable {Y Y' f : MF} {a b : KC} {c : ℝ}

theorem Plays.uncarried {k} (g : Rest)
    (sol : H.Solution k (carry ξ Y) (carry ξ f) a (carry ξ u) b) (hu : Wide R l u) :
    Plays g R R l Y (f+feed g H ξ u) a u b := by
  refine .mk' hu (light_carry_iff.mp sol.light) ?_
    (by rw [← listen_carry ξ,sol.obs]) (fun e => sol.noSlot (carry_zero_iff.mpr e))
  apply carry_inj ξ
  rw [feed,add_comm f,← add_assoc,add_sub_cancel,carry_keepOff,
    carry_add,carry_push,carry_smul,sol.eqn]

theorem Plays.carried (link : Link R ξ l k)
    (sol : Plays G R R l Y (f+feed G H ξ u) a u b) :
    Plays H R R k (carry ξ Y) (carry ξ f) a (carry ξ u) b := by
  refine .mk' (link.wide sol.w) (light_carry _ sol.light) ?_
    (by rw [listen_carry,sol.obs]) (fun e => sol.noSlot (carry_zero_iff.mp e))
  rw [← carry_smul,← sol.eqn,feed,add_comm f,← add_assoc,
    add_sub_cancel,carry_keepOff,carry_add,carry_push]

theorem Plays.switch (sol : Plays G R R l Y' f a u b)
    (hy : Light Y) (hy' : Light Y') (vac : Y = 0 → Y' = 0) :
    Plays G R R l Y (f - b • (Y'-Y)) (a - listen (Y'-Y) u) u b := by
  refine .mk' sol.w sol.light ?_ ?_ (fun e => sol.noSlot (vac e))
  · rw [← add_sub_assoc,keepOff_sub,sol.eqn,((hy'.sub hy).const_smul b).keepOff,
      smul_sub,sub_sub_cancel]
  · rw [listen_sub_left,sol.obs,sub_sub_cancel]

theorem Match.tile (m : Match R s G H) (low : Low 0 l.q)
    (link : Link R ξ l k) (hu : Tile R R l u) : Tile R R l (feed G H ξ u) :=
  (m.right.tile_push low link hu).sub (m.left.tile low hu)

/-- Stability, comparing also when changing slot.
The second solution need not be provided by an inverse. -/
theorem Match.compare (m : Match R s G H) (h : Span p w R R l)
    (link : Link R ξ l k) (shift : Price (-R+s) ξ)
    (base : Route G R R l Y c) (vac : Y = 0 → Y' = 0)
    (light : Light Y') (wide : Wide R l Y') (pin : Price s (Y'-Y))
    (hf : Tile R R l f) (ha : Y = 0 → a = 0)
    {l'} (sol : H.Solution l' (carry ξ Y') (carry ξ f) a (carry ξ u) b)
    (hu : Wide R l u) {r} (pu : Price r (u,b)) :
    Price (r-208*R+s-c) ((u,b) - G.answer Y f a) := by
  have y : Tile R R l (Y'-Y) := ⟨wide.sub base.slot,(light.sub base.slot_light).sym⟩
  have a' := Plays.uncarried G sol hu
  have v := (a'.switch base.slot_light light vac).sub (base.ans hf ha) base.valid
  rw [add_sub_assoc,add_sub_cancel_left, sub_right_comm a, sub_self] at v
  refine base.quote v ((m.tile h.low link a'.tile).sub (y.smul _))
    ((m.perturb h hu pu.fst link.price shift).sub
      ((pu.snd.smul pin).mono (by karith [h.nonneg]))) ?_
  exact Price.zero.sub ((price_pairings y.reg hu.reg (h.support y.w.within)
    pin pu.fst).1.mono (by karith [h.nonneg]))

/-- Same slot. A sharper first comparison, using the size of the solution
on the known side and the cost of the other inverse. -/
theorem Route.follow (m : Match R s G H) (h : Span p w R R l)
    (link : Link R ξ l k) (shift : Price (-R+s) ξ)
    (sol : Plays G R R l Y f a u b)
    (base : Route H R R k (carry ξ Y) c)
    (hf : Tile R R l f) (ha : Y = 0 → a = 0) {r} (pu : Price r u) :
    Price (r-208*R+s-c) (H.answer (carry ξ Y) (carry ξ f) a - (carry ξ u,b)) := by
  have moved : Plays H R R k (carry ξ Y) (carry ξ (f-feed G H ξ u)) a (carry ξ u) b :=
    Plays.carried (G:=G) link (by rw [sub_add_cancel]; exact sol)
  have out := (base.ans (link.tile hf) (fun e => ha (carry_zero_iff.mp e))).sub moved base.valid
  rw [← carry_sub,sub_sub_cancel,sub_self] at out
  exact base.quote out (link.tile (m.tile h.low link sol.tile))
    (price_carry _ (m.perturb h sol.w pu link.price shift)) .zero

/-! ## Perturbing a pass -/

structure Slide (p : Plane) (w R : ℝ) (l : Label) (G H : Rest) (Y : MF)
    (c s : ℝ) (ξ k : Label) : Prop extends Span p w R R l where
  base : Route G R R l Y c
  pair : Match R s G H
  link : Link R ξ l k
  shift : Price (-R+s) ξ
  step : 0 < s - 208*R - c

namespace Slide

variable (h : Slide p w R l G H Y c s ξ k)
include h

theorem reverb :
    Reverb G R R l Y c (feed G H ξ) Price 0 (s - 208*R - c) where
  toRoute := h.base
  charge := h.charge
  nonneg := le_rfl
  pos := h.step
  of_price _ := id
  to_price _ := by intro r pr; rwa [sub_zero]
  zero := by rw [feed,push_zero h.pair.right.toValid,h.base.valid.field.L_zero,sub_self]
  feeds := h.pair.tile h.low h.link
  improves hu hv _ pu := by
    rw [← feed_sub h.base.valid h.pair.right.toValid ξ hu.reg hv.reg]
    have y := h.pair.tile h.low h.link (hu.sub hv)
    have pr := h.base.price y.w y.sym (fun _ => rfl)
      (h.pair.perturb h.toSpan (hu.w.sub hv.w) pu h.link.price h.shift) .zero
    exact ⟨pr.fst.mono (by karith),pr.snd.mono (by karith)⟩

theorem route : Route H R R k (carry ξ Y) c := by
  refine Route.of_exists h.pair.right.toValid (h.link.wide h.base.slot)
    (light_carry _ h.base.slot_light) ?_
  intro f a hf ha r pf pa
  obtain ⟨_,_,sol,pr⟩ := h.reverb.solve (h.link.symm.tile hf)
    (fun e => ha (carry_zero_iff.mpr e)) (price_carry _ pf) pa
  rw [add_zero] at pr
  exact ⟨_, _, by simpa only [recarry] using sol.carried h.link, (price_carry ξ pr.fst).pair pr.snd⟩

end Slide

theorem Plays.unshift {k}
    (sol : Plays H R R k (carry ξ Y) (carry ξ f) a u b)
    (link : Link R ξ l k) (G : Rest) :
    Plays G R R l Y (f+feed G H ξ (carry (-ξ) u)) a (carry (-ξ) u) b :=
  Plays.uncarried (k:=k) G (by rw [recarry]; exact sol.toSolution) (link.symm.wide sol.w)

/-! ## Analytic variation in demodulated variables -/

section Arcs

theorem arc_add {f g : K → MF} (hf : Arc f) (hg : Arc g) :
    Arc (fun z => f z + g z) :=
  arc_pi_iff.mpr fun X => (hf.apply X).add (hg.apply X)

theorem arc_sub {f g : K → MF} (hf : Arc f) (hg : Arc g) :
    Arc (fun z => f z - g z) :=
  arc_pi_iff.mpr fun X => (hf.apply X).sub (hg.apply X)

theorem arc_D {f : K → K4 → KC} (hf : Arc f) (h : ∀ z ∈ delta, Reg (f z)) (i) :
    Arc (fun z => Cal.D i (f z)) :=
  arc_pi_iff.mpr fun X =>
    arc_of_hasDifZ (fun z hz => ((h z hz).holAt X).hasDifZ _)
      (Filter.Eventually.of_forall fun _ => hf.apply _)

theorem arc_cov {ξ : K → Label} (he : Arc ξ) (i) : Arc (fun z => cov (ξ z) i) := by
  fin_cases i
  · exact he.fst.fst
  · exact he.fst.snd
  · exact .const 0
  · exact he.snd

variable {u : K → MF} (hu : Arc u) (h : ∀ z ∈ delta, Reg (u z))
include hu h

theorem arc_jet (X a) : Arc (fun z => jet4 (u z) X a) := by
  have j (i k) : Arc (fun z Y => u z Y i k) :=
    arc_pi_iff.mpr fun Y => (hu.apply Y).entry i k
  have j1 (l i k) := arc_D (j i k) (fun z hz => (h z hz).entry _ _) l
  cases a with
  | v i k => exact (j i k).apply X
  | d l i k => exact (j1 l i k).apply X
  | dd l m i k =>
    exact (arc_D (j1 m i k) (fun z hz => ((h z hz).entry _ _).D m) l).apply X

variable {ξ : K → Label} (he : Arc ξ)
include he

theorem arc_boost (X a) : Arc (fun z => boost (ξ z) (u z) X a) := by
  have v := arc_jet hu h X
  have d (i a) := ((Arc.const KC.I).mul (arc_cov he i).ofK).mul (v a)
  cases a with
  | v i j => exact v (.v i j)
  | d => exact (v _).add (d _ _)
  | dd =>
    exact (((v _).add (d _ _)).add (d _ _)).sub
      (((arc_cov he _).ofK.mul (arc_cov he _).ofK).mul (v _))

theorem arc_push (hg : G.Valid) : Arc (fun z => push G (ξ z) (u z)) :=
  arc_pi_iff.mpr fun X => arc_matrix_iff.mpr fun i j =>
    (Arc.sum (s := Finset.univ) (fun a _ =>
      (Arc.const (lc G X a i j)).mul (arc_boost hu h he X a))).congr
      fun z hz => (push_apply hg _ (h z hz) X i j).symm

theorem arc_duo (G) : Arc (fun z => duo G (ξ z) (u z)) :=
  arc_pi_iff.mpr fun X => arc_matrix_iff.mpr fun i j =>
    (Arc.sum (s := Finset.univ) (fun a _ => Arc.sum (s := Finset.univ) (fun b _ =>
      ((Arc.const (bc G X a b i j)).mul (arc_boost hu h he X a)).mul
        ((arc_boost hu h he X b).linear (starLinearEquiv K).toLinearMap)))).congr
      fun z hz => (duo_apply G _ (h z hz) X i j).symm

theorem arc_feed (g : G.Valid) (v : H.Valid) :
    Arc (fun z => feed G H (ξ z) (u z)) :=
  arc_sub (arc_push hu h he v) ((arc_push hu h (Arc.const 0) g).congr fun _ _ => push_plain ..)

end Arcs

variable [EnergyTheory]

theorem Plays.scale (v : G.Valid) (h : Plays G R R l Y f a u b) (x : K) :
    Plays G R R l Y (x • f) (x • a) (x • u) (x • b) := by
  rw [← cast_smul,← cast_smul x u,KC.smul_def,KC.smul_def]
  exact h.smul v _

theorem Tile.scale (h : Tile R R l f) (x : K) : Tile R R l (x • f) :=
  cast_smul x f ▸ h.smul _

namespace Route

variable (r : Route G R R l Y c)
include r

private theorem residue {ι : Type} {f u : ι → MF} {a b : ι → KC}
    (hf : ∀ i, Tile R R l (f i)) (hu : ∀ i, Plays G R R l Y (f i) (a i) (u i) (b i))
    {v g d e} (hg : Tile R R l g) (hv : Plays G R R l Y g d v e)
    (t : ι → K) (s : Finset ι) :
    Tile R R l (g - ∑ i ∈ s, t i • f i) ∧
    Plays G R R l Y (g - ∑ i ∈ s, t i • f i) (d - ∑ i ∈ s, t i • a i)
      (v - ∑ i ∈ s, t i • u i) (e - ∑ i ∈ s, t i • b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,sub_zero]
    exact ⟨hg,hv⟩
  | insert i s hi ih =>
    have swap {A : Type} [AddCommGroup A] (x y z : A) : x-(y+z)=x-z-y := by
      rw [sub_sub, add_comm]
    simp only [Finset.sum_insert hi,swap]
    exact ⟨ih.1.sub ((hf i).scale _),ih.2.sub ((hu i).scale r.valid _) r.valid⟩

theorem arc_solution {f u : K → MF} {a b : K → KC}
    (hf : Arc f) (ha : Arc a)
    (src : ∀ z ∈ delta, Tile R R l (f z))
    (sol : ∀ z ∈ delta, Plays G R R l Y (f z) (a z) (u z) (b z)) :
    Arc u ∧ Arc b := by
  have atX (X) : Arc (fun z => (u z X,b z)) := by
    refine arc_of_linear (fun Z => (hf.apply Z).pair ha)
      (fun z hz =>
        let ⟨_,pf,pa⟩ := (src z hz).some_price (a z)
        ⟨_,fun Z => (pf.apply Z).pair pa⟩)
      (fun p => ⟨p+c,?_⟩)
    intro n z x t hz hx _ eq
    obtain ⟨hf',h⟩ := r.residue (fun i => src _ (hx i)) (fun i => sol _ (hx i))
      (src z hz) (sol z hz) t Finset.univ
    have pr := r.quote h hf' (p:=p+c)
      (fun Z => by simpa [Prod.fst_sum] using (eq Z).fst)
      (by simpa [Prod.snd_sum] using (eq X).snd)
    rw [add_sub_cancel_right] at pr
    constructor
    · simpa [Prod.fst_sum] using pr.fst.apply X
    · simpa [Prod.snd_sum] using pr.snd
  exact ⟨arc_pi_iff.mpr fun X => (atX X).fst,(atX 0).snd⟩

end Route

/-- With a varying carrier, the column varies analytically
after the carrier has been removed. -/
theorem Slide.arc_col {ξ k : K → Label}
    (h : ∀ z ∈ delta, Slide p w R l G H Y c s (ξ z) (k z)) (he : Arc ξ)
    (ne : Y ≠ 0)
    {u : K → MF} {b : K → KC}
    (sol : ∀ z ∈ delta, Plays H R R (k z) (carry (ξ z) Y) 0 1 (carry (ξ z) (u z)) (b z)) :
    Arc u ∧ Arc b := by
  have h0 := h 0 zero_mem_delta
  have ha : Y = 0 → (1:KC) = 0 := fun e => (ne e).elim
  let x z := relax G Y (feed G H (ξ z)) 0 1
  have tile z (hz : z ∈ delta) (n) : Tile R R l (x z n).1 :=
    (h z hz).reverb.tile .zero ha n
  have it n : Arc (fun z => (x z n).1) ∧ Arc (fun z => (x z n).2) := by
    induction n with
    | zero =>
      simp only [x, relax]
      exact ⟨.const _, .const _⟩
    | succ n ih =>
      refine h0.base.arc_solution (arc_add (.const 0)
        (arc_feed ih.1 (fun z hz => (tile z hz n).reg) he h0.base.valid h0.pair.right.toValid))
        (.const 1) ?_ ?_
      · exact fun z hz => Tile.zero.add ((h z hz).reverb.feeds (tile z hz n))
      · exact fun z hz => (h z hz).reverb.succ .zero ha n
  have cl p' : ∃ n, ∀ z ∈ delta, Price p' ((u z,b z) - x z n) := by
    obtain ⟨n,hn⟩ := (grows h0.step (0-c-0) p').exists
    refine ⟨n, fun z hz => ?_⟩
    have sc := sol z hz
    have sc' := Plays.unshift (f:=0) (a:=1) (Y:=Y)
      (u:=carry (ξ z) (u z)) (b:=b z) (H:=H) (by rw [carry_zero]; exact sc) (h z hz).link G
    rw [uncarry] at sc'
    exact ((h z hz).reverb.estimate .zero ha sc' .zero .one n).mono hn
  exact ⟨arc_pi_iff.mpr fun X => arc_of_approx fun _ hr p' =>
      let ⟨n,hn⟩ := cl p'
      ⟨_, (it n).1.apply X, fun z hz => (hn z (hz.high hr)).fst.apply X⟩,
    arc_of_approx fun _ hr p' =>
      let ⟨n,hn⟩ := cl p'
      ⟨_, (it n).2, fun z hz => (hn z (hz.high hr)).snd⟩⟩

/-! ## Alignment of oscillator duals

If we compare close notes via their carrier difference, the plane duals
are also close. We'll use this to compare columns entirely by comparing
their equations.
-/

/-- Global Lipschitz price from local analyticity and global price. -/
theorem global_lip {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} {r d a} (pf : Price a f) (hf : ∀ x, Hol f (disc r x))
    {x y} (h : Price d (x-y)) :
    Price (a+d-r) (f x - f y) := by
  rcases le_or_gt d r with e | e
  · exact ((pf.apply x).sub (pf.apply y)).mono (by karith [e])
  · exact (hf y).price_sub_disc (fun z _ => pf.apply z) (h.high e) mem_disc_self h

theorem phase_price (x) : Price 0 (KC.phase x) := by zprice []

theorem phase_lip {x y : K} (h : Price s (x-y)) :
    Along s 0 (KC.phase x) (KC.phase y) :=
  ⟨phase_price x,phase_price y,
    (global_lip (price_pi_iff.mpr phase_price) hol_phase h).mono (by karith)⟩

theorem Along.sq {x y : K} {d} (h : Along s d x y) :
    Along s (d+d) (x^2) (y^2) := by
  rw [pow_two,pow_two]; exact h.mul h

theorem Along.div {x y z : K} {d e} (h : Along s d x y) (hz : Low e z) :
    Along s (d-e) (x/z) (y/z) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul (.refl hz.inv)

structure Align (p : Plane) (w R s : ℝ) (m n : Note) : Prop where
  prev : ClearTone p w R R m
  next : ClearTone p w R R n
  axial : n.q = m.q
  spin : n.spin = m.spin
  level : n.level = m.level
  close : Price (-R+s) (n.lab-m.lab)

namespace Align

variable {m n : Note} (h : Align p w R s m n)
include h

theorem lab : Along s (-R) n.lab m.lab :=
  ⟨⟨⟨h.next.transverse,h.next.axial⟩,h.next.mem.key⟩,
   ⟨⟨h.prev.transverse,h.prev.axial⟩,h.prev.mem.key⟩, h.close⟩

theorem link : Link R (n.lab-m.lab) m.lab n.lab :=
  ⟨sub_eq_zero.mpr h.axial,h.lab.left.sub h.lab.right,sub_add_cancel ..⟩

theorem pitch : Along s (-R) n.pitch m.pitch := by
  change Along s (-R) (n.b / n.q) (m.b / m.q)
  rw [h.axial]
  exact (h.lab.fst.fst.div h.prev.low).mono (by karith)

theorem tune : Along s (-2*R) (p.tune n.lab n.spin) (p.tune m.lab m.spin) := by
  have k := h.prev.plane.bounds
  unfold Plane.tune
  rw [h.spin,show n.lab.q = _ from h.axial]
  refine Along.add (Along.add (h.lab.snd.mono (by karith [h.prev.nonneg]))
    ((((Along.refl k.c.exactPrice.price).mul h.lab.fst.fst.sq).div h.prev.low).mono
      (by karith))) ?_
  exact .refl ((h.prev.spin.mul k.Ω.price).mono (by karith [h.prev.nonneg]))

variable {x y : K} (hx : Price (-R) x)
include hx

theorem center (y) : Along s (-R) (x - n.pitch*p.ξ y) (x-m.pitch*p.ξ y) :=
  (.sub (.refl hx) ((h.pitch.mul (.refl (h.prev.plane.bounds.ξ.value y).price)).mono
    (by karith)))

private theorem scaled (y) :
    Along (s-2*R) (-R)
      (Hermite.scaled n.q n.level ((x-n.pitch*p.ξ y)/p.ρ y))
      (Hermite.scaled m.q m.level ((x-m.pitch*p.ξ y)/p.ρ y)) := by
  refine ⟨h.next.scaled _,h.prev.scaled _,?_⟩
  have sq : Price (-(R/2)) (K.sqrt |m.q|) := by zprice [h.prev.axial]
  have arg := (Along.refl sq).mul ((h.center hx y).div
    (h.prev.plane.bounds.ρ_unit y).exactPrice.low)
  have reg := LightTheory.hermite.regular h.prev.voice.int h.prev.voice.nonneg h.prev.nonneg
    h.prev.mem.level
  have lip := global_lip h.prev.hermite reg.hol arg.diff
  rw [Hermite.scaled,Hermite.scaled,h.axial,h.level,← mul_sub]
  have sq' : Price (-(R/4)) (K.sqrt (K.sqrt |m.q|)) := by zprice [sq]
  exact (sq'.mul lip).mono (by karith [h.prev.nonneg])

variable (hy : Price 0 y)
include hy

private theorem site :
    Along s (-2*R) (p.site (-n.pitch) (section4 x y) 1) (p.site (-m.pitch) (section4 x y) 1) := by
  have k := h.prev.plane.bounds
  have fw : Price 0 (p.W y) := by zprice [hy,(k.W y).price,k.c.exactPrice]
  have v := (k.ξ.dif y).price
  have b : Price 0 (difZ p.ξ y 1*p.ξ y + p.W y) :=
    ((v.mul (k.ξ.value y).price).mono (by karith)).add fw
  simp [Plane.site,section4]
  exact ((h.pitch.mul (.refl (v.mul hx))).mono (by karith)).sub
    ((((h.pitch.sq.div (show Low 0 2 from by zprice [])).mul (.refl b))).mono (by karith))

theorem phase :
    Price (s-3*R)
      (p.phase n.lab n.spin (section4 x y) - p.phase m.lab m.spin (section4 x y)) := by
  have k := h.prev.plane.bounds
  have θ : Price 0 (p.θ y) := by zprice [hy,(k.θ y).price]
  have b : Price (-R) (m.q * difZ p.ρ y 1 / (2 * p.ρ y)) := by
    zprice [h.prev.axial,(k.ρ.dif y).price,(k.ρ_unit y).exactPrice]
  -- spin shift cancels
  rw [Plane.phase, Plane.phase]
  rw [add_sub_add_comm,add_sub_add_comm, add_sub_add_comm]
  refine Price.add (Price.add (Price.add ?_ ?_) ?_) ?_
  · exact ((h.lab.fst.snd.mul (h.site hx hy)).diff).mono (by karith)
  · rw [h.spin,sub_self]; exact .zero
  · rw [show n.lab.q = _ from h.axial]
    exact ((Along.refl b).mul (h.center hx y).sq).diff.mono (by karith)
  · exact (h.tune.mul (.refl θ)).diff.mono (by karith [h.prev.nonneg])

theorem basis :
    Along (s-3*R) (-R) (p.basis n (section4 x y)) (p.basis m (section4 x y)) :=
  ((((h.scaled hx y).move (by karith [h.prev.nonneg])).div
      (sqrt_norm h.prev.plane y).low).smul (phase_lip (h.phase hx hy))).mono (by karith)

theorem dual_section :
    Price (s-4*R)
      (p.dual n (section4 x y) - carry (n.lab-m.lab) (p.dual m) (section4 x y)) := by
  have v : Price 0 (p.A y)⁻¹ := by zprice [(h.prev.plane.bounds.A_unit y).exactPrice]
  have pair : Along (s-3*R) (-R) (p.dual n (section4 x y)) (p.dual m (section4 x y)) := by
    rw [Plane.dual,Plane.dual,h.spin]
    exact ((Along.refl (price_dual_scale h.prev.plane y)).smul
      ((h.basis hx hy).smul (.refl (price_circ h.prev.spin v)))).mono (by karith)
  have car : Along (s-3*R) 0 1 ((n.lab-m.lab).carrier (section4 x y)) := by
    rw [Label.carrier_section,← KC.phase_zero]
    exact phase_lip ((Price.zero.sub (h.close.snd.mul hy)).mono (by karith [h.prev.nonneg]))
  have pr := (car.smul pair).diff
  rw [one_smul] at pr
  exact pr.mono (by karith)

omit hx hy

theorem dual :
    Price (s-4*R) (p.dual n - carry (n.lab-m.lab) (p.dual m)) := by
  have hu := h.next.dual.sub (h.link.wide h.prev.dual)
  intro X
  by_cases hx : Price (-R) (X 2)
  · exact hu.flo.price_of_section X fun y hy => h.dual_section hx
      ((show Price 0 (2*K.pi) from by zprice []).of_abs_le
        (by rw [abs_of_nonneg hy.1]; exact hy.2.trans (le_abs_self _)))
  · rw [by_contradiction (fun e => hx (h.next.support hu.within X e))]
    exact .zero

end Align

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build
