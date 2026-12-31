module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Track
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Lottery
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Clearance

Stencil pattern table, clearance design and verification;
final assembly of layout theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
# Short collision patterns

A near scene may carry many tests. We record a few coarse
observables and show that they suffice to place every such test
on a fixed finite set of sheets. The slot used by a leg is
recovered by arithmetic; this keeps the pattern table small.
-/

section

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

open scoped ZoomCalc.Tablet Grid
open ZoomCalc.LiftsOn renaming id → lid

variable {c : Chance}

/-- Price to quote scene observables. -/
abbrev pixel (c : Chance) := 2*raster c
abbrev bits (c : Chance) := 3*raster c

abbrev Coin (c : Chance) := (tall (bits c)).set

def read (a : Coin c) := a.val.val * mon (pixel c)

theorem lifts_read : Lifts (read (c := c)) :=
  (lid.val.post lifts_val).mul (.const _)

theorem price_coin (c) : Price (-(bits c)) (tabCard (Coin c)) := by
  rw [Zed.card_set,tall_val,max_eq_left (by karith [height_pos (bits c)])]
  have p : 0 ≤ bits c := by eprice [c.y.pos]
  exact ((height_exact p).price.add (height_exact p).price).add
    (Price.one.mono (neg_nonpos.mpr p))

theorem encode_coin (c) {x} (p : Price 0 x) : ∃ a : Coin c, High (raster c) (read a - x) := by
  let y := x / mon (pixel c)
  obtain ⟨z,i,e⟩ := IntK.exists_nearest y
  have r : Price 0 (y-z) := Price.one.of_abs_le (e.trans (by norm_num))
  have h : High (-(bits c)) z := by
    rw [← sub_sub_cancel y z]
    exact ((p.div (ExactPrice.mon _).low).high (by eprice [c.y.pos])).sub
      (r.high (by eprice [c.y.pos]))
  have d := h.abs_lt (height_exact (show 0 ≤ bits c by eprice [c.y.pos])).low
  rw [abs_of_pos (height_pos _)] at d
  have range : |(⟨z,i⟩ : Zed)| ≤ tall (bits c) :=
    Zed.val_le.mp (by rw [Zed.val_abs]; exact d.le)
  refine ⟨⟨_,range⟩,?_⟩
  have a := r.sub_symm.mul (Price.mon (pixel c))
  unfold y at a
  rw [sub_mul,div_mul_cancel₀ _ (mon_pos _).ne'] at a
  exact a.high (by eprice [c.y.pos])

namespace Stencil
variable (s : Stencil c)

abbrev Sheet := Fin (2*s.span+1) × s.Role × Index

def hop (i : s.Sheet) : Zed := (i.1 : ℕ) - (s.span : Zed)

def mass (i : s.Sheet) := K.real (s.weight i.2.2)
def slope (i : s.Sheet) := s.note i.2.1 i.2.2 - (s.hop i).val

/-- Reference block residue, velocity offset, normalized depths. -/
abbrev Pattern := Fin s.period × Coin c × Coin c × Coin c

theorem small : Price (-(fee c)) (tabCard s.Pattern) := by
  rw [tabCard_prod,tabCard_prod,tabCard_prod,tabCard_fintype (A := Fin _)]
  exact ((Price.natCast _).mul ((price_coin _).mul ((price_coin _).mul (price_coin _)))).mono
    (by eprice [c.y.pos])

def wind (p : s.Pattern) (i) := read p.2.1 + s.slope i

def depth (p : s.Pattern) : HalfBelt → K
  | .wire => read p.2.2.1
  | .gate => read p.2.2.2

def squared (p : s.Pattern) (i : s.Sheet) := s.depth p i.2.1.1.1 + (s.wind p i)^2

def guess (p : s.Pattern) (i : s.Sheet) :=
  ((s.squared p i).sqrt - s.note i.2.1 i.2.2) * N c

theorem lifts_depth (w) : Lifts (fun p => s.depth p w) :=
  match w with
  | .wire => lid.snd.snd.fst.post lifts_read
  | .gate => lid.snd.snd.snd.post lifts_read

theorem lifts_guess (i) : Lifts (fun p => s.guess p i) :=
  let v : Lifts (fun p => s.wind p i) := (lid.snd.fst.post lifts_read).add (.const _)
  (((s.lifts_depth _).add (v.pow _)).sqrt.sub (.const _)).mul (.const _)

end Stencil

section
omit [Request] [Design] [Forecast]

theorem whole_eq {x y : Zed} (e : |x.val-y.val| < 1) : x = y :=
  of_not_not (fun n => not_lt_of_ge (zsep_val n) e)

/-- Decode a guess given the residue. -/
theorem decoded {A R} [Reps A R] [DiscreteZ A] {f : A → K} (l : Lifts f)
    {m : ℕ} [NeZero m] (r : Fin m) :
    ∃ g : A → Zed, Lifts g ∧ ∀ a j, dye m j = r → |f a-j.val| < m/2 → g a = j := by
  let d : Zed := (r : ℕ)
  have p : (0:K) < m := by exact_mod_cast NeZero.pos m
  obtain ⟨u,h,b⟩ := rounded
    ((l.sub (.const d.val)).div (.const (m:K)) (fun _ _ => p.ne'))
  refine ⟨_,(h.mul (LiftsOn.const (m:Zed))).add (.const d),?_⟩
  intro a j e z
  have key : d = rem m j := by rw [← dye_val,e]
  have eq : quo m j * m + d = j := by rw [key,split_z]
  suffices t : u a = quo m j by rw [t,eq]
  refine whole_eq ?_
  rw [← mul_lt_mul_iff_of_pos_right p, ← abs_of_pos p, ← abs_mul,abs_of_pos p]
  have eq' := congrArg Zed.val eq
  rw [Zed.val_add,Zed.val_mul,Zed.val_natCast] at eq'
  obtain ⟨lo,hi⟩ := abs_le.mp (b a)
  rw [le_sub_iff_add_le,le_div_iff₀ p] at lo
  rw [sub_le_iff_le_add,div_le_iff₀ p] at hi
  rw [abs_lt]
  constructor <;> karith [lo,hi,abs_lt.mp z,eq']

end

namespace Stencil
variable (s : Stencil c)

def predict (p : s.Pattern) (i : s.Sheet) :=
  (decoded (s.lifts_guess i) i.2.1.2).choose p

def scan (p : s.Pattern) (i : s.Sheet) : s.Key :=
  (rem s.period ((p.1 : ℕ) + s.hop i),i.2.1,s.predict p i)

theorem lifts_scan : Lifts s.scan :=
  .pi fun i =>
    (((lid.fst.standard (fun a : Fin s.period => ((a : ℕ): Zed))).add (.const _)).post
      (lifts_rem (nat_pos _))).pair ((LiftsOn.const _).pair (decoded (s.lifts_guess i) _).choose_spec.1)

theorem forecast {k p i j} (a : dye s.period k = (p : s.Pattern).1)
    (r : s.role j = (i : s.Sheet).2.1) (b : k + s.hop i = j.block)
    (e : |s.guess p i - j.slot.val| < s.colors/2) : s.scan p i = s.key j := by
  rw [scan,key,← a,dye_val,residue_add (nat_pos _),b,r]
  rw [predict,(decoded (s.lifts_guess i) _).choose_spec.2 p j.slot
    (congrArg (fun t : s.Role => t.2) r) e]

def page (r : Zed) : Fin (2*s.span+1) :=
  Classical.epsilon fun n => (n : ℕ) = r+s.span

theorem open_page {r} (e : |r| ≤ (s.span : Zed)) :
    (s.page r : ℕ) = r+s.span := by
  rw [abs_le] at e
  exact Classical.epsilon_spec (small_z
    (by linarith only [e]) (by push_cast; linarith only [e]))

end Stencil

namespace Scene
variable (z : Scene)

/-- An entry for the scene in the pattern table. -/
def Fits (a : z.b.Pattern) (sheet : z.Leaf → z.b.Sheet) :=
  (∀ l, z.Hit l → z.b.scan a (sheet l) = z.lock l ∧ (sheet l).2.2 = l.2) ∧
  ∀ l j, z.Hit l → z.Hit j →
    z.b.slope (sheet l) - z.b.slope (sheet j) = z.V l - z.V j

/-- Coordinates placed relative to one fixed hit. -/
def rel (r l : z.Leaf) : z.b.Sheet :=
  (z.b.page (z.block l-z.block r),z.role l,l.2)

def drift (r) := z.V r - z.note r

namespace Near
variable {z} (h : z.Near)
include h
variable {r l : z.Leaf}

theorem hop (p : z.Hit r) (q : z.Hit l) :
    z.b.hop (z.rel r l) = z.block l - z.block r := by
  simp only [Stencil.hop,rel,z.b.open_page (h.blocks q p),add_sub_cancel_right]

theorem location (p : z.Hit r) (q : z.Hit l) :
    z.drift r + z.b.slope (z.rel r l) = z.V l := by
  rw [drift,Stencil.slope,h.hop p q,Zed.val_sub]
  change _ + (z.note l - _) = _
  karith [z.line p q]

theorem drift_price (p : z.Hit r) : Price 0 (z.drift r) :=
  (h.velocity_price p).sub (Price.real _)

theorem recover (q : z.Hit l) (a : z.b.Pattern)
    (v : High (raster z.c) (z.b.wind a (z.rel r l)-z.V l))
    (d : High (raster z.c) (z.b.depth a (z.role l).1.1 - z.X l)) :
    |z.b.guess a (z.rel r l)-(z.d l.1).slot.val| < z.b.colors/2 := by
  let x := z.b.squared a (z.rel r l)
  have e : High (raster z.c) (x - (z.X l+(z.V l)^2)) := by
    rw [show x = z.b.depth a (z.role l).1.1 + (z.b.wind a (z.rel r l))^2 from rfl,
      add_sub_add_comm,sq_sub_sq]
    zprice [v,d,h.velocity_price q,(raster_pos z.c).le]
  have err : |x - (z.U l)^2| ≤ 2*z.margin := by
    have m := e.abs_lt z.margin_exact.low
    rw [abs_of_pos z.margin_pos,abs_lt] at m
    rw [abs_le]
    constructor <;> karith [m,abs_le.mp (z.residual q)]
  have pos : 0 ≤ x := by
    karith [abs_le.mp err,z.slim,pow_le_pow_left₀ zero_le_two (z.bounds l).1 2]
  have m : |x.sqrt-z.U l| ≤ 2*z.margin :=
    (tug (K.sqrt_nonneg _) (one_le_two.trans (z.bounds l).1)).trans
      (by rwa [K.sq_sqrt pos])
  have t : 0 < N z.c := height_pos _
  change |(x.sqrt-z.note l)*_ - _| < _
  have g : z.U l*N z.c = z.note l*N z.c+(z.d l.1).slot.val := by
    rw [z.U_eq,add_mul,Address.offset,div_mul_cancel₀ _ t.ne']
  rw [sub_mul,sub_sub,← g,← sub_mul,abs_mul,abs_of_pos t]
  nlinarith only [m,z.color,z.margin_pos,t]

theorem coin (w : HalfBelt) :
    ∃ a : Coin z.c, ∀ l, z.Hit l → (z.role l).1.1 = w → High (raster z.c) (read a - z.X l) := by
  by_cases e : ∃ l, z.Hit l ∧ (z.role l).1.1 = w
  · obtain ⟨j,p,rfl⟩ := e
    obtain ⟨a,v⟩ := encode_coin z.c (h.depth_price p)
    exact ⟨a,fun _ q s => by rwa [z.depth_same q p s]⟩
  · exact ⟨(encode_coin z.c Price.zero).choose,fun l q s => (e ⟨l,q,s⟩).elim⟩

theorem place : ∃ a f, z.Fits a f := by
  obtain ⟨r,p,-⟩ := show z.Near from h
  obtain ⟨u,d⟩ := encode_coin z.c (h.drift_price p)
  obtain ⟨x,v⟩ := h.coin .wire
  obtain ⟨y,w⟩ := h.coin .gate
  let a : z.b.Pattern := (dye _ (z.block r),u,x,y)
  refine ⟨a,z.rel r,fun l q => ⟨?_,rfl⟩,fun _ _ q k => ?_⟩
  · refine z.b.forecast (k := z.block r) rfl rfl ?_ (h.recover q a ?_ ?_)
    · rw [h.hop p q,add_sub_cancel]
    · rw [Stencil.wind, ← h.location p q,add_sub_add_right_eq_sub]; exact d
    · cases t : (z.role l).1.1
      · exact v l q t
      · exact w l q t
  · rw [← h.location p q,← h.location p k,add_sub_add_left_eq_sub]

theorem finite : {l | z.Hit l}.Finite := by
  obtain ⟨_,f,e⟩ := h.place
  have k : InjOn f {l | z.Hit l} := by
    intro i p j q a
    by_contra n
    apply (z.velocity_gap p q n).ne_zero
    rw [← e.2 _ _ p q,a,sub_self]
  exact (finite_univ.subset (subset_univ _)).of_finite_image k

end Near
end Scene
end

/-!
# Applying lottery pressure

Transfer quadratic-testForm clearance from the pattern tests to
the actual words in near scenes.
-/

section

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom]

section
variable {I A : Type} (w : Word I)

def discr (a v : I → K) :=
  (w.dot a) * (w.dot fun i => a i * v i^2) - (w.dot fun i => a i * v i)^2

private theorem fold_mul (c : K) (f : I → K) :
    c * w.dot f = w.dot fun i => c * f i :=
  map_dot (c * ·) (fun _ _ => mul_add ..) w f

private theorem fold_pair (f g : I → K) :
    w.dot f * w.dot g = (w.dot fun i => w.dot fun j => f i * g j) := by
  rw [mul_comm,fold_mul]
  refine w.dot_congr fun i _ => ?_
  rw [mul_comm,fold_mul]

theorem scatter_eq (a v) : scatter w a v = 2 * discr w a v := by
  rw [scatter,discr,two_mul,sub_add_sub_comm,pow_two]
  conv_rhs => lhs; rhs; rw [mul_comm]
  simp only [fold_pair, ← Word.dot_add, ← Word.dot_sub]
  refine w.dot_congr fun i _ => ?_
  rw [Pi.sub_apply,Pi.add_apply,Pi.add_apply, ← Word.dot_add, ← Word.dot_add, ← Word.dot_sub]
  refine w.dot_congr fun j _ => ?_
  rw [Pi.sub_apply,Pi.add_apply,Pi.add_apply]
  karith

theorem discr_eq (a v) : discr w a v = scatter w a v/2 := by rw [scatter_eq]; karith

theorem push_discr (f : I → A) (a v) :
    discr (w.push f) a v = discr w (fun i => a (f i)) (fun i => v (f i)) := by
  simp only [discr,Word.push_dot]

theorem discr_congr {a b v u} (e : ∀ i, w i ≠ 0 → a i = b i)
    (g : ∀ i j, w i ≠ 0 → w j ≠ 0 → v i - v j = u i - u j) :
    discr w a v = discr w b u := by
  rw [discr_eq,discr_eq]
  congr 1
  refine w.dot_congr fun i h => w.dot_congr fun j k => ?_
  rw [Finsupp.mem_support_iff] at h k
  rw [e i h,e j k,g i j h k]

variable (a v : I → K)

/-- The two pressure tests. -/
def test : Bool → K
  | false => (w.dot a)^2
  | true => discr w a v

theorem push_test (f : I → A) (a v) (t) :
    test (w.push f) a v t = test w (fun i => a (f i)) (fun i => v (f i)) t := by
  cases t
  · exact congrArg (·^2) (w.push_dot ..)
  · exact push_discr ..

theorem test_congr {a b v u} (e : ∀ i, w i ≠ 0 → a i = b i)
    (g : ∀ i j, w i ≠ 0 → w j ≠ 0 → v i - v j = u i - u j) (t) :
    test w a v t = test w b u t := by
  cases t
  · exact congrArg (·^2) (w.dot_congr fun i h => e i (Finsupp.mem_support_iff.mp h))
  · exact discr_congr w e g

def testRow := fun i => (w i : K) * a i

def testForm : Bool → Lottery.Form I K
  | false => ![testRow w a,0,testRow w a]
  | true => ![testRow w a,testRow w (fun i => a i * v i),testRow w (fun i => a i * v i^2)]

variable [Fintype I]

theorem dot_sum : w.dot a = ∑ i, (w i : K)*a i := by
  rw [Word.dot,Finsupp.sum_fintype w (fun i k => k • a i) (fun _ => zero_smul ..)]
  simp only [zsmul_eq_mul]

theorem test_eval (t x) :
    Lottery.eval (testForm w a v t) x = test w (fun i => x i * a i) v t := by
  have e : testRow w a ⬝ᵥ x = w.dot (fun i => x i * a i) := by
    rw [dotProduct,dot_sum]
    unfold testRow
    exact Finset.sum_congr rfl fun i _ => by karith
  have g (u : I → K) : testRow w (fun i => a i * u i) ⬝ᵥ x = w.dot (fun i => x i * a i * u i) := by
    rw [dotProduct,dot_sum]
    unfold testRow
    exact Finset.sum_congr rfl fun i _ => by karith
  cases t
  · change (testRow w a ⬝ᵥ x) * (testRow w a ⬝ᵥ x) - (0 ⬝ᵥ x)^2 = _^2
    rw [e,zero_dotProduct]; karith
  · change (testRow w a ⬝ᵥ x) * (testRow w (fun i => a i * v i^2) ⬝ᵥ x) -
      (testRow w (fun i => a i * v i) ⬝ᵥ x)^2 = _
    rw [e,g (fun i => v i^2),g]; rfl

omit [Zoom] in
theorem short_finite (n : ℕ) : {w : Word I | w.len ≤ n}.Finite := by
  classical
  refine ((Set.Finite.pi fun _ : I => finite_Icc (-(n:ℤ)) n).subset ?_).of_finite_image
    (f := fun w : Word I => (w : I → ℤ)) (DFunLike.coe_injective.injOn)
  rintro _ ⟨w,h,rfl⟩ i -
  have k : (w i).natAbs ≤ w.len := by
    rw [Word.len_eq]
    by_cases p : i ∈ w.support
    · exact Finset.single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) p
    · rw [Finsupp.notMem_support_iff.mp p,Int.natAbs_zero]
      exact Nat.zero_le _
  change w.len ≤ n at h
  change w i ∈ Icc _ _
  constructor <;> omega

end

open ZoomCalc.LiftsOn renaming id → lid

namespace Lottery
variable {I A R P S : Type} [Fintype I] [Reps A R] [DiscreteZ A] [Reps P S] [Tabular P]

open scoped ZoomCalc.Tablet

/-- Simultaneous tests in a finite set of forms. -/
theorem many {b : ℝ} (pos : 0 ≤ b) (card : Price (-b) (tabCard P))
    {k : P → I → A} (l : Lifts k) {T : Type} [Finite T] (F : T → Form I K) :
    ∃ h : A → K, Lifts h ∧
      (∀ a, Price b (h a - 1)) ∧
      (∀ a d, h a ≠ h d → Low (2*b) (h a-h d)) ∧
      ∀ p t (m : A → Bool), Low 0 (eval (F t) (mask m ∘ k p)) →
        Low (4*b) (eval (F t) (h ∘ k p)) := by
  let := Fintype.ofFinite T
  let e := Fintype.equivFin T
  have c : Price (-b) (tabCard (P × Fin (Fintype.card T))) := by
    rw [tabCard_prod,tabCard_fintype (A := Fin _)]
    simpa only [add_zero] using card.mul (Price.natCast _)
  obtain ⟨h,a,d,r,g⟩ := pick pos c (lid.snd.standard (F ∘ e.symm)) (lid.fst.post l)
  refine ⟨h,a,d,r,fun p t m => ?_⟩
  rw [← e.symm_apply_apply t]
  exact g (p,e t) (m ∘ k p) (fun _ _ w => congrArg m w)

end Lottery

variable [Request] [Design] [Forecast]

abbrev limitWord (c : Chance) := c.m.v 241.49

def Stencil.probe {c} (s : Stencil c) (w : Word s.Sheet) (p) (h : s.Key → K) :=
  test w (fun i => h (s.scan p i) * s.mass i) s.slope

def Palette.Fired {c} (b : Palette c) :=
  ∀ p w, w.len ≤ limitWord c → ∀ m t, Low 0 (b.probe w p (Lottery.mask m) t) →
    Low (4*fee c) (b.probe w p b.paint t)

open scoped ZoomCalc.Tablet Grid in
theorem fired [Gen.Planar] (c : Chance) : ∃ b : Palette c, b.Fired := by
  obtain ⟨s⟩ := stencil_exists c
  let T := {w : Word s.Sheet // w.len ≤ limitWord c}
  let : Finite T := short_finite _
  obtain ⟨h,l,r,e,g⟩ := Lottery.many (by eprice [c.y.pos]) s.small s.lifts_scan
    (fun t : T × Bool => testForm t.1.val s.mass s.slope t.2)
  refine ⟨⟨s,h,l,r,e⟩,fun p w n m t => ?_⟩
  have a := g p (⟨w,n⟩,t) m
  rw [test_eval,test_eval] at a
  exact a

namespace Scene
variable (z : Scene) (w : Word z.Leaf)

def money (f : z.Txn → K) (l : z.Leaf) := f l.1 * K.real (z.b.weight l.2)
def cost (f) := test w (z.money f) z.V

theorem full : z.money z.size = z.askWeight := by
  funext l
  unfold money Site.askWeight Site.w
  rw [z.fit.weight]

def base τ := z.b.shade (z.d τ)

def Active := ∀ l, w l ≠ 0 → z.Hit l

theorem shape (r : z.Active w) {a f} (fits : z.Fits a f) (g h)
    (e : ∀ l, z.Hit l → g l.1 = h (z.lock l)) (t) :
    z.cost w g t = z.b.probe (w.push f) a h t := by
  rw [Stencil.probe,push_test]
  refine test_congr _ (fun i u => ?_)
    (fun i j u v => (fits.2 _ _ (r _ u) (r _ v)).symm) _
  rw [money,e i (r i u),(fits.1 i (r i u)).1,Stencil.mass,(fits.1 i (r i u)).2]

namespace Near
variable {z w} (h : z.Near) (r : z.Active w)
include h

theorem masks (m : z.Txn → Bool) :
    ∃ k : z.b.Key → Bool, ∀ l, z.Hit l →
      Lottery.mask (R := K) m l.1 = Lottery.mask k (z.lock l) := by
  classical
  refine ⟨fun x => decide (∃ l, z.Hit l ∧ z.lock l = x ∧ m l.1),fun i v => ?_⟩
  simp only [Lottery.mask,decide_eq_true_eq]
  exact if_congr ⟨fun p => ⟨i,v,rfl,p⟩,fun ⟨_,b,e,p⟩ => h.locked b v e ▸ p⟩ rfl rfl

include r

theorem draw (b : z.b.Fired) (n : w.len ≤ limitWord z.c) {m t}
    (lo : Low 0 (z.cost w (Lottery.mask m) t)) :
    Low (4*fee z.c) (z.cost w z.base t) := by
  obtain ⟨a,f,e⟩ := h.place
  obtain ⟨k,v⟩ := h.masks m
  rw [z.shape w r e _ _ v] at lo
  rw [z.shape w r e _ z.b.paint (fun _ _ => rfl)]
  exact b _ _ ((w.len_push_le f).trans n) k _ lo

end Near

theorem exact_size (τ) : ExactPrice 0 (z.size τ) := by
  rw [z.fit.size]
  exact z.b.ok.size _

theorem difference (τ) : Price (0.002*z.c.ω) (z.size τ - z.base τ) := by
  rw [z.fit.size]
  exact z.b.close _

theorem loss (l) : Price (0.002*z.c.ω) (z.money z.size l - z.money z.base l) := by
  rw [money,money,← sub_mul]
  zprice [z.difference l.1]

theorem exact_money (l) : ExactPrice 0 (z.money z.size l) := by
  rw [money]
  simpa only [add_zero] using (z.exact_size l.1).mul
    (ExactPrice.real (z.b.physical.nonzero l.2))

theorem loss_pair (l j) : Price (0.002*z.c.ω)
    (z.money z.size l * z.money z.size j - z.money z.base l * z.money z.base j) := by
  refine Price.sub_trans (b := z.money z.size l * z.money z.base j) ?_ ?_
  · rw [← mul_sub]
    zprice [z.exact_money l,z.loss j]
  · rw [← sub_mul]
    have a : Price 0 (z.money z.base j) := by
      rw [money]
      zprice [show ExactPrice 0 (z.base j.1) from z.b.shade_exact _]
    zprice [a,z.loss l]

namespace Near
variable {z w} (h : z.Near) (r : z.Active w)
include h r

theorem primary (t) : Price (0.002*z.c.ω) (z.cost w z.size t - z.cost w z.base t) := by
  cases t
  · rw [cost,cost,test,test,pow_two,pow_two,fold_pair,fold_pair,← Word.dot_sub]
    refine dot_price _ (fun i _ => ?_)
    rw [Pi.sub_apply,← Word.dot_sub]
    exact dot_price _ (fun _ _ => z.loss_pair ..)
  · rw [cost,cost,test,test,discr_eq,discr_eq,← sub_div]
    suffices a : Price (0.002*z.c.ω)
        (scatter w (z.money z.size) z.V - scatter w (z.money z.base) z.V) by zprice [a]
    rw [scatter,scatter,← Word.dot_sub]
    refine dot_price _ (fun i p => ?_)
    rw [Pi.sub_apply,← Word.dot_sub]
    refine dot_price _ (fun j q => ?_)
    rw [Pi.sub_apply,← sub_mul]
    zprice [z.loss_pair i j,h.velocity_price (r _ p),h.velocity_price (r _ q)]

theorem pays (b : z.b.Fired) (n : w.len ≤ limitWord z.c) {m t}
    (lo : Low 0 (z.cost w (Lottery.mask m) t)) :
    Low (4*fee z.c) (z.cost w z.size t) := by
  have e := (h.primary r t).high (show 4*fee z.c < _ by eprice [z.c.y.pos])
  zprice [e,h.draw r b n lo]

end Near
end Scene

end

/-!
# Witnesses to clearance

In a near scene we use one or two individual transactions as
quadratic witnesses for clearance. In a far encounter, clearance
is checked directly (including the secondary size correction).

-/

section

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

open Register
namespace Scene
variable (z : Scene) (w : Word z.Leaf)

private theorem reduce (s : Finset z.Leaf) (f : z.Leaf → K)
    (e : ∀ i, w i ≠ 0 → i ∉ s → f i = 0) :
    w.dot f = ∑ i ∈ s, (w i : K)*f i := by
  rw [Word.dot_def]
  simp only [zsmul_eq_mul]
  refine Finset.sum_bij_ne_zero (fun l _ _ => l)
    (fun i a n => of_not_not fun k => n (mul_eq_zero_of_right _
      (e i (Finsupp.mem_support_iff.mp a) k)))
    (fun _ _ _ _ _ _ p => p) (fun i _ n => ⟨i,Finsupp.mem_support_iff.mpr ?_,n,rfl⟩)
    (fun _ _ _ => rfl)
  intro h; rw [h,Int.cast_zero,zero_mul] at n; exact n rfl

theorem row_sum (τ) (f : z.Leaf → K) (e : ∀ l, l.1 ≠ τ → f l = 0) :
    w.dot f = ∑ i : Index, (w (τ,i) : K) * f (τ,i) := by
  classical
  let k (i : Index) : z.Leaf := (τ,i)
  rw [← Finset.sum_image (f := fun l => (w l : K) * f l)
    (s := Finset.univ) (g := k) (fun _ _ _ _ p => (Prod.mk.inj p).2)]
  exact z.reduce w _ f (fun l _ n => e l (fun h => n (Finset.mem_image.mpr
    ⟨l.2,Finset.mem_univ _,Prod.ext h.symm rfl⟩)))

open Classical in
def one (τ σ : z.Txn) : Bool := decide (σ=τ)

abbrev unit τ := z.money (Lottery.mask (z.one τ))

def head (l) := w l * z.b.weight l.2

theorem unit_here (τ i) : z.unit τ (τ,i) = K.real (z.b.weight i) := by
  simp [unit,money,Lottery.mask,one]

theorem unit_off {τ l} (n : l.1 ≠ τ) : z.unit τ l = 0 := by
  simp [unit,money,Lottery.mask,one,n]

theorem unit_energy (τ) : w.dot (z.unit τ) = K.real (∑ i : Index, z.head w (τ,i)) := by
  rw [z.row_sum w τ _ (fun _ n => z.unit_off n)]
  simp only [z.unit_here,head,map_sum,map_mul,map_intCast]

def bias τ := z.b.shift (z.d τ) + z.p.angle τ/z.c.dSlope

theorem slope (τ i) : z.V (τ,i) - z.bias τ = K.real (z.b.vel i) := by
  rw [bias,V,Site.Print.velocity,z.fit.u _ _]
  change _ + _ + _ - _ = _
  abel

theorem unit_discr (τ) :
    discr w (z.unit τ) z.V = K.real (Gen.disc z.b.vel (fun i => z.head w (τ,i))) := by
  have e := discr_congr (a := z.unit τ) (v := z.V) (u := fun l => z.V l - z.bias τ)
    w (fun _ _ => rfl) (fun _ _ _ _ => by rw [sub_sub_sub_cancel_right])
  rw [e,discr,z.unit_energy,
    z.row_sum w τ _ (fun l n => mul_eq_zero_of_left (z.unit_off n) _),
    z.row_sum w τ _ (fun l n => mul_eq_zero_of_left (z.unit_off n) _)]
  simp only [Gen.disc,z.unit_here,z.slope,head,map_sum,map_mul,map_sub,map_pow,map_intCast,mul_assoc]

variable {z} {ℓ : z.register.Label}

theorem unit_energy_low (h : ℓ.Clear) {τ i} (n : ℓ.D (τ,i) ≠ 0) :
    Low 0 (ℓ.D.dot (z.unit τ)) := by
  rw [z.unit_energy]
  refine (ExactPrice.real (fun e => n ?_)).low
  have a := z.b.physical.longitudinal (fun k => ℓ.D (τ,k)) trivial e i (ℓ.select τ) (by simp)
  exact a.trans (h.zero _)

theorem straggler (h : ℓ.Clear) {τ i a}
    (e : ∀ j, j ≠ i → ℓ.D (τ,j) = a) : a = 0 := by
  have d := h.zero τ
  rw [Label.select] at d
  split at d
  next p =>
    by_cases m : z.register.one = i
    · subst i
      exact (e _ z.register.one_ne_two.symm).symm.trans (p.symm.trans d)
    exact (e _ m).symm.trans d
  next p =>
    by_cases m : z.register.mark = i
    · subst i
      exact (p ((e _ z.register.mark_ne_one.symm).trans (e _ z.register.mark_ne_two.symm).symm)).elim
    exact (e _ m).symm.trans d

theorem unit_discr_low (h : ℓ.Clear) {τ i j}
    (v : ℓ.D (τ,i) ≠ 0) (u : ℓ.D (τ,j) ≠ 0) (n : i ≠ j) :
    Low 0 (discr ℓ.D (z.unit τ) z.V) := by
  rw [z.unit_discr]
  refine (ExactPrice.real (fun e => ?_)).low
  obtain ⟨k,a,p⟩ := z.b.physical.transverse (fun l => ℓ.D (τ,l)) trivial e
  obtain rfl := straggler h p
  exact n ((of_not_not fun m => v (p i m)).trans
    (of_not_not fun m => u (p j m)).symm)

/-! ## Two-term calculations -/

variable {w}
variable {l j : z.Leaf} {f : z.Txn → K}

def amount (z : Scene) (w : Word z.Leaf) (f : z.Txn → K) (l) :=
  (w l : K) * z.money f l

theorem scale : z.amount w f l = K.real (z.head w l) * f l.1 := by
  simp only [amount, money, head, map_mul,map_intCast]
  karith

theorem alive (n : w l ≠ 0) : ExactPrice 0 (K.real (z.head w l)) :=
  ExactPrice.real (mul_ne_zero (Int.cast_ne_zero.mpr n) (z.b.physical.nonzero _))

theorem pair_calc (n : l ≠ j)
    (a : ∀ i, w i ≠ 0 → i ≠ l → i ≠ j → z.money f i = 0) :
    w.dot (z.money f) = z.amount w f l + z.amount w f j ∧
    discr w (z.money f) z.V = z.amount w f l * z.amount w f j * (z.V l - z.V j)^2 := by
  classical
  have off (i) (e : w i ≠ 0) (h : i ∉ ({l,j}:Finset _)) : z.money f i = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact a i e h.1 h.2
  have d := (reduce _ _ _ _ off).trans (Finset.sum_pair n)
  refine ⟨d,?_⟩
  rw [discr,d,
    z.reduce w _ _ (fun i e h => mul_eq_zero_of_left (off i e h) _), Finset.sum_pair n,
    z.reduce w _ _ (fun i e h => mul_eq_zero_of_left (off i e h) _), Finset.sum_pair n]
  unfold amount
  karith

theorem pair_low (r : z.Active w) (n : l ≠ j) (p : w l ≠ 0) (q : w j ≠ 0)
    (b : Low 0 (f l.1)) (c : Low 0 (f j.1))
    (a : ∀ i, w i ≠ 0 → i ≠ l → i ≠ j → z.money f i = 0) :
    Low 0 (discr w (z.money f) z.V) := by
  rw [(pair_calc n a).2, scale, scale]
  zprice [b,c,alive p,alive q,z.velocity_gap (r _ p) (r _ q) n]

abbrev Mono (z : Scene) (w : Word z.Leaf) :=
  ∃ l n, w = Finsupp.single l n

theorem live (o : w ≠ 0) : ∃ l, w l ≠ 0 := by
  by_contra! h
  exact o (Finsupp.ext h)

theorem two (o : w ≠ 0) (a : ¬z.Mono w) : ∃ l j, l ≠ j ∧ w l ≠ 0 ∧ w j ≠ 0 := by
  classical
  obtain ⟨l,p⟩ := live o
  refine ⟨l,?_⟩
  by_contra! h
  refine a ⟨l,w l,Finsupp.ext fun i => ?_⟩
  by_cases n : l = i
  · subst i; rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm n),h _ n p]

theorem witness_energy (o : ℓ.D ≠ 0) (h : ℓ.Clear) :
    ∃ m, Low 0 (z.cost ℓ.D (Lottery.mask m) false) := by
  obtain ⟨⟨τ,_⟩,p⟩ := live o
  exact ⟨z.one τ, by simpa [cost,test,unit] using (unit_energy_low h p).pow 2⟩

theorem witness_discr (o : ℓ.D ≠ 0) (h : ℓ.Clear) (r : z.Active ℓ.D) (s : ¬z.Mono ℓ.D) :
    ∃ m, Low 0 (z.cost ℓ.D (Lottery.mask m) true) := by
  classical
  by_cases e : ∃ τ i j, ℓ.D (τ,i) ≠ 0 ∧ ℓ.D (τ,j) ≠ 0 ∧ i ≠ j
  · obtain ⟨τ,_,_,p,q,n⟩ := e
    exact ⟨z.one τ,unit_discr_low h p q n⟩
  push Not at e
  have inj {a b : z.Leaf} (p : ℓ.D a ≠ 0) (q : ℓ.D b ≠ 0) (eq : a.1 = b.1) : a = b :=
    Prod.ext eq (e _ _ _ p (by rw [eq]; exact q))
  obtain ⟨i,j,n,p,q⟩ := two o s
  let m τ := decide (τ = i.1 ∨ τ = j.1)
  refine ⟨m,pair_low r n p q ?_ ?_ ?_⟩
  · simpa [m,Lottery.mask] using (ExactPrice.one (A := K)).low
  · simpa [m,Lottery.mask] using (ExactPrice.one (A := K)).low
  · intro k t a b
    have ni : k.1 ≠ i.1 := fun d => a (inj t p d)
    have nj : k.1 ≠ j.1 := fun d => b (inj t q d)
    simp [money,m,Lottery.mask,ni,nj]

/-! ## Near scene clearance -/

theorem Near.fair (h : z.Near) (b : z.b.Fired) : z.p.Fair := by
  refine ⟨h.finite,fun ℓ o c len r => ⟨?_,?_⟩⟩
  · obtain ⟨_,lo⟩ := witness_energy o c
    have e := h.pays r b len lo
    rw [cost,test,z.full] at e
    have g : Low ((4*fee z.c)/2) (ℓ.D.dot z.askWeight) := by zprice [e]
    exact g.mono (by eprice [z.c.y.pos])
  · by_cases s : z.Mono ℓ.D
    · left; exact s
    right
    obtain ⟨_,lo⟩ := witness_discr o c r s
    have e := h.pays r b len lo
    rw [cost,test,z.full] at e
    rw [scatter_eq]
    exact ((show Low 0 (2:K) by zprice []).mul e).mono (by eprice [z.c.y.pos])

/-! ## Far scene clearance -/

theorem single_energy (o : w ≠ 0) (s : z.Mono w) :
    Low 0 (w.dot (z.money z.size)) := by
  obtain ⟨l,n,rfl⟩ := s
  have e : ExactPrice 0 (n : K) := by
    rw [← map_intCast K.real]
    exact .real (Int.cast_ne_zero.mpr (fun h => o (by rw [h,Finsupp.single_zero])))
  rw [Word.single_dot,zsmul_eq_mul]
  zprice [e,z.exact_money l]

theorem nearly (z : Scene) (w) (l) :
    High 0 (z.amount w z.size l - K.real (z.head w l)) := by
  rw [scale,z.fit.size]
  have h := (Price.real (z.head w l)).mul_high (z.b.soft (z.d l.1))
  rwa [mul_sub,mul_one,add_zero] at h

namespace Far
variable (h : z.Far) (r : z.Active w) (n : l ≠ j) (p : w l ≠ 0) (q : w j ≠ 0)
include h r n p q

theorem off (i) (e : w i ≠ 0) (a : i ≠ l) (b : i ≠ j) :
    z.money z.size i = 0 := by
  have u := h.sign (r _ p) (r _ q) n
  have v := h.sign (r _ e) (r _ p) a
  have w := h.sign (r _ e) (r _ q) b
  rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w <;> karith [u,v,w]

theorem energy : Low (Layout.fine z.c) (w.dot (z.money z.size)) := by
  rw [(pair_calc n (h.off r n p q)).1]
  by_cases e : z.head w l + z.head w j = 0
  · have a : z.head w j = -(z.head w l) := by karith [e]
    rw [scale,scale,a,map_neg,neg_mul,← sub_eq_add_neg,← mul_sub]
    simpa only [zero_add] using
      (alive p).low.mul (h.size_gap (r _ p) (r _ q) n)
  · have a := (z.nearly w l).add (z.nearly w j)
    rw [sub_add_sub_comm,← map_add] at a
    refine Low.mono ?_ (show 0 ≤ _ by eprice [z.c.y.pos])
    zprice [a,ExactPrice.real e]

omit r n p q

theorem fair : z.p.Fair := by
  refine ⟨h.finite,fun ℓ o _ _ a => ?_⟩
  rw [← z.full]
  by_cases s : z.Mono ℓ.D
  · exact ⟨(single_energy o s).mono (by eprice [z.c.y.pos]),Or.inl s⟩
  obtain ⟨_,_,n,p,q⟩ := two o s
  refine ⟨(h.energy a n p q).mono (by eprice [z.c.y.pos]),Or.inr ?_⟩
  rw [scatter_eq]
  exact ((show Low 0 (2:K) by zprice []).mul
    (pair_low a n p q (z.exact_size _).low (z.exact_size _).low (h.off a n p q))).mono
      (by eprice [z.c.y.pos])

end Far

theorem fair (f : z.b.Fired) : z.p.Fair :=
  z.dichotomy.elim Far.fair (fun n => n.fair f)

end Scene

theorem deploy [Gen.Planar] : ∃ A, Deploys A := by
  choose b f using fired
  refine ⟨fun c => (b c).program, fun c => (b c).ok,?_⟩
  intro s d h p k
  exact Scene.fair (z := ⟨s,b s.c,d,h,p,k⟩) (f s.c)

end

section

open ZoomCalc

theorem track [Request] [Design] [Forecast] [Zoom]
    [CircuitTheory] [Gen.Planar] [Geo.MeridianTheory] [Geo.Short] [T.Glide.PocketTheory]
    [ArcTheory] [ElemTheory] [IntegrationTheory]
    [GenericTheory] [TransferTheory] [FilterTheory] :
    Track := by
  obtain ⟨_,d⟩ := deploy
  exact ⟨d.build⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Layout.track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout
