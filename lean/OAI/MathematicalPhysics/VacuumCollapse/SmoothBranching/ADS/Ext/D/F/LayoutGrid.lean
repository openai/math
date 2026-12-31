module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutHub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawSidon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Installing an emission grid

Sidon keys for register labeling, the mesh and the emission grid,
and setting up the velocity and clearance design task.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
# Sidon encoding of label alphabets

Transport the multiset Sidon system to a free abelian alphabet.
-/

section
namespace Layout

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom]

namespace Tags
open scoped ZoomCalc.Tablet
open ZoomCalc.LiftsOn renaming id → lid

/-- A linear form with a signed multiset representation. -/
def Cost {A : Type} (g : (A → Zed) → Zed) (n : ℕ) :=
  ∃ p q : Multiset A, p.card + q.card = n ∧
    ∀ f, g f = (p.map f).sum - (q.map f).sum

variable {A : Type} {m n : ℕ} {g h : (A → Zed) → Zed}

theorem Cost.zero : Cost (fun _ : A → Zed => 0) 0 :=
  ⟨0,0,by simp,by simp⟩

theorem Cost.add (a : Cost g m) (b : Cost h n) : Cost (fun f => g f + h f) (m+n) := by
  obtain ⟨p,q,rfl,a⟩ := a
  obtain ⟨x,y,rfl,b⟩ := b
  refine ⟨p+x,q+y,by rw [Multiset.card_add,Multiset.card_add]; omega,fun f => ?_⟩
  dsimp only
  rw [a,b,Multiset.map_add,Multiset.map_add,Multiset.sum_add,Multiset.sum_add]
  abel

theorem Cost.single (z : ℤ) (a : A) : Cost (fun f => z • f a) z.natAbs := by
  cases z with
  | ofNat n =>
    exact ⟨.replicate n a,0,by simp,by simp⟩
  | negSucc n =>
    exact ⟨0,.replicate (n+1) a,by simp,fun _ => by simp; ring⟩

theorem Cost.word {B} (w : Word B) (t : B → A) : Cost (fun f => w.dot (f ∘ t)) w.len := by
  classical
  rw [Word.len_eq]
  change Cost (fun f => ∑ i ∈ w.support, w i • f (t i)) (∑ i ∈ w.support,(w i).natAbs)
  induction w.support using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Cost.zero
  | insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact (Cost.single _ _).add ih

theorem Cost.price {f P} (a : Cost g m) (b : ∀ i, Price 0 ((f i : Zed).val/P)) :
    Price 0 ((g f).val/P) := by
  have e (s : Multiset A) : Price 0 ((s.map f).sum.val/P) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero,Multiset.sum_zero,Zed.val_zero,zero_div]
      exact .zero
    | cons i s ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Zed.val_add,add_div]
      exact (b i).add ih
  obtain ⟨p,q,-,x⟩ := a
  rw [x,Zed.val_sub,sub_div]
  exact (e p).sub (e q)

abbrev Token (r : Register) := r.Leaf ⊕ r.Carrier ⊕ r.Glider

variable {r : Register}

def score (f : Token r → Zed) : Score r Zed :=
  ⟨f ∘ .inl,f ∘ (.inr <| .inl ·),f ∘ (.inr <| .inr ·)⟩

theorem lift_score {f : Token r → Zed} (l : Lifts f) : Lifts (score f).read :=
  Score.Portable.read ⟨lid.inl.post l,lid.inl.inr.post l,lid.inr.inr.post l⟩

theorem cost (ℓ : r.Label) : Cost (fun f => (score f).read ℓ) ℓ.size := by
  have p := ((Cost.word (A := Token r) ℓ.D .inl).add (Cost.word ℓ.E (.inr <| .inl ·))).add
    (Cost.word ℓ.G (.inr <| .inr ·))
  exact p

theorem trivial_word (w : Word A) (h : ∀ f : A → Zed, w.dot f = 0) : w = 0 := by
  classical
  ext i
  have e := h (fun j => if j = i then 1 else 0)
  rwa [Word.dot_single,zsmul_eq_mul,mul_one,Int.cast_eq_zero] at e

theorem trivial_label (ℓ : r.Label) (h : ∀ f, (score f).read ℓ = 0) : ℓ = 0 := by
  have e (d s t) : ℓ.D.dot d + ℓ.E.dot s + ℓ.G.dot t = (0 : Zed) :=
    h (Sum.elim d (Sum.elim s t))
  refine Register.Label.ext (trivial_word _ fun d => ?_) (trivial_word _ fun s => ?_)
    (trivial_word _ fun t => ?_)
  · simpa only [Word.dot_zero,add_zero] using e d 0 0
  · simpa only [Word.dot_zero,zero_add,add_zero] using e 0 s 0
  · simpa only [Word.dot_zero,zero_add] using e 0 0 t

theorem key_exists (r : Register) (n : ℕ) : ∃ k : StampKey r, k.Good n := by
  obtain ⟨f,l,b,sep⟩ := exists_sidon (Token r) (n+n)
  let P := (tabCard (Token r)+1)^(n+n+(n+n))+1
  have pp : 1 ≤ P := le_add_of_nonneg_left (pow_nonneg (add_nonneg tabCard_nonneg zero_le_one) _)
  have pos := zero_lt_one.trans_le pp
  refine ⟨⟨fun ℓ => ((score f).read ℓ).val,P⟩, Zed.lifts_val_iff.mpr (lift_score l),
    fun x y => congrArg Zed.val ((score f).read_add x y), fun _ => Zed.int _, pp,
    fun ℓ => (cost ℓ).price (fun i => Price.one.of_le
      (div_nonneg (zero_le_one.trans (b i).1) pos.le) ((div_le_one pos).mpr (b i).2)),?_⟩
  intro x y a s e
  have eq : (score f).read (x + -y) = 0 := by
    rw [Score.read_add,Score.read_neg, Zed.val_injective e,add_neg_cancel]
  have z : (x + -y).size ≤ n+n :=
    (x.size_add_le _).trans (Nat.add_le_add a (by rwa [Register.Label.size_neg]))
  obtain ⟨i,j,c,m⟩ := cost (x + -y)
  have r := sep i j (by omega) (by omega)
    (sub_eq_zero.mp ((m f).symm.trans eq))
  rw [← sub_eq_zero,sub_eq_add_neg]
  exact trivial_label _ fun g => (m g).trans (by rw [r,sub_self])

def key (r : Register) (n : ℕ) := (key_exists r n).choose

theorem key_good (r : Register) (n : ℕ) : (key r n).Good n :=
  (key_exists r n).choose_spec

end Tags
end Layout
end

/-!
# The emission mesh and its bell profile

Mesh step is an integer subdivision of the angular unit for the
parabolic clearance test; this enables us to have identical slope
gaps when testing different scenes.
-/

section
namespace Layout

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

section
omit [Request] [Design] [Forecast]

/-- Integer, of the indicated order, rounding up. -/
def height (p : ℝ) := Classical.epsilon fun n : K =>
  IntK n ∧ (mon p)⁻¹ ≤ n ∧ n ≤ (mon p)⁻¹ + 1

theorem height_spec (p : ℝ) :
    IntK (height p) ∧ (mon p)⁻¹ ≤ height p ∧ height p ≤ (mon p)⁻¹ + 1 := by
  obtain ⟨i,h,a,b⟩ := IntK.exists_floor ((mon p)⁻¹)
  exact Classical.epsilon_spec
    (p := fun n => IntK n ∧ (mon p)⁻¹ ≤ n ∧ n ≤ (mon p)⁻¹ + 1)
    ⟨_,h.add .one,b.le,add_le_add_left a _⟩

theorem height_int (p) : IntK (height p) := (height_spec p).1

theorem height_pos (p) : 0 < height p :=
  (inv_pos.mpr (mon_pos _)).trans_le (height_spec p).2.1

theorem height_one (p) : 1 ≤ height p := by
  simpa using IntK.zero.add_one_le (height_int p) (height_pos p)

theorem height_exact {p} (h : 0 ≤ p) : ExactPrice (-p) (height p) := by
  obtain ⟨-,a,b⟩ := height_spec p
  have m := (ExactPrice.mon p).inv
  exact ⟨(m.price.add (Price.one.mono (by karith [h]))).of_le (height_pos p).le b,
    m.low.of_abs_le (by rw [abs_of_pos (inv_pos.mpr (mon_pos _)),abs_of_pos (height_pos _)]; exact a)⟩

theorem height_le {p} (h : 0 < p) : height p * mon p ≤ 2 := by
  calc
    _ ≤ ((mon p)⁻¹+1)*mon p :=
        mul_le_mul_of_nonneg_right (height_spec p).2.2 (mon_pos _).le
    _ ≤ _ := by
        rw [add_mul,inv_mul_cancel₀ (mon_pos _).ne',one_mul]
        have b := ((Price.mon _).high h).abs_lt (show Low 0 1 by zprice [])
        rw [abs_one,abs_of_pos (mon_pos _)] at b
        karith [b]

/-- A partition rule. -/
theorem bump_add {s x} (p : 0 < s) (e : x ∈ Icc 0 s) :
    bump (s/3) x + bump (s/3) (x-s) = 1 := by
  have a : 1 ≤ 2 + x*(s/3)⁻¹ := by field_simp; karith [p,e.1]
  have b : 1 ≤ 2 - (x-s)*(s/3)⁻¹ := by field_simp; karith [p,e.2]
  rw [bump,bump,K.smoothTransition.one_of_one_le a,K.smoothTransition.one_of_one_le b,
    show 2 + (x-s)*(s/3)⁻¹ = 1 - (2 - x*(s/3)⁻¹) by field_simp;karith,
    K.smoothTransition.one_sub,one_mul,mul_one,add_sub_cancel]

variable [IntegrationTheory] {f : K → K}

private theorem splice (l : Lifts f) (a b c) :
    integralZ (boxZ a c) f = integralZ (boxZ a b) f + integralZ (boxZ b c) f :=
  (boxZ_add_k (l.mono (subset_univ _))).symm

theorem loop_integral (l : Lifts f) {t} (h : ∀ x, f (x+t) = f x) (a) :
    integralZ (boxZ 0 t) f = integralZ (boxZ a (a+t)) f := by
  have e := boxZ_translate (a := 0) (b := a) (t := t) (l.mono (subset_univ _))
  simp only [h,zero_add] at e
  rw [splice l 0 a t,splice l a t (a+t),e,add_comm]

theorem bell_integral (l : Lifts f) {t} (h : ∀ x, f (x+t) = f x) {s} (pos : 0 < s)
    (q : 2*s ≤ t) (a)
    (add : ∀ x ∈ Icc a (a+s), f x + f (x-s) = 1)
    (zero : ∀ x ∈ Icc (a+s) (a-s+t), f x = 0) :
    integralZ (boxZ 0 t) f = s := by
  have z : integralZ (boxZ (a+s) (a-s+t)) f = 0 := by
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    rw [boxZ_set_k,uIcc_of_le (by karith [q])]
    exact zero
  have e := boxZ_translate (a := a) (b := a+s) (t := -s) (l.mono (subset_univ _))
  simp only [← sub_eq_add_neg,add_sub_cancel_right] at e
  rw [loop_integral l h (a-s),splice l _ (a+s),z,add_zero,splice l _ a,← e,
    add_comm,← integralZ_add]
  refine (integralZ_congr' (g := fun _ => 1) ?_).trans ?_
  · rw [boxZ_set_k,uIcc_of_le (by karith [pos])]
    exact add
  · rw [integralZ_const,boxZ_mass_k,smul_eq_mul,mul_one,add_sub_cancel_left]

end

variable (c : Chance)

abbrev N := height (raster c)
def step := c.dSlope / N c
abbrev radius := step c / 3
def bell := dot c (radius c)

theorem step_pos : 0 < step c := div_pos (mon_pos _) (height_pos _)

theorem step_le : step c ≤ mon c.bellWidth := by
  rw [step,div_le_iff₀ (height_pos _)]
  have eq : c.dSlope = mon c.bellWidth * (mon (raster c))⁻¹ := by
    rw [← mon_neg, ← mon_add,show c.bellWidth + -(raster c) = c.dWidth by eprice [c.y.pos]]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (height_spec _).2.1 (mon_pos _).le

theorem raster_pos : 0 < raster c := by eprice [c.y.pos]

theorem N_exact : ExactPrice (-(raster c)) (N c) := height_exact (raster_pos c).le

theorem step_exact : ExactPrice c.bellWidth (step c) := by
  rw [step,show c.bellWidth = c.dWidth - -(raster c) by eprice [c.y.pos]]
  exact (ExactPrice.mon _).div (N_exact c)

theorem step_small {x} (h : |x| ≤ step c) : Price c.bellWidth x :=
  (step_exact c).price.of_abs_le (h.trans (le_abs_self _))

theorem radius_pos : 0 < radius c := div_pos (step_pos _) (by norm_num)

theorem radius_exact : ExactPrice c.bellWidth (radius c) := by
  unfold radius; zprice [step_exact c]

theorem lifts_bell : Lifts (Function.uncurry (bell c)) := lifts_dot ..

theorem bell_price (x y) : Price 0 (bell c x y) := dot_price_zero ..

theorem bell_sub (x y a) : bell c x (y-a) = bell c (x+a) y := by
  rw [bell,dot,sub_right_comm,sub_sub]; rfl

end Layout
end
section
namespace Chance.Valid

open ZoomCalc Set Layout
variable [Zoom] [Request] [Design] [Forecast]
variable {c : Chance} (v : c.Valid) {x y z : K}
include v

theorem ann_bell : c.annFee < c.bellWidth :=
  v.annFee_hi.trans_lt (by eprice [c.y.pos])

theorem loop_turn : c.DeckY (loop c) := by simpa using v.deck_mul .one

theorem bell_hol [ElemTheory] (x y) : Hol (bell c x) (disc c.yCore y) :=
  v.dot_regular (radius_pos _) (radius_exact _) v.ann_bell (by eprice [c.y.pos,v.annFee_lo]) _ _

theorem bell_deck (d : c.DeckY z) (x y) : bell c x (y+z) = bell c x y :=
  v.dot_deck _ _ _ d

theorem limit (h : bell c x y ≠ 0) : ∃ z, c.DeckY z ∧ |y-x-z| < step c :=
  let ⟨_,d,e⟩ := v.dot_limit (radius_pos _) h
  ⟨_,d,e.trans (by unfold radius; karith [step_pos c])⟩

theorem bell_seat (h : bell c x y ≠ 0) : By c c.bellWidth y x :=
  let ⟨_,d,e⟩ := v.limit h
  ⟨_,d,step_small _ e.le⟩

theorem bell_reach (h : bell c x y ≠ 0) : ∃ z, c.DeckY z ∧ |y-x-z| ≤ 10*mon c.bellWidth :=
  let ⟨_,d,e⟩ := v.limit h
  ⟨_,d,by karith [e,step_le c,mon_pos c.bellWidth]⟩

theorem bell_near (p : |y-x| ≤ step c) : bell c x y = bump (radius c) (y-x) := by
  rw [bell,dot,v.gap_short ((step_small c p).high v.ann_bell),bump_abs]

theorem bell_add (e : y ∈ Icc x (x+step c)) :
    bell c x y + bell c (x+step c) y = 1 := by
  rw [v.bell_near,v.bell_near, ← sub_sub]
  · exact bump_add (step_pos _) ⟨by karith [e.1],by karith [e.2]⟩
  all_goals rw [abs_le]; constructor <;> karith [e.1,e.2]

theorem bell_zero (e : y ∈ Icc (x+step c) (x-step c+loop c)) : bell c x y = 0 := by
  by_contra h
  obtain ⟨z,d,r⟩ := v.limit h
  rw [abs_lt] at r
  have k : 0 < z := by karith [r,e.1]
  exact k.ne' (v.deck_small d (by rw [abs_of_pos k]; karith [r,e.2]))

theorem bell_weight [IntegrationTheory] (x) :
    ExactPrice c.bellWidth (integralZ (boxZ 0 (loop c)) (bell c x)) := by
  have l : Lifts (bell c x) := ((LiftsOn.const x).pair .id).post (lifts_bell _)
  have a := ((step_exact c).price.add (step_exact c).price).high v.ann_bell
  have q := a.abs_lt v.loop_exact.low
  rw [abs_of_pos v.loop_pos,abs_lt,← two_mul] at q
  rw [bell_integral l (v.bell_deck v.loop_turn _) (step_pos c) q.2.le x
    (fun _ e => by rw [bell_sub]; exact v.bell_add e)
    (fun _ e => v.bell_zero e)]
  exact step_exact _

end Chance.Valid
end

/-!
# Emission grid

Choose mesh seats for transactions. Detuners have private positions
near the reserve. Other seats use a common angular mesh, filtered
by a flag criterion. No circular wrap is necessary because of
the reserve.
-/

namespace Layout

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

open scoped ZoomCalc.Tablet
open ZoomCalc.LiftsOn renaming id → lid

/-- A grid over the hub. -/
structure Grid extends Hub, Press where
  pos : Cell → K
  stand : toHub.Detuner → K

namespace Grid
variable (g : Grid)

def seat : g.Txn → K
  | .inl a => g.stand a
  | .inr (a,_) => g.hole + g.pos a * step g.c

def chime τ := bell g.c (g.seat τ)

structure Good : Prop extends g.toHub.Ok where
  sound : g.choir.Sound g.c
  mark (a) : IntK (g.pos a)
  range (a) : g.pos a * step g.c ∈ Icc 0 (loop g.c)
  seat_flag (a b) : (g.front (g.carrierAt a)).flag (g.seat (.inr (a,b))) ≠ 0
  injective : Function.Injective (fun a => (g.aim a,g.pos a))
  entry {i x} : IntK x → x * step g.c ∈ Icc 0 (loop g.c) →
    (g.front (g.carrier i)).flag (g.hole + x * step g.c) = 1 →
    ∀ n, ∃ a, g.aim a = (i,n) ∧ g.pos a = x
  cluster (a) : Price (0.12*g.c.ω) (g.stand a-g.hole)
  sep {a b} : a ≠ b → Low (0.13*g.c.ω) (g.stand a-g.stand b)
  aim : Lifts g.aim
  pos : Lifts g.pos
  stand : Lifts g.stand

end Grid

section
omit [Request] [Design] [Forecast]

/-- Liftable nearest integer; ties may break either way. -/
theorem rounded {A R : Type} [Reps A R] [DiscreteZ A] {f : A → K} (l : Lifts f) :
    ∃ z : A → Zed, Lifts z ∧ ∀ a, |f a - (z a).val| ≤ 1/2 := by
  obtain ⟨_,e,b⟩ := round_family l
  exact ⟨fun a => ⟨_,(b a).1⟩,Zed.lifts_val_iff.mp e,fun a => (b a).2⟩

theorem threshold {A : Tablet} {f : A → K} (l : Lifts f) :
    ∃ t : A → Prop, Lifts t ∧ (∀ a, t a → f a ≠ 0) ∧ (∀ a, f a = 1 → t a) := by
  obtain ⟨z,h,b⟩ := rounded l
  refine ⟨fun a => 0 < z a,Zed.lifts_lt (.const 0) h,fun a e k => ?_,fun a k => ?_⟩
  · have p := abs_le.mp (b a)
    have one := IntK.zero.add_one_le (z a).int e
    karith [p,k,one]
  · have p := abs_le.mp (b a)
    change 0 < (z a).val
    karith [p,k]

/-- An appointment list on a bounded range of integer times,
with rough acceptance criterion. -/
theorem enroll {A : Tablet} {f : A × K → K} (l : Lifts f) (x : K) :
    ∃ (T : Tablet) (a : T → A) (p : T → K),
      Lifts a ∧ Lifts p ∧ Function.Injective (fun i => (a i,p i)) ∧
      (∀ i, IntK (p i) ∧ p i ∈ Icc 0 x ∧ f (a i,p i) ≠ 0) ∧
      ∀ b y, IntK y → y ∈ Icc 0 x → f (b,y) = 1 → ∃ i, a i = b ∧ p i = y := by
  let s := Zed.floor x
  let R := Tablet.of (A × s.set)
  let p : R → K := fun i => i.2.1.val
  have lp : Lifts p := Zed.lifts_val_iff.mpr lid.snd.val
  obtain ⟨t,h,pos,yes⟩ := threshold (A := R) ((lid.fst.pair lp).post l)
  let ok (i : R) := 0 ≤ i.2.1 ∧ t i
  have lo : Lifts ok := (Zed.lifts_le (.const 0) lid.snd.val).and h
  let := Tabular.subtype lo
  refine ⟨.of (Subtype ok),fun i => i.val.1,fun i => p i.val,lid.val.fst,lid.val.post lp,
    fun _ _ e => Subtype.ext (Prod.ext (congrArg (Prod.fst (β := K)) e) (Subtype.ext
      (Zed.val_injective (congrArg Prod.snd e)))),?_,?_⟩
  · rintro ⟨⟨i,z,w⟩,n,q⟩
    exact ⟨z.int,⟨n,Zed.le_floor.mp ((le_abs_self z).trans w)⟩,pos _ q⟩
  · intro b y z e h
    let j : Zed := ⟨y,z⟩
    have n : 0 ≤ j := e.1
    have w : |j| ≤ s := by rw [abs_of_nonneg n]; exact Zed.le_floor.mpr e.2
    exact ⟨⟨(b,⟨j,w⟩),n,yes _ h⟩,rfl,rfl⟩

end

namespace Grid

scoped instance (c : Chance) : NeZero c.banner := ⟨(c.m.pos (by decide +kernel)).ne'⟩

theorem install (u : Hub) (h : u.Ok) (o : u.choir.Sound u.c) :
    ∃ g : Grid, g.toHub = u ∧ g.Good := by
  have card : Price (-u.c.circuitFee) (tabCard u.Detuner) := by
    rw [tabCard_prod,tabCard_fintype (A := Fin _)]
    simpa only [add_zero] using h.good.ok.stations.mul (Price.natCast _)
  obtain ⟨d,ld,c,_,s⟩ := rows (I := .of u.Detuner) card
    (show 0.12*u.c.ω ≤ 0.13*u.c.ω + _ by eprice [u.c.y.pos]) u.hole
  let A := Tablet.of (u.Target × Fin u.c.banner)
  let f : A × K → K := fun i => (u.front (u.carrier i.1.1)).flag (u.hole+i.2*step u.c)
  have lf : Lifts f :=
    ((lid.fst.fst.post u.lift_carrier).pair ((LiftsOn.const _).add
      (lid.snd.mul (.const _)))).post o.flag
  obtain ⟨T,a,p,la,lp,inj,r,e⟩ := enroll (A := A) lf (loop u.c / step u.c)
  have iff (x) : x * step u.c ∈ Icc 0 (loop u.c) ↔ x ∈ Icc 0 (loop u.c / step u.c) := by
    rw [mem_Icc,mem_Icc,le_div_iff₀ (step_pos _),mul_nonneg_iff_of_pos_right (step_pos _)]
  exact ⟨⟨u,T,a,p,d⟩,rfl,h,o,fun i => (r i).1,fun i => (iff _).mpr (r i).2.1,fun i _ => (r i).2.2,
    inj,fun {i _} m b k n => e (i,n) _ m ((iff _).mp b) k,c,s _ _,la,lp,ld⟩

/-! ## Reading from the reserve -/

structure Reading (g : Grid) (y t : K) : Prop where
  val : t ∈ Ico 0 (loop g.c)
  deck : g.c.DeckY (y-(g.hole+t))

namespace Good
variable {g : Grid} (h : g.Good)
include h

local notation "s" => step g.c
local notation "L" => loop g.c
local notation "Y" => g.hole
local macro "rate" : tactic => `(tactic|eprice [g.c.y.pos])

theorem read (y) : ∃ t, g.Reading y t := by
  obtain ⟨t,a,b⟩ := h.valid.loop_repr (y-Y)
  exact ⟨t,a,by rwa [← sub_sub]⟩

theorem unique {y t x} (a : g.Reading y t) (b : g.Reading y x) : t = x := by
  have d := deck_sub b.deck a.deck
  rw [sub_sub_sub_cancel_left,add_sub_add_left_eq_sub] at d
  exact sub_eq_zero.mp (h.valid.deck_small d (by
    rw [abs_lt]; constructor <;> karith [a.val.1,a.val.2,b.val.1,b.val.2]))

/-- Extent of the buffer around the reserve, on either side. -/
theorem room {i x z} (e : x ∈ Icc 0 L) (f : (g.front i).flag (Y+x) ≠ 0)
    (p : Price (halo g.c) (z-x)) : z ∈ Ioo 0 L := by
  have near {k} (d : g.c.DeckY k) (a : Price (halo g.c) (x-k)) : False :=
    f (h.closed ⟨_,d,by rwa [add_sub_cancel_left]⟩ _)
  constructor
  · by_contra! n
    exact near deck_zero (p.sub_symm.of_le (sub_nonneg.mpr e.1) (by karith [n]))
  · by_contra! n
    exact near h.valid.loop_turn (p.of_le (sub_nonneg.mpr e.2) (by karith [n])).sub_symm

theorem unfold_seat {a b y t z} (r : g.Reading y t)
    (d : g.c.DeckY (y - g.seat (.inr (a,b)) - z)) (p : Price (halo g.c) z) :
    z = t - g.pos a * s := by
  have m : Price (halo g.c) (g.pos a*s+z - g.pos a*s) := by rwa [add_sub_cancel_left]
  have w := h.room (h.range a) (h.seat_flag a b) m
  rw [seat,sub_sub,add_assoc] at d
  exact (eq_sub_iff_add_eq').mpr (h.unique ⟨Ioo_subset_Ico_self w,d⟩ r)

/-- A nearby point (within one mesh step) from a marked angle. -/
theorem reach {i t y v x} (f : (g.front i).Outer g.c (t,y))
    (r : g.Reading y v) (e : |v-x| ≤ s) :
    x ∈ Icc 0 L ∧ (g.front i).flag (Y+x) = 1 := by
  obtain ⟨k,d,kval⟩ := r.deck
  have m : (g.front i).Sound g.c := h.sound.valid i
  have a : (g.front i).flag (Y+v) = 1 := by
    rw [← m.flag_deck d, ← kval,add_sub_cancel]; exact m.marked f
  have p := step_small g.c e
  refine ⟨Ioo_subset_Icc_self (h.room (Ico_subset_Icc_self r.val)
    (ne_zero_of_eq_one a) (p.sub_symm.mono (by rate))),?_⟩
  have b : Price g.c.flagFee (y - (Y+x+g.c.b.a*k)) := by
    rw [← kval]
    convert p.mono (show g.c.flagFee ≤ _ by rate) using 1
    abel
  obtain ⟨w,⟨et,ey⟩,n⟩ := f
  rw [← m.flag_deck d]
  exact m.marked (z := (t,_)) ⟨w,⟨et,ey.sub_trans b⟩,n⟩

/-! ## Bell cover -/

theorem hit {a y t} (r : g.Reading y t) (b) (e : g.chime (.inr (a,b)) y ≠ 0) :
    |t - g.pos a * s| < s := by
  obtain ⟨z,d,p⟩ := h.valid.limit e
  rw [← h.unfold_seat (b := b) r (by rwa [sub_sub_cancel])
    ((step_small _ p.le).mono (by rate))]
  exact p

theorem cell {i t y v j} (f : (g.front (g.carrier i)).Outer g.c (t,y))
    (r : g.Reading y v) (m : IntK j) (e : |v - j*s| ≤ s) (n) :
    ∃ a, g.aim a = (i,n) ∧ g.pos a = j :=
  h.entry m (h.reach f r e).1 (h.reach f r e).2 n

omit h in
theorem two {j k t} (i : IntK j) (m : IntK k) (r : t ∈ Icc (j*s) ((j+1)*s))
    (e : |t-k*s| < s) : k = j ∨ k = j+1 := by
  rw [abs_lt] at e
  have lo : j ≤ k := by
    by_contra! lt
    have u := mul_le_mul_of_nonneg_right (m.add_one_le i lt) (step_pos g.c).le
    karith [e,r.1,u]
  rcases lo.eq_or_lt with a|a
  · exact .inl a.symm
  right
  apply le_antisymm _ (i.add_one_le m a)
  by_contra! lt
  have u := mul_le_mul_of_nonneg_right ((i.add .one).add_one_le m lt) (step_pos g.c).le
  karith [e,r.2,u]

theorem cover (i n t y) (f : (g.front (g.carrier i)).Outer g.c (t,y)) :
    ∃ S : Finset g.Cell,
      (∀ a, a ∈ S ↔ g.aim a = (i,n) ∧ g.chime (.inr (a,true)) y ≠ 0) ∧
      ∑ a ∈ S, g.chime (.inr (a,true)) y = 1 := by
  classical
  obtain ⟨v,r⟩ := h.read y
  obtain ⟨j,m,l,b⟩ := IntK.exists_floor (v/s)
  rw [le_div_iff₀ (step_pos _)] at l
  rw [div_lt_iff₀ (step_pos _)] at b
  obtain ⟨a,ia,pa⟩ := h.cell f r m (by rw [abs_le]; constructor <;> karith [l,b]) n
  obtain ⟨u,iu,pu⟩ := h.cell f r (m.add .one) (by
    rw [abs_le]; constructor <;> karith [l,b]) n
  refine ⟨({a,u} : Finset _).filter (fun z => g.chime (.inr (z,true)) y ≠ 0),?_,?_⟩
  · intro z
    rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl,e⟩
      · exact ⟨ia,e⟩
      · exact ⟨iu,e⟩
    · rintro ⟨w,e⟩
      refine ⟨?_,e⟩
      rcases two m (h.mark z) ⟨l,b.le⟩ (h.hit r _ e) with p|p
      · exact .inl (h.injective (Prod.ext (w.trans ia.symm) (p.trans pa.symm)))
      · exact .inr (h.injective (Prod.ext (w.trans iu.symm) (p.trans pu.symm)))
  · have n : a ≠ u := by rintro rfl; karith [pa,pu]
    rw [Finset.sum_filter_of_ne (fun _ _ e => e),Finset.sum_pair n]
    rw [← show Y+v+(y-(Y+v)) = y by abel,chime,chime,
      h.valid.bell_deck r.deck,h.valid.bell_deck r.deck,seat,seat,pa,pu,
      add_mul,one_mul,← add_assoc Y]
    exact h.valid.bell_add (by constructor <;> karith [l,b])

theorem pocket (τ) : g.c.d.Ap g.c.b 520 (g.seat τ) := by
  rcases τ with i|⟨a,b⟩
  · exact ap_step h.refuge.ap ((h.cluster i).mono (by rate))
  · let y := g.seat (.inr (a,b))
    exact (h.sound.valid (g.carrierAt a)).aperture (z := (0,y))
      ⟨.zero,y,h.seat_flag a b, show Price _ (y-y) by rw [sub_self]; exact .zero⟩

theorem lift_seat : Lifts g.seat :=
  .sum_cases h.stand ((LiftsOn.const Y).add ((lid.fst.post h.pos).mul (.const _)))

theorem lift_chime : Lifts (Function.uncurry g.chime) :=
  ((lid.fst.post h.lift_seat).pair lid.snd).post (lifts_bell _)

end Good
end Grid

/-! ## Plug for velocity and clearance design -/

/-- The face of a grid address encodes side (wire or gate), harmonic
and twin. Detuners can default to any address. -/
abbrev Face (c : Chance) := HalfBelt × Fin c.banner × Bool
abbrev Address (c : Chance) := Face c × Zed

/-- How to select velocities and weights, given the grid address.
One program works for *all* grids with a given `Chance`. -/
structure Program (c : Chance) where
  rule : Rule
  vel : Index → ℝ
  weight : Index → ℝ
  size : Address c → K
  shift : Address c → K

namespace Program
variable {c : Chance} (A : Program c)

def u x i := K.real (A.vel i)+A.shift x

structure Ok : Prop where
  physical : Gen.Physical A.vel A.weight {b | ∀ i, (b i).natAbs ≤ c.m.v 241.49}
  cubic : ∑ i, A.weight i * A.vel i ^ 3 ≠ 0
  size (x) : ExactPrice 0 (A.size x)
  shift (x) : Price 0 (A.shift x)
  span (x i) : A.u x i ∈ Icc 1 20
  gap {i j} : i ≠ j → 1 ≤ A.rule.factor * |A.vel i - A.vel j|
  split {a b} : a ≠ b → ∀ t, Low 0 (A.shift (a,t) - A.shift (b,t))
  lift_size : Lifts A.size
  lift_shift : Lifts A.shift

end Program

/-- Address constraints at transactions traveling through a
single snapshot together. -/
structure Pairing (k : Press) (d : k.Txn → Address k.c) (angle : k.Txn → K)
    (x y : k.Txn) : Prop where
  seat : angle x + (d x).2.val * step k.c = angle y + (d y).2.val * step k.c
  stop : (d x).1.1 = (d y).1.1 → k.stop x = k.stop y
  inj : d x = d y → x = y

structure Site.Fit (s : Site) (A : Program s.c) (d : s.Txn → Address s.c) : Prop where
  weight : s.weight = A.weight
  u (τ i) : s.u τ i = A.u (d τ) i
  size (τ) : s.size τ = A.size (d τ)
  rule : s.rule = A.rule
  pairing (p : s.Print) {l l'} : p.Hit l → p.Hit l' →
    Pairing s.toPress d p.angle l.1 l'.1

/-- Contract for a universal clearance design. -/
structure Deploys (A : ∀ c, Program c) : Prop where
  ok (c) : (A c).Ok
  fair (s : Site) {d} : s.Fit (A s.c) d → s.Fair

/-! ## Address certification -/

namespace Grid

def face (g : Grid) (a : g.Cell) (b : Bool) : Face g.c :=
  (g.half (g.target a),(g.aim a).2,b)

def angle (g : Grid) y τ := saw g.c (y-g.seat τ)

structure Lit (g : Grid) (t y : K) (τ : g.Txn) : Prop where
  heard (i) : g.pay.coupon τ i ≠ 0 → (g.front i).Outer g.c (t,y)
  deck : g.c.DeckY (y-g.seat τ-g.angle y τ)
  travel : Price (narrow g.c) (g.angle y τ)

variable {g : Grid} {t y : K}

theorem Lit.by_seat {τ} (p : g.Lit t y τ) : By g.c (narrow g.c) y (g.seat τ) :=
  ⟨_,p.deck,by rw [sub_sub_cancel]; exact p.travel⟩

theorem Lit.outer {a b} (p : g.Lit t y (.inr (a,b))) :
    (g.front (g.carrierAt a)).Outer g.c (t,y) := by
  apply p.heard
  rw [Press.pay]
  dsimp only
  rw [Finsupp.single_eq_same]
  exact_mod_cast (g.times_pos a).ne'

namespace Good
variable (h : g.Good)

def addr : g.Txn → Address g.c
  | .inl _ => ((.wire,0,true),0)
  | .inr (a,b) => (g.face a b,⟨_,h.mark a⟩)

include h

local macro "rate" : tactic => `(tactic|eprice [g.c.y.pos])

theorem lift_addr : Lifts h.addr :=
  .sum_cases (.const _) ((((lid.fst.post h.aim).fst.post g.lift_half).pair
    ((lid.fst.post h.aim).snd.pair lid.snd)).pair (Zed.lifts_val_iff.mp (lid.fst.post h.pos)))

theorem isolate {i τ} (p : g.Lit t y (.inl i)) (q : g.Lit t y τ) : τ = .inl i := by
  have e : By g.c (halo g.c) y g.hole :=
    (p.by_seat.mono (by rate)).trans (By.sub ((h.cluster i).mono (by rate)))
  rcases τ with j|⟨a,b⟩
  · by_cases m : i = j
    · rw [m]
    exfalso
    have near : By g.c (narrow g.c) (g.stand i) (g.stand j) :=
      p.by_seat.symm.trans q.by_seat
    have low := h.valid.annFee_hi
    have c := (h.cluster i).sub_trans (h.cluster j).sub_symm
    have r := h.valid.by_short (low.trans_lt (by rate)) near (c.high (low.trans_lt (by rate)))
    exact not_lt_of_ge (r.le (h.sep m)) (by rate)
  · exact (one_ne_zero (((h.sound.valid _).marked q.outer).symm.trans (h.closed e _))).elim

omit h in
private theorem carrier_inj {k : Kiosk} {x y : k.Target}
    (e : k.carrier x = k.carrier y) (v : k.half x = k.half y) : x = y := by
  rcases x with i|⟨i,b⟩ <;> rcases y with j|⟨j,a⟩
  · exact congrArg _ (Sum.inl.inj e)
  · cases e
  · cases e
  · exact congrArg _ (Prod.ext (Sum.inr.inj e) v)

theorem angle {a b v} (r : g.Reading y v) (p : g.Lit t y (.inr (a,b))) :
    g.angle y (.inr (a,b)) + g.pos a * step g.c = v :=
  eq_sub_iff_add_eq.mp (h.unfold_seat r p.deck (p.travel.mono (by rate)))

theorem pairing {τ σ} (p : g.Lit t y τ) (q : g.Lit t y σ) :
    Pairing g.toPress h.addr (g.angle y) τ σ := by
  rcases τ with i|⟨a,b⟩
  · rw [h.isolate p q]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  rcases σ with i|⟨u,c⟩
  · cases h.isolate q p
  obtain ⟨_,r⟩ := h.read y
  have e := h.solo p.outer q.outer
  refine ⟨(h.angle r p).trans (h.angle r q).symm,
    fun k => congrArg (fun x => (g.port x).1) (carrier_inj e k),?_⟩
  intro k
  simp only [addr,face,Prod.mk.injEq] at k
  rcases k with ⟨⟨s,n,rfl⟩,d⟩
  have m : a = u :=
    h.injective (Prod.ext (Prod.ext (carrier_inj e s) n) (congrArg Zed.val d))
  rw [m]

/-! ## Final assembly -/

abbrev site (A : Program g.c) : Site where
  toPress := g.toPress
  key := Tags.key g.register g.c.wall
  inside := g.inside
  hole := g.hole
  peak := g.peak
  pip := g.pip
  seat := g.seat
  bell := g.chime
  vel := A.vel
  weight := A.weight
  size τ := A.size (h.addr τ)
  shift τ := A.shift (h.addr τ)
  rule := A.rule

theorem fit (A) : (h.site A).Fit A h.addr where
  weight := rfl
  u _ _ := rfl
  size _ := rfl
  rule := rfl
  pairing v _ _ p q := h.pairing (t := v.t) (y := v.y)
    ⟨p.heard,p.deck,p.travel⟩ ⟨q.heard,q.deck,q.travel⟩

variable [ElemTheory] [IntegrationTheory]

theorem banners (A) : (h.site A).foundry.Banners where
  hol _ := h.valid.bell_hol _
  price _ := bell_price _ _
  deck d _ := h.valid.bell_deck d _
  seat := h.valid.bell_seat
  twin _ := rfl
  cover := h.cover
  cluster := h.cluster
  weight _ := h.valid.bell_weight _

variable [MeridianTheory] [ArcTheory] [Short] [T.Glide.PocketTheory]

omit [IntegrationTheory] in
theorem pins (A) : (h.site A).foundry.Pins where
  inner p := (h.beacon _).inner p
  peak := h.peak
  plateau := (h.beacon _).plateau
  bound _ _ := Beacon.pip_bound ..
  hol i := (h.beacon i).pip_hol
  deck d i := (h.beacon i).pip_deck d
  orientation i := (h.beacon i).orientation
  freq := h.freq

theorem start {A} (a : Program.Ok A) : (h.site A).Open where
  valid := h.valid
  outside := h.outside
  good := h.good
  sound := h.sound
  key := Tags.key_good ..
  pins := h.pins A
  banners := h.banners A
  reach := h.valid.bell_reach
  seat_flag := h.seat_flag
  pocket := h.pocket
  physical := a.physical
  cubic := a.cubic
  size _ := a.size _
  shift _ := a.shift _
  lower τ i := (a.span (h.addr τ) i).1
  upper τ i := (a.span (h.addr τ) i).2
  gap := a.gap
  twins x := ⟨rfl,a.split (show g.face x true ≠ g.face x false by simp [face]) _⟩
  lift_aim := h.aim
  lift_peak := h.lift_peak
  lift_pip := h.family.pip
  lift_seat := h.lift_seat
  lift_bell := h.lift_chime
  lift_size := h.lift_addr.post a.lift_size
  lift_shift := h.lift_addr.post a.lift_shift

end Good
end Grid

variable [CircuitTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable [MeridianTheory] [Short] [T.Glide.PocketTheory]
variable [GenericTheory] [TransferTheory] [FilterTheory]

theorem Deploys.build {A} (d : Deploys A)
    {c : Chance} {s : Choir} (v : c.Valid) (e : s.External c) (H : ℝ) :
    ∃ f : Foundry, f.c = c ∧ f.outside = s ∧ f.Good H ∧ f.Commissions := by
  obtain ⟨k,rfl,rfl,r,r₀⟩ := install_kiosk v e H
  obtain ⟨u,rfl,h⟩ := Hub.install k v r₀ e
  obtain ⟨g,rfl,a⟩ := Grid.install u h h.orchestra
  exact ⟨_,rfl,rfl,r,(a.start (d.ok g.c)).commissions (d.fair _ (a.fit _))⟩

end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
