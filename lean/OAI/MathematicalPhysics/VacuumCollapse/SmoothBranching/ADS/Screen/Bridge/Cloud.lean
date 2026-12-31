module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Local tests in passing between charts

We use this small abstraction to verify estimates in the chart constructions
(ADS screening and transition). A setting of tests (a bench) can record
different local widths, motions moving with parameters, etc. We test:

* lifts and arc regularity
* equalities (e.g., periodicity)
* a price

The key point is that in all cases, after these conditions are ascertained,
they propagate **simultaneously** in algebraic constructions with a common
derivative rule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open ZoomCalc
open scoped Matrix

variable [Zoom]

structure Bench (X : Type) where
  dom : Set X
  paths : (K → X) → Prop
  ties : X → X → Prop := Eq

variable {X R Y S A T : Type}

structure Bench.Path (B : Bench X) (x : K → X) : Prop where
  mem : Set.MapsTo x delta B.dom
  rule : B.paths x

structure Bench.Tie (B : Bench X) (x y : X) : Prop where
  left : x ∈ B.dom
  right : y ∈ B.dom
  rule : B.ties x y

variable [Reps X R] [Reps Y S] [Reps A T]

/-- Admissible map from one bench to another. -/
structure Bench.Sends (B : Bench X) (C : Bench Y) (f : X → Y) : Prop where
  mem : Set.MapsTo f B.dom C.dom
  lifts : LiftsOn f B.dom
  paths {x} : B.Path x → C.paths (fun t => f (x t))
  ties {x y} : B.Tie x y → C.ties (f x) (f y)

variable {B : Bench X} {C : Bench Y}

namespace Bench.Sends

variable {f : X → Y}

theorem id : B.Sends B id where
  mem _ h := h
  lifts := .id
  paths h := h.rule
  ties h := h.rule

theorem path (h : B.Sends C f) {x} (hp : B.Path x) :
    C.Path (fun t => f (x t)) :=
  ⟨h.mem.comp hp.mem, h.paths hp⟩

theorem tie (h : B.Sends C f) {x y} (hp : B.Tie x y) :
    C.Tie (f x) (f y) :=
  ⟨h.mem hp.left, h.mem hp.right, h.ties hp⟩

theorem comp {D : Bench A} {g : Y → A} (k : C.Sends D g) (h : B.Sends C f) :
    B.Sends D (fun x => g (f x)) where
  mem := k.mem.comp h.mem
  lifts := k.lifts.comp h.lifts h.mem
  paths hp := k.paths (h.path hp)
  ties hp := k.ties (h.tie hp)

end Bench.Sends

variable [Prices A] [Arcs A]

structure Bench.Fee (B : Bench X) (p : ℝ) (f : X → A) : Prop where
  price : ∀ ⦃x⦄, x ∈ B.dom → Price p (f x)
  lifts : LiftsOn f B.dom
  arc {x} : B.Path x → Arc (fun t => f (x t))
  eq {x y} : B.Tie x y → f x = f y

namespace Bench.Fee

variable {p q : ℝ}

theorem comp {f : X → Y} {g : Y → A} (h : C.Fee p g) (k : B.Sends C f) :
    B.Fee p (fun x => g (f x)) where
  price _ hx := h.price (k.mem hx)
  lifts := h.lifts.comp k.lifts k.mem
  arc hp := h.arc (k.path hp)
  eq hp := h.eq (k.tie hp)

variable {f g : X → A}

theorem reprice (h : B.Fee p f) (hp : ∀ x ∈ B.dom, Price q (f x)) :
    B.Fee q f :=
  { h with price := hp }

theorem mono (h : B.Fee p f) (le : q ≤ p) : B.Fee q f :=
  h.reprice (fun _ hx => (h.price hx).mono le)

theorem congr (h : B.Fee p f) (e : Set.EqOn f g B.dom) : B.Fee p g where
  price _ hx := e hx ▸ h.price hx
  lifts := h.lifts.congr e
  arc hp := (h.arc hp).congr (fun _ hz => e (hp.mem hz))
  eq hp := (e hp.left).symm.trans ((h.eq hp).trans (e hp.right))

theorem const {c : A} (hc : Price p c) : B.Fee p (fun _ => c) where
  price _ _ := hc
  lifts := .const c
  arc _ := .const c
  eq _ := rfl

section
variable [Prices Y] [Arcs Y]

theorem pair {g : X → Y} (h : B.Fee p f) (k : B.Fee p g) :
    B.Fee p (fun x => (f x, g x)) where
  price _ hx := (h.price hx).pair (k.price hx)
  lifts := h.lifts.pair k.lifts
  arc hp := (h.arc hp).pair (k.arc hp)
  eq hp := by rw [h.eq hp, k.eq hp]

theorem fst {f : X → A × Y} (h : B.Fee p f) :
    B.Fee p (fun x => (f x).1) where
  price _ hx := (h.price hx).fst
  lifts := h.lifts.fst
  arc hp := (h.arc hp).fst
  eq hp := by rw [h.eq hp]

theorem snd {f : X → A × Y} (h : B.Fee p f) :
    B.Fee p (fun x => (f x).2) where
  price _ hx := (h.price hx).snd
  lifts := h.lifts.snd
  arc hp := (h.arc hp).snd
  eq hp := by rw [h.eq hp]

end

section
variable {ι : Type} {E U : ι → Type} [∀ i, Prices (E i)] [∀ i, Arcs (E i)]
  [∀ i, Reps (E i) (U i)]
  {f : X → (i : ι) → E i}

theorem apply (h : B.Fee p f) (i) :
    B.Fee p (fun x => f x i) where
  price _ hx := (h.price hx).apply i
  lifts := h.lifts.apply i
  arc hp := (h.arc hp).apply i
  eq hp := by rw [h.eq hp]

theorem pi (h : ∀ i, B.Fee p (fun x => f x i)) :
    B.Fee p f where
  price _ hx i := (h i).price hx
  lifts := .pi (fun i => (h i).lifts)
  arc hp i := (h i).arc hp
  eq hp := funext (fun i => (h i).eq hp)

end

theorem zero [AddCommGroup A] [PriceGroup A] :
    B.Fee p (fun _ => (0 : A)) :=
  .const .zero

theorem one [One A] [PriceOne A] :
    B.Fee 0 (fun _ => (1 : A)) :=
  .const .one

section
variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem add (h : B.Fee p f) (k : B.Fee p g) :
    B.Fee p (fun x => f x + g x) where
  price _ hx := (h.price hx).add (k.price hx)
  lifts := h.lifts.add k.lifts
  arc hp := (h.arc hp).add (k.arc hp)
  eq hp := by rw [h.eq hp, k.eq hp]

theorem sub (h : B.Fee p f) (k : B.Fee p g) :
    B.Fee p (fun x => f x - g x) where
  price _ hx := (h.price hx).sub (k.price hx)
  lifts := h.lifts.sub k.lifts
  arc hp := (h.arc hp).sub (k.arc hp)
  eq hp := by rw [h.eq hp, k.eq hp]

theorem neg (h : B.Fee p f) :
    B.Fee p (fun x => -f x) where
  price _ hx := (h.price hx).neg
  lifts := h.lifts.neg
  arc hp := (h.arc hp).neg
  eq hp := by rw [h.eq hp]

theorem smul {c : X → K} (h : B.Fee p c) (k : B.Fee q f) :
    B.Fee (p+q) (fun x => c x • f x) where
  price _ hx := (h.price hx).smul (k.price hx)
  lifts := h.lifts.smul k.lifts
  arc hp := (h.arc hp).smul (k.arc hp)
  eq hp := by rw [h.eq hp, k.eq hp]

theorem unit_smul {c : X → K} (h : B.Fee 0 c) (k : B.Fee p f) :
    B.Fee p (fun x => c x • f x) :=
  (h.smul k).mono (by rw [zero_add])

theorem smul_unit {c : X → K} (h : B.Fee p c) (k : B.Fee 0 f) :
    B.Fee p (fun x => c x • f x) :=
  (h.smul k).mono (by rw [add_zero])

theorem sum {ι : Type} {s : Finset ι} {f : X → ι → A}
    (h : ∀ i ∈ s, B.Fee p (fun x => f x i)) :
    B.Fee p (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self ..)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end

section
variable {f g : X → K}

theorem mul (h : B.Fee p f) (k : B.Fee q g) :
    B.Fee (p+q) (fun x => f x * g x) :=
  h.smul k

theorem unit_mul (h : B.Fee 0 f) (k : B.Fee p g) :
    B.Fee p (fun x => f x * g x) :=
  h.unit_smul k

theorem mul_unit (h : B.Fee p f) (k : B.Fee 0 g) :
    B.Fee p (fun x => f x * g x) :=
  h.smul_unit k

theorem pow (h : B.Fee p f) (n : ℕ) :
    B.Fee (n*p) (fun x => f x ^ n) where
  price _ hx := (h.price hx).pow n
  lifts := h.lifts.pow n
  arc hp := (h.arc hp).pow n
  eq hp := by rw [h.eq hp]

theorem unit_pow (h : B.Fee 0 f) (n : ℕ) :
    B.Fee 0 (fun x => f x ^ n) :=
  (h.pow n).mono (by rw [mul_zero])

theorem prod {ι : Type} {s : Finset ι} {f : X → ι → K}
    (h : ∀ i ∈ s, B.Fee 0 (fun x => f x i)) :
    B.Fee 0 (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact .one
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h i (Finset.mem_insert_self ..)).unit_mul
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem inv [ArcTheory] (h : B.Fee p f) (hl : ∀ x ∈ B.dom, Low p (f x)) :
    B.Fee (-p) (fun x => (f x)⁻¹) where
  price _ hx := (hl _ hx).inv
  lifts := h.lifts.inv (fun x hx => (hl x hx).ne_zero)
  arc hp := (h.arc hp).inv
    (fun _ hz => h.price (hp.mem hz)) (hl _ (hp.mem zero_mem_delta))
  eq hp := by rw [h.eq hp]

theorem unit_inv [ArcTheory] (h : B.Fee 0 f) (hl : ∀ x ∈ B.dom, Low 0 (f x)) :
    B.Fee 0 (fun x => (f x)⁻¹) :=
  (h.inv hl).mono (by rw [neg_zero])

theorem div [ArcTheory] (h : B.Fee p f) (k : B.Fee q g)
    (hl : ∀ x ∈ B.dom, Low q (g x)) :
    B.Fee (p-q) (fun x => f x / g x) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact h.mul (k.inv hl)

private theorem diff_arc_price (h : B.Fee p f) {x} (hp : B.Path x) :
    ∀ t ∈ delta, Price p (f (x t) - f (x 0)) :=
  fun _ ht => (h.price (hp.mem ht)).sub (h.price (hp.mem zero_mem_delta))

variable [ElemTheory]

theorem sin (h : B.Fee 0 f) :
    B.Fee 0 (fun x => K.sin (f x)) where
  price _ _ := Price.sin _
  lifts := h.lifts.sin
  arc hp := (h.arc hp).sin (h.diff_arc_price hp)
  eq hp := by rw [h.eq hp]

theorem cos (h : B.Fee 0 f) :
    B.Fee 0 (fun x => K.cos (f x)) where
  price _ _ := Price.cos _
  lifts := h.lifts.cos
  arc hp := (h.arc hp).cos (h.diff_arc_price hp)
  eq hp := by rw [h.eq hp]

theorem smoothTransition (h : B.Fee 0 f) :
    B.Fee 0 (fun x => K.smoothTransition (f x)) where
  price _ _ := Price.smoothTransition _
  lifts := h.lifts.smoothTransition
  arc hp := (h.arc hp).smoothTransition (h.diff_arc_price hp)
  eq hp := by rw [h.eq hp]

theorem sqrt (h : B.Fee p f) (hl : ∀ x ∈ B.dom, Low p (f x)) :
    B.Fee (p/2) (fun x => K.sqrt (f x)) where
  price _ hx := (h.price hx).sqrt
  lifts := h.lifts.sqrt
  arc hp := (h.arc hp).sqrt (hl _ (hp.mem zero_mem_delta)) (h.diff_arc_price hp)
  eq hp := by rw [h.eq hp]

end

section Matrices

variable {m n l : Type}

theorem dot [Fintype m] {f g : X → m → K} (h : B.Fee p f) (k : B.Fee q g) :
    B.Fee (p+q) (fun x => f x ⬝ᵥ g x) :=
  sum (fun i _ => (h.apply i).mul (k.apply i))

variable {f : X → Matrix m n K}

theorem row (h : B.Fee p f) (i : m) :
    B.Fee p (fun x => f x i) :=
  apply h i

theorem entry (h : B.Fee p f) (i : m) (j : n) :
    B.Fee p (fun x => f x i j) :=
  (h.row i).apply j

theorem matrix (h : ∀ i j, B.Fee p (fun x => f x i j)) :
    B.Fee p f :=
  .pi (fun i => .pi (h i))

theorem transpose (h : B.Fee p f) :
    B.Fee p (fun x => (f x)ᵀ) :=
  matrix (fun i j => h.entry j i)

theorem col (h : B.Fee p f) (j : n) :
    B.Fee p (fun x i => f x i j) :=
  h.transpose.row j

theorem mulVec [Fintype n] {v : X → n → K} (h : B.Fee p f) (k : B.Fee q v) :
    B.Fee (p+q) (fun x => f x *ᵥ v x) :=
  .pi (fun i => (h.row i).dot k)

theorem matMul [Fintype n] {g : X → Matrix n l K} (h : B.Fee p f) (k : B.Fee q g) :
    B.Fee (p+q) (fun x => f x * g x) :=
  matrix (fun i j => (h.row i).dot (k.col j))

theorem unit_matMul [Fintype n] {g : X → Matrix n l K} (h : B.Fee 0 f) (k : B.Fee p g) :
    B.Fee p (fun x => f x * g x) :=
  (h.matMul k).mono (by rw [zero_add])

theorem matMul_unit [Fintype n] {g : X → Matrix n l K} (h : B.Fee p f) (k : B.Fee 0 g) :
    B.Fee p (fun x => f x * g x) :=
  (h.matMul k).mono (by rw [add_zero])

theorem unit_mulVec [Fintype n] {g : X → n → K} (h : B.Fee 0 f) (k : B.Fee p g) :
    B.Fee p (fun x => f x *ᵥ g x) :=
  (h.mulVec k).mono (by rw [zero_add])

theorem mulVec_unit [Fintype n] {g : X → n → K} (h : B.Fee p f) (k : B.Fee 0 g) :
    B.Fee p (fun x => f x *ᵥ g x) :=
  (h.mulVec k).mono (by rw [add_zero])

variable {u : X → Matrix m m K}
variable [Fintype m] [DecidableEq m]

theorem det (h : B.Fee 0 u) :
    B.Fee 0 (fun x => (u x).det) := by
  simp only [Matrix.det_apply']
  exact sum (fun _ _ => (const (.intCast _)).unit_mul (prod (fun _ _ => h.entry _ _)))

theorem adjugate (h : B.Fee 0 u) :
    B.Fee 0 (fun x => (u x).adjugate) := by
  apply matrix
  intro i j
  simp only [Matrix.adjugate_apply]
  apply det
  apply matrix
  intro k l
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact .one
  · exact .zero
  · exact h.entry k l

theorem matrix_inv [ArcTheory] (h : B.Fee 0 u)
    (hl : ∀ x ∈ B.dom, Low 0 (u x).det) :
    B.Fee 0 (fun x => (u x)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.det.unit_inv hl).unit_smul h.adjugate

end Matrices

section

variable {n : ℕ}

theorem zero_coord {f : X → KV (n+1)} (h : B.Fee p f) :
    B.Fee p (fun x => f x 0) :=
  h.apply 0

theorem ksp {f : X → KV (n+1)} (h : B.Fee p f) :
    B.Fee p (fun x => ksp (f x)) :=
  .pi (fun i => h.apply i.succ)

theorem ktx {t : X → K} {y : X → KV n}
    (h : B.Fee p t) (k : B.Fee p y) :
    B.Fee p (fun x => ktx (t x) (y x)) := by
  apply pi
  intro i
  cases i using Fin.cases
  · exact h
  · simp only [ktx_succ]
    exact k.apply _

end

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem limit (h : ∀ p', ∃ g, B.Fee p g ∧ ∀ x ∈ B.dom, Price p' (g x - f x)) :
    B.Fee p f where
  price _ hx := by
    obtain ⟨g,hg,e⟩ := h p
    simpa only [sub_add_cancel] using (e _ hx).sub_symm.add (hg.price hx)
  lifts := .limit fun p' =>
    let ⟨_,hg,e⟩ := h p'
    ⟨_,hg.lifts,e⟩
  arc hp := arc_of_approx fun _ hr p' =>
    let ⟨_,hg,e⟩ := h p'
    ⟨_,hg.arc hp,fun _ ht => (e _ (hp.mem (ht.high hr))).sub_symm⟩
  eq hp := eq_of_price fun p' => by
    obtain ⟨_,hg,e⟩ := h p'
    exact (e _ hp.left).sub_symm.sub_trans (by rw [hg.eq hp]; exact e _ hp.right)

theorem coeff [ArcTheory] {f : X → K → A}
    (h : ∀ t ∈ delta, B.Fee p (fun x => f x t))
    (ha : ∀ x ∈ B.dom, Arc (f x)) (m : ℕ) :
    B.Fee p (fun x => coeffZ (f x) m) := by
  refine reprice (limit (p := -(m * (1:ℝ)) + p) fun p' => ?_) (fun x hx =>
    (ha x hx).price_coeffZ (fun t ht => (h t ht).price hx) m)
  obtain ⟨n,u,c,hu,hc,e⟩ := arc_interp_coeffZ
    (fun x : B.dom => ha x.1 x.2) (fun t ht => ⟨_,fun x => (h t ht).price x.2⟩)
    zero_lt_one p' m
  exact ⟨fun x => ∑ j, c j • f x (u j), sum (fun j _ =>
    (const (hc j)).smul (h _ ((hu j).high zero_lt_one))),
    fun x hx => (e ⟨x,hx⟩).sub_symm⟩

end Bench.Fee

namespace Bench

/-! ## Differentiating the last argument -/

variable [AddCommGroup Y] [Module K Y] [Prices Y]

/-- Width in the last (vector) argument of a product. Use `X = Unit`
if there are no other parameters. -/
structure Width (B : Bench (X × Y)) (w : ℝ) : Prop where
  add {v} : High w v → B.Sends B (fun u => (u.1, u.2 + v))
  lines {u v} : u ∈ B.dom → Price w v → B.paths (fun t => (u.1, u.2 + t • v))

variable [Arcs Y] [Cart Y] {B : Bench (X × Y)} {p w : ℝ} {u : X × Y}

omit [Arcs Y] [Cart Y] in
theorem Width.ball (h : B.Width w) (hu : u ∈ B.dom) {y} (hy : y ∈ disc w u.2) :
    (u.1,y) ∈ B.dom := by
  simpa only [add_sub_cancel] using (h.add hy).mem hu

theorem Width.path (h : B.Width w) (hu : u ∈ B.dom) {v} (hv : Price w v) :
    B.Path (fun t => (u.1, u.2 + t • v)) :=
  ⟨fun _ ht => h.ball hu (mapsTo_line_disc _ hv ht), h.lines hu hv⟩

variable [ArcTheory] [AddCommGroup A] [Module K A] [Cart A] {f : X × Y → A}

namespace Fee

theorem hol (h : B.Fee p f) (hw : B.Width w) (hu : u ∈ B.dom) :
    Hol (fun y => f (u.1,y)) (disc w u.2) :=
  hol_of_line fun _ hy _ hv => h.arc (hw.path (hw.ball hu hy) hv)

theorem holAt (h : B.Fee p f) (hw : B.Width w) (hu : u ∈ B.dom) :
    HolAt (fun y => f (u.1,y)) u.2 :=
  ⟨_, h.hol hw hu⟩

variable [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem dif (h : B.Fee p f) (hw : B.Width w) {v} (hv : Price 0 v) :
    B.Fee (p-w) (fun u => difZ (fun y => f (u.1, y)) u.2 v) := by
  let W := mon w • v
  have pv : Price w W := (Price.mon _).smul hv |>.mono (by rw [add_zero])
  have k : B.Fee p (fun u => difZ (fun y => f (u.1, y)) u.2 W) := by
    have c := coeff (f := fun u t => f (u.1, u.2 + t • W))
      (fun t ht => h.comp (hw.add ((mem_delta.mp ht).smul_price pv |>.mono (by rw [zero_add]))))
      (fun u hu => h.arc (hw.path hu pv)) 1
    simp only [coeffZ_one] at c
    exact c.congr (fun u _ => difZ_line (f := fun y => f (u.1,y)) (x := u.2) (v := W))
  rw [sub_eq_add_neg, add_comm]
  apply ((const (ExactPrice.mon w).low.inv).smul k).congr
  intro u hu
  let L := (h.holAt hw hu).difZLinear
  change _ • L (mon w • v) = L v
  rw [map_smul, inv_smul_smul₀ (mon_pos _).ne']

/-- Compare by a tiny displacement in the last argument.
For the preservation of paths we rely only on *constant*
translations being allowed. -/
theorem shift [AddCommGroup S] [Module ℝ S] [RepsCart Y S]
    (h : B.Fee p f) (hw : B.Width w)
    {v : X × Y → Y} {q : ℝ} (hv : B.Fee q v) (hq : w < q) :
    B.Fee (p+q-w) (fun u => f (u.1,u.2 + v u) - f u) := by
  have e u (hu : u ∈ B.dom) : High w (v u) := (hv.price hu).high hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    exact (h.hol hw hu).price_sub_disc (fun _ hy => h.price (hw.ball hu hy))
      (add_mem_disc (e u hu)) (mem_disc_self ..)
      (by simpa only [add_sub_cancel_left] using hv.price hu)
  · exact (h.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.add hv.lifts))
      (fun u hu => (hw.add (e u hu)).mem hu)).sub h.lifts
  · intro z hp
    refine Arc.sub ?_ (h.arc hp)
    exact arc_diag (fun s t => f ((z s).1, (z s).2 + v (z t)))
      (fun s hs => (h.hol hw (hp.mem hs)) ((Arc.const _).add (hv.arc hp))
        (fun _ ht => add_mem_disc (e _ (hp.mem ht))))
      (fun _ ht => h.arc ((hw.add (e _ (hp.mem ht))).path hp))
  · intro u z hp
    exact congrArg₂ _ (by rw [hv.eq hp]; exact h.eq ((hw.add (e _ hp.right)).tie hp)) (h.eq hp)

theorem move [AddCommGroup S] [Module ℝ S] [RepsCart Y S]
    (h : B.Fee p f) (hw : B.Width w)
    {v : X × Y → Y} {q : ℝ} (hv : B.Fee q v) (hq : w < q) :
    B.Fee p (fun u => f (u.1,u.2 + v u)) := by
  simpa only [sub_add_cancel] using
    ((h.shift hw hv hq).mono (le_sub_iff_add_le.mpr (by gcongr))).add h

end Fee
end Bench

end

/-!
# Central cloud

For the transition and central gauge (ADS screening), we frequently
operate only inside the echo core, where in particular the palette
constraints are simple width and neutrality rules. Here we package
the local regularity calculus there for cold runs. We use a domain
truncated a bit inside the core to facilitate cutoff.
-/

open ZoomCalc Wave Echo Wave.Lab
open scoped Matrix

section
variable [Request] [Design] [Block]

def scale (s : Strip) (t : K) : ℝ :=
  Classical.epsilon (fun p => ExactPrice p (s.L t))

/-- Scaled radius. -/
def snow (s : Strip) (x : KV 4) : K :=
  krad (ksp x) / (mon 0.5 * s.L (x 0))

/-- Slightly inside the core. -/
def Cloud (s : Strip) (x : KV 4) : Prop :=
  Price 0 (snow s x)

def flake (s : Strip) (x : KV 4) : K :=
  K.smoothTransition (1 - snow s x ^ 2)

theorem flake_out {s x} (h : 1 ≤ snow s x) : flake s x = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (one_le_pow₀ h))

theorem cloud_ktx (s t) : Cloud s (ktx t 0) := by
  rw [Cloud, snow, ksp_ktx, krad_zero, zero_div]
  exact .zero

variable {s : Strip} {k : ℝ} (hs : s.OK k)
include hs

theorem snow_nonneg (x) : 0 ≤ snow s x :=
  div_nonneg (krad_nonneg _) (mul_nonneg (mon_pos _).le (hs.pos _).le)

theorem cloud_of_le_price {x} {b} (hb : Price 0 b) (h : snow s x ≤ b) : Cloud s x :=
  hb.of_le (snow_nonneg hs _) h

theorem exact_scale (t) : ExactPrice (scale s t) (s.L t) :=
  Classical.epsilon_spec (hs.width.exactAt t)

theorem scale_sub {t u} (h : High (scale s t) (u - t)) : scale s u = scale s t :=
  (exact_scale hs _).uniq (hs.width.exact_of_sub (exact_scale hs _) h)

theorem scale_le (t) : scale s t ≤ k :=
  (exact_scale hs _).price.le (hs.low t)

theorem cloud_iff {x} : Cloud s x ↔ Price (0.5 + scale s (x 0)) (ksp x) := by
  rw [Cloud, snow, ((ExactPrice.mon _).mul (exact_scale hs _)).div_price_iff, zero_add,
    price_krad_iff]

end

variable [Request] [Design] [Block] [Loom]

def ray (P : Plan) (t : K) : ℝ := P.p + scale P.s t

variable {P : Plan} {k : ℝ} {x y : KV 4} {t : K}

section
variable (hP : P.Valid k)
include hP

theorem le_ray (t) : 0.5 + scale P.s t ≤ ray P t :=
  add_le_add_left (le_trans (by norm_num) hP.tier.1) _

theorem scale_ray (t) : scale P.s t < ray P t :=
  lt_of_lt_of_le (lt_add_of_pos_left _ (by norm_num)) (le_ray hP t)

theorem tier_le : P.p ≤ k :=
  hP.tier.2.trans (by price [hP.lower])

theorem ray_le (t) : ray P t ≤ 2*k := by
  rw [ray, two_mul]; exact add_le_add (tier_le hP) (scale_le hP.strip _)

theorem disc_ray (t) : disc (ray P t) t = {t' | High P.p ((t'-t) / P.s.L t)} :=
  Set.ext fun _ => ((exact_scale hP.strip _).div_high_iff).symm

theorem Cloud.central (h : Cloud P.s x) : P.Central x := by
  rw [Plan.Central, (exact_scale hP.strip _).div_high_iff, zero_add]
  exact ((cloud_iff hP.strip).mp h).krad.high (lt_add_of_pos_left _ (by norm_num))

theorem Cloud.tube (h : Cloud P.s x) : x ∈ kTube :=
  (h.central hP).tube hP

theorem Cloud.high (h : Cloud P.s x) : High 0 (ksp x) :=
  ((h.central hP).high hP).mono (by price [])

theorem Cloud.of_disc (h : Cloud P.s x) (hy : y ∈ disc (ray P (x 0)) x) :
    Cloud P.s y := by
  have d := mem_disc.mp hy
  rw [cloud_iff hP.strip] at h ⊢
  rw [scale_sub hP.strip ((d.apply 0).mono (scale_ray hP _).le)]
  simpa only [ksp_sub, sub_add_cancel] using (d.ksp.price.mono (le_ray hP _)).add h

theorem Cloud.rect (cold : P.heat = none) (h : Cloud P.s x) :
    P.rect x = disc (ray P (x 0)) x := by
  have ht : ExactPrice (ray P (x 0)) (P.timeWidth x) := by
    refine (ExactPrice.mon _).mul ((exact_scale hP.strip _).also ?_)
    rw [add_sub_cancel_left]
    have hc := h.central hP
    rwa [Plan.Central, (exact_scale hP.strip _).div_high_iff, zero_add] at hc
  refine Set.ext fun y => ?_
  rw [Plan.rect, P.spaceWidth_none cold, Set.mem_ofPred_eq, ht.div_high_iff,
    ht.inv_smul_high_iff, zero_add, mem_disc, ← ktx_ksp (y-x),
    high_ktx, Pi.sub_apply, ksp_sub]

end

variable {X R : Type} [Reps X R] {F : Family X} {μ : K → X} {f : K → K → K}

structure Cold (F : Family X) : Prop where
  valid : F.Valid
  heat (x : X) : x ∈ F.dom → (F.plan x).heat = none

theorem cold_singleton (hP : P.Valid k) (cold : P.heat = none) :
    Cold (Family.singleton P k) :=
  ⟨Family.valid_singleton.mpr hP, fun _ _ => cold⟩

theorem slide_scale (hF : F.Valid) (hp : F.paths μ f) {z} (hz : z ∈ delta) (t) :
    scale (F.strip (μ z)) (f z t) = scale (F.strip (μ 0)) t := by
  have hs {w} (hw : w ∈ delta) : (F.strip (μ w)).OK F.k :=
    (hF.plan _ (hF.mapsTo hp hw)).strip
  apply (exact_scale (hs hz) _).uniq
  simpa only [Family.strip, zero_add,
    div_mul_cancel₀ _ ((hF.plan _ (hF.mapsTo hp zero_mem_delta)).strip.pos t).ne'] using
    ((hF.slide hp).width_exact hz t).mul (exact_scale (hs zero_mem_delta) t)

theorem cloud_center_iff (hF : F.Valid) (hp : F.paths μ f) {z} (hz : z ∈ delta) :
    Cloud (F.strip (μ z)) (Box.center (f z) x) ↔ Cloud (F.strip (μ 0)) x := by
  have hs {w} (hw : w ∈ delta) : (F.strip (μ w)).OK F.k :=
    (hF.plan _ (hF.mapsTo hp hw)).strip
  rw [cloud_iff (hs hz), cloud_iff (hs zero_mem_delta), Box.center_zero, Box.ksp_center,
    slide_scale hF hp hz]

/-! ## Two benches -/

/-- Base motions. Either use the full static width, or the small
uniform width around a moving time. -/
inductive Route (F : Family X) (t : K) :
    (K → X) → (K → K → K) → ℝ → Prop
  | stay (a : X) : a ∈ F.dom →
      Route F t (fun _ => a) (fun _ => id) (ray (F.plan a) t)
  | slide {μ : K → X} {f : K → K → K} : F.paths μ f → Route F t μ f (2*F.k)

def clock (F : Family X) : Bench (X × K) where
  dom := F.dom ×ˢ Set.univ
  paths u := Arc (fun z => (u z).2) ∧
    ∃ t f q, Route F t (fun z => (u z).1) f q ∧
      ∀ z ∈ delta, (u z).2 ∈ disc q (f z t)
  ties u v := v.1 = u.1 ∧ ∃ j, IntK j ∧ v.2 = u.2 + K.pi * j

def sky (F : Family X) : Bench (X × KV 4) where
  dom := {u | u.1 ∈ F.dom ∧ Cloud (F.strip u.1) u.2}
  paths u := Arc (fun z => (u z).2) ∧
    ∃ x f q, Route F (x 0) (fun z => (u z).1) f q ∧
      Cloud (F.strip (u 0).1) x ∧
      ∀ z ∈ delta, (u z).2 ∈ disc q (Box.center (f z) x)
  ties u v := (clock F).ties (u.1,u.2 0) (v.1,v.2 0) ∧ ksp v.2 = ksp u.2

variable {q p : ℝ}
variable {A T : Type} [Prices A] [Arcs A] [Reps A T]

theorem Route.le (h : Route F t μ f q) (hF : F.Valid) : q ≤ 2*F.k := by
  cases h with
  | stay a ha => exact ray_le (hF.plan a ha) t
  | slide => exact le_rfl

theorem clock_width (hF : F.Valid) : (clock F).Width (2*F.k) where
  add {v} hv := {
    mem := fun _ hu => ⟨hu.1, Set.mem_univ _⟩
    lifts := LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const _))
    paths := by
      intro _ hp
      obtain ⟨ha,t,f,q,r,e⟩ := hp.rule
      refine ⟨ha.add (.const _), t, f, q, r, fun z hz => ?_⟩
      rw [← disc_eq (e z hz)]
      exact add_mem_disc (hv.mono (r.le hF))
    ties := by
      intro u w hp
      obtain ⟨h,j,hj,e⟩ := hp.rule
      exact ⟨h,j,hj,(congrArg (·+v) e).trans (add_right_comm ..)⟩
  }
  lines hu hv := ⟨.line .., _, _, _, .stay _ hu.1, fun _ hz =>
    disc_anti (ray_le (hF.plan _ hu.1) _) (mapsTo_line_disc _ hv hz)⟩

theorem sky_static {a} (ha : a ∈ F.dom) (hx : Cloud (F.strip a) x)
    {y} (hy : Arc y) (hm : Set.MapsTo y delta (disc (ray (F.plan a) (x 0)) x)) :
    (sky F).paths (fun z => (a,y z)) := by
  refine ⟨hy, x, _, _, .stay _ ha, hx, fun z hz => ?_⟩
  simpa only [Box.center, id_eq, ktx_ksp] using hm hz

theorem sky_width (hF : F.Valid) : (sky F).Width (2*F.k) where
  add {v} hv := {
    mem := by
      intro u hu
      have hP := hF.plan _ hu.1
      exact ⟨hu.1, Cloud.of_disc hP hu.2 (add_mem_disc (hv.mono (ray_le hP _)))⟩
    lifts := LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const _))
    paths := by
      intro _ hp
      obtain ⟨ha,x,f,q,r,c,e⟩ := hp.rule
      refine ⟨ha.add (.const _), x, f, q, r, c, fun z hz => ?_⟩
      rw [← disc_eq (e z hz)]
      exact add_mem_disc (hv.mono (r.le hF))
    ties := by
      intro u w hp
      obtain ⟨⟨h,j,hj,e⟩,e'⟩ := hp.rule
      refine ⟨⟨h,j,hj,(congrArg (·+v 0) e).trans (add_right_comm ..)⟩,?_⟩
      rw [ksp_add, ksp_add, e']
  }
  lines hu hv := sky_static hu.1 hu.2 (.line ..) (fun _ hz =>
    disc_anti (ray_le (hF.plan _ hu.1) _) (mapsTo_line_disc _ hv hz))

theorem sky_time : (sky F).Sends (clock F) (fun u => (u.1, u.2 0)) where
  mem _ hu := ⟨hu.1, Set.mem_univ _⟩
  lifts := LiftsOn.id.fst.pair (LiftsOn.id.snd.apply _)
  paths hp :=
    let ⟨ha,_,_,_,r,_,e⟩ := hp.rule
    ⟨ha.apply _,_,_,_,r,fun z hz => High.apply (e z hz) _⟩
  ties hp := hp.rule.1

theorem clock_axis : (clock F).Sends (sky F) (fun u => (u.1, ktx u.2 0)) where
  mem _ hu := ⟨hu.1, cloud_ktx ..⟩
  lifts := by
    apply LiftsOn.id.fst.pair
    apply LiftsOn.pi
    intro i
    cases i using Fin.cases
    · exact LiftsOn.id.snd
    · simp only [ktx_succ]
      exact .const _
  paths hp := by
    obtain ⟨ha,t,f,q,r,e⟩ := hp.rule
    refine ⟨ha.ktx (.const _), ktx t 0, f, q, r, cloud_ktx .., fun z hz => ?_⟩
    rw [Box.center, ksp_ktx, mem_disc, ← ktx_sub, sub_self]
    exact High.ktx (e z hz) .zero
  ties hp := ⟨hp.rule, by rw [ksp_ktx, ksp_ktx]⟩

theorem sky_space (hF : F.Valid) : (sky F).Fee 0 (fun u => ksp u.2) where
  price _ hu := (Cloud.high (hF.plan _ hu.1) hu.2).price
  lifts := LiftsOn.pi (fun i => LiftsOn.id.snd.apply i.succ)
  arc hp i := hp.rule.1 i.succ
  eq hp := hp.rule.2.symm

theorem Bench.Fee.hol_sky {g : X × KV 4 → A}
    (h : (sky F).Fee p g) (hF : F.Valid) {a} (ha : a ∈ F.dom)
    (hx : Cloud (F.strip a) x) :
    Hol (fun y => g (a,y)) (disc (ray (F.plan a) (x 0)) x) :=
  fun _ hy hm => h.arc ⟨fun _ hz => ⟨ha, Cloud.of_disc (hF.plan a ha) hx (hm hz)⟩,
    sky_static ha hx hy hm⟩

/-! ## Clock fee and bells -/

section
variable {u : X × K → A}

theorem Bench.Fee.rings (h : (clock F).Fee p u) (hF : F.Valid) :
    Rings F p (fun a t => u (a,t)) where
  bell a ha :=
    let hm t : (a,t) ∈ (clock F).dom := ⟨ha, Set.mem_univ _⟩
    { price := fun t => h.price (hm t)
      lifts := h.lifts.comp ((LiftsOn.const _).pair .id) (fun t _ => hm t)
      hol := by
        intro t
        rw [← disc_ray (hF.plan _ ha)]
        intro _ hy hy'
        exact h.arc ⟨fun _ _ => hm _, hy, t, _, _, .stay a ha, hy'⟩
      period := fun t j hj => (h.eq ⟨hm t, hm (t+K.pi*j), rfl, j, hj, rfl⟩).symm }
  lifts := h.lifts
  arc hp t := h.arc ⟨fun _ hz => ⟨hF.mapsTo hp hz, Set.mem_univ _⟩,
    (hF.slide hp).step.arc t, t, _, _, .slide hp, fun _ _ => mem_disc_self ..⟩

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup T] [Module ℝ T]
  [RepsCart A T] [BellTheory]

theorem Route.arc (r : Route F t μ f q) (hF : F.Valid) {u : X → K → A}
    (h : Rings F p u) {y} (hy : Arc y) (hm : ∀ z ∈ delta, y z ∈ disc q (f z t)) :
    Arc (fun z => u (μ z) (y z)) := by
  cases r with
  | stay a ha =>
      have hol := (h.bell _ ha).hol t
      rw [← disc_ray (hF.plan _ ha)] at hol
      exact hol hy hm
  | slide hp =>
      apply h.arc_wide hF hp (fun _ hz => tier_le (hF.plan _ (hF.mapsTo hp hz))) hy (t := t)
      intro z hz
      have hP := hF.plan _ (hF.mapsTo hp zero_mem_delta)
      rw [(exact_scale hP.strip _).div_high_iff]
      exact (mem_disc.mp (hm z hz)).mono (by
        rw [two_mul]; exact add_le_add le_rfl (scale_le hP.strip t))

theorem clock_fee (hF : F.Valid) {u : X → K → A} (h : Rings F p u) :
    (clock F).Fee p (fun x => u x.1 x.2) where
  price _ hx := h.price _ hx.1 _
  lifts := h.lifts
  arc hp :=
    let ⟨ha,_,_,_,r,e⟩ := hp.rule
    r.arc hF h ha e
  eq hp := by
    obtain ⟨e,j,hj,e'⟩ := hp.rule
    rw [e,e',(h.bell _ hp.left.1).period _ j hj]

theorem Bench.Fee.part (h : (clock F).Fee p u) (hF : F.Valid) :
    (clock F).Fee p (fun x => Bell.part (fun t => u (x.1,t)) x.2) :=
  clock_fee hF ((h.rings hF).part hF)

end

/-! ## Flake cutoff -/

theorem Route.arc_scale (r : Route F t μ f q) (hF : F.Valid) {y : K → K}
    (hm : ∀ z ∈ delta, y z ∈ disc q (f z t)) (z) (hz : z ∈ delta) :
    scale (F.strip (μ z)) (y z) = scale (F.strip (μ 0)) t := by
  cases r with
  | stay a ha =>
      have hP := hF.plan a ha
      exact scale_sub hP.strip ((mem_disc.mp (hm z hz)).mono (scale_ray hP t).le)
  | slide hp =>
      have hP := hF.plan _ (hF.mapsTo hp hz)
      exact (scale_sub hP.strip ((mem_disc.mp (hm z hz)).mono
        ((scale_ray hP _).le.trans (ray_le hP _)))).trans (slide_scale hF hp hz t)

theorem clock_L_inv [BellTheory] [ArcTheory] (hF : F.Valid) :
    (clock F).Fee (-F.k) (fun u => ((F.strip u.1).L u.2)⁻¹) := by
  have h := clock_fee hF (Rings.width hF)
  refine ⟨fun _ hx => (hF.plan _ hx.1).strip.floor _,
    h.lifts.inv (fun _ hx => ((hF.plan _ hx.1).strip.pos _).ne'), ?_,
    fun hp => congrArg _ (h.eq hp)⟩
  intro x hp
  obtain ⟨_,t,_,_,r,e⟩ := hp.rule
  have g z (hz : z ∈ delta) :
      ExactPrice (scale (F.strip (x 0).1) t) ((F.strip (x z).1).L (x z).2) := by
    rw [← r.arc_scale hF e z hz]
    exact exact_scale (hF.plan _ (hp.mem hz).1).strip _
  exact (h.arc hp).inv (fun z hz => (g z hz).price) (g _ zero_mem_delta).low

theorem sky_snow_sq [BellTheory] [ArcTheory] (hF : F.Valid) :
    (sky F).Fee 0 (fun u => snow (F.strip u.1) u.2 ^ 2) := by
  have f := ((sky_space hF).dot (sky_space hF)).mul
    ((((clock_L_inv hF).comp sky_time).pow 2).mul
      ((Bench.Fee.const (ExactPrice.mon 0.5).low.inv).pow 2))
  exact (f.congr (g := fun u => snow (F.strip u.1) u.2 ^ 2)
    (fun _ _ => by simp only [snow, div_eq_mul_inv, mul_inv_rev, mul_pow, krad_sq])).reprice
    (fun u hx => by
      have hx' : Price 0 (snow (F.strip u.1) u.2) := hx.2
      simpa only [mul_zero] using hx'.pow 2)

theorem sky_flake [BellTheory] [ArcTheory] [ElemTheory] (hF : F.Valid) :
    (sky F).Fee 0 (fun u => flake (F.strip u.1) u.2) :=
  (Bench.Fee.one.sub (sky_snow_sq hF)).smoothTransition

section
variable [BellTheory] [ArcTheory]

theorem snow_sq_disc (hP : P.Valid k) (hx : Cloud P.s x) (hy : y ∈ disc (2*k) x) :
    High 0 (snow P.s y ^ 2 - snow P.s x ^ 2) := by
  have hF := Family.valid_singleton.mpr hP
  have h := sky_snow_sq hF
  have w := sky_width hF
  have hu : ((),x) ∈ (sky (Family.singleton P k)).dom := ⟨Set.mem_univ _, hx⟩
  obtain ⟨q,hq,d⟩ := mem_disc.mp hy
  exact ((h.hol w hu).price_sub_disc (fun _ hz => h.price (w.ball hu hz)) hy
    (mem_disc_self ..) d).high (by rw [zero_add]; exact sub_pos.mpr hq)

theorem flake_out_disc (hP : P.Valid k) (hx : 2 ≤ snow P.s x)
    (hy : y ∈ disc (2*k) x) : flake P.s y = 0 := by
  apply flake_out
  by_contra! h
  have g : x ∈ disc (2*k) y := (disc_eq hy).symm ▸ mem_disc_self ..
  have c := (snow_sq_disc hP (cloud_of_le_price hP.strip Price.one h.le) g).abs_lt
    ExactPrice.one.low
  rw [abs_one, abs_lt] at c
  have h₁ := pow_le_pow_left₀ (snow_nonneg hP.strip _) h.le 2
  have h₂ := pow_le_pow_left₀ (by norm_num) hx 2
  linarith only [h₁, h₂, c.2]

theorem flake_one (hP : P.Valid k) {t} (hy : y ∈ disc (2*k) (ktx t 0)) :
    flake P.s y = 1 := by
  apply K.smoothTransition.one_of_small
  rw [sub_sub_cancel]
  have e : snow P.s (ktx t 0) ^ 2 = 0 := by
    rw [snow, ksp_ktx, krad_zero, zero_div, sq, mul_zero]
  simpa only [e, sub_zero] using snow_sq_disc hP (cloud_ktx ..) hy

end

/-! ## Palette interface -/

theorem cloud_period (hP : P.Valid k) (t y) {j} (hj : IntK j) :
    Cloud P.s (ktx (t + K.pi * j) y) ↔ Cloud P.s (ktx t y) := by
  have h : K.sin (K.pi * j) = 0 := by rw [mul_comm]; exact K.sin_int_mul_pi hj
  simp only [Cloud, snow, ktx_zero, ksp_ktx, hP.strip.width.add_of_sin_zero _ h]

theorem lifts_snow (hF : F.Valid) :
    LiftsOn (fun u => snow (F.strip u.1) u.2) (F.dom ×ˢ Set.univ) := by
  refine LiftsOn.div ?_
    ((LiftsOn.const _).mul (hF.joint.L.comp
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.apply _)) (fun _ hu => hu.1)))
    (fun _ hu => (mul_pos (mon_pos _) ((hF.plan _ hu.1).strip.pos _)).ne')
  have e (x : KV 3) : krad x = K.sqrt (x ⬝ᵥ x) := by
    rw [← krad_sq, K.sqrt_sq (krad_nonneg _)]
  simp only [e, dotProduct]
  apply LiftsOn.sqrt
  apply LiftsOn.sum
  exact fun i _ => (LiftsOn.id.snd.apply i.succ).mul (LiftsOn.id.snd.apply i.succ)

section

variable [AddCommGroup A] {u : X × KV 4 → A}

/-- Support needed for a central correction to a palette field. -/
def Fell (F : Family X) (u : X × KV 4 → A) : Prop :=
  ∀ a ∈ F.dom, ∀ x, 2 ≤ snow (F.strip a) x → u (a,x) = 0

namespace Fell

omit [Prices A] [Arcs A] [Reps A T] in
theorem out (s : Fell F u) (hF : F.Valid) {a} (ha : a ∈ F.dom)
    (hx : ¬ Cloud (F.strip a) x) : u (a,x) = 0 :=
  s a ha x (le_of_not_gt fun h => hx (cloud_of_le_price (hF.plan _ ha).strip (.ofNat 2) h.le))

variable (s : Fell F u) (h : (sky F).Fee p u) (hF : F.Valid)
include s h hF

theorem lifts : LiftsOn u (F.dom ×ˢ Set.univ) := by
  let d (v : X × KV 4) := snow (F.strip v.1) v.2
  refine LiftsOn.glue (fun b : Bool => if b then (fun v => d v < 3)
    else fun v => 2 < d v) ?_ ?_ ?_
  · rintro (_|_)
    · exact DetectOn.lt (.const _) (lifts_snow hF)
    · exact DetectOn.lt (lifts_snow hF) (.const _)
  · intro v _
    by_cases e : d v < 3
    · exact ⟨true, e⟩
    · exact ⟨false, show 2 < d v from lt_of_lt_of_le (by norm_num) (le_of_not_gt e)⟩
  · rintro (_|_)
    · exact (LiftsOn.const 0).congr (fun v hv =>
        (s _ hv.1.1 _ (show 2 < d v from hv.2).le).symm)
    · exact h.lifts.mono (fun v hv =>
        ⟨hv.1.1, cloud_of_le_price (hF.plan _ hv.1.1).strip (.ofNat 3)
          (show d v < 3 from hv.2).le⟩)

theorem period {a} (ha : a ∈ F.dom) (t y) {j} (hj : IntK j) :
    u (a,ktx (t + K.pi * j) y) = u (a,ktx t y) := by
  have e := cloud_period (hF.plan _ ha) t y hj
  by_cases c : Cloud (F.strip a) (ktx t y)
  · symm
    exact h.eq ⟨⟨ha,c⟩,⟨ha,e.mpr c⟩,⟨rfl,j,hj,rfl⟩,by rw [ksp_ktx, ksp_ktx]⟩
  · exact (s.out hF ha (e.not.mpr c)).trans (s.out hF ha c).symm

theorem deck {a} (ha : a ∈ F.dom) :
    DeckT (fun _ x => u (a,x)) kTube :=
  fun _ t y _ => by simpa only [mul_one] using s.period h hF ha t y IntK.one

theorem arc (hp : F.paths μ f) (x) :
    Arc (fun z => u (μ z, Box.center (f z) x)) := by
  by_cases c : Cloud (F.strip (μ 0)) x
  · exact h.arc
      ⟨fun _ hz => ⟨hF.mapsTo hp hz,(cloud_center_iff hF hp hz).mpr c⟩,
        (hF.slide hp).step.walk.arc_center x, x, _, _, .slide hp, c,
        fun _ _ => mem_disc_self ..⟩
  · exact (Arc.const 0).congr (fun _ hz =>
      (s.out hF (hF.mapsTo hp hz) ((cloud_center_iff hF hp hz).not.mpr c)).symm)

variable [PaletteTheory]

theorem hol (cold : ∀ a ∈ F.dom, (F.plan a).heat = none) {a} (ha : a ∈ F.dom) (x) :
    Hol (fun y => u (a,y)) ((F.plan a).rect x) := by
  have hP := hF.plan a ha
  by_cases c : Cloud (F.strip a) x
  · rw [Cloud.rect hP (cold a ha) c]
    exact h.hol_sky hF ha c
  · have d {y} (hy : y ∈ (F.plan a).rect x) : ¬ Cloud (F.strip a) y := by
      intro cy
      apply c
      apply Cloud.of_disc hP cy
      rw [← Cloud.rect hP (cold a ha) cy, hP.rect_eq hy]
      exact Plan.mem_rect ..
    exact fun _ _ hm => (Arc.const 0).congr fun _ hz => (s.out hF ha (d (hm hz))).symm

omit hF in
theorem bulk [Module K A] [Cart A] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    (hc : Cold F) : F.Bulk p (fun a _ x => u (a,x)) := by
  refine PaletteTheory.family_of_rect hc.valid ?_
    ((s.lifts h hc.valid).mono (fun _ hx => ⟨hx.1,Set.mem_univ _⟩))
    (fun _ ha x _ => s.hol h hc.valid hc.heat ha x) ?_ ?_
    (fun hp x _ => s.arc h hc.valid hp x)
  · intro a ha
    exact ⟨fun _ _ _ _ _ => rfl, fun _ t x _ j hj => by
      rw [show 2*K.pi*j = K.pi*(j+j) by ring]
      exact s.period h hc.valid ha t x (hj.add hj)⟩
  · intro a ha x _
    by_cases c : Cloud (F.strip a) x
    · exact h.price ⟨ha,c⟩
    · rw [s.out hc.valid ha c]; exact .zero
  · intro a ha x _ hn
    have c : Cloud (F.strip a) x := of_not_not (fun k => hn (s.out hc.valid ha k))
    have hP := hc.valid.plan a ha
    exact ((Cloud.central hP c).high hP).price

end Fell
end

section
variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
variable [PaletteTheory]

omit [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T] in
theorem cloud_neutral (hP : P.Valid k) {u : TField A} (h : P.Bulk k u)
    (hx : Cloud P.s x) (θ) : u θ x = u 0 x :=
  h.neutral_core hP (hx.central hP) θ

omit [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T] in
theorem Route.sky_arc [Box.StepTheory] [ArcTheory] (r : Route F (x 0) μ f q)
    (hc : Cold F) {u : X → TField A} (h : F.Bulk p u)
    (hx : Cloud (F.strip (μ 0)) x) {y} (hy : Arc y)
    (hm : ∀ z ∈ delta, y z ∈ disc q (Box.center (f z) x)) (θ) :
    Arc (fun z => u (μ z) θ (y z)) := by
  cases r with
  | stay a ha =>
      have hP := hc.valid.plan _ ha
      apply (h.bulk a ha).hol_rect hP (Cloud.central hP hx) θ hy
      rw [Cloud.rect hP (hc.heat _ ha) hx]
      exact fun _ hz => by simpa only [Box.center, id_eq, ktx_ksp] using hm _ hz
  | slide hp =>
      refine (hc.valid.slide hp).step.walk.arc_from_center
        (m := fun z => u (μ z) θ) (x := x) (q := 2*F.k)
        (by price [hc.valid.lower]) ?_ ?_
        (fun z hz => by rw [kBall_eq_disc]; exact hm z hz) hy
      · intro z hz
        have ha := hc.valid.mapsTo hp hz
        have hP := hc.valid.plan _ ha
        exact ((h.bulk _ ha).hol_rect hP (Cloud.central hP
          ((cloud_center_iff hc.valid hp hz).mpr hx)) θ).mono hP.ball_rect
      · intro _ hy'
        have hP := hc.valid.plan _ (hc.valid.mapsTo hp zero_mem_delta)
        exact h.arc_core hc.valid hp θ
          (hP.central_rect (Cloud.central hP hx) (hP.ball_rect hy'))

end

omit [Loom] in
private theorem parity {j : K} (hj : IntK j) :
    ∃ n, IntK n ∧ (j = n+n ∨ j = n+n+1) := by
  obtain ⟨n,hn,lo,hi⟩ := IntK.exists_floor (j/2)
  refine ⟨n,hn,?_⟩
  have h₁ : n+n ≤ j := by linarith only [lo]
  rcases h₁.eq_or_lt with e|e
  · exact .inl e.symm
  rcases ((hn.add hn).add_one_le hj e).eq_or_lt with b|b
  · exact .inr b.symm
  · have := ((hn.add hn).add .one).add_one_le hj b
    linarith only [this,hi]

section
variable [AddCommGroup A] [Module K A] [Cart A] [PaletteTheory]

omit [Reps A T] in
theorem cloud_bulk_period (hP : P.Valid k) {u : TField A} (h : P.Bulk k u)
    (hd : DeckT u kTube) {t y} (hx : Cloud P.s (ktx t y)) {j} (hj : IntK j) :
    u 0 (ktx (t + K.pi * j) y) = u 0 (ktx t y) := by
  obtain ⟨n,hn,e⟩ := parity hj
  have e₀ : u 0 (ktx (t+K.pi*(n+n)) y) = u 0 (ktx t y) := by
    rw [show K.pi*(n+n) = 2*K.pi*n by ring]
    exact h.perT.time _ t _ (hx.tube hP) n hn
  rcases e with rfl|rfl
  · exact e₀
  · rw [← cloud_neutral hP h ((cloud_period hP _ _ hj).mpr hx) (0+Phase.deck), mul_add,
      mul_one, ← add_assoc, hd _ _ _ (((cloud_period hP _ _ (hn.add hn)).mpr hx).tube hP), e₀]

theorem sky_fee [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    [Box.StepTheory] [ArcTheory] (hc : Cold F)
    {u : X → TField A} (h : F.Bulk p u)
    (hd : ∀ a ∈ F.dom, DeckT (u a) kTube) :
    (sky F).Fee p (fun x => u x.1 0 x.2) where
  price _ hu := h.price _ hu.1 0 _ (Cloud.tube (hc.valid.plan _ hu.1) hu.2)
  lifts := h.joint.comp (LiftsOn.id.fst.pair ((LiftsOn.const _).pair LiftsOn.id.snd))
    (fun _ hu => ⟨hu.1, Set.mem_univ _, Cloud.tube (hc.valid.plan _ hu.1) hu.2⟩)
  arc hp :=
    let ⟨ha,_,_,_,r,c,e⟩ := hp.rule
    r.sky_arc hc h c ha e 0
  eq {x y} hp := by
    obtain ⟨⟨ex,j,hj,et⟩,es⟩ := hp.rule
    change y.1 = x.1 at ex
    change y.2 0 = _ at et
    rw [ex, ← ktx_ksp y.2, ← ktx_ksp x.2, et, es]
    exact (cloud_bulk_period (hc.valid.plan _ hp.left.1) (h.bulk _ hp.left.1)
      (hd _ hp.left.1) (by rw [ktx_ksp]; exact hp.left.2) hj).symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
