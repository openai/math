module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pad
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex

/-!
# Pages of a symbol calculus

On a pad, identify moderate symbols differing negligibly; this lets us
rewrite long algebraic identities in ordinary mathematics, while tracking
errors at finite depths via a filtration. Operations are typically
linear or bilinear with growth control. So we also have an easy calculus
of expansions along sample values tending to zero (`Track`).

* `Has`: interface to representatives.
* `Bd`: filtration, equivalent to `OK` on any good representative.
* `Arr`, `Pairing`: operations on representatives with estimates and
  linearity properties. To descend them to pages (coercion to function),
  use an arbitrary representative and check compatibility with `Has`;
  thereby derive the algebraic properties we want to rewrite with.
* `⋅₀`: point product with the typed multiplication conventions of
  the stencil API.

A page `Q` can be interpreted via any moderate representative. For reducing
a statement to representatives, `pages` recurses by the operations and
emits the negligibility or growth goal (preferring local representative
hypotheses at the leaves). Use `est` also for propagating
estimates or expansions at page level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

public section
noncomputable section
open scoped Dominance Est

section
namespace Pad
open scoped Price

open Filter Topology

variable {K : Scale} {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Axes X ι] [Fintype ι] {R : Pad K X ι}
    {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m n d : ℝ} {f g h : ℋ (X → E)}

section
open scoped EvRW

-- Keep uniform assumptions, in particular the axis Fintype instance.
-- Thus Q also requires them (via the setoid); simplifies instance APIs
-- on Q and makes it convenient to freely use the full Pad calculus.

set_option linter.unusedSectionVars false

@[expose] def Like (R : Pad K X ι) (f g : ℋ (X → E)) : Prop :=
  R.Negl (fun x => f x - g x)

theorem Like.refl : R.Like f f := by
  intro x _; simp only [sub_self]; dominance

theorem Like.symm (a : R.Like f g) : R.Like g f :=
  fun x hx m => by simpa using (a x hx m).neg

theorem Like.trans (a : R.Like f g) (b : R.Like g h) : R.Like f h :=
  fun x hx m => by simpa using (a x hx m).add (b x hx m)

theorem Like.of_eq (a : ∀ x : ℋ X, R.cell x → Ev (f x = g x)) :
    R.Like f g := by
  intro x hx
  evrw [a x hx]
  simp only [sub_self]
  dominance

end

section

variable (R E)

private def relation : Setoid { f : ℋ (X → E) // R.Modt f } where
  r a b := R.Like a.val b.val
  iseqv := ⟨fun _ => .refl, Like.symm, Like.trans⟩

/-- A page on R, valued in E. -/
def Q := Quotient (relation R E)

end

namespace Q

def get (a : R.Q E) : ℋ (X → E) := (Quotient.out a).val

/-- A moderate representative (not just agreement modulo negligible:
need derivative control). -/
@[estimate a -f]
def Has (a : R.Q E) (f : ℋ (X → E)) : Prop :=
  ∃ hf : R.Modt f, Quotient.mk _ ⟨f, hf⟩ = a

open Classical in
/-- Build a page; correct for moderate input. -/
def make (R : Pad K X ι) (f : ℋ (X → E)) : R.Q E :=
  if h : R.Modt f then Quotient.mk _ ⟨f, h⟩
  else Quotient.mk _ ⟨fun _ => 0, ⟨0, .zero⟩⟩

/-- Filtration. -/
@[estimate a -m]
def Bd (a : R.Q E) (m : ℝ) : Prop := R.OK m a.get

variable {a b : R.Q E}

@[est low]
theorem has_get (a : R.Q E) : a.Has a.get :=
  ⟨(Quotient.out a).property, Quotient.out_eq _⟩

theorem Has.modt (ha : a.Has f) : R.Modt f := ha.fst

theorem modt (a : R.Q E) : R.Modt a.get := a.has_get.modt

@[est]
theorem has_make (hf : R.Modt f) : (make R f).Has f := by
  exact ⟨hf, by simp [make, hf]⟩

theorem Has.eq_iff (ha : a.Has f) (hb : b.Has g) : a = b ↔ R.Like f g := by
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, rfl⟩ := hb
  exact Quotient.eq

theorem Has.eq (ha : a.Has f) (hb : b.Has g) (h : R.Like f g) : a = b :=
  (ha.eq_iff hb).mpr h

theorem Has.like (ha : a.Has f) (hb : b.Has g) (h : a = b) : R.Like f g :=
  (ha.eq_iff hb).mp h

theorem Has.switch (ha : a.Has f) (hg : R.Modt g) (h : R.Like f g) : a.Has g :=
  (ha.eq (has_make hg) h).symm ▸ has_make hg

theorem Has.ok (ha : a.Has f) (hb : a.Bd m) : R.OK m f :=
  OK.like hb ha.modt (a.has_get.like ha rfl)

theorem Has.bd (ha : a.Has f) (hb : R.OK m f) : a.Bd m :=
  hb.like a.modt (ha.like a.has_get rfl)

theorem exists_bd (a : R.Q E) : ∃ m, a.Bd m := a.modt

@[est_weaken]
theorem Bd.mono (ha : a.Bd m) (hm : m ≤ n) : a.Bd n :=
  OK.mono ha hm

theorem Has.bd_iff (ha : a.Has f) : a.Bd m ↔ R.OK m f := ⟨ha.ok, ha.bd⟩

theorem Has.congr (ha : a.Has f)
    (h : ∀ x : ℋ X, R.cell x → Ev (f x = g x)) :
    a.Has g := by
  obtain ⟨_, hf⟩ := ha.modt
  exact ha.switch (hf.congr fun x hx => (h x hx).mono Eq.symm).modt
    (Like.of_eq h)

theorem Bd.reframe (h : a.Bd m) (e : a = b) (d : m ≤ n) : b.Bd n :=
  e ▸ h.mono d

meta section
open Lean Elab Tactic Meta

scoped elab &"skip_nonpage" : tactic => do
  let t ← getMainTarget
  if t.isAppOf ``Has then failure

/-- Rewrite one page equality or bound to a statement on representatives.
Arguments as to `est` (for the side goals specifying representatives). -/
scoped syntax &"pages" (ppSpace "[" term,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| pages $[[$facts,*]]? $[$loc]?) =>
    `(tactic|
      (first | rewrite [Has.eq_iff] $[$loc]? | rewrite [Has.bd_iff] $[$loc]?) <;>
        (first | skip_nonpage | est $[[$facts,*]]?))

/-- Prove page equality by proving equality at points. -/
scoped macro &"leafwise" : tactic =>
  `(tactic| (pages; apply Like.of_eq; intro _ _; apply Ev.all; intro; try dsimp only))

end

/-! ## Additive operations -/

instance : Zero (R.Q E) := ⟨make R (fun _ => 0)⟩
instance : Add (R.Q E) :=
  ⟨fun a b => make R (fun x => a.get x + b.get x)⟩
instance : Neg (R.Q E) := ⟨fun a => make R (fun x => -a.get x)⟩

@[est]
theorem Has.zero : (0 : R.Q E).Has (fun _ => 0) :=
  has_make ⟨0, .zero⟩

@[est]
theorem Has.add (ha : a.Has f) (hb : b.Has g) :
    (a + b).Has (fun x => f x + g x) := by
  obtain ⟨_, hu⟩ := a.exists_bd
  obtain ⟨_, hv⟩ := b.exists_bd
  apply (has_make (OK.addMax hu hv).modt).switch
  · exact ((ha.ok hu).addMax (hb.ok hv)).modt
  · intro x hx r
    simpa only [add_sub_add_comm] using
      (a.has_get.like ha rfl x hx r).add (b.has_get.like hb rfl x hx r)

@[est]
theorem Has.neg (ha : a.Has f) : (-a).Has (fun x => -f x) := by
  obtain ⟨_, hu⟩ := a.exists_bd
  apply (has_make (OK.neg hu).modt).switch (ha.ok hu).neg.modt
  intro x hx r
  simpa [sub_eq_add_neg, add_comm] using (a.has_get.like ha rfl x hx r).neg

instance : AddCommGroup (R.Q E) where
  add_assoc _ _ _ := by leafwise; exact add_assoc _ _ _
  zero_add _ := by leafwise; exact zero_add _
  add_zero _ := by leafwise; exact add_zero _
  add_comm _ _ := by leafwise; exact add_comm _ _
  neg_add_cancel _ := by leafwise; exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

@[est]
theorem Has.sub (ha : a.Has f) (hb : b.Has g) :
    (a - b).Has (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem bd_zero : (0 : R.Q E).Bd m := Has.zero.bd .zero

@[est]
theorem Bd.neg (ha : a.Bd m) : (-a).Bd m := by pages; exact OK.neg ha

theorem Bd.add (ha : a.Bd m) (hb : b.Bd m) : (a + b).Bd m := by pages; exact OK.add ha hb
theorem Bd.sub (ha : a.Bd m) (hb : b.Bd m) : (a - b).Bd m := by pages; exact OK.sub ha hb

@[est]
theorem Bd.addMax (ha : a.Bd m) (hb : b.Bd n) : (a + b).Bd (max m n) :=
  (ha.mono (le_max_left ..)).add (hb.mono (le_max_right ..))

@[est]
theorem Bd.subMax (ha : a.Bd m) (hb : b.Bd n) : (a - b).Bd (max m n) :=
  (ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))

theorem Has.zero_iff (ha : a.Has f) : a = 0 ↔ R.Negl f := by
  rw [ha.eq_iff Has.zero]
  simp [Like]

theorem separated (h : ∀ m, a.Bd m) : a = 0 :=
  a.has_get.zero_iff.mpr fun _ hx m => (a.has_get.ok (h m)).cost _ hx

theorem improve (d : ℝ) (hd : 0 < d)
    (h : ∀ n : ℝ, a.Bd n → a.Bd (max m (n - d))) :
    a.Bd m := by
  obtain ⟨n, hn⟩ := a.exists_bd
  have hi (i : ℕ) : a.Bd (max m (n - d * i)) := by
    induction i with
    | zero => exact hn.mono (by simp)
    | succ i ih => exact (h _ ih).mono (by push_cast; price)
  obtain ⟨i, _, he⟩ := late n m hd 0
  exact (hi i).mono (max_le le_rfl he)

theorem vanish (d : ℝ) (hd : 0 < d)
    (h : ∀ n : ℝ, a.Bd n → a.Bd (n - d)) : a = 0 :=
  separated fun _ => improve d hd fun n hn => (h n hn).mono (le_max_right ..)

end Q

/-! ## Lifting operations -/

variable {Y κ Z μ : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y κ] [Fintype κ] {S : Pad K Y κ}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z μ] [Fintype μ] {T : Pad K Z μ}

section
variable {a b : R.Q E}

section

variable (R S T E F G)

-- Include Fintype: used for Q, the coercion target.
-- Parameter order (e.g. Arr R E F S d) follows section variables.

/-- A linear operation with order estimate, specified at representative level.
Linearity on moderate inputs need only hold modulo negligible error (e.g.
derivative: linearity is only on differentiable inputs at each point).
We ask the scaling rule against any scalar; only need it for moderate scalar. -/
structure Arr [Fintype ι] [Fintype κ] (d : ℝ) where
  fn : ℋ ((X → E) → Y → F)
  ok {f : ℋ (X → E)} {m : ℝ} : R.OK m f → S.OK (m + d) (fn f)
  diff {f g : ℋ (X → E)} : R.Modt f → R.Modt g → S.Like (fn (f - g)) (fn f - fn g)
  scale (t : ℋ ℝ) {f : ℋ (X → E)} : R.Modt f → S.Like (fn (t • f)) (t • fn f)

/-- Bilinear operation with order estimate. For convenience we only treat
operations that are exactly bilinear on representatives even out of regime. -/
structure Pairing [Fintype ι] [Fintype κ] [Fintype μ] where
  fn : ℋ ((X → E) → (Y → F) → Z → G)
  ok {f : ℋ (X → E)} {u : ℋ (Y → F)} {m n : ℝ} :
    R.OK m f → S.OK n u → T.OK (m + n) (fn f u)
  diff_left [Cur] (f g : X → E) (u : Y → F) : fn (f - g) u = fn f u - fn g u
  diff_right [Cur] (f : X → E) (u v : Y → F) : fn f (u - v) = fn f u - fn f v
  scale_left [Cur] (t : ℝ) (f : X → E) (u : Y → F) : fn (t • f) u = t • fn f u
  scale_right [Cur] (t : ℝ) (f : X → E) (u : Y → F) : fn f (t • u) = t • fn f u

end

namespace Arr

variable (D : Arr R E F S d)

def apply : R.Q E → S.Q F := fun a => Q.make S (D.fn a.get)

instance : CoeFun (Arr R E F S d) (fun _ => R.Q E → S.Q F) := ⟨apply⟩

theorem modt (hf : R.Modt f) : S.Modt (D.fn f) := by
  obtain ⟨_, hf⟩ := hf
  exact (D.ok hf).modt

theorem like (hf : R.Modt f) (hg : R.Modt g) (he : R.Like f g) :
    S.Like (D.fn f) (D.fn g) := by
  intro x hx e
  have hs : R.OK (e - d) (f - g) := (hf.sub hg).of_negl he
  have ha : S.OK e (D.fn (f - g)) := (D.ok hs).mono (by price)
  have hb := ha.like ((D.modt hf).sub (D.modt hg)) (D.diff hf hg)
  exact hb.cost x hx

@[est]
theorem has (ha : a.Has f) : (D a).Has (D.fn f) :=
  (Q.has_make (D.modt a.modt)).switch (D.modt ha.modt)
    (D.like a.modt ha.modt (a.has_get.like ha rfl))

@[est]
theorem bd (ha : a.Bd m) : (D a).Bd (m + d) :=
  (D.has a.has_get).bd (D.ok (a.has_get.ok ha))

theorem sub : D (a - b) = D a - D b :=
  (D.has (a.has_get.sub b.has_get)).eq ((D.has a.has_get).sub (D.has b.has_get))
    (D.diff a.modt b.modt)

theorem zero : D 0 = 0 := by
  simpa using D.sub (a := 0) (b := 0)

theorem add : D (a + b) = D a + D b := by
  rw [← sub_eq_iff_eq_add, ← D.sub, add_sub_cancel_right]

theorem neg : D (-a) = -D a := by
  simpa [D.zero] using D.sub (a := 0) (b := a)

theorem sum {J : Type} (s : Finset J) (v : J → R.Q E) :
    D (∑ i ∈ s, v i) = ∑ i ∈ s, D (v i) := by
  let L : R.Q E →+ S.Q F := ⟨⟨D, D.zero⟩, fun _ _ => D.add⟩
  exact map_sum L v s

end Arr

namespace Pairing

variable (B : Pairing R E F G S T) {c c' : S.Q F} {u v : ℋ (Y → F)}

def apply : R.Q E → S.Q F → T.Q G := fun a c => Q.make T (B.fn a.get c.get)

instance : CoeFun (Pairing R E F G S T) (fun _ => R.Q E → S.Q F → T.Q G) := ⟨apply⟩

-- View in either slot as an arrow on representatives,
-- giving the descent proof and also linearity on pages.

private def inLeft (hu : S.OK n u) : Arr R E G T n where
  fn f := B.fn f u
  ok hf := B.ok hf hu
  diff _ _ := .of_eq (fun _ _ => Ev.all (by intro; rw [B.diff_left]))
  scale _ _ _ := .of_eq (fun _ _ => Ev.all (by intro; rw [B.scale_left]))

private def inRight (hf : R.OK m f) : Arr S F G T m where
  fn := B.fn f
  ok hu := (B.ok hf hu).mono (by price)
  diff _ _ := .of_eq (fun _ _ => Ev.all (by intro; rw [B.diff_right]))
  scale _ _ _ := .of_eq (fun _ _ => Ev.all (by intro; rw [B.scale_right]))

theorem modt (hf : R.Modt f) (hu : S.Modt u) : T.Modt (B.fn f u) := by
  obtain ⟨_, hf⟩ := hf
  exact (B.inRight hf).modt hu

theorem like (hf : R.Modt f) (hg : R.Modt g) (hu : S.Modt u) (hv : S.Modt v)
    (hx : R.Like f g) (hy : S.Like u v) : T.Like (B.fn f u) (B.fn g v) := by
  obtain ⟨_, hu'⟩ := hu
  obtain ⟨_, hg'⟩ := hg
  exact ((B.inLeft hu').like hf hg'.modt hx).trans
    ((B.inRight hg').like hu'.modt hv hy)

@[est]
theorem has (ha : a.Has f) (hc : c.Has u) : (B a c).Has (B.fn f u) :=
  (Q.has_make (B.modt a.modt c.modt)).switch (B.modt ha.modt hc.modt)
    (B.like a.modt ha.modt c.modt hc.modt (a.has_get.like ha rfl) (c.has_get.like hc rfl))

@[est]
theorem bd (ha : a.Bd m) (hc : c.Bd n) : (B a c).Bd (m + n) :=
  (B.has a.has_get c.has_get).bd (B.ok (a.has_get.ok ha) (c.has_get.ok hc))

-- With arbitrary choice of order for the known slot (only need algebra).
-- Application on pages coincides definitionally with B.

private def inLeftQ (c : S.Q F) := B.inLeft c.modt.choose_spec

private def inRightQ (a : R.Q E) := B.inRight a.modt.choose_spec

theorem add_left : B (a + b) c = B a c + B b c := (B.inLeftQ c).add

theorem sub_left : B (a - b) c = B a c - B b c := (B.inLeftQ c).sub

theorem zero_left : B 0 c = 0 := (B.inLeftQ c).zero

theorem neg_left : B (-a) c = -B a c := (B.inLeftQ c).neg

theorem add_right : B a (c + c') = B a c + B a c' := (B.inRightQ a).add

theorem sub_right : B a (c - c') = B a c - B a c' := (B.inRightQ a).sub

theorem zero_right : B a 0 = 0 := (B.inRightQ a).zero

theorem neg_right : B a (-c) = -B a c := (B.inRightQ a).neg

variable {J : Type}

theorem sum_left (s : Finset J) (v : J → R.Q E) (c : S.Q F) :
    B (∑ i ∈ s, v i) c = ∑ i ∈ s, B (v i) c :=
  (B.inLeftQ c).sum ..

theorem sum_right (s : Finset J) (a : R.Q E) (v : J → S.Q F) :
    B a (∑ i ∈ s, v i) = ∑ i ∈ s, B a (v i) :=
  (B.inRightQ a).sum ..

end Pairing

end

/-! ## A few operations -/

namespace Q

@[expose] def clm (A : E →L[ℝ] F) : Arr R E F R 0 where
  fn f x := A (f x)
  ok := fun hf => (hf.clm A).mono (by price)
  diff := fun _ _ => Like.of_eq fun _ _ => Ev.all (map_sub A _ _)
  scale := fun t _ _ => .of_eq (fun _ _ => Ev.all (map_smul A _ _))

@[expose] def D (i : ι) : Arr R E E R (R.cap i) where
  fn := pd i
  ok := fun hf => hf.pd i
  scale := by
    rintro t f ⟨_, hf⟩
    refine Like.of_eq fun x hx => ?_
    evt [(hf x hx).uc 1 le_top] with h
    exact pds_clm (t • ContinuousLinearMap.id ℝ E) [i] h
  diff := by
    rintro f g ⟨_, hf⟩ ⟨_, hg⟩
    refine Like.of_eq fun x hx => ?_
    evt [(hf x hx).uc 1 le_top, (hg x hx).uc 1 le_top] with hf hg
    exact pds_sub [i] hf hg

theorem uc (a : R.Q E) {x : ℋ X} (hx : R.cell x) : UCAt ⊤ a.get x := by
  obtain ⟨_, ha⟩ := a.modt
  exact (ha _ hx).uc

theorem D_comm (i j : ι) (a : R.Q E) : D i (D j a) = D j (D i a) := by
  pages
  refine Like.of_eq fun x hx => ?_
  evt [a.uc hx 2 le_top] with h
  exact pd_comm i j h

theorem D_clm (i : ι) (A : E →L[ℝ] F) (a : R.Q E) :
    D i (clm A a) = clm A (D i a) := by
  pages
  refine Like.of_eq fun x hx => ?_
  evt [a.uc hx 1 le_top] with h
  exact pds_clm A [i] h

def const (R : Pad K X ι) (v : E) : R.Q E := make R (fun _ => v)

@[est]
theorem has_const (v : E) : (const R v).Has (fun _ => v) :=
  has_make ⟨0, .const (by dominance)⟩

@[est]
theorem bd_const (v : E) : (const R v).Bd 0 := by pages; exact .const (by dominance)

theorem D_const (v : E) (i : ι) : D i (const R v) = 0 := by
  leafwise
  simp [D, pd]

end Q

/-! ## Scaling and rays -/

/-- Scaling (by a real scalar independent of the spatial argument). -/
@[expose] def push {t : ℋ ℝ} (ht : K.Bd d t) : Arr R E E R d where
  fn f := t • f
  ok := fun hf => ((OK.const ht).smul hf).mono (by price)
  diff := fun _ _ => Like.of_eq fun _ _ => Ev.all (smul_sub ..)
  scale := fun _ _ _ => Like.of_eq fun _ _ => Ev.all (smul_comm ..)

open scoped Q

theorem Q.double_inj {u v : R.Q E} (h : u + u = v + v) : u = v := by
  have hh := K.const_bd (2⁻¹ : ℝ)
  have he (w : R.Q E) : push hh (w + w) = w := by
    leafwise
    dsimp only [push, Pi.smul_apply]
    rw [← two_smul ℝ, smul_smul]
    norm_num
  simpa only [he] using congrArg (push hh) h

variable {t : ℋ ℝ} {u : R.Q E} {v : S.Q F}

theorem Arr.push (A : Arr R E F S m) (ht : K.Bd d t) :
    A (push ht u) = push ht (A u) := by
  pages
  exact A.scale t u.modt

theorem Pairing.push_left (B : Pairing R E F G S T) (ht : K.Bd d t) :
    B (push ht u) v = push ht (B u v) := by
  pages
  exact Like.of_eq fun x _ => Ev.all (congrFun (B.scale_left ..) x)

theorem Pairing.push_right (B : Pairing R E F G S T) (ht : K.Bd d t) :
    B u (push ht v) = push ht (B u v) := by
  pages
  exact Like.of_eq fun x _ => Ev.all (congrFun (B.scale_right ..) x)

/-- Scale by `K ^ m`. -/
@[expose] def boost (m : ℝ) : Arr R E E R m :=
  push (t := fun [Cur] => K.val ^ m) (by dominance)

theorem boost_add (m n : ℝ) : boost (m + n) u = boost m (boost n u) := by
  leafwise
  simp [boost, push, Real.rpow_add K.pos, smul_smul]

theorem boost_zero : boost 0 u = u := by
  leafwise
  simp [boost, push]

theorem Arr.boost (A : Arr R E F S m) (d : ℝ) :
    A (boost d u) = boost d (A u) := A.push _

theorem Pairing.boost_left (B : Pairing R E F G S T) (d : ℝ) :
    B (boost d u) v = boost d (B u v) := B.push_left _

theorem Pairing.boost_right (B : Pairing R E F G S T) (d : ℝ) :
    B u (boost d v) = boost d (B u v) := B.push_right _

/-- Sample an arc at powers, indexed by negative or zero exponent. -/
abbrev Ray := { r : ℝ // r ≤ 0 }

/-- First order expansion along powers. Allows any finite losses in
the quadratic remainder (still determines both coefficients since we
can use arbitrarily tiny powers). -/
@[estimate a -u -u', expose]
def Track (a : Ray → R.Q E) (u u' : R.Q E) : Prop :=
  ∃ b : ℝ, ∀ r : Ray, (a r - (u + boost r.val u')).Bd (b + 2 * r.val)

namespace Track

variable {a b : Ray → R.Q E} {u' w w' : R.Q E}

theorem uniq_zero (ha : Track (fun _ => 0) u u') : u = 0 ∧ u' = 0 := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := u'.exists_bd
  have hu : u = 0 := by
    refine Q.separated fun e => ?_
    let r := min 0 (min (e - m) (e - n))
    have hh : (-u).Bd e := by
      simpa only [zero_sub, neg_add, neg_add_cancel_right] using
        ((hm ⟨r, min_le_left ..⟩).mono (by dsimp [r]; price)).add
          (((boost r).bd hn).mono (show n + r ≤ e by dsimp [r]; price))
    simpa using hh.neg
  refine ⟨hu, Q.separated fun e => ?_⟩
  simp only [hu, zero_add, zero_sub] at hm
  let r := min 0 (e - m)
  have h := ((boost (-r)).bd (hm ⟨r, min_le_left ..⟩).neg).mono
    (show _ ≤ e by dsimp [r]; price)
  rw [neg_neg, ← boost_add, neg_add_cancel, boost_zero] at h
  exact h

@[est high]
theorem const : Track (fun _ => u) u 0 :=
  ⟨0, fun _ => by rw [Arr.zero, add_zero, sub_self]; exact Q.bd_zero⟩

@[est]
theorem neg (ha : Track a u u') : Track (fun r => -a r) (-u) (-u') := by
  obtain ⟨e, h⟩ := ha
  refine ⟨e, fun r => ?_⟩
  rw [Arr.neg, ← neg_add, ← neg_sub']
  exact (h r).neg

@[est]
theorem add (ha : Track a u u') (hb : Track b w w') :
    Track (fun r => a r + b r) (u + w) (u' + w') := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨max m n, fun r => ?_⟩
  rw [Arr.add, add_add_add_comm u, add_sub_add_comm]
  exact ((hm r).addMax (hn r)).mono (by price)

@[est]
theorem sub (ha : Track a u u') (hb : Track b w w') :
    Track (fun r => a r - b r) (u - w) (u' - w') := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem eq (ha : Track a u u') (hb : Track b w w') (he : ∀ r, a r = b r) :
    u = w ∧ u' = w' := by
  have hd := ha.sub hb
  simp only [he, sub_self] at hd
  simpa [sub_eq_zero] using hd.uniq_zero

theorem near (ha : Track a u u') : ∃ e, ∀ r : Ray, (a r - u).Bd (e + r.val) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := u'.exists_bd
  refine ⟨max m n, fun r => ?_⟩
  have hd := (hm r).addMax ((boost r.val).bd hn)
  rw [← sub_sub, sub_add_cancel] at hd
  exact hd.mono (by price [r.property])

theorem bound (ha : Track a u u') : ∃ e, ∀ r, (a r).Bd e := by
  obtain ⟨m, hm⟩ := ha.near
  obtain ⟨n, hn⟩ := u.exists_bd
  refine ⟨max m n, fun r => ?_⟩
  have hd := (hm r).addMax hn
  rw [sub_add_cancel] at hd
  exact hd.mono (by price [r.property])

@[est]
theorem arr (A : Arr R E F S m) (ha : Track a u u') :
    Track (fun r => A (a r)) (A u) (A u') := by
  obtain ⟨e, he⟩ := ha
  refine ⟨e + m, fun r => ?_⟩
  rw [← A.boost, ← A.add, ← A.sub]
  exact (A.bd (he r)).mono (by price)

@[est high]
theorem twist (ha : Track a u u') : Track (fun r => boost r.val (a r)) 0 u := by
  obtain ⟨m, hm⟩ := ha.near
  refine ⟨m, fun r => ?_⟩
  rw [zero_add, ← Arr.sub]
  exact ((boost r.val).bd (hm r)).mono (by price)

@[est]
theorem pair (B : Pairing R E F G S T) {c : Ray → S.Q F} {v' : S.Q F}
    (ha : Track a u u') (hc : Track c v v') :
    Track (fun r => B (a r) (c r)) (B u v) (B u' v + B u v') := by
  obtain ⟨m, hm⟩ := u.exists_bd
  obtain ⟨n, hn⟩ := v.exists_bd
  obtain ⟨e, he⟩ := ha.near
  obtain ⟨f, hf⟩ := hc.near
  obtain ⟨j, hj⟩ := ha
  obtain ⟨k, hk⟩ := hc
  refine ⟨max (e + f) (max (j + n) (m + k)), fun r => ?_⟩
  have h := (B.bd (he r) (hf r)).addMax
    ((B.bd (hj r) hn).addMax (B.bd hm (hk r)))
  rw [show B (a r) (c r) - (B u v + boost r.val (B u' v + B u v')) =
      B (a r - u) (c r - v) +
      (B (a r - (u + boost r.val u')) v + B u (c r - (v + boost r.val v'))) by
        simp only [Arr.add, Pairing.sub_left, Pairing.sub_right, Pairing.add_left,
          Pairing.add_right, Pairing.boost_left, Pairing.boost_right]
        abel]
  exact h.mono (by price)

theorem error (ha : Track a u u') (e : ℝ)
    (h : ∀ r : Ray, (b r - a r).Bd (e + 2 * r.val)) : Track b u u' := by
  obtain ⟨f, hf⟩ := ha
  refine ⟨max e f, fun r => ?_⟩
  have k := (h r).addMax (hf r)
  rw [sub_add_sub_cancel] at k
  exact k.mono (by price)

end Track

/-- Obtaining a power track from an arc of representatives. -/
theorem Line.track {a : ℋ (ℝ → X → E)} {b : Ray → R.Q E} {u' : R.Q E}
    (ha : R.Line m a)
    (hb : ∀ r, (b r).Has (a (K.val ^ r.val)))
    (hu : u.Has (a 0)) (hu' : u'.Has (K.pcoeff .arc a 1)) :
    Track b u u' := by
  refine ⟨m, fun r => ?_⟩
  rw [← sub_sub]
  pages [hb r]
  exact ha.linear (by dominance) r.property

/-! ## Finite sums -/

variable {J : Type} (s : Finset J)

@[est]
theorem Q.Has.sum {v : J → R.Q E} {f : J → ℋ (X → E)}
    (h : ∀ i, (v i).Has (f i)) :
    (∑ i ∈ s, v i).Has (fun x => ∑ i ∈ s, f i x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_hom_rel (r := Q.Has) Q.Has.zero (fun i _ _ => (h i).add)

@[est]
theorem Q.Bd.sum {v : J → R.Q E} (h : ∀ i, (v i).Bd m) :
    (∑ i ∈ s, v i).Bd m :=
  Finset.sum_induction v (Q.Bd · m) (fun _ _ => Q.Bd.add) Q.bd_zero (fun i _ => h i)

@[est]
theorem Track.sum {a : J → Ray → R.Q E} {v v' : J → R.Q E}
    (h : ∀ i, Track (a i) (v i) (v' i)) :
    Track (fun r => ∑ i ∈ s, a i r) (∑ i ∈ s, v i) (∑ i ∈ s, v' i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Track.const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Pad
end

open ER PS
open scoped Matrix.Norms.Elementwise

/-! ## Point products

Use the same `Join` as the stencil. Mainly for rectangular matrices (and
scalars, column vectors); associativity also works across these types.
-/

variable {m n : ℝ}
  {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]

section
open scoped Pad.Q

variable {i j k l : Type} [Fintype i] [Fintype j] [Fintype k] [Fintype l]

variable {K : Scale} {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Axes X ι] [Fintype ι] {R : Pad K X ι}

def joinB : A →L[ℝ] B →L[ℝ] C := Join.map.bilinearRestrictScalars ℝ

theorem joinB_apply (a : A) (b : B) : joinB a b = Join.m a b := Join.map_apply a b

@[est]
theorem Pad.OK.join {f : ℋ (X → A)} {g : ℋ (X → B)}
    (hf : R.OK m f) (hg : R.OK n g) :
    R.OK (m + n) (fun x => Join.m (f x) (g x)) := by
  simpa only [joinB_apply] using hf.bilinear hg joinB

@[expose] def Pad.Q.point : Pairing R A B C R R where
  fn f g x := Join.m (f x) (g x)
  ok := fun hf hg => hf.join hg
  diff_left := fun _ _ _ => funext fun _ => Join.m_sub_left ..
  diff_right := fun _ _ _ => funext fun _ => Join.m_sub_right ..
  scale_left := fun t f g => funext fun x => Join.m_smul_left t (f x) (g x)
  scale_right := fun t f g => funext fun x => Join.m_smul_right t (f x) (g x)

scoped infixl:70 " ⋅₀ " => Pad.Q.point

theorem Pad.Q.D_point (i : ι) (a : R.Q A) (b : R.Q B) :
    D i (a ⋅₀ b) = D i a ⋅₀ b + a ⋅₀ D i b := by
  pages
  refine Like.of_eq fun x hx => ?_
  evt [a.uc hx 1 le_top, b.uc hx 1 le_top] with ha hb
  simpa only [D, point, joinB_apply] using
    pd_bilinear joinB i (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))

open Pad

class Assoc (A B U : Type) (C V W : outParam Type)
    [Join A B C] [Join B U V] [Join C U W] [Join A V W] : Prop where
  law (x : A) (y : B) (z : U) :
    Join.m (Join.m x y) z = Join.m x (Join.m y z)

abbrev Mx (i j : Type) := Matrix i j ℂ

instance : Assoc (Mx i j) (Mx j k) (Mx k l) (Mx i k) (Mx j l) (Mx i l) :=
  ⟨Matrix.mul_assoc⟩

instance : Assoc (Mx i j) (Mx j k) (k → ℂ) (Mx i k) (j → ℂ) (i → ℂ) :=
  ⟨fun a b v => (Matrix.mulVec_mulVec v a b).symm⟩

instance : Assoc (Mx i j) ℂ (Mx j k) (Mx i j) (Mx j k) (Mx i k) :=
  ⟨by simp [Join.m_mat_scalar, Join.m_scalar, Join.m_mat]⟩

instance : Assoc (Mx i j) ℂ (j → ℂ) (Mx i j) (j → ℂ) (i → ℂ) :=
  ⟨by simp [Join.m_mat_scalar, Join.m_scalar, Join.m_vec,
    Matrix.smul_mulVec, Matrix.mulVec_smul]⟩

instance : Assoc (Mx i j) (Mx j k) ℂ (Mx i k) (Mx j k) (Mx i k) :=
  ⟨by simp [Join.m_mat_scalar, Join.m_mat]⟩

instance : Assoc (Mx i j) ℂ ℂ (Mx i j) ℂ (Mx i j) :=
  ⟨fun a b c => by simp [Join.m_mat_scalar, Join.m_scalar, smul_smul, mul_comm]⟩

instance : Assoc ℂ A B A C C where
  law := Join.m_smul_left

theorem point_assoc {U V W : Type}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [Join B U V] [Join.OK B U V] [Join C U W] [Join.OK C U W] [Join A V W] [Join.OK A V W]
    [Assoc A B U C V W] {a : R.Q A} {b : R.Q B} {u : R.Q U} :
    a ⋅₀ b ⋅₀ u = a ⋅₀ (b ⋅₀ u) := by
  leafwise
  exact Assoc.law ..

theorem point_scalar {a : R.Q ℂ} {b : R.Q (Mx i j)} : b ⋅₀ a = a ⋅₀ b := by
  leafwise
  rfl

theorem point_const (a : A) (b : B) :
    Q.const R a ⋅₀ Q.const R b = Q.const R (Join.m a b) := by
  leafwise
  rfl

/-- Identity matrix. -/
abbrev unitMx (R : Pad K X ι) (i : Type) [Fintype i] [DecidableEq i] : R.Q (Mx i i) :=
  Q.const R 1

variable [DecidableEq i] [DecidableEq j]

@[est]
theorem has_unit : (unitMx R i).Has (fun _ => 1) := Q.has_const 1

@[est]
theorem bd_unit : (unitMx R i).Bd 0 := Q.bd_const 1

omit [DecidableEq j] in
theorem unit_point {a : R.Q (Mx i j)} : unitMx R i ⋅₀ a = a := by
  leafwise; exact Matrix.one_mul _

omit [DecidableEq i] in
theorem point_unit {a : R.Q (Mx i j)} : a ⋅₀ unitMx R j = a := by
  leafwise; exact Matrix.mul_one _

omit [DecidableEq j]

theorem scalarUnit_point (x : R.Q ℂ) (a : R.Q (Mx i j)) :
    x ⋅₀ unitMx _ i ⋅₀ a = x ⋅₀ a := by rw [point_assoc, unit_point]

theorem point_scalarUnit (a : R.Q (Mx j i)) (x : R.Q ℂ) :
    a ⋅₀ (x ⋅₀ unitMx _ i) = x ⋅₀ a := by rw [← point_assoc, point_unit, point_scalar]

theorem D_unit (r : ι) : Q.D r (unitMx R i) = 0 := Q.D_const ..

theorem D_scalarUnit (r : ι) (x : R.Q ℂ) :
    Q.D r (x ⋅₀ unitMx _ i) = Q.D r x ⋅₀ unitMx _ i := by
  rw [Q.D_point, D_unit, Pairing.zero_right, add_zero]

end

/-! ## Plotting stencil terms -/

variable {z : ℋ Z4}

variable {u : ℋ (ℝ → Z4 → A)} {v : ℋ (ℝ → Z4 → B)} {p : ℋ (ℝ → ℝ)}
variable {K : Scale} {R : Pad K Z4 (Fin 4 ⊕ Fin 3)}

theorem plot_contract (hu : R.Line m u) (hv : R.Line n v) (r : ℕ) (hz : R.cell z) :
    K.Plot .arc (fun t => contract r (u t) (v t) z) := by
  induction r generalizing u v m n with
  | zero =>
    simp only [contract, ← joinB_apply]
    exact (hu.bilinear hv joinB).plot _ hz
  | succ r ih =>
    simp only [contract]
    apply Scale.Plot.sum
    exact fun _ _ => ih (hu.pd _) (hv.pd _)

theorem plot_approx (hu : R.Line m u) (hv : R.Line n v)
    (hp : K.Plot .arc p) (N : ℕ) (hz : R.cell z) :
    K.Plot .arc (fun t => approx (p t) N (u t) (v t) z) := by
  unfold approx
  simp only [div_eq_mul_inv]
  apply Scale.Plot.sum
  intro r _
  have hi : K.Plot .arc (fun _ => -Complex.I) := .const (by dominance)
  exact (((hi.mul hp.ofReal).pow r).mul (.const (by dominance))).smul
    (plot_contract hu hv r hz)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
