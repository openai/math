module

public import OAI.NumberTheory.BSD.C02.Landing.Sample
public import OAI.NumberTheory.BSD.C02.Assign.Core
public import OAI.NumberTheory.BSD.C02.Compare.Canvas
public import OAI.NumberTheory.BSD.C02.Transfer.Coda
public import OAI.NumberTheory.BSD.C02.Pair.API
public import OAI.NumberTheory.BSD.C02.LA.Repeat
import OAI.NumberTheory.BSD.C02.Guard.Meter
import OAI.NumberTheory.BSD.C02.PriceSpace.Overlap

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Guard

open Equiv (Perm)

variable {I : Type 1}

/-- One set of shapes and group, repeated many times. -/
private structure Round (I : Type 1) where
  M : Row I
  N : Row I
  [grp : ∀ i, AddCommGroup (M i)]
  Rep : I → Type
  [fin : ∀ i, Fintype (Rep i)]
  [dec : ∀ i, DecidableEq (Rep i)]

namespace Round

attribute [local instance] Round.grp Round.fin Round.dec

variable (c : Round I)

/-- Table of permutations. Uses of Fintype.ofFinite via letter rows need
to match this convention (the notation here doesn't depend on Round). -/
private abbrev tab (M N : Slot) : Slot where
  carrier := M → Perm N
  fin := Fintype.ofFinite _

private abbrev batch (M : Row I) : Row I :=
  fun i => Slot.of (c.Rep i → M i)

private abbrev table : Row I :=
  fun i => tab (c.M i) (c.N i)

private abbrev Y := c.batch c.M
private abbrev Z := c.batch c.N
private abbrev X := c.batch c.table

private abbrev Control (A : Row I) := ∀ i, A i → c.Rep i → c.M i
private abbrev Pay := ∀ i, c.M i → Perm (c.N i)

variable {A : Row I} (f : c.Control A) (p : c.Pay)

private def shear (f : c.Control A) : Row.Iso (A*c.Y) (A*c.Y) :=
  fun i =>
    { toFun := fun x => (x.1, fun r => x.2 r + f i x.1 r)
      invFun := fun x => (x.1, fun r => x.2 r - f i x.1 r)
      left_inv := by rintro ⟨_,_⟩; simp
      right_inv := by rintro ⟨_,_⟩; simp }

private def deliver (f : c.Control A) (p : c.Pay) : Row.Iso (A*c.Z) (A*c.Z) :=
  fun i =>
    { toFun := fun x => (x.1, fun r => (p i (f i x.1 r)) (x.2 r))
      invFun := fun x => (x.1, fun r => (p i (f i x.1 r)).symm (x.2 r))
      left_inv := by rintro ⟨_,_⟩; simp
      right_inv := by rintro ⟨_,_⟩; simp }

/-! ## Parallel gates -/

private abbrev state (i : I) : Type := ((c.M i) × (c.N i)) × c.table i
private abbrev Move := ∀ i, Perm (c.state i)
private abbrev Dep := ∀ i, c.M i → Perm (c.state i)

section
variable {K M N T : Type}

private abbrev tri (K M N T : Type) := ((K → M) × (K → N)) × (K → T)
private abbrev zipTri : tri K M N T ≃ (K → (M × N) × T) where
  toFun x k := ((x.1.1 k, x.1.2 k), x.2 k)
  invFun y := ((fun k => (y k).1.1, fun k => (y k).1.2), fun k => (y k).2)

private abbrev actTri (g : K → Perm ((M × N) × T)) : Perm (tri K M N T) :=
  zipTri.trans ((Equiv.piCongrRight g).trans zipTri.symm)

end

private abbrev parallel (m : c.Move) :
    Row.Iso (c.Y*c.Z*c.X) (c.Y*c.Z*c.X) :=
  fun i => actTri fun _ => m i

private abbrev step (f : c.Control A) (g : c.Dep) :
    Row.Iso (A*(c.Y*c.Z)*c.X) (A*(c.Y*c.Z)*c.X) :=
  fun i =>
    let h (a : A i) := actTri fun r => g i (f i a r)
    (Equiv.prodAssoc ..).trans <| Equiv.trans
      { toFun := fun x => (x.1, h x.1 x.2)
        invFun := fun x => (x.1, (h x.1).symm x.2)
        left_inv := by rintro ⟨_,_⟩; simp
        right_inv := by rintro ⟨_,_⟩; simp }
      (Equiv.prodAssoc ..).symm

/-! ## One-table word -/

private abbrev independent {c : Round I} (m : c.Move) : c.Dep :=
  fun i _ => m i

private def bind {c : Round I} (g h : c.Dep) : c.Dep :=
  fun i x => (g i x).trans (h i x)

local infixr:70 " ⇾ " => bind

private def shearOne : c.Dep := fun i x =>
  { toFun := fun s => ((s.1.1 + x, s.1.2), s.2)
    invFun := fun s => ((s.1.1 - x, s.1.2), s.2)
    left_inv := by intro; simp
    right_inv := by intro; simp }

private def loadOne (p : c.Pay) : c.Dep := fun i x =>
  { toFun := fun s => ((s.1.1, p i x s.1.2), s.2)
    invFun := fun s => ((s.1.1, (p i x).symm s.1.2), s.2)
    left_inv := by intro; simp
    right_inv := by intro; simp }

private def encode : c.Move := fun _ =>
  { toFun := fun s => (s.1, fun b => s.2 (b - s.1.1))
    invFun := fun s => (s.1, fun b => s.2 (b + s.1.1))
    left_inv := by intro; simp
    right_inv := by intro; simp }

private def readOffset : c.Move := fun _ =>
  { toFun := fun s => ((s.1.1, s.2 s.1.1 s.1.2), s.2)
    invFun := fun s => ((s.1.1, (s.2 s.1.1).symm s.1.2), s.2)
    left_inv := by intro; simp
    right_inv := by intro; simp }

private def advance (p : c.Pay) : c.Move := fun i =>
  { toFun := fun s => (s.1, fun b => p i b * s.2 b)
    invFun := fun s => (s.1, fun b => (p i b)⁻¹ * s.2 b)
    left_inv := by intro; simp
    right_inv := by intro; simp }

private def lookup : c.Dep := fun _ x =>
  { toFun := fun s => ((s.1.1, s.2 x s.1.2), s.2)
    invFun := fun s => ((s.1.1, (s.2 x).symm s.1.2), s.2)
    left_inv := by intro; simp
    right_inv := by intro; simp }

private abbrev surround (r : c.Move) : c.Dep :=
  (independent c.encode ⇾ c.shearOne) ⇾
    independent r ⇾ (c.shearOne⁻¹ ⇾ independent c.encode⁻¹)

private theorem lookup_eq : c.lookup = c.surround c.readOffset := by
  funext i x
  apply Equiv.ext
  intro s
  simp [surround, bind, independent, encode, shearOne, readOffset, lookup]

private theorem lookup_inv_eq : c.lookup⁻¹ = c.surround c.readOffset⁻¹ := by
  rw [lookup_eq]
  funext i x
  exact Equiv.ext fun _ => rfl

private theorem loadOne_eq :
    c.loadOne p = c.lookup⁻¹ ⇾
      independent (c.advance p) ⇾ c.lookup ⇾ independent (c.advance p)⁻¹ := by
  funext i x
  apply Equiv.ext
  intro s
  simp [bind, independent, loadOne, lookup, advance]

private theorem loadOne_cost (q : c.Dep → ℝ → ℝ)
    (tri : ∀ g h t u, 0 ≤ u → q (g ⇾ h) (t+u) ≤ q g t + q h u)
    (inv : ∀ (m : c.Move) (g : c.Dep) t, q (independent m ⇾ g) t = q g t ∧
      q (g ⇾ independent m) t = q g t)
    (t : ℝ) (ht : 0 ≤ t) :
    q (c.loadOne p) (4*t) ≤ 2 * q c.shearOne t + 2 * q c.shearOne⁻¹ t := by
  have b (r : c.Move) :
      q (c.surround r) (t+t) ≤ q c.shearOne t + q c.shearOne⁻¹ t := by
    refine (tri _ _ t t ht).trans ?_
    rw [(inv ..).1, (inv ..).1, (inv ..).2]
  rw [loadOne_eq, show 4*t=(t+t)+(t+t) by ring]
  refine (tri _ _ (t+t) (t+t) (add_nonneg ht ht)).trans ?_
  rw [(inv ..).1, (inv ..).2, lookup_inv_eq, lookup_eq]
  exact (add_le_add (b _) (b _)).trans_eq (by ring)

/-! ## Coupon construction -/

private theorem step_indep (m : c.Move) :
    c.step f (independent m) = Row.privateAct A (c.parallel m) := by
  funext i; exact Equiv.ext fun _ => rfl

private theorem step_bind (g h : c.Dep) :
    c.step f (g ⇾ h) = (c.step f g).trans (c.step f h) := by
  funext i; exact Equiv.ext fun _ => rfl

variable {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
  {L : Panel a C} {R : Panel a D} {r : Rack D}
  {B : Bilateral L R}

private def CanHide (B : Bilateral L R)
    (y : R.T 1 c.Y) (z : R.T 1 c.Z) : Prop :=
  ∀ j : ℝ, 0 < j →
  ∃ t : R.T 1 c.X, B.Q j (L.o 1 c.X) t = 1 ∧
    ∀ m : c.Move, R.rebin (c.parallel m) (R.ten (R.ten y z) t) =
      R.ten (R.ten y z) t

private theorem coupon {y : R.T 1 c.Y} {z : R.T 1 c.Z}
    (can : c.CanHide B y z) :
    B.Coupon (R.ten y z) (Row.sendL c.Z (c.shear f)) (Row.sendR c.Y (c.deliver f p)) := by
  intro j hj
  obtain ⟨x,hx,h⟩ := can j hj
  refine ⟨c.X,x,hx,?_⟩
  intro q tri inv t ht
  refine c.loadOne_cost p (fun g => q (c.step f g)) ?_ ?_ t ht
  · intro g k s u hu
    rw [step_bind]
    exact tri _ _ _ _ hu
  · intro m g u
    rw [step_bind, step_bind, step_indep]
    exact inv _ (h m) _ _

variable [CharZero K] [a.Air] [B.Sound] [api : PairAPI] {W : WOps a D} [WCore W]
include api

private theorem control
    (join_good : ∀ {r : Rack D} {E O : Row I}, Row.Match a.U E O →
      ∀ {x y : R.T r (E+O)}, B.paint.Good x → B.paint.Good y → B.paint.Good (R.overlap x y))
    (F : B.paint.Recovery W)
    {y : R.T 1 c.Y} {z : R.T 1 c.Z}
    (can : c.CanHide B y z)
    (hy : B.paint.Gen y) (hz : B.paint.Gen z)
    (x : W r A) :
    W.hop (c.deliver f p) (W.ten x (F.rep z)) ≤
      4 * W.hop (c.shear f) (W.ten x (F.rep y)) :=
  Bilateral.control_hop join_good F hy hz _ _
    (c.coupon f p can) (c.coupon f p⁻¹ can) x

end Round
end OAI.NumberTheory.BSD.C02.Guard

namespace OAI.NumberTheory.BSD.C02.Guard

open scoped Classical
attribute [local instance] Round.grp Round.fin Round.dec

/-! ## Recorded rows

Known relation on active letters of a spray, lifted from rows via a
diagonal. -/

variable {K : Type} [Field K] {A B C D : Slot}

private def Ribbon (x : Spray K B A) (R : Arena2 → A → A → Prop) : Prop :=
  ∃ d : A → x.fmt, Function.Injective d ∧
    (∀ k b a, x.val k b a = if k = d a then 1 else 0) ∧
    (∀ s i j, x.fmt.rel s (d i) (d j) ↔ R s i j) ∧
    (∀ i j, x.fmt.score (d i) = x.fmt.score (d j))

namespace Ribbon

variable {R : Arena2 → A → A → Prop} {x : Spray K B A}

private theorem shift (hx : Ribbon x R) (s : ℝ) : Ribbon (x.shift s) R := by
  obtain ⟨d,hd,hv,hr,hs⟩ := hx
  exact ⟨d,hd,hv,hr,fun i j => congrArg (· + s) (hs i j)⟩

private theorem kron {y : Spray K C D} {S : Arena2 → D → D → Prop}
    (hx : Ribbon x R) (hy : Ribbon y S) :
    Ribbon (x.kron y) (fun s i j => R s i.1 j.1 ∧ S s i.2 j.2) := by
  obtain ⟨d,hd,hv,hr,hs⟩ := hx
  obtain ⟨e,he,hv',hr',hs'⟩ := hy
  refine ⟨fun a => (d a.1, e a.2), ?_,?_,?_,?_⟩
  · intro a b h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (hd h₁) (he h₂)
  · rintro ⟨p,q⟩ b a
    change x.val p b.1 a.1 * y.val q b.2 a.2 = _
    rw [hv, hv']
    simp only [ite_mul, one_mul, zero_mul]
    rw [← ite_and]
    exact if_congr (Prod.mk.injEq .. ▸ Iff.rfl) rfl rfl
  · exact fun s i j => and_congr (hr ..) (hr' ..)
  · exact fun i j => congrArg₂ (·+·) (hs ..) (hs' ..)

private theorem perm (hx : Ribbon x R) (e : Equiv.Perm A)
    (rel : ∀ s i j, R s i j ↔ R s (e i) (e j)) :
    (x.reindex e).Match x := by
  obtain ⟨d,hd,hv,hr,hs⟩ := hx
  refine ⟨A,d,fun i => d (e i),fun s i j => (hr ..).trans ((rel ..).trans (hr ..).symm),
    ?_,?_,fun i => hs ..,?_⟩
  · intro k hk; by_contra h; apply hk
    funext b a
    exact (hv ..).trans (ite_eq_right (fun eq => h ⟨_,eq.symm⟩))
  · intro k hk; by_contra h; apply hk
    funext b a
    refine (hv ..).trans (ite_eq_right (fun eq => h ⟨e.symm a, ?_⟩))
    dsimp only
    rw [e.apply_symm_apply, ← eq]
  · intro i
    funext b a
    change x.val (d i) b (e.symm a) = _
    obtain ⟨j,rfl⟩ := e.surjective a
    simp [hv, hd.eq_iff]

variable {J : Type}

private abbrev On (t : J → ℝ) (s : Arena2) (x y : J → A) :=
  ∀ r, s = 0 ∨ s = vert (t r) → x r = y r

private theorem staff_val (A : Slot) (t : ℝ) (k : A × A) (a : A) :
    (Silk.staff K A t).val k a = (if k=(a,a) then 1 else 0) := by
  rcases k with ⟨p,q⟩
  change (if p = a then 1 else 0) * ((if q = a then 1 else 0) : K) = _
  by_cases h : q = a <;> simp [h]

private theorem staff [Fintype J] [DecidableEq J] (A : Slot) (t : J → ℝ) :
    Ribbon ((Silk.kronPi (fun r => Silk.staff K A (t r))).spit (.of (J → A))) (On t) := by
  refine ⟨fun x r => (x r, x r), ?_,?_,?_,fun _ _ => rfl⟩
  · intro x y h
    funext r
    exact (Prod.mk.inj (congrFun h r)).1
  · intro k b x
    change (Silk.kronPi _).val k x = _
    rw [Silk.val_kronPi]
    refine (Finset.prod_congr rfl (fun r _ => staff_val A (t r) (k r) (x r))).trans ?_
    simp [Finset.prod_ite_zero, funext_iff]
  · intro s x y
    exact forall_congr' fun r => or_imp.symm

open Round

private theorem on_actTri (g : J → Equiv.Perm ((A × B) × C))
    (t : J → ℝ) (s : Arena2) (i j : tri J A B C) :
    let R (x y : tri J A B C) :=
      (On t s x.1.1 y.1.1 ∧ On t s x.1.2 y.1.2) ∧ On t s x.2 y.2
    R i j ↔ R (actTri g i) (actTri g j) := by
  intro R
  have eqn (x y : tri J A B C) :
      R x y ↔ On (A := A*B*C) t s (zipTri x) (zipTri y) := by
    change _ ↔ ∀ r, _ →
      ((x.1.1 r, x.1.2 r), x.2 r) = ((y.1.1 r, y.1.2 r), y.2 r)
    simp only [Prod.mk.injEq, forall_and]
    rfl
  rw [eqn, eqn]
  exact forall_congr' fun r => forall_congr' fun _ => (g r).injective.eq_iff.symm

end Ribbon

/-! ## Playing staff records on the grid -/

section

open scoped RankCircuits
open RankCircuits (Cp)

variable {I : Type 1} {p : Nat.Primes} {cv : Canvas I (Cp p)} [cv.toAtmos.Air]
variable {D : Catalog Arena2} {lo : Ink cv D} {hi : ℝ → Ink cv D}
variable (R : Sprayer lo hi) (g : Grid) (s : Scale)
variable (time : I → Time)

private abbrev schedule (M N : Row ℕ+) [∀ n, AddCommGroup (M n)] : Round I where
  M i := M (time i).n
  N i := N (time i).n
  Rep i := g.rep (time i).n

private abbrev height (t l : ℝ) (n : ℕ+) (r : g.rep n) :=
  (l / feed g s n) * (n * t / (g n).d r.2.1)

private theorem ribbon_staff (p : Nat.Primes) (t l : ℝ) (A : Row ℕ+) (i : Time) :
    Ribbon ((Note.staff p A t).stream g s l i)
      (Ribbon.On (height g s t l i.n)) := by
  unfold Note.stream Note.play Note.batch Note.staff
  rw [Silk.dilate_kronPi]
  simp only [Silk.dilate_staff]
  exact Ribbon.staff ..

variable (sync : Filter.Tendsto time cv.U timeF)
include sync

/-- The table can hide private permutations of aligned records.
Normalization has no real-size hypothesis. -/
private theorem hide_staff (M N : Row ℕ+) [∀ n, AddCommGroup (M n)]
    (t l : ℝ)
    {y : Mist cv.U (Cp p) 1 (g.reprint M ∘ time)}
    {z : Mist cv.U (Cp p) 1 (g.reprint N ∘ time)}
    (hy : ∀ i, y i = (Note.staff p M t).stream g s l (time i))
    (hz : ∀ i, z i = (Note.staff p N t).stream g s l (time i)) :
    (schedule g time M N).CanHide R.B (R.R.emit 1 y) (R.R.emit 1 z) := by
  let T : Row ℕ+ := fun n => Round.tab (M n) (N n)
  have fit := Note.fits_staff p T t
  let X : Mist cv.U (Cp p) 1 (g.reprint T ∘ time) :=
    ⟨fun i => (Note.staff p T t).stream g s l (time i),
      fun ε hε => sync.eventually (fit.near g s l ε hε)⟩
  have nz (i : I) : (X i).val ≠ 0 := by
    obtain ⟨a⟩ := (g.reprint T (time i)).ne
    obtain ⟨b,hb⟩ := (fit.free_play g s l (time i)).exists_one a
    intro h
    have : (X i).val b () a = 1 := hb
    rw [h] at this
    exact zero_ne_one this
  intro j hj
  obtain ⟨u,hu⟩ := R.normalize hj X (.of_forall nz)
  refine ⟨R.R.emit 1 (X.shift u), hu, ?_⟩
  intro m
  rw [← R.R.emit_kron, ← R.R.emit_kron, Panel.rebin, ← R.R.emit_reindex]
  refine R.R.emit_match _ (.of_forall fun i => ?_)
  change Spray.Match (Spray.reindex _ (((y i).kron (z i)).kron ((X i).shift (u i))))
    (((y i).kron (z i)).kron ((X i).shift (u i)))
  rw [hy, hz]
  exact (((ribbon_staff g s p t l M (time i)).kron
    (ribbon_staff g s p t l N (time i))).kron
      ((ribbon_staff g s p t l T (time i)).shift (u i))).perm _
      (Ribbon.on_actTri (fun _ => m i) _)

end

end OAI.NumberTheory.BSD.C02.Guard

namespace OAI.NumberTheory.BSD.C02.Guard

open Sample HeckeWeil.Ent
open scoped RankCircuits

/-! ## At each trial -/

variable {B : Bench} {r : Run B} {v : B.V} {l : Gear} {I : Type 1}
variable (T : Trial r v l I)
variable {D : Catalog Arena2} (c : Coda T.cv D)
variable {R : Rack D} {A M N : Reg B.size.ent} {E : Row Time}

private theorem readout_eq (g : Gate (A ×ₑ M) (A ×ₑ M)) :
    let V := c.W.toRowWeb.pull T.time
    let L := B.grid.label A
    let H := B.grid.label M
    let a := RowWeb.pullIso T.time (Row.prodAssoc E L H)
    let q := RowWeb.pullIso T.time (.prod (.refl E) (pairIso B g))
    ∀ (x : V R (E*L)) (y : V 1 H)
      (p : Row.Iso ((E*L*H) ∘ T.time) ((E*L*H) ∘ T.time)),
      (∀ i j, a i (p i j) = q i (a i j)) →
      readout B V g x y = c.W.hop p (c.W.ten x y) := by
  dsimp only
  intro x y p hp
  unfold readout
  dsimp only
  rw [c.W.pull_reindex, c.W.pull_reindex]
  exact c.W.hop_congr _ _ _ hp (c.W.ten x y)

/-- Staff records satisfy the readout inequality of `Sample.Lineage`.
Here the staff heights and dilation are arbitrary but common.
No assumption that the temperature is nonnegative is needed at this point.
We ask directly for generator membership of the staff records used
to realize the points of the lineage. -/
public theorem ea [PairAPI] (t h : ℝ)
    (z : ∀ U : Reg B.size.ent, c.W.toRowWeb.pull T.time 1 (B.grid.label U))
    (hz : ∀ U : Reg B.size.ent,
      ∃ m : Mist T.cv.U (B.K v) 1 (B.grid.label U ∘ T.time),
        (∀ i, m i = (Note.staff v.1.1 (letter U) t).stream B.grid B.size h (T.time i)) ∧
        c.Gen 1 m ∧ z U = c.point 1 m)
    (x : c.W.toRowWeb.pull T.time R (E * B.grid.label A))
    (f : Value A M) (p : ∀ i, M i → (N i ≃ N i)) :
    readout B (c.W.toRowWeb.pull T.time) (Gate.ctrl (fun i a => p i (f i a))) x (z N) ≤
      16 * readout B (c.W.toRowWeb.pull T.time) (Gate.shear f) x (z M) := by
  obtain ⟨m,hm,gm,em⟩ := hz M
  obtain ⟨n,hn,gn,en⟩ := hz N
  rw [em, en, c.point_def, c.point_def]
  let d := schedule B.grid T.time (letter M) (letter N)
  let F : d.Control ((E * B.grid.label A) ∘ T.time) :=
    fun i x r => f _ (x.2 r)
  let P : d.Pay := fun i => p (T.time i).n
  rw [readout_eq T c _ x _ (d.deliver F P), readout_eq T c _ x _ (d.shear F)]
  · have can := hide_staff c.kit B.grid B.size T.time T.tendsto_time
      (letter M) (letter N) t h hm hn
    exact (d.control F P (fun h => c.B.paint.good_overlap h h) c.recov can gm gn x).trans
      (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

end OAI.NumberTheory.BSD.C02.Guard
