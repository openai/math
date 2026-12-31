module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store.Patterns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# The wall keyboard

Reflecting proof (ADS G end). On normalized jets of the
regular wave system we can play an effective score.

* `Hall`: a point of play. A `Sheet` here reads off the normalized
  jets of an input (`Kit`).
* `Gear`: one operator on such kits — we use the fabric (metric)
  and wave residual. We classify them as analytic in the sheet,
  with explicit price bounds on safe sheets.
* The keyboard allows touching keys cleanly: first (`beat`) and
  second (`duet`) variations, and their holomorphic extension to
  complex directions.
* `Bend`, `Gear.late`: the second-order Taylor estimate on moving
  in the keyboard, effective residual with the sum over labels.
* `Relay`: score transformation on identifying a kit with one
  rigidly pulled from another point of play.
* `Chime`: transforming a wave encounter with rotation amplitude
  and checking the variations, including mixed and soft sectors.
* `Same`: respecting germs.
* `fabric_pair` etc.: explicit quadratic expressions for the fabric.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix
open Metro Filter

variable [Request] [Design] [Block]

/-!
## Bilinear fabric

Local algebra of the fabric curve.
-/

section

open Drum

abbrev Co := Fin 4 → KV 5

def addend : Paint K →ₗ[K] KV 5 →ₗ[K] Co :=
  LinearMap.mk₂ K (fun a v i => a i *ᵥ v)
    (by intros; funext i; apply Matrix.add_mulVec)
    (by intros; funext i; rw [Pi.smul_apply, Pi.smul_apply]; apply Matrix.smul_mulVec)
    (by intros; funext i; apply Matrix.mulVec_add)
    (by intros; funext i; apply Matrix.mulVec_smul)

def pairAll : Co →ₗ[K] Co →ₗ[K] Sq 4 K :=
  LinearMap.mk₂ K (fun a b => Matrix.of fun i j => pair (a i) (b j))
    (by intros; ext; simp [pair])
    (by intros; ext; simp [pair])
    (by intros; ext; simp [pair, Matrix.mulVec_add])
    (by intros; ext; simp [pair, Matrix.mulVec_smul])

def stitchBoth := pairAll + pairAll.flip

variable (d : Drum K) (x : KV 4)
lemma cloth_diff (a h) : d.coframe x (a+h) = d.coframe x a + addend h (X x) := by
  funext i; simp [coframe, ← add_assoc, addend, Matrix.add_mulVec]

lemma fabric_diff (a h) :
    d.fabricAt x (a+h) = d.fabricAt x a +
      stitchBoth (d.coframe x a) (addend h (X x)) +
      pairAll (addend h (X x)) (addend h (X x)) := by
  let k : Sq 4 K := Matrix.of fun i j =>
    difZ omega x (Pi.single i 1) * difZ omega x (Pi.single j 1)
  change pairAll _ _ + k = pairAll _ _ + k + _ + _
  rw [cloth_diff]
  simp [stitchBoth]
  abel

lemma cloth_add (a) :
    d.coframe x a = d.coframe x 0 + addend a (X x) :=
  by simpa only [zero_add] using cloth_diff d x 0 a

lemma fabric_add (a) :
    d.fabricAt x a = d.fabricAt x 0 +
      stitchBoth (d.coframe x 0) (addend a (X x)) +
      pairAll (addend a (X x)) (addend a (X x)) :=
  by simpa only [zero_add] using fabric_diff d x 0 a

lemma fabric_hol {s} : Hol (d.fabricAt x) s := by
  conv => enter [1, a]; rw [fabric_add]
  have e : Hol (fun a => addend a (X x)) s := Hol.id.bilinear (.const _) _
  exact ((Hol.const _).add ((Hol.const _).bilinear e stitchBoth)).add (e.bilinear e pairAll)

variable {d x} {p q : ℝ}

lemma addend_price {a v} (h : Price p a) (g : Price q v) :
    Price (p+q) (addend a v) :=
  fun i => Price.mulVec (h i) g

lemma pair_price {a b} (h : Price p a) (g : Price q b) :
    Price (p+q) (pairAll a b) := by
  intro i j
  have v := (Capsule.Case.cheap_form.mulVec (g j)).mono (zero_add q).ge
  change Price (p+q) (∑ k, a i k * (form *ᵥ b j) k)
  exact Price.sum fun k _ => Price.mul (h i k) (v k)

lemma stitch_price {a b} (h : Price p a) (g : Price q b) :
    Price (p+q) (stitchBoth a b) :=
  (pair_price h g).add ((pair_price g h).mono (add_comm ..).le)

variable [FrameTheory] [Drums.Theory]

lemma fabric_price (hd : d.Framed) (hx : x ∈ Around) {a} (ha : Price 0 a) :
    Price 0 (d.fabricAt x a) := by
  have v := addend_price ha (hd.velvet.X.price hx)
  rw [add_zero] at v
  rw [fabric_add, Drums.Theory.fabric_zero (hd.velvet.regularAt hx)]
  exact ((hd.velvet.blank.price hx).add
    ((stitch_price (hd.velvet.coframe.price hx) v).mono (by simp))).add
      ((pair_price v v).mono (by simp))

omit [FrameTheory] [Drums.Theory] in
lemma stitch_sym (a b) : (stitchBoth a b).IsSymm := by
  ext i j
  change pair (a j) (b i) + pair (b j) (a i) = pair (a i) (b j) + pair (b i) (a j)
  rw [pair_comm, add_comm, pair_comm]

end

/-!
## Keyboard

Normalizing the two-jet to unit scale.
-/

section

abbrev Key := Σ n : Fin 3, Fin n.val → Fin 4
abbrev Keys (A : Type) := Key → A
def emptyKey : Key := ⟨0, Fin.elim0⟩
def finger (k : Key) (i : Fin k.1.val) : KV 4 := Pi.single (k.2 i) 1

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

/-- Normalized two-jet at width r. -/
def keys (r : ℝ) (x : KV 4) (f : KV 4 → A) : Keys A :=
  fun k => mon (k.1.val*r) • iterZ k.1.val f x (finger k)

theorem keys_start (r x) (f : KV 4 → A) : keys r x f emptyKey = f x := by
  simp [keys, emptyKey]

def rawKey (r : ℝ) (k : Key) (a : Keys A) : A := mon (-(k.1.val*r)) • a k

theorem keys_raw (r x) (f : KV 4 → A) (k) :
    rawKey r k (keys r x f) = iterZ k.1.val f x (finger k) := by
  rw [rawKey, keys, smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul]

variable [Arcs A] [Cart A]
variable {r : ℝ} {x : KV 4} {f g : KV 4 → A}

theorem keys_congr (e : f =ᶠ[nhdsZ x] g) :
    keys r x f = keys r x g := by
  funext k; rw [keys, keys, iterZ_congr e]

variable [ArcTheory]

theorem keys_add (a : HolAt f x) (b : HolAt g x) :
    keys r x (f + g) = keys r x f + keys r x g := by
  funext k
  change _ • iterZ _ (fun y => f y + g y) x _ = _
  rw [a.iterZ_add b, smul_add]
  rfl

theorem keys_sub (a : HolAt f x) (b : HolAt g x) :
    keys r x (f - g) = keys r x f - keys r x g :=
  eq_sub_iff_add_eq.mpr ((keys_add (f := f-g) (a.sub b) b).symm.trans (by rw [sub_add_cancel]))

theorem keys_smul (a : HolAt f x) (c : K) :
    keys r x (c • f) = c • keys r x f := by
  funext k
  change _ • iterZ _ (fun y => c • f y) x _ = _
  rw [a.iterZ_const_smul, smul_comm]
  rfl

theorem keys_price {p} (a : Token r p f x) : Price p (keys r x f) := by
  intro k
  have v : Price 0 (finger k) := by
    intro i j
    rw [finger, Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact ((Price.mon _).smul
    (a.hol.price_iterZ_disc' a.paid mem_disc_self _ v)).mono (by linarith only)

variable {B I I' : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] [Reps I I']
  [IntegrationTheory] {μ : MeasureZ I} [μ.Finite] {u : I → KV 4 → A} {S : Set (KV 4)}

theorem Choir.iter (h : Choir μ S u f) (n) (v) :
    Choir μ S (fun i y => iterZ n (u i) y v) (fun y => iterZ n f y v) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih _).dif _

theorem Choir.keys_sum (h : Choir μ S u f) (a : x ∈ S) :
    SumZ μ (fun i => keys r x (u i)) (keys r x f) :=
  .pi fun k => ((h.iter _ (finger k)).sum a).linear
    (mon (k.1.val*r) • LinearMap.id)

end

/-!
## Board workspace

Normalized keyboard at a fixed point.
-/

section

abbrev Sheet := Keys (Paint K) × Keys (Sq 5 K)

/-- Fixed site for the keyboard. -/
structure Hall where
  d : Drum K
  frame : d.Framed
  x : KV 4
  loc : x ∈ Around
  width : ℝ
  pos : 0 ≤ width

namespace Hall
variable (h : Hall)

def sheet (s : Kit) : Sheet := (keys h.width h.x s.A, keys h.width h.x s.target)
def step (v : KV 4 → Paint K) : Sheet := (keys h.width h.x v, 0)
def rug (y : Sheet) := h.d.fabricAt h.x (y.1 emptyKey)

/-- Valid state at this site. -/
structure Valid (s : Kit) : Prop where
  drum : s.d = h.d
  fit : s.FitAt h.x

structure Cheap (y : Sheet) : Prop where
  price : Price 0 y
  low : Low 0 (h.rug y).det

structure Ready (s : Kit) : Prop extends h.Valid s where
  cheap : h.Cheap (h.sheet s)

/-- Reading a quantity off the keyboard. -/
def Scores {B : Type} [Prices B] [Arcs B] (p : ℝ) (v : Kit → B) :=
  ∃ f : Sheet → B,
    (∀ s, h.Valid s → v s = f (h.sheet s)) ∧
    (∀ y, (h.rug y).det ≠ 0 → HolAt f y) ∧
    (∀ y, h.Cheap y → Token 0 p f y)

theorem rug_hol {S} : Hol h.rug S :=
  (fabric_hol (s := Set.univ) ..).comp (Hol.id.fst.apply _) (by simp)

variable {h} {s : Kit}

theorem Valid.rug (a : h.Valid s) : h.rug (h.sheet s) = s.g h.x := by
  simp only [Hall.rug, sheet, keys_start, ← a.drum]; rfl

theorem Valid.ne (a : h.Valid s) : (h.rug (h.sheet s)).det ≠ 0 :=
  (a.rug.symm ▸ a.fit.det)

variable {y z : Sheet}
theorem price_next (a : Price 0 y) (b : z ∈ disc 0 y) : Price 0 z := by
  simpa using (show High 0 (z-y) from b).price.add a

variable [FrameTheory] [Drums.Theory]

theorem rug_token (h : Hall) (a : Price 0 y) : Token 0 0 h.rug y :=
  ⟨h.rug_hol, fun _ b => fabric_price h.frame h.loc ((price_next a b).1 _)⟩

theorem rug_score (h : Hall) : h.Scores 0 (fun s => s.g h.x) :=
  ⟨h.rug, fun _ a => a.rug.symm, fun _ _ => ⟨0,  h.rug_hol⟩,
    fun _ a => h.rug_token a.price⟩

variable [ArcTheory]
theorem Cheap.next (a : h.Cheap y) (b : z ∈ disc 0 y) : h.Cheap z :=
  ⟨price_next a.price b, (h.rug_token a.price).det.low a.low b⟩

theorem inv_score (h : Hall) : h.Scores 0 (fun s => s.u h.x) := by
  refine ⟨fun y => (h.rug y)⁻¹, fun _ a => congrArg Inv.inv a.rug.symm,
    fun y e => ?_, fun y a => ?_⟩
  · exact (show HolAt h.rug y from ⟨0, h.rug_hol⟩).matrix_invZ e
  · have t := h.rug_token a.price
    exact ⟨h.rug_hol.matrix_invZ (fun _ b => ⟨t.det.paid _ b, (a.next b).low⟩),
      fun _ b => by simpa using (t.paid _ b).matrix_invZ (a.next b).low⟩

end Hall

end

/-!
## Scoring

Scores for scalar recipes.
-/

section

namespace Hall

variable {p q : ℝ} {h : Hall} {B : Type} [Prices B] [Arcs B] {f g : Kit → B}

theorem Scores.congr (a : h.Scores p f) (e : ∀ s, h.Valid s → f s = g s) : h.Scores p g :=
  let ⟨v, b, c⟩ := a
  ⟨v, fun _ k => (e _ k).symm.trans (b _ k), c⟩

theorem Scores.const (b : B) (a : Price p b) : h.Scores p (fun _ => b) :=
  ⟨fun _ => b, fun _ _ => rfl, fun _ _ => .const _, fun _ _ => ⟨.const _, fun _ _ => a⟩⟩

theorem Scores.mono (a : h.Scores p f) (le : q ≤ p) : h.Scores q f :=
  let ⟨u, b, c, d⟩ := a
  ⟨u, b, c, fun _ k => (d _ k).mono le⟩

theorem Scores.pi {I : Type} [Finite I] {u : Kit → I → B}
    (a : ∀ i, h.Scores p (fun s => u s i)) : h.Scores p u := by
  choose v b c d using a
  exact ⟨fun y i => v i y, fun _ k => funext fun i => b i _ k,
    fun _ l => holAt_pi_iff.mpr fun i => c i _ l,
    fun _ l => ⟨hol_pi_iff.mpr (fun i => (d i _ l).hol), fun _ z i => (d i _ l).paid _ z⟩⟩

section
variable [AddCommGroup B] [Module K B] [Cart B]
theorem Scores.add (a : h.Scores p f) (b : h.Scores p g) : h.Scores p (f+g) :=
  let ⟨u, c, d, e⟩ := a
  let ⟨v, x, y, z⟩ := b
  ⟨u+v, fun _ s => congrArg₂ (·+·) (c _ s) (x _ s), fun _ k => (d _ k).add (y _ k),
    fun _ k => (e _ k).add (z _ k)⟩

theorem Scores.row (a : h.Scores p f) (L : B →ₗ[K] K)
    (b : ∀ y, Price p y → Price p (L y)) : h.Scores p (fun s => L (f s)) :=
  let ⟨u, c, d, e⟩ := a
  ⟨L ∘ u, fun _ s => congrArg L (c _ s), fun _ k => (d _ k).linear L,
    fun _ k => ⟨(e _ k).hol.linear L, fun _ z => b _ ((e _ k).paid _ z)⟩⟩

end

theorem Scores.mul {u v : Kit → K} (a : h.Scores p u) (b : h.Scores q v) :
    h.Scores (p+q) (u*v : Kit → K) :=
  let ⟨f, c, d, e⟩ := a
  let ⟨g, x, y, z⟩ := b
  ⟨f*g, fun _ s => congrArg₂ (·*·) (c _ s) (x _ s), fun _ k => (d _ k).mul (y _ k),
    fun _ k => (e _ k).smul (z _ k)⟩

variable [AddCommGroup B] [Module K B] [Cart B] [ArcTheory]
theorem rawScore (k : Key) (L : B →ₗ[K] K) (F : Kit → KV 4 → B) (piece : Sheet → Keys B)
    (v : ∀ s, h.Valid s → HolAt (F s) h.x)
    (eq : ∀ s, piece (h.sheet s) = keys h.width h.x (F s))
    (hol : ∀ S, Hol piece S)
    (fee : ∀ y, Price 0 y → Price 0 (L (piece y k))) :
    h.Scores (-(k.1.val*h.width))
      (fun s => iterZ k.1.val (fun x => L (F s x)) h.x (finger k)) := by
  let c := mon (-(k.1.val*h.width))
  have hol' S : Hol (fun y => c • L (piece y k)) S :=
    (Hol.const _).smul (((hol S).apply k).linear L)
  refine ⟨_, fun s a => ?_, fun _ _ => ⟨0, hol' _⟩, fun _ a =>
    ⟨hol' _, fun _ b => ((Price.mon _).smul (fee _ (price_next a.price b))).mono (by simp)⟩⟩
  dsimp only
  rw [eq, (v s a).iterZ_linear L, ← map_smul, ← keys_raw h.width]; rfl

end Hall

end

/-!
## Playing a recipe

Analyticity of the operators on normalized jets with unit safety.
-/

section

namespace Hall

variable [FrameTheory] (h : Hall)

omit [FrameTheory] in
theorem drumScore {f : Drum K → K} (a : Price 0 (f h.d)) :
    h.Scores 0 (fun s => f s.d) :=
  (Scores.const _ a).congr fun _ b => congrArg f b.drum.symm

theorem basic {f} (b : Basic f) : h.Scores 0 (fun s => f s h.x) := by
  let a := FrameTheory.velvet
  cases b with
  | rate => exact h.drumScore (f := Drum.rate) h.frame.rate
  | rate_inv => exact h.drumScore (f := fun d => d.rate⁻¹) h.frame.rate_inv
  | spin => exact h.drumScore (f := Drum.spin) h.frame.spin
  | sdir i => exact Scores.const _ (a.direction.price h.loc i)
  | srad => exact Scores.const _ (a.radius.price h.loc)
  | srad_inv => exact Scores.const _ (a.radius_inv.price h.loc)
  | omega => exact Scores.const _ (a.scale.price h.loc)
  | sin => exact Scores.const _ (a.sin.price h.loc)
  | sin_inv => exact Scores.const _ (a.sin_inv.price h.loc)

theorem Valid.target {h : Hall} {s} (a : h.Valid s) : HolAt s.target h.x :=
  ((show HolAt z h.x from ⟨0, FrameTheory.velvet.depth.hol h.loc⟩).pow 3).smul
    (a.fit.ink.linear Drum.skLinear)

variable [ArcTheory]

omit [FrameTheory] in
theorem paintScore (k : Key) (i : PaintIx) :
    h.Scores (-(k.1.val*h.width))
      (fun s => iterZ k.1.val (fun x => paintRow i (s.A x)) h.x (finger k)) :=
  rawScore k ((Matrix.entryLinearMap K K i.2.1 i.2.2.1).comp (LinearMap.proj i.1)) Kit.A Prod.fst
    (fun _ a => a.fit.A) (fun _ => rfl) (fun _ => Hol.id.fst) fun _ a => a.1 _ _ _ _

theorem inkScore (k : Key) (i : GaugeIx) :
    h.Scores (-(k.1.val*h.width))
      (fun s => iterZ k.1.val (fun x => gaugeRow i (s.target x)) h.x (finger k)) :=
  rawScore k (Matrix.entryLinearMap K K i.1 i.2.1) Kit.target Prod.snd
    (fun _ a => a.target) (fun _ => rfl) (fun _ => Hol.id.snd) fun _ a => a.2 _ _ _

variable [Drums.Theory]

theorem poly {n f} (a : Poly n f) : h.Scores (-(n*h.width)) (fun s => f s h.x) := by
  induction a with
  | rat q => exact Scores.const _ (by simpa using Price.real (q:ℝ))
  | basic a => simpa using h.basic a
  | A i => exact h.paintScore emptyKey i
  | dA a i => exact h.paintScore ⟨1, fun _ => a⟩ i
  | ddA a b i => exact h.paintScore ⟨2, Fin.cons a (fun _ => b)⟩ i
  | target i => exact (h.inkScore emptyKey i).mono (by simpa [emptyKey] using h.pos)
  | dtarget a i =>
    exact (h.inkScore ⟨1, fun _ => a⟩ i).mono (by norm_num; linarith only [h.pos])
  | u a b =>
    rw [Nat.cast_zero, zero_mul, neg_zero]
    exact h.inv_score.row (Matrix.entryLinearMap K K a b) (fun _ p => p _ _)
  | add _ _ b c => exact b.add c
  | mul _ _ b c => rw [Nat.cast_add, add_mul, neg_add]; exact b.mul c
  | mono _ _ b => exact b.mono (by gcongr; exact h.pos)
  | congr _ e b => exact b.congr fun _ v => e _ _ v.fit

theorem play : h.Scores (-(2*h.width)) (fun s => s.wave h.x) :=
  Scores.pi fun i => Scores.pi fun j => Scores.pi fun k =>
    (h.poly (Drums.Theory.weights.wave (i, j, k, ()))).mono (by simp)

end Hall

end

/-!
## The machine

Reading an operator on a normalized sheet.
-/

section

abbrev Color := KV 4 → Paint K
abbrev Hueing := KV 4 → Paint KC

def fill (s : Kit) (v : Color) := {s with A := v}

/-- Covariant operator on kits, with second-order costs. -/
structure Gear (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] where
  act : KV 4 → Kit → B
  pull : Rigid → B →ₗ[K] B
  cov (T : Rigid) {s : Kit} {x} :
    s.FitAt (T.φ x) → act x (s.pull T) = pull T (act (T.φ x) s)
  scores (h : Hall) : h.Scores (-(2*h.width)) (act h.x)

section
variable [FrameTheory] [Drums.Theory] [ArcTheory]
def fabricGear : Gear (Sq 4 K) where
  act x s := s.g x
  pull T := T.cloth
  cov _ _ _ a := (Drums.Theory.cov _ a).g
  scores h := h.rug_score.mono (by linarith only [h.pos])

def waveGear : Gear (Paint K) where
  act x s := s.wave x
  pull T := T.paint
  cov _ _ _ a := (Drums.Theory.cov _ a).wave
  scores h := h.play
end

namespace Gear
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] (g : Gear B)
def run (h : Hall) := (g.scores h).choose

variable {h : Hall} {s t : Kit}

theorem run_eq (a : h.Valid s) : g.act h.x s = g.run h (h.sheet s) :=
  (g.scores h).choose_spec.1 _ a

theorem run_hol (a : h.Valid s) : HolAt (g.run h) (h.sheet s) :=
  (g.scores h).choose_spec.2.1 _ a.ne

theorem run_token (a : h.Ready s) : Token 0 (-(2*h.width)) (g.run h) (h.sheet s) :=
  (g.scores h).choose_spec.2.2 _ a.cheap

section
variable (x : KV 4) (s : Kit)

def read (v : Color) := g.act x (fill s v)
def beat := difZ (g.read x s) s.A
def duet (v w : Color) := difZ (fun u => difZ (g.read x s) u w) s.A v
/-- Trace over real and imaginary inputs. -/
def pair (v : Hueing) :=
  g.duet x s (Tint.re v) (Tint.re v) + g.duet x s (Tint.im v) (Tint.im v)

def soft (v : Color) (w : Bool → Hueing) :=
  g.beat x s v + ∑ i, g.pair x s (w i)

variable {Z : Type} [Tint Z B] [Hue B Z]

def first := var1 (g.read x s) s.A
def second := var2 (g.read x s) s.A
def mixed [Add Z] (v : Hueing) (w : Bool → Hueing) :=
  g.first x s v + g.second x s (w true) (Tint.bar (w false))
end

end Gear

end

/-!
## Touching keys

Variations of a score.
-/

section

def breathe (s : Kit) (v : Color) (t : K) := fill s (s.A + t • v)

section
variable [ArcTheory] {h : Hall} {s : Kit} {v : Color}

theorem nonzero_near {f : K → K} {x} (a : HolAt f x) (e : f x ≠ 0) :
    ∀ᶠ y in nhdsZ x, f y ≠ 0 := by
  obtain ⟨p, b⟩ := exists_exact e
  obtain ⟨q, c⟩ := a.contAtZ p
  refine mem_nhdsZ.mpr ⟨q, fun _ k => ?_⟩
  simpa using (b.add (mem_disc.mp (c k))).low.ne_zero

theorem Hall.Valid.breath (a : h.Valid s) (b : HolAt v h.x) :
    ∀ᶠ t in nhdsZ 0, h.Valid (breathe s v t) := by
  let f := s.d.fabricAt h.x
  have p : HolAt (fun t : K => f (s.A h.x + t • v h.x)) 0 :=
    HolAt.comp ⟨0, fabric_hol ..⟩ ((HolAt.const _).add (HolAt.id.smul (.const _)))
  filter_upwards [nonzero_near p.detZ (by simpa [f, Kit.g, Drum.fabric] using a.fit.det)] with t e
  exact ⟨a.drum, a.fit.loc, a.fit.ink, a.fit.A.add ((HolAt.const _).smul b), e⟩
end

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [ArcTheory]
variable {h : Hall} {s : Kit} {v w : Color}

namespace Gear
variable (g : Gear B)

lemma sheet_breath (a : h.Valid s) (b : HolAt v h.x) (t) :
    h.sheet (breathe s v t) = h.sheet s + t • h.step v := by
  refine Prod.ext ?_ ?_
  · exact (keys_add (g := t • v) a.fit.A ((HolAt.const _).smul b)).trans
      (congrArg _ (keys_smul b t))
  · simp only [Prod.snd_add, Prod.smul_snd, Hall.step, smul_zero, add_zero]; rfl

def touch (a : h.Valid s) := (g.run_hol a).difZLinear

theorem touch_spec (a : h.Valid s) (b : HolAt v h.x) :
    HasDifZ (g.read h.x s) s.A v (g.touch a (h.step v)) := by
  apply ((g.run_hol a).hasDifZ (h.step v)).congr_line
  filter_upwards [a.breath b] with t p
  rw [← sheet_breath a b t, ← g.run_eq p]; rfl

theorem touched (a : h.Valid s) (b : HolAt v h.x) :
    g.beat h.x s v = g.touch a (h.step v) :=
  (g.touch_spec a b).difZ

def chordAt (h : Hall) (y v w : Sheet) :=
  difZ (fun z => difZ (g.run h) z w) y v

def chordLeft (a : h.Valid s) (u : Sheet) :=
  ((g.run_hol a).holAt_difZ_const u).difZLinear

def chord (a : h.Valid s) : Sheet →ₗ[K] Sheet →ₗ[K] B :=
  LinearMap.mk₂ K (g.chordAt h (h.sheet s))
    (fun _ _ z => (g.chordLeft a z).map_add ..)
    (fun _ _ z => (g.chordLeft a z).map_smul ..)
    (fun z x y => by
      unfold chordAt
      simp_rw [(g.run_hol a).difZ_comm z]
      exact (g.chordLeft a z).map_add ..)
    (fun c z x => by
      unfold chordAt
      simp_rw [(g.run_hol a).difZ_comm z]
      exact (g.chordLeft a z).map_smul ..)

theorem chord_spec (a : h.Valid s) (b : HolAt v h.x) (c : HolAt w h.x) :
    HasDifZ (fun y => difZ (g.read h.x s) y w) s.A v
      (g.chord a (h.step v) (h.step w)) := by
  have l := (g.run_hol a).holAt_difZ_const (h.step w)
  apply (l.hasDifZ (h.step v)).congr_line
  filter_upwards [a.breath b] with t p
  rw [← sheet_breath a b t]
  exact (g.touched p c).symm

theorem sounded (a : h.Valid s) (b : HolAt v h.x) (c : HolAt w h.x) :
    g.duet h.x s v w = g.chord a (h.step v) (h.step w) :=
  (g.chord_spec a b c).difZ

end Gear

end

/-!
## Bending a kit

Price estimates on the safety sheet.
-/

section

/-- Moving in a safety neighborhood. -/
structure Bend (h : Hall) (p : ℝ) (s t : Kit) : Prop where
  start : h.Ready s
  pos : 0 < p
  end_ok : h.Valid t
  step : Price p (h.sheet t - h.sheet s)

variable {h : Hall} {p q k : ℝ} {s t u : Kit} {v w : Color}
theorem Bend.mem (a : Bend h p s t) :
    h.sheet t ∈ disc 0 (h.sheet s) :=
  a.step.high a.pos

variable [ArcTheory]

lemma step_price (a : Token h.width q v h.x) :
    Price q (h.step v) :=
  ⟨keys_price a, .zero⟩

namespace Gear
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] (g : Gear B)

lemma secant (a : Bend h p s t) (b : Bend h p s u) (hv : HolAt v h.x)
    (e : h.sheet u - h.sheet t = h.step v) :
    Price (2*p-2*h.width) (g.act h.x u - g.act h.x t - g.beat h.x s v) := by
  rw [g.run_eq a.end_ok, g.run_eq b.end_ok, g.touched a.start.toValid hv, ← e]
  have d : Price p (h.sheet u - h.sheet t) := by simpa using b.step.sub a.step
  have r := g.run_token a.start
  exact (r.hol.price_secant_disc r.paid a.mem b.mem le_rfl a.step d).mono (by linarith only)

theorem beat_bend (a : Bend h p s t) (b : Token h.width q v h.x) :
    Price (q+p-2*h.width) (g.beat h.x t v - g.beat h.x s v) := by
  rw [g.touched a.end_ok b.holAt, g.touched a.start.toValid b.holAt]
  have r := (g.run_token a.start).dif (step_price b)
  exact (r.hol.price_sub_disc r.paid a.mem mem_disc_self a.step).mono (by linarith only)

theorem duet_bend (a : Bend h p s t) (b : Token h.width q v h.x) (c : Token h.width k w h.x) :
    Price (q+k+p-2*h.width) (g.duet h.x t v w - g.duet h.x s v w) := by
  rw [g.sounded a.end_ok b.holAt c.holAt, g.sounded a.start.toValid b.holAt c.holAt]
  have r := ((g.run_token a.start).dif (step_price c)).dif (step_price b)
  exact (r.hol.price_sub_disc r.paid a.mem mem_disc_self a.step).mono (by linarith only)

variable {z z' : Hueing}
omit [ArcTheory] in
theorem splits (b : Token h.width q z h.x) :
    Token h.width q (Tint.re z) h.x ∧ Token h.width q (Tint.im z) h.x :=
  ⟨⟨b.hol.linear (axis true), fun _ y => (Tint.price_iff.mp (b.paid _ y)).1⟩,
    ⟨b.hol.linear (axis false), fun _ y => (Tint.price_iff.mp (b.paid _ y)).2⟩⟩

theorem pair_bend (a : Bend h p s t) (b : Token h.width q z h.x) :
    Price (q+q+p-2*h.width) (g.pair h.x t z - g.pair h.x s z) := by
  rw [pair, pair, add_sub_add_comm]
  exact (g.duet_bend a (splits b).1 (splits b).1).add
    (g.duet_bend a (splits b).2 (splits b).2)

variable {Z : Type} [Tint Z B] [Hue B Z] [AddCommGroup Z]
  [Tint.Plus Z B] [Prices Z] [Tint.Priced Z B]

theorem first_bend (a : Bend h p s t) (b : Token h.width q z h.x) :
    Price (q+p-2*h.width) (g.first h.x t z - g.first h.x s z) := by
  simp only [Tint.price_iff, first, var1, tint, Tint.re_sub,
    Tint.im_sub, Tint.re_pack, Tint.im_pack]
  exact ⟨g.beat_bend a (splits b).1, g.beat_bend a (splits b).2⟩

theorem second_bend (a : Bend h p s t)
    (b : Token h.width q z h.x) (c : Token h.width q z' h.x) :
    Price (q+q+p-2*h.width) (g.second h.x t z (Tint.bar z') - g.second h.x s z (Tint.bar z')) := by
  obtain ⟨u, v⟩ := splits b
  obtain ⟨e, f⟩ := splits c
  have l : Token h.width q (-(Tint.im z')) h.x :=
    ⟨f.hol.neg, fun _ n => (f.paid _ n).neg⟩
  simp only [Tint.price_iff, second, var2, tint2, Tint.re_sub,
    Tint.im_sub, Tint.re_pack, Tint.im_pack,
    Tint.re_bar, Tint.im_bar]
  rw [sub_sub_sub_comm, add_sub_add_comm]
  exact ⟨(g.duet_bend a u e).sub (g.duet_bend a v l),
    (g.duet_bend a v e).add (g.duet_bend a u l)⟩

theorem mixed_bend [PriceGroup Z] (a : Bend h p s t) (b : Token h.width (q+q) z h.x)
    {leg : Bool → Hueing} (c : ∀ i, Token h.width q (leg i) h.x) :
    Price (q+q+p-2*h.width) (g.mixed h.x t z leg - g.mixed h.x s z leg) := by
  rw [mixed, mixed, add_sub_add_comm]
  exact (g.first_bend a b).add (g.second_bend a (c _) (c _))

end Gear

end

/-!
## Taking stock

Effective prices after bending and paying the soft response.
-/

section

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [ArcTheory]
variable {h : Hall} {s : Kit} {v w : Color}

namespace Gear
variable (g : Gear B)

variable [IntegrationTheory]
variable {μ : MeasureZ (Label K)} [μ.Finite]
variable {B' : Type} [Reps B B'] [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']

lemma step_sum {v : Label K → Color} {total}
    (a : Choir μ (disc h.width h.x) v total) :
    SumZ μ (fun l => h.step (v l)) (h.step total) :=
  (a.keys_sum (r := h.width) mem_disc_self).linear (LinearMap.inl K _ (Keys (Sq 5 K)))

include B'
lemma beat_sum (a : h.Valid s) {v : Label K → Color} {total}
    (b : Choir μ (disc h.width h.x) v total) (k : HolAt total h.x) :
    (∫ᶻ l, g.beat h.x s (v l) ∂μ) = g.beat h.x s total := by
  rw [g.touched a k, ← ((step_sum b).linear (g.touch a)).val]
  exact integralZ_congr fun l e => g.touched a ⟨_, b.hol l e⟩

lemma duet_lift (a : h.Valid s) {v : Label K → Color} {total}
    (b : Choir μ (disc h.width h.x) v total) :
    LiftsOn (fun l => g.duet h.x s (v l) (v l)) μ.set :=
  have d := (step_sum b).lift
  (bilift d d (fun v w => g.chord a v w)
    (fun z => ((g.chord a).flip z).isLinear) (fun z => (g.chord a z).isLinear)).congr
    (fun l e => (g.sounded a ⟨_, b.hol l e⟩ ⟨_, b.hol l e⟩).symm)

lemma pair_lift (a : h.Valid s) {v : Label K → Hueing} {total}
    (b : Choir μ (disc h.width h.x) v total) :
    LiftsOn (fun l => g.pair h.x s (v l)) μ.set :=
  (g.duet_lift a (b.linear (axis true))).add (g.duet_lift a (b.linear (axis false)))

def mean (μ) (x) (s : Kit) := prepaid μ (g.read x s) s.A (Z := Hueing)

theorem late [GenericTheory] {t u : Kit} {p q k m : ℝ}
    {leg : Label K → Bool → Hueing} {v : Label K → Color} {total}
    (a : Bend h p s t) (b : Bend h p s u)
    (d : Choir μ (disc h.width h.x) v total) (dt : HolAt total h.x)
    (e : h.sheet u - h.sheet t = h.step total)
    (y : ∀ i, ∃ w, Choir μ (disc h.width h.x) (fun l => leg l i) w)
    (r : ∀ l ∈ μ.set, ∀ i, Token h.width q (leg l i) h.x)
    (budget : Price k μ.mass)
    (first : m ≤ 2*p - 2*h.width) (second : m ≤ k+(q+q+p-2*h.width)) :
    Price m (g.mean μ h.x u leg - g.act h.x t -
      ∫ᶻ l, g.soft h.x s (v l) (leg l) ∂μ) := by
  let T (s : Kit) l := ∑ i, g.pair h.x s (leg l i)
  have z {s} (c : h.Valid s) : LiftsOn (T s) μ.set :=
    .sum fun i _ => g.pair_lift c (y i).choose_spec
  change Price m (g.act h.x u + integralZ μ (T u) - g.act h.x t -
    ∫ᶻ l, (g.beat h.x s (v l) + T s l) ∂μ)
  rw [integralZ_add, g.beat_sum a.start.toValid d dt,
    add_sub_right_comm, add_sub_add_comm, ← integralZ_sub]
  refine ((g.secant a b dt e).mono first).add
    ((price_integralZ_finite budget ((z b.end_ok).sub (z a.start.toValid)) ?_).mono second)
  intro l hl
  dsimp only [T]
  rw [← Finset.sum_sub_distrib]
  exact Price.sum fun i _ => g.pair_bend b (r l hl i)

end Gear

end

/-!
## Rigid hits

Moving the score to another point.
-/

section

def Hall.next (h : Hall) (T : Rigid) : Hall :=
  {h with x := T.φ h.x
          loc := by
            change High 0 (z (T.φ h.x))
            rw [T.z_φ]; exact h.loc}

def put (T : Rigid) (v : Color) (x) := T.paint (v (T.φ x))

/-- One state is the rigid pullback of another. -/
structure Relay (h : Hall) (T : Rigid) (s t : Kit) : Prop where
  src : (h.next T).Valid t
  drum : s.d = h.d
  ink : s.ink =ᶠ[nhdsZ h.x] (t.pull T).ink
  A : s.A =ᶠ[nhdsZ h.x] (t.pull T).A

/-- A transported test field. -/
structure Belongs (h : Hall) (T : Rigid) (v w : Color) : Prop where
  src : HolAt w (T.φ h.x)
  eq : v =ᶠ[nhdsZ h.x] put T w

variable {h : Hall} {T : Rigid} {s t : Kit} {u u' v v' : Color}

lemma Belongs.hol [ArcTheory] (a : Belongs h T v v') : HolAt v h.x :=
  ((a.src.comp T.holAt_φ).linear T.paint).congr a.eq.symm

theorem Relay.pull [Drums.Theory] (a : Relay h T s t) : h.Valid (t.pull T) :=
  ⟨a.src.drum, (Drums.Theory.cov T a.src.fit).fit⟩

/-- States with the same valid sheet. -/
structure Same (h : Hall) (s t : Kit) : Prop where
  left : h.Valid s
  right : h.Valid t
  sheet : h.sheet s = h.sheet t

theorem same (a : h.Valid t) (d : s.d = h.d)
    (i : s.ink =ᶠ[nhdsZ h.x] t.ink) (v : s.A =ᶠ[nhdsZ h.x] t.A) : Same h s t := by
  have b := a.fit
  have e := d.trans a.drum.symm
  refine ⟨⟨d, by rw [e]; exact b.loc, b.ink.congr i.symm, b.A.congr v.symm, ?_⟩, a,
    Prod.ext (keys_congr v) (keys_congr ?_)⟩
  · have p : s.A h.x = t.A h.x := by
      obtain ⟨_, j⟩ := v
      exact j mem_disc_self
    rw [Kit.g, Drum.fabric, e, p]
    exact b.det
  · filter_upwards [i] with y hy
    rw [Kit.target, Kit.target, hy]

theorem Relay.same [Drums.Theory] (a : Relay h T s t) : Same h s (t.pull T) :=
  Store.same a.pull a.drum a.ink a.A

theorem Relay.breathe [ArcTheory] (a : Relay h T s t) (b : Belongs h T v v') :
    ∀ᶠ i in nhdsZ 0, Relay h T (breathe s v i) (breathe t v' i) := by
  filter_upwards [a.src.breath b.src] with i ha
  refine ⟨ha, a.drum, a.ink, ?_⟩
  filter_upwards [a.A, b.eq] with y e p
  change s.A y + i • v y = T.paint (t.A _ + i • v' _)
  rw [p, e, map_add, map_smul]
  rfl

namespace Gear
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] (g : Gear B)

theorem act_same (a : Same h s t) : g.act h.x s = g.act h.x t := by
  rw [g.run_eq a.left, g.run_eq a.right, a.sheet]

variable [Drums.Theory]

theorem act_relay (a : Relay h T s t) :
    g.act h.x s = g.pull T (g.act (T.φ h.x) t) :=
  (g.act_same a.same).trans (g.cov _ a.src.fit)

variable [Cart B] [ArcTheory]

theorem beat_relay (a : Relay h T s t) (b : Belongs h T v v') :
    g.beat h.x s v = g.pull T (g.beat (T.φ h.x) t v') := by
  have e := g.touch_spec a.src b.src
  rw [← g.touched a.src b.src] at e
  refine ((e.linear (g.pull T)).congr_line ?_).difZ
  exact (a.breathe b).mono fun _ p => (g.act_relay p).symm

theorem duet_relay (a : Relay h T s t) (b : Belongs h T u u') (c : Belongs h T v v') :
    g.duet h.x s u v = g.pull T (g.duet (T.φ h.x) t u' v') := by
  have e := g.chord_spec a.src b.src c.src
  rw [← g.sounded a.src b.src c.src] at e
  refine ((e.linear (g.pull T)).congr_line ?_).difZ
  exact (a.breathe b).mono fun _ p => (g.beat_relay p c).symm

end Gear

end

/-!
## Rotations

Trace and mixed second variation under a common phase shift.
-/

section

section
variable {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

def ruby (c : KC) (x y : A) := c.re • x - c.im • y
def jade (c : KC) (x y : A) := c.re • y + c.im • x

theorem spin_trace (L : A →ₗ[K] A →ₗ[K] B) (c : KC) (x y u v) :
    L (ruby c x y) (ruby c u v) + L (jade c x y) (jade c u v) =
      c.normSq • (L x u + L y v) := by
  simp [ruby, jade, KC.normSq_apply, smul_add, smul_sub, add_smul,
    pow_two, mul_smul, smul_comm c.re c.im]
  abel

theorem spin_skew (L : A →ₗ[K] A →ₗ[K] B) (c : KC) (x y u v) :
    L (jade c x y) (ruby c u v) - L (ruby c x y) (jade c u v) =
      c.normSq • (L y u - L x v) := by
  simp [ruby, jade, KC.normSq_apply, smul_add, smul_sub, add_smul,
    pow_two, mul_smul, smul_comm c.re c.im]
  abel

end

variable {h : Hall} {T : Rigid} {s t : Kit} {z z' w w' : Hueing} {c : KC}

/-- Fields rotated and pulled on a rigid impact. -/
structure Chime (h : Hall) (T : Rigid) (c : KC) (z z' : Hueing) : Prop where
  src : HolAt z' (T.φ h.x)
  eq : z =ᶠ[nhdsZ h.x] fun x => c • dye T.paint (z' (T.φ x))

lemma red_hol {x} (a : HolAt z x) : HolAt (Tint.re z) x := a.linear (axis true)
lemma blue_hol {x} (a : HolAt z x) : HolAt (Tint.im z) x := a.linear (axis false)

theorem Chime.re (a : Chime h T c z z') :
    Belongs h T (Tint.re z) (ruby c (Tint.re z') (Tint.im z')) := by
  have x := red_hol a.src
  have y := blue_hol a.src
  refine ⟨((HolAt.const _).smul x).sub ((HolAt.const _).smul y), ?_⟩
  filter_upwards [a.eq] with r e
  change Tint.re (z r) = _
  simp only [e, Tint.re_cmul, re_dye, im_dye, put, ruby,
    Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
  rfl

theorem Chime.im (a : Chime h T c z z') :
    Belongs h T (Tint.im z) (jade c (Tint.re z') (Tint.im z')) := by
  have x := red_hol a.src
  have y := blue_hol a.src
  refine ⟨((HolAt.const _).smul y).add ((HolAt.const _).smul x), ?_⟩
  filter_upwards [a.eq] with r e
  change Tint.im (z r) = _
  simp only [e, Tint.im_cmul, re_dye, im_dye, put, jade,
    Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  rfl

namespace Hall
variable [ArcTheory] {u v : Color}

theorem step_smul (b : HolAt v h.x) (a : K) : h.step (a • v) = a • h.step v :=
  Prod.ext (keys_smul b a) (by simp [step])

theorem step_neg (b : HolAt v h.x) : h.step (-v) = -h.step v := by
  simpa using step_smul b (-1)

theorem step_sub (a : HolAt u h.x) (b : HolAt v h.x) :
    h.step (u - v) = h.step u - h.step v :=
  Prod.ext (keys_sub a b) (by simp [step])

theorem step_ruby (c) (a : HolAt u h.x) (b : HolAt v h.x) :
    h.step (ruby c u v) = ruby c (h.step u) (h.step v) := by
  unfold ruby
  rw [step_sub (h := h) (u := c.re • u) (v := c.im • v)
    ((HolAt.const _).smul a) ((HolAt.const _).smul b),
    step_smul a, step_smul b]

theorem step_add (a : HolAt u h.x) (b : HolAt v h.x) :
    h.step (u + v) = h.step u + h.step v :=
  Prod.ext (keys_add a b) (by simp [step])

theorem step_jade (c) (a : HolAt u h.x) (b : HolAt v h.x) :
    h.step (jade c u v) = jade c (h.step u) (h.step v) := by
  unfold jade
  rw [step_add (h := h) (u := c.re • v) (v := c.im • u)
    ((HolAt.const _).smul b) ((HolAt.const _).smul a),
    step_smul a, step_smul b]

end Hall

end

/-!
## Replaying the chord

Quadratic covariance after phase rotation.
-/

section

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [ArcTheory]
variable {h : Hall} {s : Kit} {v w : Color}

namespace Gear
variable (g : Gear B)

def dot (x) (s) (z w : Hueing) :=
  g.duet x s (Tint.re z) (Tint.re w) + g.duet x s (Tint.im z) (Tint.im w)
def skew (x) (s) (z w : Hueing) :=
  g.duet x s (Tint.im z) (Tint.re w) - g.duet x s (Tint.re z) (Tint.im w)

variable {t : Kit} {z z' y y' : Hueing} {c : KC} {T : Rigid}

lemma duet_neg (a : h.Valid s) (b : HolAt v h.x) (d : HolAt w h.x) :
    g.duet h.x s v (-w) = -g.duet h.x s v w := by
  rw [g.sounded a b d, g.sounded a b (show HolAt (-w) h.x from d.neg), Hall.step_neg d, map_neg]

variable [Drums.Theory]

theorem dot_relay (a : Relay h T s t) (b : Chime h T c z z') (d : Chime h T c y y') :
    g.dot h.x s z y = c.normSq • g.pull T (g.dot (T.φ h.x) t z' y') := by
  rw [dot, dot, g.duet_relay a b.re d.re, g.duet_relay a b.im d.im, ← map_add, ← map_smul]
  apply congrArg
  rw [show T.φ h.x = (h.next T).x from rfl]
  have x := red_hol b.src
  have u := blue_hol b.src
  have n := red_hol d.src
  have m := blue_hol d.src
  rw [g.sounded a.src b.re.src d.re.src, g.sounded a.src b.im.src d.im.src,
    g.sounded a.src x n, g.sounded a.src u m]
  rw [Hall.step_ruby (h := h.next T) c x u, Hall.step_jade (h := h.next T) c x u,
    Hall.step_ruby (h := h.next T) c n m, Hall.step_jade (h := h.next T) c n m]
  exact spin_trace ..

theorem skew_relay (a : Relay h T s t) (b : Chime h T c z z') (d : Chime h T c y y') :
    g.skew h.x s z y = c.normSq • g.pull T (g.skew (T.φ h.x) t z' y') := by
  rw [skew, skew, g.duet_relay a b.im d.re, g.duet_relay a b.re d.im, ← map_sub, ← map_smul]
  apply congrArg
  rw [show T.φ h.x = (h.next T).x from rfl]
  have x := red_hol b.src
  have u := blue_hol b.src
  have n := red_hol d.src
  have m := blue_hol d.src
  rw [g.sounded a.src b.im.src d.re.src, g.sounded a.src b.re.src d.im.src,
    g.sounded a.src u n, g.sounded a.src x m]
  rw [Hall.step_ruby (h := h.next T) c x u, Hall.step_jade (h := h.next T) c x u,
    Hall.step_ruby (h := h.next T) c n m, Hall.step_jade (h := h.next T) c n m]
  exact spin_skew ..

theorem beat_scaled (a : Relay h T s t) (r : K) (b : HolAt w (T.φ h.x))
    (e : v =ᶠ[nhdsZ h.x] fun x => r • T.paint (w (T.φ x))) :
    g.beat h.x s v = r • g.pull T (g.beat (T.φ h.x) t w) := by
  have l : Belongs h T v (r • w) :=
    ⟨(HolAt.const _).smul b, e.mono fun _ k => k.trans (map_smul T.paint r _).symm⟩
  rw [g.beat_relay a l, show T.φ h.x = (h.next T).x from rfl, g.touched a.src l.src,
    g.touched a.src b, Hall.step_smul (h := h.next T) b, map_smul, map_smul]

theorem soft_relay (a : Relay h T s t) (b : HolAt w (T.φ h.x))
    (e : v =ᶠ[nhdsZ h.x] fun x => c.normSq • T.paint (w (T.φ x)))
    {leg leg' : Bool → Hueing} (l : ∀ i, Chime h T c (leg i) (leg' i)) :
    g.soft h.x s v leg = c.normSq • g.pull T (g.soft (T.φ h.x) t w leg') := by
  rw [soft, soft, g.beat_scaled a _ b e, map_add, smul_add, map_sum, Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => g.dot_relay a (l i) (l i))

variable {Z : Type} [Tint Z B] [Hue B Z]

omit [ArcTheory] [Cart B] [Drums.Theory] in
theorem first_pack : g.first h.x s z =
    Tint.pack (g.beat h.x s (Tint.re z)) (g.beat h.x s (Tint.im z)) := rfl

omit [Drums.Theory] in
theorem second_pack (a : h.Valid s)
    (b : HolAt (Tint.re z) h.x) (d : HolAt (Tint.im z) h.x) (k : HolAt (Tint.im y) h.x) :
    g.second h.x s z (Tint.bar y) = Tint.pack (g.dot h.x s z y) (g.skew h.x s z y) := by
  change Tint.pack
    (g.duet h.x s (Tint.re z) (Tint.re (Tint.bar y))
      - g.duet h.x s (Tint.im z) (Tint.im (Tint.bar y)))
    (g.duet h.x s (Tint.im z) (Tint.re (Tint.bar y))
      + g.duet h.x s (Tint.re z) (Tint.im (Tint.bar y))) = _
  rw [Tint.re_bar, Tint.im_bar, g.duet_neg a d k, g.duet_neg a b k,
    sub_neg_eq_add, ← sub_eq_add_neg]
  rfl

variable [AddCommGroup Z] [Module KC Z] [Tint.Plus Z B] [Tint.Turns Z B]

theorem first_relay (a : Relay h T s t) (b : Chime h T c z z') :
    g.first h.x s z = c • dye (g.pull T) (g.first (T.φ h.x) t z') := by
  have x := red_hol b.src
  have u := blue_hol b.src
  rw [g.first_pack, g.beat_relay a b.re, g.beat_relay a b.im,
    show T.φ h.x = (h.next T).x from rfl, g.first_pack, g.touched a.src b.re.src,
    g.touched a.src b.im.src, g.touched a.src x, g.touched a.src u,
    Hall.step_ruby (h := h.next T) c x u, Hall.step_jade (h := h.next T) c x u]
  apply Tint.ext <;> simp [Tint.re_cmul, Tint.im_cmul, re_dye, im_dye, ruby, jade]

variable [Module K Z] [Tint.Via K Z B]

theorem second_relay (a : Relay h T s t) (b : Chime h T c z z') (d : Chime h T c y y') :
    g.second h.x s z (Tint.bar y) =
      c.normSq • dye (g.pull T) (g.second (T.φ h.x) t z' (Tint.bar y')) := by
  rw [g.second_pack a.same.left b.re.hol b.im.hol d.im.hol, g.dot_relay a b d, g.skew_relay a b d,
    show T.φ h.x = (h.next T).x from rfl,
    g.second_pack a.src (red_hol b.src) (blue_hol b.src) (blue_hol d.src)]
  apply Tint.ext <;> simp [Tint.re_smul, Tint.im_smul, re_dye, im_dye]

theorem mixed_relay (a : Relay h T s t) (b : HolAt z' (T.φ h.x))
    (e : z =ᶠ[nhdsZ h.x] fun x => c.normSq • dye T.paint (z' (T.φ x)))
    {leg leg' : Bool → Hueing} (l : ∀ i, Chime h T c (leg i) (leg' i)) :
    g.mixed h.x s z leg = c.normSq • dye (g.pull T) (g.mixed (T.φ h.x) t z' leg') := by
  rw [mixed, mixed, g.second_relay a (l _) (l _), map_add, smul_add]
  refine congrArg₂ (·+·) ?_ rfl
  rw [g.first_pack, show T.φ h.x = (h.next T).x from rfl, g.first_pack]
  apply Tint.ext
  · rw [Tint.re_pack, Tint.re_smul, re_dye, Tint.re_pack]
    refine g.beat_scaled a _ (red_hol b) ?_
    filter_upwards [e] with x p
    change Tint.re (z x) = _
    rw [p, Tint.re_smul, re_dye]
    rfl
  · rw [Tint.im_pack, Tint.im_smul, im_dye, Tint.im_pack]
    refine g.beat_scaled a _ (blue_hol b) ?_
    filter_upwards [e] with x p
    change Tint.im (z x) = _
    rw [p, Tint.im_smul, im_dye]
    rfl

end Gear

end

/-!
## Silence

Dependence of the score on germs.
-/

section

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [ArcTheory]
variable {h : Hall} {s : Kit} {v w : Color}

namespace Gear
variable (g : Gear B)

variable {t : Kit} {v' w' : Color} {z z' : Hueing}
omit [ArcTheory] in
lemma step_congr (e : v =ᶠ[nhdsZ h.x] v') : h.step v = h.step v' :=
  Prod.ext (keys_congr e) rfl

theorem beat_congr (a : Same h s t) (e : v =ᶠ[nhdsZ h.x] v') (b : HolAt v' h.x) :
    g.beat h.x s v = g.beat h.x t v' := by
  rw [g.touched a.right b, g.touched a.left (b.congr e.symm), step_congr e]
  change difZ (g.run h) _ _ = difZ (g.run h) _ _
  rw [a.sheet]

theorem duet_congr (a : Same h s t) (e : v =ᶠ[nhdsZ h.x] v') (b : HolAt v' h.x)
    (f : w =ᶠ[nhdsZ h.x] w') (d : HolAt w' h.x) :
    g.duet h.x s v w = g.duet h.x t v' w' := by
  rw [g.sounded a.right b d, g.sounded a.left (b.congr e.symm) (d.congr f.symm),
    step_congr e, step_congr f]
  change g.chordAt h _ _ _ = g.chordAt h _ _ _
  rw [a.sheet]

structure Sync (h : Hall) (z z' : Hueing) : Prop where
  eq : z =ᶠ[nhdsZ h.x] z'
  hol : HolAt z' h.x

section
omit [ArcTheory]
theorem Sync.red (a : Sync h z z') : Tint.re z =ᶠ[nhdsZ h.x] Tint.re z' :=
  a.eq.mono fun _ e => congrArg (axis true) e
theorem Sync.blue (a : Sync h z z') : Tint.im z =ᶠ[nhdsZ h.x] Tint.im z' :=
  a.eq.mono fun _ e => congrArg (axis false) e
end

theorem pair_congr (a : Same h s t) (b : Sync h z z') :
    g.pair h.x s z = g.pair h.x t z' := by
  have x := red_hol b.hol
  have y := blue_hol b.hol
  rw [pair, pair, g.duet_congr a b.red x b.red x, g.duet_congr a b.blue y b.blue y]

theorem mean_congr (a : Same h s t) {μ : MeasureZ (Label K)} {leg leg'}
    (b : ∀ l ∈ μ.set, ∀ i, Sync h (leg l i) (leg' l i)) :
    g.mean μ h.x s leg = g.mean μ h.x t leg' :=
  congrArg₂ (·+·) (g.act_same a) (integralZ_congr fun l e =>
    Finset.sum_congr rfl fun i _ => g.pair_congr a (b l e i))

section
variable {Z : Type} [Tint Z B] [Hue B Z]

theorem first_congr (a : Same h s t) (b : Sync h z z') :
    g.first h.x s z = g.first h.x t z' :=
  congrArg₂ Tint.pack (g.beat_congr a b.red (red_hol b.hol))
    (g.beat_congr a b.blue (blue_hol b.hol))

theorem second_congr (a : Same h s t) (b : Sync h z z') {u u'} (d : Sync h u u') :
    g.second h.x s z (Tint.bar u) = g.second h.x t z' (Tint.bar u') := by
  have x := red_hol b.hol
  have y := blue_hol b.hol
  have n := red_hol d.hol
  have m := blue_hol d.hol
  rw [g.second_pack a.right x y m, g.second_pack a.left (x.congr b.red.symm)
    (y.congr b.blue.symm) (m.congr d.blue.symm)]
  unfold dot skew
  rw [g.duet_congr a b.red x d.red n, g.duet_congr a b.blue y d.blue m,
    g.duet_congr a b.blue y d.red n, g.duet_congr a b.red x d.blue m]

theorem mixed_congr [Add Z] (a : Same h s t) (b : Sync h z z') {leg leg'}
    (l : ∀ i, Sync h (leg i) (leg' i)) :
    g.mixed h.x s z leg = g.mixed h.x t z' leg' :=
  congrArg₂ (·+·) (g.first_congr a b) (g.second_congr a (l _) (l _))

end

omit [ArcTheory] in
lemma beat_at_zero (x) : g.beat x s 0 = 0 := difZ_dir_zero ..
omit [ArcTheory] in
lemma duet_at_zero (x) : g.duet x s 0 v = 0 := difZ_dir_zero ..

theorem soft_mute (a : h.Valid s) (e : v =ᶠ[nhdsZ h.x] 0) {leg}
    (l : ∀ i, leg i =ᶠ[nhdsZ h.x] 0) :
    g.soft h.x s v leg = 0 := by
  have m : Same h s s := ⟨a, a, rfl⟩
  rw [soft, g.beat_congr m e (.const 0), beat_at_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [g.pair_congr m ⟨l i, .const 0⟩, pair, Tint.re_zero, Tint.im_zero, duet_at_zero, add_zero]

variable {Z : Type} [Tint Z B] [Hue B Z] [AddCommGroup Z] [Tint.Plus Z B]

theorem first_mute (a : h.Valid s) (e : z =ᶠ[nhdsZ h.x] 0) :
    g.first h.x s z = 0 := by
  have m : Same h s s := ⟨a, a, rfl⟩
  rw [g.first_congr m ⟨e, .const 0⟩, g.first_pack, Tint.re_zero, Tint.im_zero, beat_at_zero]
  apply Tint.ext <;> simp

theorem mixed_mute (a : h.Valid s) (e : z =ᶠ[nhdsZ h.x] 0) {leg}
    (l : ∀ i, leg i =ᶠ[nhdsZ h.x] 0) :
    g.mixed h.x s z leg = 0 := by
  have m : Same h s s := ⟨a, a, rfl⟩
  rw [mixed, g.first_mute a e, zero_add, g.second_congr m ⟨l true, .const 0⟩ ⟨l false, .const 0⟩,
    g.second_pack (z := 0) (y := 0) a (red_hol (.const 0))
      (blue_hol (.const 0)) (blue_hol (.const 0))]
  apply Tint.ext <;> simp [dot, skew, duet_at_zero]

end Gear

end

/-!
## The pitch of the fabric

Explicit responses through fabric.
-/

section

open Drum

def fringe (x : KV 4) := addend.flip (X x)

lemma frame_touch (d : Drum K) (x) (A v : Color) :
    HasDifZ (fun B : Color => d.coframe x (B x)) A v (fringe x (v x)) := by
  rw [← hasDifZ_line_iff]
  simp only [Pi.add_apply, Pi.smul_apply, cloth_diff, map_smul, LinearMap.smul_apply]
  have i : HasDifZ (fun t : K => t) 0 1 1 := HasDifZ.id
  exact ((HasDifZ.const (d.coframe x (A x))).add (i.smul (.const (addend (v x)
    (X x))))).congr_value (by simp; rfl)

lemma fabric_touch (d : Drum K) (x) (A v : Color) :
    difZ (fun B : Color => d.fabric B x) A v =
      stitchBoth (d.coframe x (A x)) (fringe x (v x)) := by
  let k : Sq 4 K := Matrix.of fun i j =>
    difZ omega x (Pi.single i 1) * difZ omega x (Pi.single j 1)
  have p := frame_touch d x A v
  have e := ((p.bilinear p pairAll).add (.const k)).difZ
  rw [add_zero, add_comm (pairAll (fringe x _) _)] at e
  exact e

lemma fabric_both (d : Drum K) (x) (A v w : Color) :
    difZ (fun B => difZ (fun C : Color => d.fabric C x) B w) A v =
      stitchBoth (fringe x (v x)) (fringe x (w x)) := by
  simp_rw [fabric_touch]
  exact ((frame_touch d x A v).linear (stitchBoth.flip (fringe x (w x)))).difZ

variable [FrameTheory] [Drums.Theory]

theorem fabric_beat (s : Kit) (x) (v : Color) :
    fabricGear.beat x s v =
      stitchBoth (s.d.coframe x (s.A x)) (fringe x (v x)) :=
  fabric_touch ..

theorem fabric_duet (s : Kit) (x) (v w : Color) :
    fabricGear.duet x s v w =
      stitchBoth (fringe x (v x)) (fringe x (w x)) :=
  fabric_both ..

lemma fabric_pair {z : Hueing} (s : Kit) {x} {p : Paint KC} {c : KC}
  (e : z x = c • p) (a : KC.normSq c = 1) :
    fabricGear.pair x s z =
      stitchBoth (fringe x (Tint.re p)) (fringe x (Tint.re p)) +
      stitchBoth (fringe x (Tint.im p)) (fringe x (Tint.im p)) := by
  rw [Gear.pair, fabric_duet, fabric_duet]
  have n : fringe x (Tint.re z x) = ruby c (fringe x (Tint.re p)) (fringe x (Tint.im p)) := by
    change fringe x (Tint.re (z x)) = _
    rw [e, Tint.re_cmul, map_sub, map_smul, map_smul]
    rfl
  have m : fringe x (Tint.im z x) = jade c (fringe x (Tint.re p)) (fringe x (Tint.im p)) := by
    change fringe x (Tint.im (z x)) = _
    rw [e, Tint.im_cmul, map_add, map_smul, map_smul]
    rfl
  rw [n, m, spin_trace, a, one_smul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store
