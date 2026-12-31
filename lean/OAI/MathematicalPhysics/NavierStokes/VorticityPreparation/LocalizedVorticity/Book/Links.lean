module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Winches
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Gate.Product

/-!
# Wiring and active multiplication at the cable level

Packet primitives for a single wiring layer: copies (including
erasure), two-way joins, and shuffles. Compared to the gate
interface we can require dim **actual** inputs, needed for the long
journeys. Also the two-lane product instruction for an active layer.
Cf. Paper I, "Applying matrices stored in arrays of packets".
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Shift and lane permutation geometry

For the residue permutations in the routing compiler of Paper I, the
first long slide tags each lane with its image lane. Then a local
slide, then erase tags with another long slide.
We arrange even the lane shifts for ordinary rectangle moves as
instances of a common amount of travel (three hops).

Layouts handed to small and large slide specifications. All positions
here are between moves (there will be washes, so even between the hops
we use the active sink layout).
-/

namespace VorticityPreparation.LocalizedVorticity.Book

open scoped FastVector Gate.Pay

open Gate Sheet

variable {p : Cell} {R : ℝ} {w m : ℕ} {ι L : Type}

structure Hall (p : Cell) (R : ℝ) (w m : ℕ) [Fintype L] (n : L → ℕ) : Prop where
  refine : p.Refinement m
  range : R ∈ Set.Icc 1 p.L
  span : 8 * (p.pitch * 2 ^ w) ≤ R
  count : (Fintype.card L : ℝ) ≤ p.N ^ (0.001 : ℝ)
  inj : Function.Injective n
  bound (i) : (n i : ℝ) ≤ p.N

structure Plot (w : ℕ) (s : ι → Site) (l : ι → L) : Prop where
  cube (i) : Cube w (s i)
  spot : OnePer s l

abbrev home (p : Cell) (n : L → ℕ) (s : ι → Site) (l : ι → L) :=
  atLane p (base p ∘ s) l (stripe p ∘ n)

structure Hop (p : Cell) (R : ℝ) [Fintype ι] (x y : ι → R3) : Prop where
  left : Ready p R x
  right : Ready p R y
  spec : LargeSlide.Addressed p x y ∨ Routed p x y (fun _ => 0)

def Flight (p : Cell) (R : ℝ) [Fintype ι] (x y : ι → R3) : Prop :=
  ∃ v w, Hop p R x v ∧ Hop p R v w ∧ Hop p R w y

theorem Hop.symm [Fintype ι] {x y : ι → R3} (h : Hop p R x y) : Hop p R y x := by
  refine ⟨h.right, h.left, ?_⟩
  rcases h.spec with hs | hs
  · obtain ⟨i, j, r, f, hij, hr, hr', tag, other, delta⟩ := hs
    left
    refine ⟨i, j, r, f, hij, hr, hr', fun _ => (other _ _ hij).symm.trans (tag _),
      fun a k hk => (other a k hk).symm, ?_⟩
    intro a b e
    rw [← neg_sub, delta a b e, neg_sub]
  · right
    exact hs.symm

namespace Flight

private theorem decode {P a b r x y : ℤ}
    (ha : a ∈ Set.Ico 0 P) (hb : b ∈ Set.Ico 0 P)
    (h : (a + P * x) % (P * r) = (b + P * y) % (P * r)) :
    a = b ∧ x % r = y % r := by
  have e : a = b := by
    have md : (a + P * x) % P = (b + P * y) % P :=
      Int.ModEq.of_dvd (dvd_mul_right P r) h
    simpa [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] using md
  subst b
  exact ⟨rfl, Int.ModEq.mul_left_cancel' (ha.1.trans_lt ha.2).ne'
    (Int.ModEq.add_left_cancel' a h)⟩

end Flight

namespace Hall

variable [Fintype L] [Cash p] {n : L → ℕ} {s : ι → Site} {l : ι → L}

variable (H : Hall p R w m n)
include H

theorem grounds (h : ∀ i, Cube w (s i)) : Grounds p R (base p ∘ s) where
  toSiteGrid := base_sites H.refine _
  lo := H.range.1
  hi := H.range.2.trans (by pay)
  lean_hi _ := H.range.2
  bound i := (base_norm (h i)).trans (by linarith only [H.span, H.range.1])

theorem tray (h : Plot w s l) : Tray p R (base p ∘ s) l where
  toGrounds := H.grounds h.cube
  one _ _ e := h.spot (base_inj e)
  few := H.count.trans (by pay)

theorem wide : Spacious p (stripe p ∘ n) := stripe_wide H.inj H.bound

variable [Fintype ι]

theorem bank (h : Plot w s l) : Bank p R (home p n s l) :=
  have t := H.tray h
  Sheet.bank H.range.2 t.toSiteGrid t.one (H.count.trans (by pay)) H.inj H.bound
    (t.inside H.wide.dry.toLayout)

theorem ready (h : Plot w s l) : Ready p R (home p n s l) :=
  (H.tray h).ready H.wide.dry

private theorem large (h : Plot w s l) {y : ι → R3} (hy : Ready p R y)
    {i j : Axis} (hij : i ≠ j)
    {r : ℕ} (hr : 0 < r) (hb : (r : ℝ) ≤ p.N ^ (0.001 : ℝ))
    (same : ∀ a k, k ≠ j → home p n s l a k = y a k)
    (by_tag : ∀ a b, l a = l b → (2 ^ m * s a i) % r = (2 ^ m * s b i) % r →
      y a j - home p n s l a j = y b j - home p n s l b j) :
    Hop p R (home p n s l) y := by
  obtain ⟨P, he⟩ := P_int H.refine
  have hp : 0 < P := by exact_mod_cast (show (0 : ℝ) < P by rw [← he]; pay)
  have hn a : (n (l a) : ℤ) ∈ Set.Ico 0 (P : ℤ) := by
    have : (n (l a) : ℝ) < P := (H.bound _).trans_lt (by rw [← he]; pay)
    exact ⟨by positivity, by exact_mod_cast this⟩
  let tag a : ℤ := n (l a) + P * (2 ^ m * s a i)
  refine ⟨H.ready h, hy, .inl ⟨i, j, P * r, tag, hij, Nat.mul_pos hp hr, ?_, ?_, same, ?_⟩⟩
  · rw [Nat.cast_mul, ← he]
    pay [hb]
  · intro a
    simp only [home, atLane, tag, PiLp.add_apply, base_apply, Function.comp_apply,
      PiLp.smul_apply, smul_eq_mul, stripe_apply]
    push_cast
    rw [← he, H.refine.eqn, Cell.P]
    ring
  · intro a b e
    rw [Nat.cast_mul] at e
    obtain ⟨e₁, e₂⟩ := Flight.decode (hn a) (hn b) e
    exact by_tag _ _ (H.inj (by exact_mod_cast e₁)) e₂

/-- Shifting some lanes; the displacement depends only on lane.
Intermediate hops inside the same cube. -/
theorem shift (h : Plot w s l) {t : ι → Site} (hc : ∀ a, Cube w (t a))
    (hl : ∀ a b, l a = l b → t a - s a = t b - s b) :
    Flight p R (home p n s l) (home p n t l) := by
  let path (u : ℕ) (a : ι) (k : Axis) := if k.val < u then t a k else s a k
  have plot u : Plot w (path u) l := {
    cube := fun a k => by
      unfold path
      by_cases e : k.val < u
      · simpa [e] using hc a k
      · simpa [e] using h.cube a k
    spot := by
      intro a b hs he
      refine h.spot (funext fun k => ?_) he
      have ha := congrFun hs k
      have hb : t a k - s a k = t b k - s b k := congrFun (hl a b he) k
      unfold path at ha
      split at ha <;> omega }
  have step (j : Axis) : Hop p R (home p n (path j.val) l)
      (home p n (path (j.val + 1)) l) := by
    obtain ⟨i, hij⟩ := exists_ne j
    refine H.large (plot _) (H.ready (plot _)) hij Nat.one_pos
      (by rw [Nat.cast_one]; pay) ?_ ?_
    · intro a k hne
      have he : (k.val < j.val + 1) = (k.val < j.val) := by
        have : k.val ≠ j.val := Fin.val_ne_of_ne hne
        apply propext
        omega
      simp only [home, atLane, PiLp.add_apply, Function.comp_apply, base_apply, path, he]
    · intro a b he _
      have hz : (t a j : ℝ) - s a j = (t b j : ℝ) - s b j := by
        exact_mod_cast congrFun (hl a b he) j
      simp [home, atLane, path, base_apply, ← mul_sub, hz]
  have h₀ : path 0 = s := funext fun _ => funext fun _ => ite_eq_right (Nat.not_lt_zero _)
  have h₃ : path 3 = t := funext fun _ => funext fun k => ite_eq_left k.isLt
  rw [← h₀, ← h₃]
  exact ⟨_, _, step 0, step 1, step 2⟩

/-- Within-site permutation controlled by a residue.

In a coordinate j distinct from controlling coordinate i, tag
the lane by the image lane under that site's permutation (still
decode the old lane in i). Conversely, tag final lane by the old.
These tag hops are allowed since the amount of translation along
j is determined by the starting lane and the residue. In between,
a local slide on lane-pairs bridges the two tagged layouts.
-/
theorem perm (h : Plot w s l) {r : ℕ} (hr : 0 < r)
    (hb : (r : ℝ) ≤ p.N ^ (0.001 : ℝ))
    {i : Axis} {f : Site → Equiv.Perm L}
    (hf : ∀ x y : Site, 2 ^ m * x i % r = 2 ^ m * y i % r → f x = f y) :
    let d a := f (s a) (l a)
    Plot w s d ∧ Flight p R (home p n s l) (home p n s d) := by
  intro d
  let rel a b := 2 ^ m * s a i % r = 2 ^ m * s b i % r
  have iff_lane a b (he : rel a b) : d a = d b ↔ l a = l b := by
    unfold d
    rw [hf _ _ he, Equiv.apply_eq_iff_eq]
  have h' : Plot w s d :=
    ⟨h.cube, fun a b hs hd => h.spot hs ((iff_lane a b (by unfold rel; rw [hs])).mp hd)⟩

  obtain ⟨j, hj⟩ := exists_ne i
  let tag (x : L × L) : R3 :=
    WithLp.toLp 2 fun k => stripe p (n (if k = j then x.2 else x.1)) k
  have wide : Spacious p tag := by
    refine stripe_mix ?_ (fun _ _ => H.bound _)
    intro x y e
    exact Prod.ext
      (H.inj (by simpa [Ne.symm hj] using congrFun e i))
      (H.inj (by simpa using congrFun e j))

  have pair {u v : ι → L} (hu : Plot w s u) :
      Tray p R (base p ∘ s) (fun a => (u a, v a)) := {
    toGrounds := (H.tray hu).toGrounds
    one := fun _ _ e g => (H.tray hu).one e (congrArg Prod.fst g)
    few := by rw [Few, Fintype.card_prod, Nat.cast_mul]; pay [H.count] }
  have step {u v : ι → L} (hu : Plot w s u) (he : ∀ a b, rel a b → u a = u b → v a = v b) :
      Hop p R (home p n s u) (atLane p (base p ∘ s) (fun a => (u a, v a)) tag) := by
    refine H.large hu ((pair hu).ready wide.dry) hj.symm hr hb ?_ ?_
    · intro a k hk
      simp [home, atLane, tag, hk]
    · intro a b g e
      simp [home, atLane, tag, g, he _ _ e g]

  have hi := step h (fun a b e => (iff_lane a b e).mpr)
  have ho := step h' (fun a b e => (iff_lane a b e).mp)
  refine ⟨h', _, _, hi, ⟨hi.right, ho.right, .inr ?_⟩, ho.symm⟩
  exact (pair h).route wide.dry.toLayout
    (wide.reindex Prod.swap_injective).dry.toLayout (z := fun _ => 0) (by simp)

end Hall

end VorticityPreparation.LocalizedVorticity.Book

/-! ## Link specifications and shuffle primitives -/

open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity
open Lens Set

variable {ι κ σ : Type}

namespace Book
open Gate
open scoped Gate.Pay

/-- A signal on a bus travels from all inputs on that bus to
all outputs on the same bus. -/
structure Links (ι κ σ : Type) where
  src : ι → σ
  dst : κ → σ
  weight : ι → ℝ

namespace Links

variable [Fintype ι] (L : Links ι κ σ)

structure Valid : Prop where
  all : Function.Surjective L.src
  card (j) : (fiber L.src j).card ≤ 2
  setting (i) : Setting (L.weight i)

def act (v : ι → ℂ) (j : κ) : ℂ :=
  ∑ i ∈ fiber L.src (L.dst j), L.weight i * v i

def Agrees (x : Wire ι) : Prop :=
  ∀ b i j, L.src i = L.src j → x.ink b i = x.ink b j

variable (p : Cell)

abbrev cap := p.E ^ (1e-12 : ℝ)
abbrev err := p.E ^ (-2.8 : ℝ)

def spec (k : Register) : WireSpec ι κ where
  pre x := Gate.Valid p (cap p) x ∧ LargeSlide.Dim p x ∧ L.Agrees x
  post x y := ∀ wt : Bool → σ → ℂ, (∀ b i, x.ink b i = wt b (L.src i)) →
    Effect p k y (fun b => wt b ∘ L.dst) (L.act (x.read k)) (err p)

abbrev Wired [Fintype κ] (r : Rig) (k : Register) (x : ι → R3) (y : κ → R3) :=
  BuildWithin p r 100 x y (L.spec p k)

def unary (par : κ → ι) : Links ι κ ι where
  src := id
  dst := par
  weight _ := 1

@[simp] theorem fiber_id (i : ι) : fiber id i = {i} := by ext; simp

theorem unary_valid (par : κ → ι) : (unary par).Valid where
  all := Function.surjective_id
  card j := by simp [unary]
  setting i := by norm_num [Setting, unary]

theorem unary_act (par : κ → ι) (v : ι → ℂ) : (unary par).act v = v ∘ par := by
  funext j
  simp [act, unary]

end Links

/-!
### Cascade on a shuffle

Each hop boosts by the same c; after three hops, compensate by
broadcasting in place. Allow a bit of degradation in accuracy at
each step. Large slides also need actual signals very dim; the ink,
and thus this dimness, is preserved.
-/

variable {p : Cell} {k : WashKit} {r : Rig} {R : ℝ}

theorem Links.unary_post [Fintype ι] {par : κ → ι} {reg : Register} {x : Wire ι} {y : Wire κ}
    {ε} (h : Effect p reg y (fun b => x.ink b ∘ par) (x.read reg ∘ par) ε)
    (he : ε ≤ Links.err p) :
    ((Links.unary par).spec p reg).post x y := by
  intro wt hw
  rw [Links.unary_act]
  exact ⟨h.packet, fun b i => (h.ink b i).trans (hw _ _), fun i => (h.near i).mono he⟩

namespace Signal

abbrev step (p : Cell) (k : WashKit) (g : ℝ) : WireSpec ι ι :=
  let b := broadcast p k (id : ι → ι) (fun _ => g)
  { b with pre := fun x => b.pre x ∧ LargeSlide.Dim p x }

theorem lift {g} :
    (broadcast p k (id : ι → ι) (fun _ => g)).Refines (step p k g) :=
  fun _ h => ⟨h.1, fun _ => id⟩

/-- Invariant after several steps. -/
abbrev Played (p : Cell) (reg : Register) (x : Wire ι) (a ε : ℝ) (y : Wire ι) :=
  Effect p reg y x.ink (fun i => a * x.read reg i) ε

abbrev worse (p : Cell) (g ε : ℝ) :=
  p.E ^ (-2.92 : ℝ) + (|g| * (readCost * ε)) * 10

theorem more [Cash p] (hr : k.toRegister.Good p.N) {x y : Wire ι} {a ε}
    (hx : Gate.Valid p (Links.cap p) x) (hd : LargeSlide.Dim p x)
    (hy : Played p k.toRegister x a ε y) (ha : |a| ≤ 100) (he : ε ≤ 1)
    {g} {Q} (next : ∀ z, Played p k.toRegister x (g * a) (worse p g ε) z → Q z) :
    (step p k g).wp y Q := by
  refine ⟨⟨?_, ?_⟩, fun z hz => next z ?_⟩
  · exact hy.valid hr (by pay) (fun i => by pay [hx.bound hr i, ha, he])
      (fun b i => by pay [hx.coeff b i])
  · intro i
    rw [Wire.c, hy.ink]
    exact hd i
  · change Effect .. at hz
    refine hz.change hr hy.ink (fun i => ?_)
    rw [id_eq, Complex.ofReal_mul, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hy.read hr i) (norm_nonneg _)) (by norm_num))

variable [Fintype ι] (D : Parts p r R k)
include D

variable [Cash p]

abbrev gain (k : WashKit) := k.boost .center 0

theorem hop (large : LargeSlide.Builder p r R) {x y : ι → R3}
    (h : Hop p R x y) (T : Clock p r) :
    Build p r T 3 x y (step p k (gain k)) := by
  have hx := h.left
  have hy := h.right
  rcases h.spec with g | g
  · have glide := Build.tick (T := T.drop 1)
      (large D.reg g hx.toSeated hy.toSeated ((T.drop 1).increment 0))
    refine ((Broadcast.wash D hx.toSeated hx.ports T).seq
      (glide.seq (Broadcast.wash D hy.toSeated hy.ports _))).verify ?_
    rintro a ⟨ha, dim⟩
    have old := Broadcast.verify D le_rfl (par := id) (arm := fun _ : ι => .center)
      (z := fun _ => 0) (g := fun _ => gain k) (fun _ => rfl) a ha
    refine ⟨⟨old.1.1, fun u hu => ?_⟩, old.2⟩
    obtain ⟨st, post⟩ := old.1.2 u hu
    refine ⟨⟨st, fun i => ?_⟩, post⟩
    change Effect .. at hu
    rw [Wire.c, hu.ink]
    exact dim _
  · exact (D.send hx hy.toSeated g hy.ports (g := fun _ => gain k)
      (fun _ => rfl) T).verify lift

end Signal

section
open Signal

variable [Cash p]
variable [Fintype ι]

/-- Implement one shuffle. Each hop boosts by c, independent of the
wire; use a fourth (stationary arithmetic) instruction to compensate
at destination. -/
theorem Flight.wired (D : Parts p r R k) (large : LargeSlide.Builder p r R)
    {x y : ι → R3} (h : Flight p R x y) (home : Bank p R y) :
    (Links.unary id).Wired p r k.toRegister x y := by
  obtain ⟨u, v, o, n, e⟩ := h
  let c := gain k
  obtain ⟨(hc : _ ≤ c), hhi⟩ := D.tunable.zero .center
  have hpos : 0 < c := by pay [hc]
  have hi : |c⁻¹ ^ 3| ≤ 8 := by pay [hc]
  refine ⟨12, by decide, fun T => ?_⟩
  have last S : Build p r S 3 y y (step p k (c⁻¹ ^ 3)) :=
    (D.tune e.right e.right (fun _ => hi)
      (fun _ hf => home.route (hf _)) S).verify lift
  refine ((hop D large o T).seq ((hop D large n _).seq
    ((hop D large e _).seq (last _)))).verify ?_
  rintro x ⟨hx, hd, -⟩
  refine Contract.step ⟨hx.mono (by pay) le_rfl (by pay), hd⟩ fun y hy => ?_
  change Played _ _ x c _ y at hy
  rw [Contract.wp_seq]
  refine more D.reg hx hd hy (by pay [hc, hhi]) (by pay) fun z hz => ?_
  rw [Contract.wp_seq]
  refine more D.reg hx hd hz (by pay [hc, hhi]) (by pay [hc, hhi]) fun z hz => ?_
  refine more D.reg hx hd hz (by pay [hc, hhi]) (by pay [hc, hhi]) fun z hz => ?_
  rw [show c⁻¹ ^ 3 * (c * (c * c)) = 1 by field_simp] at hz
  simp only [Played, Complex.ofReal_one, one_mul] at hz
  exact Links.unary_post hz (by pay [hc, hhi])

end

/-! ### Local edits -/

def Links.joining (dst : ι → κ) (g : ι → ℝ) : Links ι κ κ where
  src := dst
  dst := id
  weight := g

namespace Hall
variable [Cash p]
variable [Fintype ι] [Fintype κ]
variable {w m : ℕ} {L : Type} [Fintype L] {n : L → ℕ}
variable (H : Hall p R w m n) (D : Parts p r R k)
variable {s : ι → Site} {l : ι → L} {t : κ → Site} {q : κ → L}
variable {par : κ → ι}
include H D

theorem copy (F : Fork l q par)
    (h : Plot w s l) (h' : Plot w t q) (same : ∀ i, s (par i) = t i) :
    (Links.unary par).Wired p r k.toRegister (home p n s l) (home p n t q) := by
  refine ⟨6, by decide, fun T =>
    (F.build D (H.tray h) (H.tray h') (fun i => congrArg _ (same i))
      H.wide.dry H.wide.dry T).verify ?_⟩
  exact fun _ hx =>
    ⟨hx.1.mono (by pay) le_rfl (by pay), fun _ hy => Links.unary_post hy (by pay)⟩

theorem erase (h : Plot w s l) (h' : Plot w t q) (same : ∀ i, s (par i) = t i)
    (lane : ∀ i, l (par i) = q i)
    (keep : L → Prop) (live : ∀ i, i ∈ Set.range par ↔ keep (l i)) :
    (Links.unary par).Wired p r k.toRegister (home p n s l) (home p n t q) := by
  classical
  let J : Join l q par := {
    key := id
    tag b := if keep b then some false else none
    tags _ _ e _ := e
    lane := lane
    inj _ _ e := h'.spot (by rw [← same, ← same, e]) (by rw [← lane, ← lane, e])
    live i := by simp [live] }
  refine ⟨3, by decide, fun T =>
    (J.build D (H.tray h) (t := base p ∘ t) (fun i => congrArg _ (same i))
      H.wide.dry H.wide (f := fun _ => 1) (by norm_num) T).verify ?_⟩
  intro x hx
  refine ⟨hx.1.mono (by pay) le_rfl (by pay), fun y hy => ?_⟩
  change Effect .. at hy
  simp only [Function.comp_apply, Complex.ofReal_one, one_mul] at hy
  exact Links.unary_post hy (by pay)

/-- Several (at most two) input ports may aim at the same output.
Make them colocated by a broadcasting pass (with distinct wash
inputs, and gains tuned to link weights); merge at zero cost. -/
theorem fuse (F : Fork l q par)
    (h : Plot w t q) (same : ∀ i, s (par i) = t i)
    {g : L → ℝ} (hg : ∀ i, |g i| ≤ 8)
    (ok : (Links.joining par (g ∘ q)).Valid) :
    (Links.joining par (g ∘ q)).Wired p r k.toRegister (home p n t q) (home p n s l) := by
  choose a ha using ok.all
  let sum : Fold par := ⟨fiber par, fun _ _ => mem_fiber, ok.card, a⟩
  refine ⟨3, by decide, fun T => ?_⟩
  have core := F.reverse.build D (H.tray h) (t := base p ∘ s ∘ par)
    (fun i => congrArg _ (same i).symm) H.wide.dry H.wide hg T
  refine (core.post (home p n s l) sum.hol).verify ?_
  rintro x ⟨hx, -, agree⟩
  refine Contract.step (hx.mono (by pay) le_rfl (by pay)) fun y hy => ?_
  refine repack_wp (sum.mass (home p n s l) hy (fun _ _ => agree _ _ _ (ha _))) ?_
  intro wt he
  have effect := (sum.effect hy (by pay)).mono (show _ ≤ Links.err p from by pay)
  exact ⟨effect.packet, fun b i =>
    (effect.ink b i).trans ((he b (a i)).trans (congrArg _ (ha i))), effect.near⟩

end Hall

/-!
## The product opcode

Group a whole product into one cable so that it can later be exposed in
one emitting tile. This is essentially a two-column invocation of the
row product. The physical input level only has to be unit divided by
the level range (or less if receiving), so dark operations at service
fees can precede it with no change of units.
-/

abbrev Pair (ι : Type) := ι × Fin 2
abbrev rx (i : ι) : Pair ι := (i, 0)
abbrev tx (i : ι) : Pair ι := (i, 1)

structure Staging (p : Cell) (R : ℝ) [Fintype ι]
    (x : Pair ι → R3) (y : ι → R3) : Prop where
  inlet : Bank p R x
  outlet : Bank p R y
  plan : ∃ (s : ι → R3) (u : Unit × Fin 2 → R3),
    Rows p R s (fun _ => ()) 3 ∧ Spacious p u ∧
    x = onRows p s (fun _ => ()) u ∧ y = x ∘ rx

theorem Hall.staging [Cash p] [Fintype ι] {w m} {L : Type} [Fintype L] {n : L → ℕ}
    (H : Hall p R w m n) {e : Fin 2 → L} (he : Function.Injective e)
    {s : ι → Site} (hs : Function.Injective s) (hc : ∀ a, Cube w (s a)) :
    Staging p R (home p n (s ∘ Prod.fst) (e ∘ Prod.snd)) (home p n s (fun _ => e 0)) where
  inlet := H.bank ⟨fun _ => hc _, fun _ _ a b => Prod.ext (hs a) (he b)⟩
  outlet := H.bank ⟨hc, fun _ _ a _ => hs a⟩
  plan := by
    refine ⟨base p ∘ s, _, ?_, H.wide.reindex (f := e ∘ Prod.snd)
      (fun _ _ h => Prod.ext (Subsingleton.elim ..) (he h)), rfl, rfl⟩
    refine ⟨H.grounds hc, fun _ _ h _ => hs (Sheet.base_inj h), fun j hj => ?_⟩
    have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    simp only [Few, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    pay [hj']

namespace Spark

def act (z : Pair ι → ℂ) (i : ι) := z (rx i) * z (tx i)

abbrev err (p : Cell) := p.E ^ (-0.026 : ℝ)

def spec (p : Cell) (Q : ℝ) (k : Register) : WireSpec (Pair ι) ι where
  pre := Product.Input p (fun _ => Q)
  post x y := Effect p k y (fun b => x.ink b ∘ rx) (act (x.read k)) (err p)

theorem wired [Cash p] [p.Knob] [Fintype ι]
    (D : Parts p r R k) {Q} (hQ : Q ∈ p.levelRange)
    {x : Pair ι → R3} {y} (stage : Staging p R x y) :
    BuildWithin p r p.chargeCap x y (spec p Q k.toRegister) := by
  obtain ⟨s, u, h, hu, rfl, rfl⟩ := stage.plan
  refine ⟨Product.cost p, Product.cost_bounds p, fun T => ?_⟩
  have hv := hu.reindex (f := fun _ : Unit × Fin 1 => ((), 0))
    (fun _ _ _ => Subsingleton.elim ..)
  let col := (Equiv.prodUnique ι (Fin 1)).symm
  refine ((Product.build h D (by decide) hu.dry hv (fun _ => hQ) T).post _
    (Wire.hol_rename col)).verify ?_
  intro a ha
  refine Contract.step ha fun b hb => repack_wp ?_ ?_
  · refine Wire.mass_rename col.bijective _ ?_ _
    exact rfl
  · change Effect .. at hb
    exact hb.rename col

end Spark
end Book
end VorticityPreparation.LocalizedVorticity

/-! ## Positive routes and working bays -/

namespace VorticityPreparation.LocalizedVorticity.Book
open scoped FastVector
open Metric

abbrev Row (I : Type) := I → ℝ

/-- Local rig context. -/
structure Base where
  p : Cell
  r : Lens.Rig
  R : ℝ
  kit : WashKit

abbrev Base.reg (B : Base) := B.kit.toRegister

variable {I ι κ σ : Type}

structure Links.Loaded [Fintype ι] [Fintype κ] (L : Links ι κ σ)
    (B : Base) (x : ι → R3) (y : κ → R3) : Prop extends L.Valid where
  inlet : Bank B.p B.R x
  outlet : Bank B.p B.R y
  wired : L.Wired B.p B.r B.reg x y

structure Links.Pushes [Fintype ι] (L : Links ι κ σ)
    (v : ι → Row I) (w : κ → Row I) : Prop where
  pos (i) : 0 < L.weight i
  target (j a) : w j a = ∑ i ∈ fiber L.src (L.dst j), L.weight i * v i a

def Edge [Fintype ι] [Fintype κ] (B : Base)
    (x : ι → R3) (y : κ → R3) (v : ι → Row I) (w : κ → Row I) :=
  ∃ (σ : Type) (_ : Fintype σ) (L : Links ι κ σ),
    L.Loaded B x y ∧ L.Pushes v w

/-- Positive-length route in physical coordinates. The index types
needn't be fixed throughout. Each edge carries the link instruction
on the given locations, and transforms rows via ideal weights. -/
inductive Travel (B : Base) : ℕ → ∀ {ι κ : Type} [Fintype ι] [Fintype κ],
    (ι → R3) → (κ → R3) → (ι → Row I) → (κ → Row I) → Prop
  | last {ι κ : Type} [Fintype ι] [Fintype κ]
      {x : ι → R3} {y : κ → R3} {v w} :
      Edge B x y v w → Travel B 1 x y v w
  | cons {ι τ κ : Type} [Fintype ι] [Fintype τ] [Fintype κ]
      {x : ι → R3} {y : τ → R3} {z : κ → R3} {u v w} {n : ℕ} :
      Edge B x y u v → Travel B n y z v w →
      Travel B (n + 1) x z u w

/-- Origin and layout radius for a program at one base. -/
structure Bay where
  z : R3
  R : ℝ

abbrev Bay.Area (D : Bay) (l : Reel) := closedBall D.z (l.seat D.R)

abbrev Bay.valid (D : Bay) (c : Caps) (l : Reel) (E : ℝ) :=
  l.Clears c D.z D.R E ∅

abbrev Bay.base (D : Bay) (c : Caps) (l : Reel) (E : ℝ) : Base where
  p := c.cell E
  r := l.rig c D.z D.R
  R := D.R
  kit := c.kit

def Bay.abs (D : Bay) (x : ι → R3) (i : ι) := D.z + x i

abbrev Bay.bank (D : Bay) (c : Caps) (E : ℝ) [Fintype ι] :=
  Bank (α := ι) (c.cell E) D.R

abbrev steps (c : Caps) := c.M ^ (1e-5 : ℝ)

structure Cranes (c : Caps) (l : Reel) : Prop extends Winches c l where
  good : l.Good c
  two : 2 ≤ l.m
  large {z R E} : l.Clears c z R E ∅ →
    LargeSlide.Builder (c.cell E) (l.rig c z R) R

theorem cranes [Wash.API] [SlotMove.API] [Quad.API] [LargeSlide.API] :
    ForReels Cranes :=
  ((winches.and ForReels.good).and ((ForReels.margin 2).and
    (ForReels.of_pockets LargeSlide.API.build))).mono
      fun _ _ ⟨⟨a, b⟩, m, h⟩ => ⟨a, b, m, fun x => h x⟩

/-! ## Pair devices (indices and wiring) -/

def pair {α} (r t : ι → α) (j : Pair ι) := if j.2 = 0 then r j.1 else t j.1

namespace Device

/- Inlet indices: receiver/transmitter pairs, and sleeping slots. -/
scoped notation "X[" ι ", " κ "]" => Pair ι ⊕ κ

/- Outlet indices. -/
scoped notation "Y[" ι ", " κ "]" => ι ⊕ κ

/-- Which inlet continues to which outlet. -/
abbrev fetch : Y[ι, κ] → X[ι, κ] := Sum.map rx id

/-- Transmitters. -/
abbrev eye (i : ι) : X[ι, κ] := .inl (tx i)

def bus : X[ι, κ] → Y[ι, κ] := Sum.map Prod.fst id

/-- Selector `s` for lane 1 (transmitter in a device), `t` for lane 0. -/
def handle (s t : ℝ) : X[ι, κ] → ℝ :=
  Sum.elim (pair (fun _ => t) (fun _ => s)) (fun _ => 1)

def wires (s t : ℝ) : Links X[ι, κ] Y[ι, κ] Y[ι, κ] := Links.joining bus (handle s t)

theorem fiber_pair [Fintype ι] [Fintype κ] [DecidableEq X[ι, κ]] (i : ι) :
    fiber bus (.inl i) = ({fetch (.inl i), eye i} : Finset X[ι, κ]) := by
  ext (⟨j, k⟩|j)
  · fin_cases k <;> simp [bus, fetch, eye, tx, rx]
  · simp [bus, fetch, eye]

theorem fiber_single [Fintype ι] [Fintype κ] (j : κ) :
    fiber bus (.inr j) = ({.inr j} : Finset X[ι, κ]) := by
  ext (⟨i, k⟩|i) <;> simp [bus]

theorem apart (i : ι) : (fetch (.inl i) : X[ι, κ]) ≠ eye i := by simp [fetch, eye, tx, rx]

theorem valid [Fintype ι] [Fintype κ] {g}
    (h : ∀ i, Setting (g i)) :
    (Links.joining (bus : X[ι, κ] → Y[ι, κ]) g).Valid where
  setting := h
  all j := ⟨fetch j, by cases j <;> rfl⟩
  card j := by
    classical
    cases j
    · simp [Links.joining, fiber_pair]
    · simp [Links.joining, fiber_single]

end Device

end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
