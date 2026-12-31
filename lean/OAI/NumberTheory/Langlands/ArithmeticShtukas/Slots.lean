module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod
public import OAI.NumberTheory.Langlands.UFrame.BrewDiag

/-!
# The slot interpolation interface

This is the data and properties wanted from the slot construction
(P5). Coefficient
system B with polynomial pod P. We use *primal* tape, so shorter
slots are quotients.

* `Slots.Regular`: geometry independent of the pod. A graded family
  of wires over a step (Sea), with maps of restriction and prior insertion.
* `Slots.Action`: a pod acts on slots, including through-window crossings
  related to disk contact.
* `Slots.Order`, `Thin`: bounds on image lengths; behavior as thickness
  tends to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac
open Filter Topology

/-- Index slot readings: a family of points, or the origin. -/
inductive Wave (D : DiskChart) (I : Type)
  | point (x : I → D.Pt)
  | origin

namespace Wave

variable {D : DiskChart} {I : Type}

def fixed (z : D.Pt) : Wave D I := point fun _ => z

def Deep (w : Wave D I) (q : ℝ) : Prop :=
  match w with
  | .origin => True
  | .point x => ∀ i, q ≤ D.val (x i)

def Bounded (w : Wave D I) : Prop :=
  match w with
  | .origin => True
  | .point x => ∃ r, ∀ i, D.val (x i) ≤ r

def Close (w w' : Wave D I) (q : ℝ) : Prop :=
  match w, w' with
  | .point x, .point x' => ∀ i, D.Close (x i) (x' i) q
  | .origin, v => v.Deep q
  | .point x, .origin => (point x).Deep q

/-- Valid wave at a strictly smaller, positive tilt. -/
structure Fits (w : Wave D I) (c : ℝ) : Prop where
  pos : 0 < c
  high : ∃ q, c < q ∧ w.Deep q
  bounded : w.Bounded

variable {c q : ℝ}

lemma fits_origin (hc : 0 < c) : (origin : Wave D I).Fits c :=
  let ⟨q,h⟩ := exists_gt c; ⟨hc, ⟨q, h, trivial⟩, trivial⟩

lemma fits_fixed {z : D.Pt} (hc : 0 < c) (hz : c < D.val z) :
    (fixed z : Wave D I).Fits c :=
  ⟨hc, ⟨_, hz, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩⟩

lemma close_self (w : Wave D I) (q : ℝ) : w.Close w q := by
  cases w
  · exact fun _ => D.close_self ..
  · trivial

lemma Close.swap {w w' : Wave D I} (h : w.Close w' q) : w'.Close w q := by
  cases w <;> cases w' <;> try exact h
  exact fun i => D.close_swap (h i)

lemma close_fixed {z z' : D.Pt} (h : D.Close z z' q) :
    (fixed z : Wave D I).Close (fixed z') q := fun _ => h

end Wave

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (B : Cloud) (D : DiskChart) (U : UFrame I)

local notation "E" => U.brew (fun _ => B)
local notation "F" => U.bconst B

/-- Slot data. Parameters are not restricted in the data, only in laws.
a,b thickness; c tilt; d duration; g inertia element (usually in `D.patch n`). -/
structure Slots where
  /-- Whole slot. -/
  T (a : ℝ) : (E).N
  /-- Patch wires, one for each member of `D.patch n`. -/
  patch (n : ℕ) (g : D.Spin) (a : ℝ) : (E).N
  /-- Slot reading (use on `P.Poly`). -/
  eval (c : ℝ) (w : Wave D I) (a : ℝ) {X Y : B.N} (f : D.Pt → B.W.Mat X Y) :
    (E).W.Mat (T a ⊗ₒ F X) (T a ⊗ₒ F Y)
  /-- Restriction onto shorter slot. Also used as a crossing map *into* w. -/
  cut (c : ℝ) (w : Wave D I) (a b : ℝ) : (E).W.Mat (T a) (T b)
  /-- Prior insertion from shorter to longer slot. -/
  ins (c : ℝ) (w : Wave D I) (b a : ℝ) : (E).W.Mat (T b) (T a)
  /-- Patch projection (with clearing scalar included). -/
  proj (c : ℝ) (w : Wave D I) (a : ℝ) (n : ℕ) (g : D.Spin) :
    (E).W.Mat (T a) (patch n g a)

namespace Slots

variable {B D}
variable {X Y : B.N}

/-- Direct reading in the sea. -/
def pointwise (x : I → D.Pt) (f : D.Pt → B.W.Mat X Y) :
    (E).W.Mat (F X) (F Y) :=
  U.bmat _ _ _ (fun i => f (x i))

variable {U} (S : Slots B D U)

local notation "av" => U.pass (fun _ => B)
local notation "K" => Wires.coeff (Cloud.W E)
local notation "WR" => Active.wr (Wires.Running.active (Cloud.R E))
local notation "WL" => Active.wl (Wires.Running.active (Cloud.R E))
local notation "rk" => Wires.crk (Cloud.W E)
local notation "length" => Length.sb (len (Cloud.C E))

/-- Single short exact system of slot restrictions and insertions.
We only require compatibility between inserting a fixed prior at different
thicknesses; no composition law for `ins`. -/
structure Filtered (c : ℝ) (w : Wave D I) : Prop where
  cut_pure {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    (E).R.stored.Supports ⊥ (S.cut c w a b)
  cut_self {a : ℝ} (ha : 0 < a) :
    S.cut c w a a = aid ((E).W.wire (S.T a))
  cut_cut {a b l : ℝ} (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    S.cut c w a b ≫ₐ S.cut c w b l = S.cut c w a l
  cut_epic {a b : ℝ} (hb : 0 < b) (h : b ≤ a) (d : ℝ) :
    (K (S.cut c w a b) d).Epic
  ins_pure {a b : ℝ} (hb : 0 < b) (h : b < a) :
    (E).R.stored.Supports ⊥ (S.ins c w b a)
  ins_monic {a b : ℝ} (hb : 0 < b) (h : b < a) (d : ℝ) :
    (K (S.ins c w b a) d).Monic
  ins_range {a b : ℝ} (hb : 0 < b) (h : b < a) (d : ℝ) :
    (K (S.ins c w b a) d).range = (K (S.cut c w a (a-b)) d).ker
  ins_cut {a b s : ℝ} (hs : 0 < s) (hb : 0 < b) (h : b ≤ a) :
    S.ins c w a (s+a) ≫ₐ S.cut c w (s+a) (s+b) =
    S.cut c w a b ≫ₐ S.ins c w b (s+b)

/-- Basic Slot geometry sufficient for crossing. -/
structure Regular : Prop where
  rank {a : ℝ} (ha : 0 < a) : (E).W.rank (S.T a) = a
  filtered {c : ℝ} {w : Wave D I} (h : w.Fits c) : S.Filtered c w
  cut_cross {a b l c q d : ℝ} {w w' : Wave D I} (h : w.Fits c) (h' : w'.Fits c)
      (hw : w.Close w' q) (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a)
      (cap : d ≤ (q - c) * (b - l)) :
    K (S.cut c w a b ≫ₐ S.cut c w' b l) d = K (S.cut c w' a l) d

variable (P : Pod B D)

/-- Evaluation at any one slot: additive and respects the active structure. -/
structure Acts (c : ℝ) (w : Wave D I) (a : ℝ) : Prop where
  eval_const {X Y : B.N} (f : B.W.Mat X Y) :
    S.eval c w a (fun _ => f) = WL (S.T a) ((U.bdiag B).mat f)
  eval_seq {X Y Z : B.N} {f : D.Pt → B.W.Mat X Y} {g : D.Pt → B.W.Mat Y Z}
      (hf : P.Poly f) (hg : P.Poly g) :
    S.eval c w a (fun z => f z ≫ₐ g z) = S.eval c w a f ≫ₐ S.eval c w a g
  eval_add {X Y : B.N} {f g : D.Pt → B.W.Mat X Y} (hf : P.Poly f) (hg : P.Poly g) :
    S.eval c w a (fun z => f z + g z) = S.eval c w a f + S.eval c w a g
  eval_wr {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (hf : P.Poly f) (Z : B.N) :
    (E).W.wire.map (tAssoc (S.T a) (F X) (F Z)).hom ≫ₐ
      S.eval c w a (fun z => B.R.active.wr (f z) Z) =
    WR (S.eval c w a f) (F Z) ≫ₐ (E).W.wire.map (tAssoc _ (F Y) (F Z)).hom
  eval_move {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (hf : P.Poly f) (m : B.S.Move) :
    S.eval c w a (fun z => B.R.stored.move m (f z)) =
      (E).R.stored.move (U.cls fun _ => m) (S.eval c w a f)

/-- Slot action and restriction laws. -/
structure Action : Prop where
  acts {c : ℝ} {w : Wave D I} (hw : w.Fits c) {a : ℝ} (ha : 0 < a) :
    S.Acts P c w a
  cut_eval {c : ℝ} {w : Wave D I} (hw : w.Fits c)
      {a b : ℝ} (hb : 0 < b) (h : b ≤ a) {X Y : B.N} {f : D.Pt → B.W.Mat X Y}
      (hf : P.Poly f) :
    WR (S.cut c w a b) (F X) ≫ₐ S.eval c w b f =
    S.eval c w a f ≫ₐ WR (S.cut c w a b) (F Y)
  ins_eval {c : ℝ} {w : Wave D I} (hw : w.Fits c)
      {a b : ℝ} (hb : 0 < b) (h : b < a) {X Y : B.N} {f : D.Pt → B.W.Mat X Y}
      (hf : P.Poly f) :
    WR (S.ins c w b a) (F X) ≫ₐ S.eval c w a f =
    S.eval c w b f ≫ₐ WR (S.ins c w b a) (F Y)
  cross_eval {c q : ℝ} {w w' : Wave D I} (hw : w.Fits c) (hw' : w'.Fits c)
      (close : w.Close w' q) {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
      {d : ℝ} (cap : d ≤ (q-c)*(a-b)) {X Y : B.N} {f : D.Pt → B.W.Mat X Y}
      (hf : P.Poly f) :
    K (WR (S.cut c w' a b) (F X) ≫ₐ S.eval c w' b f) d =
    K (S.eval c w a f ≫ₐ WR (S.cut c w' a b) (F Y)) d

/-- Slot action size bound by Gauss and by endpoint.
Includes a kernel telescope statement, also for crossing maps. -/
structure Order : Prop where
  upper {c : ℝ} {w : Wave D I} (hw : w.Fits c)
      {a : ℝ} (ha : 0 < a) (d : ℝ) {X Y : B.N} {f : D.Pt → B.W.Mat X Y}
      (hf : P.Poly f) :
    rk d (S.eval c w a f) ≤ a * P.gauss c d f
  lower {c : ℝ} (hc : 0 < c) {z : D.Pt} (hz : c < D.val z)
      {a : ℝ} (ha : 0 < a) (d : ℝ) {X Y : B.N} {f : D.Pt → B.W.Mat X Y}
      {n : ℕ} (hf : P.At n f) :
    a * D.mean n (fun z' => B.W.crk d (f z')) z ≤ rk d (S.eval c (.fixed z) a f)
  cut_ker {c : ℝ} {w : Wave D I} (hw : w.Fits c)
      {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
      (d : ℝ) {X Y : B.N} {f : D.Pt → B.W.Mat X Y} (hf : P.Poly f) :
    b * (d * B.W.rank X - P.gauss c d f) ≤
      length ((K (WR (S.cut c w a b) (F X)) d).push (K (S.eval c w a f) d).ker)
  cross_ker {c q : ℝ} {w w' : Wave D I} (hw : w.Fits c) (hw' : w'.Fits c)
      (close : w.Close w' q) {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
      {d : ℝ} (cap : d ≤ (q-c)*(a-b)) {X Y : B.N} {f : D.Pt → B.W.Mat X Y}
      (hf : P.Poly f) :
    b * (d * B.W.rank X - P.gauss c d f) ≤
      length ((K (WR (S.cut c w' a b) (F X)) d).push (K (S.eval c w a f) d).ker)

/-- Thin slot comparison. Patches become asymptotically jointly epic
(and monic), and intertwine the slot and endpoint actions up to little-o
of thickness. Uniform in bounded waves: this matters e.g. for selecting
angular cells where implicit columns are near-graphs at every point. -/
structure Thin : Prop where
  rank_patch {a : ℝ} (ha : 0 < a) (n : ℕ) (g : D.Spin) (hg : g ∈ D.patch n) :
    (E).W.rank (S.patch n g a) = a / (D.patch n).card
  proj_iso {c : ℝ} (hc : 0 < c) (C d : ℝ) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : I → D.Pt, (Wave.point x).Fits c →
      (∀ i, D.val (x i) ≤ C) →
      length ((D.patch n).inf fun g => (K (S.proj c (.point x) a n g) d).ker) ≤ ε * a
  proj_eval {c : ℝ} (hc : 0 < c) (C d : ℝ) {n : ℕ} {X Y : B.N}
      {f : D.Pt → B.W.Mat X Y} (hf : P.At n f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : I → D.Pt, (Wave.point x).Fits c →
      (∀ i, D.val (x i) ≤ C) → ∀ g ∈ D.patch n,
      rk d (
        (S.eval c (.point x) a f ≫ₐ WR (S.proj c (.point x) a n g) (F Y)) -
        (WR (S.proj c (.point x) a n g) (F X) ≫ₐ
          WL _ (pointwise U (fun i => D.rot g (x i)) f))
      ) ≤ ε * a
  limit_eval {c : ℝ} (hc : 0 < c) (C d : ℝ) {n : ℕ} {X Y : B.N}
      {f : D.Pt → B.W.Mat X Y} (hf : P.At n f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ z : D.Pt, c < D.val z → D.val z ≤ C →
      |rk d (S.eval c (.fixed z) a f) - a * D.mean n (fun y => B.W.crk d (f y)) z| ≤ ε * a

/-- Additional estimate on f wanted in some applications (typically on
the good level). No patches. The tilt cost term is explicit; the remaining
error is little-o uniformly in duration and valuation. -/
def GoodThin (f : D.Pt → B.W.Mat X Y) : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
  ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (d : ℝ), 0 < d → ∀ {c : ℝ}, 0 < c → ∀ z, c < D.val z →
    rk d (S.eval c (.fixed z) a f - WL (S.T a) ((U.bdiag B).mat (f z)))
      ≤ (ε * d + B.W.rank X * c * a) * a

section

variable [B.Central]

/-- Tame family: there is a sequence of polynomials representing the matrix
multiplied by a fixed scalar at every point wave (that fits). Hence its graph
through finite width can be presented by polynomial equations, with a known
amount of slack for a depth lift. -/
def Tame (c : ℝ) {G H : (E).N} (M : Wave D I → (E).W.Mat G H) : Prop :=
  ∃ s, 0 ≤ s ∧
  ∃ f : ∀ i, D.Pt → B.W.Mat (av i G) (av i H),
     (∀ i, P.Poly (f i)) ∧
     ∀ x : I → D.Pt, (Wave.point x).Fits c →
       U.bmat _ G H (fun i => f i (x i)) =
       M (.point x) ≫ₐ (E).W.scalar s H

/-- Additional properties used for preparation at small slots on the Gauss
disk. The forward map (`cut` crossing from origin) is tame. The backward
comparison uses an implicit map: solve through d
```
    V z = H y    (uniquely solvable); output R z.
```
Here y is in the small slot, output back at the big slot at origin. The
preimage along this map of the image at origin contains the image here, and
its length has a Gauss upper bound. -/
structure Ready : Prop where
  rank_ae {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in U.f, B.W.rank (av i (S.T a)) = a
  rank_patch_ae {a : ℝ} (ha : 0 < a) (n : ℕ) (g : D.Spin) (hg : g ∈ D.patch n) :
    ∀ᶠ i in U.f, B.W.rank (av i (S.patch n g a)) = a / (D.patch n).card
  tame_cut {c : ℝ} (hc : 0 < c) {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) :
    Tame P c (fun w => S.cut c w a b)
  tame_proj {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 < a)
      (n : ℕ) (g : D.Spin) (hg : g ∈ D.patch n) :
    Tame P c (fun w => S.proj c w a n g)
  backward {c q d : ℝ} (hc : 0 < c) (hq : c < q) (hd : 0 < d)
      {a b : ℝ} (hb : 0 < b) (ha : b < a) (cap : d ≤ (q-c)*(a-b)) :
    ∃ (G L : (E).N) (V : Wave D I → (E).W.Mat G L)
       (H : Wave D I → (E).W.Mat (S.T b) L) (R : Wave D I → (E).W.Mat G (S.T a)),
      Tame P c V ∧ Tame P c H ∧ Tame P c R ∧
      ∀ w : Wave D I, w.Fits c → w.Deep q →
        ∀ {X Y : B.N} {f : D.Pt → B.W.Mat X Y}, P.Poly f →
        (K (WR (V w) (F Y)) d).Monic ∧
        ∃ Z, Z ≫ₐ K (WR (V w) (F Y)) d = K (WR (H w) (F Y)) d ∧
          let p := (Z ≫ₐ K (WR (R w) (F Y)) d).pull (K (S.eval c .origin a f) d).range
          (K (S.eval c w b f) d).range ≤ p ∧ length p ≤ b * P.gauss c d f

/-- Slot interpolation kit. For readiness applications one generally also
wants `U.CI`. -/
structure Valid : Prop extends S.Regular, S.Action P, S.Order P, S.Thin P, S.Ready P where
  law : P.Law

end
end Slots
end OAI.NumberTheory.Langlands.ArithmeticShtukas
