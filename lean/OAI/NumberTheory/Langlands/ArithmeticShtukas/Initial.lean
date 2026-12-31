module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Sunrise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Gens.Syntax
public import OAI.NumberTheory.Langlands.Reach

/-!
# Untilted slot inputs

For the abstract tilted slot proof we start with the raw slot geometry
*already* living in a cloud of genuine through matrices. These are data
and statement APIs only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open Filter Topology

variable {B : Cloud} {D : DiskChart}

namespace Slots

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I)

local notation "E" => U.brew (fun _ => B)
local notation "F" => U.bconst B

/-- Slot inputs before tilt. -/
structure Seed (G : Pod.Gens B D) where
  /-- Whole slot. -/
  T (a : ℝ) : (E).N
  /-- Patch slot. -/
  patch (n : ℕ) (g : D.Spin) (a : ℝ) : (E).N
  /-- Restriction (a ≥ b > 0). -/
  cut (w : Wave D I) (a b : ℝ) : (E).W.Mat (T a) (T b)
  /-- Section independent of w. -/
  incl (b a : ℝ) : (E).W.Mat (T b) (T a)
  /-- Prior insertion (a > b > 0). -/
  ins (w : Wave D I) (b a : ℝ) : (E).W.Mat (T b) (T a)
  /-- Patch projection. -/
  proj (w : Wave D I) (a : ℝ) (n : ℕ) (g : D.Spin) :
    (E).W.Mat (T a) (patch n g a)
  /-- Radix of exponent parameter s ≥ 0. -/
  rad (w : Wave D I) (s a : ℝ) : (E).W.Mat (T a) (T a)
  /-- Action by primitive. -/
  jet (w : Wave D I) (a : ℝ) {n : ℕ} {X Y : B.N} (f : G.Prim n X Y) :
    (E).W.Mat (T a ⊗ₒ F X) (T a ⊗ₒ F Y)

namespace Seed

local notation "av" => U.pass (fun _ => B)
local notation "K" => Wires.coeff (Cloud.W E)
local notation "WR" => Active.wr (Wires.Running.active (Cloud.R E))
local notation "WL" => Active.wl (Wires.Running.active (Cloud.R E))
local notation "rk" => Wires.crk (Cloud.W E)

variable {U} {G : Pod.Gens B D} (S : Seed U G)

/-- Slot and crossing geometry. -/
structure Geometry : Prop where
  rank_ae {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in U.f, B.W.rank (av i (S.T a)) = a
  cut_pure (w) {a b} (hb : 0 < b) (ha : b ≤ a) :
    (E).R.stored.Supports ⊥ (S.cut w a b)
  cut_self (w) {a} (ha : 0 < a) :
    S.cut w a a = aid _
  cut_cut (w) {a b l} (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    S.cut w a b ≫ₐ S.cut w b l = S.cut w a l
  incl_cut (w) {a b} (hb : 0 < b) (ha : b ≤ a) :
    S.incl b a ≫ₐ S.cut w a b = aid _
  cut_cross {w w' : Wave D I} {q} (h : w.Close w' q)
      {a b l} (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    (E).W.Delay (S.cut w a b ≫ₐ S.cut w' b l - S.cut w' a l) (q*(b-l))
  ins_pure (w) {a b} (hb : 0 < b) (ha : b < a) :
    (E).R.stored.Supports ⊥ (S.ins w b a)
  ins_monic (w) {a b} (hb : 0 < b) (ha : b < a) (d : ℝ) :
    (K (S.ins w b a) d).Monic
  ins_land (w) {a b} (hb : 0 < b) (ha : b < a) :
    S.ins w b a ≫ₐ S.cut w a (a-b) = 0
  ins_cut (w) {a b t l} (hl : 0 < l) (hb : l ≤ b) (ha : b < a)
      (eq : a-b = t-l) :
    S.ins w b a ≫ₐ S.cut w a t = S.cut w b l ≫ₐ S.ins w l t

/-- Radix compatibilities. -/
structure Radicals : Prop where
  rad_pure (w) {s a} (hs : 0 ≤ s) (ha : 0 < a) :
    (E).R.stored.Supports ⊥ (S.rad w s a)
  cut_rad (w) {s} (hs : 0 ≤ s) {a b} (hb : 0 < b) (ha : b ≤ a) :
    S.cut w a b ≫ₐ S.rad w s b =
      S.rad w s a ≫ₐ S.cut w a b
  ins_rad (w) {s} (hs : 0 ≤ s) {a b} (hb : 0 < b) (ha : b < a) :
    S.ins w b a ≫ₐ S.rad w s a =
      S.rad w s b ≫ₐ S.ins w b a
  rad_cross {w w' : Wave D I} {q} (h : w.Close w' q)
      {s} (hs : 0 ≤ s) {a b} (hb : 0 < b) (ha : b ≤ a) :
    (E).W.Delay (S.cut w' a b ≫ₐ S.rad w' s b -
        S.rad w s a ≫ₐ S.cut w' a b) (q*(a-b))
  rad_delay {w : Wave D I} {c} (hc : 0 < c) (h : w.Deep c)
      {s} (hs : 0 ≤ s) {a} (ha : 0 < a) :
    (E).W.Delay (S.rad w s a) (c*(s-a))
  rad_reach (z) {s} (hs : 0 ≤ s) {a} (ha : 0 < a) :
    (E).W.Reaches (S.rad (.fixed z) s a) (D.val z * (s+a))
  rad_ker {s a} (hs : 0 < s) (ha : s < a) (d : ℝ) :
    (K (S.rad .origin s a) d).ker = (K (S.cut .origin a (a-s)) d).ker
  rad_stop {a s} (ha : 0 < a) (hs : a ≤ s) :
    S.rad .origin s a = 0

/-- Primitive jet compatibilities. -/
structure Jets : Prop where
  jet_pure (w) {a} (ha : 0 < a) {n X Y} (f : G.Prim n X Y) :
    (E).R.stored.Supports ⊥ (S.jet w a f)
  jet_lift (w) {a} (ha : 0 < a) {m n : ℕ} (h : m ≤ n)
      {X Y} (f : G.Prim m X Y) :
    S.jet w a (G.lift h f) = S.jet w a f
  cut_jet (w) {a b} (hb : 0 < b) (ha : b ≤ a)
      {n X Y} (f : G.Prim n X Y) :
    WR (S.cut w a b) (F X) ≫ₐ S.jet w b f =
      S.jet w a f ≫ₐ WR (S.cut w a b) (F Y)
  ins_jet (w) {a b} (hb : 0 < b) (ha : b < a)
      {n X Y} (f : G.Prim n X Y) :
    WR (S.ins w b a) (F X) ≫ₐ S.jet w a f =
      S.jet w b f ≫ₐ WR (S.ins w b a) (F Y)
  rad_jet (w) {s} (hs : 0 ≤ s) {a} (ha : 0 < a)
      {n X Y} (f : G.Prim n X Y) :
    WR (S.rad w s a) (F X) ≫ₐ S.jet w a f =
      S.jet w a f ≫ₐ WR (S.rad w s a) (F Y)
  jet_cross {w w' : Wave D I} {q} (h : w.Close w' q)
      {a b} (hb : 0 < b) (ha : b ≤ a)
      {n X Y} (f : G.Prim n X Y) :
    (E).W.Delay (WR (S.cut w' a b) (F X) ≫ₐ S.jet w' b f -
        S.jet w a f ≫ₐ WR (S.cut w' a b) (F Y)) (q*(a-b))

/-- Thin patches. -/
structure Patches : Prop where
  rank_patch_ae {a} (ha : 0 < a) (n : ℕ) (g) (hg : g ∈ D.patch n) :
    ∀ᶠ i in U.f, B.W.rank (av i (S.patch n g a)) = a / (D.patch n).card
  proj_pure (w) {a} (ha : 0 < a) (n : ℕ) (g) (hg : g ∈ D.patch n) :
    (E).R.stored.Supports ⊥ (S.proj w a n g)
  proj_epic (w) {a} (ha : 0 < a) (n : ℕ) (g) (hg : g ∈ D.patch n) (d : ℝ) :
    (K (S.proj w a n g) d).Epic
  proj_jet {n X Y} (f : G.Prim n X Y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : I → D.Pt, ∀ g ∈ D.patch n, ∀ d, 0 < d →
      rk d (
        (S.jet (.point x) a f ≫ₐ WR (S.proj (.point x) a n g) (F Y)) -
        (WR (S.proj (.point x) a n g) (F X) ≫ₐ
          WL _ (pointwise U (fun i => D.rot g (x i)) (G.eval f)))
      ) ≤ ε * d * a

/-- Chain of projectors fitting origin restriction. Componentwise on
a large set to facilitate construction of a tilted gauge by fine meshes. -/
def Frame (a : ℝ) : Prop :=
  ∃ p : ∀ i, ℝ → B.W.Mat (av i (S.T a)) (av i (S.T a)),
    (∀ᶠ i in U.f, p i 0 = 0 ∧ p i a = aid _ ∧
      ∀ b ∈ Set.Icc 0 a, B.R.stored.Supports ⊥ (p i b) ∧
        ∀ l ∈ Set.Icc 0 a, p i b ≫ₐ p i l = p i (min b l)) ∧
    ∀ b, 0 < b → b ≤ a →
      U.bmat _ (S.T a) (S.T a) (fun i => p i b) =
        S.cut .origin a b ≫ₐ S.incl b a

/-- Component lifts as polynomials. Separate at origin. -/
def Lifts (G : Pod.Gens B D) {X Y : (E).N}
    (M : Wave D I → (E).W.Mat X Y) : Prop :=
  (∃ f : ∀ i, D.Pt → B.W.Mat (av i X) (av i Y),
     (∀ i, G.pod.Poly (f i)) ∧
     ∀ x : I → D.Pt, U.bmat _ X Y (fun i => f i (x i)) = M (.point x)) ∧
  (∃ g, U.bmat _ X Y g = M .origin)

/-- Component-level features used in tilting and tameness. -/
structure Lifting : Prop where
  frame {a} (ha : 0 < a) : S.Frame a
  lifts_cut {a b} (hb : 0 < b) (ha : b ≤ a) :
    Lifts G (fun w => S.cut w a b)
  lifts_incl {a b} (hb : 0 < b) (ha : b ≤ a) :
    ∃ g, U.bmat _ _ _ g = S.incl b a
  lifts_ins {a b} (hb : 0 < b) (ha : b < a) :
    Lifts G (fun w => S.ins w b a)
  lifts_rad {s} (hs : 0 ≤ s) {a} (ha : 0 < a) :
    Lifts G (fun w => S.rad w s a)
  lifts_proj {a} (ha : 0 < a) (n : ℕ) (g) (hg : g ∈ D.patch n) :
    Lifts G (fun w => S.proj w a n g)

structure Laws : Prop extends S.Geometry, S.Radicals, S.Jets, S.Patches, S.Lifting

end Seed
end Slots

/-- Statement API for raising tilted slots. -/
class Raising [Serre.Available.{0}] [Brew] : Prop where
  raise {I : Type} {U : UFrame I} [U.CI] {B : Cloud} [B.Central] {D : DiskChart}
      {G : Pod.Gens B D} {S : Slots.Seed U G}
      (close : ∀ z z' q, q ≤ min (D.val z) (D.val z') → D.Close z z' q)
      (patch : D.patch 0 = {1}) (law : G.pod.Law) (sep : G.pod.Separates)
      (h : S.Laws) :
    G.pod.HasSlots U

end OAI.NumberTheory.Langlands.ArithmeticShtukas
