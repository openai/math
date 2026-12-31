module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Dial

/-!
# Single-angle rotor

Data in one angle: a genuine root-wire dial. Thinness and JP ranks are
limits over angles, taken separately. This leaves tape mass arbitrary:
a rotor can be adjusted afterwards with a spectator.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    {P : WireSys K} {d : ℝ}

structure Track (K : Ac.{0}) where
  L : K
  T : ℝ → K
  read (b : ℝ) : Mor L (T b)

-- `T b` allowed huge outside valid thickness, but bundling requires bounded.
-- Put e.g. `T b = T (max 0 b)`; thus size globally.
structure Track.Grade (σ : SpoolData K) (A ρ : ℝ) (r : Track K) : Prop where
  size (b) : σ.mass (r.T b) = max 0 b * ρ
  total : σ.mass r.L = A * ρ
  parts {a b} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A) :
    ∃ (p : Mor (r.T b) (r.T a)), r.read b ≫ₐ p = r.read a ∧
    ∃ (V : K) (q : Mor (r.T b) V), σ.mass V = (b-a)*ρ ∧
    ∃ i j, p ≫ₐ i + q ≫ₐ j = aid _

@[instance_reducible]
def Track.on (s : Stage σ S) (r : Track K) : Rail s where
  L := s.root r.L
  T b := s.root (r.T b)
  read b := s.root.map (r.read b)

structure Rotor (s : Stage σ S) (P : WireSys K) (t : ℝ) where
  r : Track K
  x : Pocket P (r.on s) t
  y : Pocket P (r.on s) t

namespace Rotor

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    {O : Orchestra σ G H} (p : s.Score O.motif)
    {B : ChartBook S} {M : PackOn B K} (k : Sky s G H) (g : Console M P G)

-- Clippable: lift by the score to angular lines.
structure Clip (A : ℝ) {r : Track K} (e : Pocket P (r.on s) t) : Prop where
  place {b} (hb : b ∈ Set.Icc 0 A) :
    ∃ f : O.Arrow (r.T b) r.L, p.fixed f = e.place b
  film {b} (hb : b ∈ Set.Icc 0 A) {X} (z : P.pred X) :
    ∃ f : O.Arrow (X ⊗ₒ r.L) (X ⊗ₒ r.L),
      (s.D.W.coeff (p.fixed f) t).range = e.film b z

structure Works (ζ : Tie G H) (d ρ : ℝ) (R : s.Rotor P t) : Prop where
  rail : R.r.Grade σ (t+2*d) ρ
  x : R.x.Fits (t+2*d)
  y : R.y.Fits (t+2*d)
  fixed {b} (hb : b ∈ Set.Icc 0 (t+2*d)) :
    ∃ f : H.arr (R.r.T b) R.r.L, k.floor.fixed f = R.x.place b
  clipX : Clip p (t+2*d) R.x
  clipY : Clip p (t+2*d) R.y
  columns {X} (z : P.pred X) :
    ∃ f : H.arr (X ⊗ₒ R.r.T t) (X ⊗ₒ R.r.T t),
      (s.D.W.coeff (k.floor.fixed f) t).range = R.x.projected t z
  quiet {X} (z : P.pred X) : s.D.R.SupportsSb ⊥ (R.x.projected t z)
  cyl (ht : 0 < t) : R.x.Cyl ht t
  clear {X} (z : P.pred X) (q : Sb (H.F X)) (hz : g.amp.base z = ζ.inc.sb q) :
    R.x.projected t z = s.D.R.cyl (s.root (R.r.T t)) (bare k g t z)
  volume {b} (hb : b ∈ Set.Icc 0 (t+2*d)) {X} (z : P.pred X) :
    (len s.D.C).sb (R.y.film b z) = (len s.D.C).sb (R.x.film b z)
  image {b} (hb : b ∈ Set.Icc 0 (t+2*d)) {X Y} (z : P.pred X) (u : Mor X Y) :
    (len s.D.C).sb (((s.reel t (s.root R.r.L)).map u).push (R.x.film b z)) ≤
    (len s.D.C).sb (((s.reel t (s.root R.r.L)).map u).push (R.y.film b z))

-- Measurements
def trial (R : s.Rotor P t) (a b : ℝ) {X} (j : PPTrial P.pred Unit X) : ℝ :=
  (len s.D.C).sb (j.read (S := (s.reel t (s.root (R.r.T b))).pp.toRawPP)
    (R.x.projected b) (fun _ => R.x.flag b a _))

def target (a b : ℝ) {X} (j : PPTrial P.pred Unit X) : ℝ :=
  (len s.D.C).sb (j.read (S := (s.root.toAF.seq (s.D.W.eval b)).pp.toRawPP)
    (bare k g b) (fun _ => Depths.D (b-a) _))

def thickness (R : s.Rotor P t) (a b : ℝ) {X} (z : P.pred X) : ℝ :=
  (len s.D.C).sb (R.y.film b z) -
  (len s.D.C).sb (R.y.film b z ⊓
    (s.D.R.cyl (s.root R.r.L) (bare k g t z) ⊔ R.y.endpt a X))

structure Bundle (ζ : Tie G H) (d : ℝ)
    (ρ : s.I → ℝ) (R : s.I → s.Rotor P t) : Prop where
  pos (i) : 0 < ρ i
  works (i) : Works p k g ζ d (ρ i) (R i)
  runs {b} (hb : 0 < b) (hb' : b ≤ t+2*d) {a} (ha : a ∈ Set.Icc 0 b)
      {X} (j : PPTrial P.pred Unit X) :
    Tendsto (fun i => (R i).trial a b j / (t * ρ i)) s.U.f (𝓝 (target k g a b j))
  crossing {X} (z : P.pred X) :
    ∀ᶠ i in s.U.f, (R i).x.film d z ≤ (R i).y.film (t+2*d) z
  thin {X} (z : P.pred X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ t+2*d → b-a ≤ δ →
      ∀ᶠ i in s.U.f, (R i).thickness k g a b z / (t * ρ i) ≤ ε * (b-a)

end Rotor
end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
