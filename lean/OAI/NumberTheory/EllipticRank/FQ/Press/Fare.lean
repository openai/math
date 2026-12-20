module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Rates
public import OAI.NumberTheory.EllipticRank.Inv.API.Scene

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

private theorem span {W : Type} {α : W → Type} {c : Ctx α} {K : Clock}
    {p : Db α K} {err} (h : p.Local c err) (v) (a) :
    |p.fare v (.step c a) - a * ∑ i, p.rate (c.slot i)| ≤ |a| * err := by
  let r := ∑ i, p.rate (c.slot i)
  have high (x) : p.fare none (.step c x) ≤ x * r + |x| * err := by
    obtain ⟨y,n,t⟩ : ∃ y, |y| ≤ 1 ∧ x = |x| * y := by
      rcases le_total 0 x with l|l
      · exact ⟨1,by simp,by simp [abs_of_nonneg l]⟩
      · exact ⟨-1,by simp,by simp [abs_of_nonpos l]⟩
    have u : p.fare none (.step c y) ≤ y * r + err := by
      rw [show y*r = ∑ i, y * p.rate (c.slot i) from Finset.mul_sum ..]
      exact h.upper fun _ => n
    conv_lhs => rw [t,h.fare_step _ _ (abs_nonneg x)]
    refine (mul_le_mul_of_nonneg_left u (abs_nonneg x)).trans ?_
    rw [mul_add, ← mul_assoc, ← t]
  have mix (x y z) (e : z = x+y) :
      p.fare v (.step c z) ≤ p.fare v (.step c x) + (y * r + |y| * err) :=
    (h.merge (Tape.step_stitch _ _ _ _ e.le)).trans (add_le_add le_rfl (high y))
  have l := mix a (-a) 0 (by simp)
  have u := mix 0 a a (by simp)
  have zz : p.fare v (.step c 0) = 0 := h.fare_zero _
  rw [abs_neg] at l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {z : Input} {c d : Stage z} {v : Mode z} (ω : Oracle.Eye)

@[internal] def tapes (c : Stage z) (v : Mode z) : Obj.{1} :=
  ★[F := z.f](Tape c (F.K.ports v))

/-- Starts and test for given context and mode. -/
abbrev Reel (c : Stage z) (v : Mode z) : Type 1 := tapes c v

namespace Reel

/-- All starts at `a`, empty test. -/
@[internal] def step (c : Stage z) (v : Mode z) (a : ℝˢ) : Reel c v := ★(.step c a)
@[internal] def reader (x : Reel c v) : Oracle.Read :=
  ★[F := z.f](fun w => (F.reader.table w).fare v x)

/-- Gross price in residue. -/
def fare (x : Reel c v) : z.G.R := score z ω x.reader

theorem bounded (x : Reel c v) : Oracle.Bounded x.reader := by
  fqstd; exact F.reader.quote_capped _

theorem reads_step (h : c.Sound) (v) {a} (ha : z.G.Mod a) :
    Reads z ω (step c v a).reader (z.G.res a * c.rate ω) := by
  refine ((h.rate_reads ω).mul ha).pull (bounded _) h.on ?_
  intro w hw
  have g :
      |(step c v a).reader w - (a • c.rateRead) w| ≤ |a| * z.M⁻¹ := by
    fqstd with hw; exact span hw.db _ _
  have : (step c v a).reader w - (a • c.rateRead) w =ₐ[z.G.v] 0 := by trop
  trop

@[internal] def Clamp (x : Reel c v) (a : ℝˢ) := ★(x.block.Clamp a)
@[internal] def Clean (x : Reel c v) :=
  ★[F := z.f](Qualified (admits F.book v) x.t)

/-- Working size and qualified labels; starts moderate, test depths
bounded above by moderate. -/
structure Good (x : Reel c v) : Prop where
  sound : c.Sound
  clean : x.Clean
  clamp : ∃ a, z.G.Mod a ∧ x.Clamp a

variable {x y : Reel c v}

theorem Good.reads (h : x.Good) : Reads z ω x.reader (x.fare ω) := by
  obtain ⟨a,u,e⟩ := h.clamp
  refine reads_between (reads_step ω h.sound v u.neg) (reads_step ω h.sound v u)
    (bounded x) on_true ?_
  fqstd with e
  exact fun w _ => ⟨(F.reader.blanket w).fare_mono (Tape.clamp_lower e),
    (F.reader.blanket w).fare_mono (Tape.clamp_upper e)⟩

theorem Good.mono (h : x.Good) (k : y.Good) (le : ★(x.scene ≤ y.scene)) :
    x.fare ω ≤ y.fare ω := by
  refine (h.reads ω).le (k.reads ω) on_true ?_
  fqstd with le; exact fun w _ => (F.reader.blanket w).fare_mono le

theorem good_step (h : c.Sound) (v) {a} (ha : z.G.Mod a) : (step c v a).Good := by
  refine ⟨h, ?_, |a|,by trop, ?_⟩
  · standardize; intro x hx; exact (Test.notMem_zero hx).elim
  · standardize; exact ⟨fun _ => le_rfl, fun _ hx => (Test.notMem_zero hx).elim⟩

/-- Price of a full step. `span` gives scenario estimate via scaling and stitching. -/
theorem fare_step (h : c.Sound) (v) {a} (ha : z.G.Mod a) :
    (step c v a).fare ω = z.G.res a * c.rate ω :=
  (reads_step ω h v ha).score_eq

theorem reads_zero (h : c.Sound) (v) : Reads z ω (step c v 0).reader 0 := by
  simpa using reads_step ω h v z.G.mod_zero

theorem Reads_fare {a : z.G.R} (r : Reads z ω x.reader a) : x.fare ω = a := r.score_eq
