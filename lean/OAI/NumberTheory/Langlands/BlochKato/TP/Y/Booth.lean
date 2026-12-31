module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.WallBound

/-!
# Wall-sector booths and their replies

TP Y3. Records for a single marking on a single rectangle, and answer
relations on eventual enlargements. Interpolate, compare replies, and
extract a linear response section if a critical box is available.

This way the sector calculation doesn't have to keep track of many quotient
groups and diagrams between them. In applications a sector is the point
in a quotient by a kernel (base plus wall). We work upstairs in one
ambient module, and replies are agents of those quotient points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Filter
open scoped ENNReal

structure Booth (E : Point) (X η : Type) [AddCommGroup X] [Module E.R X] where
  W : Submodule E.R X
  L : Submodule E.R X
  K : η → Submodule E.R X

variable {E : Point} {X η : Type} [AddCommGroup X] [Module E.R X]

namespace Booth

variable (b : Booth E X η)

abbrev Detect : Prop := (⨅ i, b.K i) ≤ b.L

structure OK : Prop where
  stone : E.Stone X
  fin : E.length b.W ≠ ⊤
  whole : E.Compact (b.W : Set X)
  base : E.Compact (b.L : Set X)
  compact (i) : E.Compact (b.K i : Set X)
  le (i) : b.L ≤ b.K i
  incl (i) : b.K i ≤ b.W

structure Full : Prop where
  ok : b.OK
  reaches : Reaches E b.W b.K
  detect : b.Detect

structure Count [Fintype η] (V w s : ℝ) : Prop where
  ok : b.OK
  bound : WallBound E b.W b.L b.K V w s

variable {b} [Nonempty η]

theorem OK.meet_le (h : b.OK) : (⨅ i, b.K i) ≤ b.W :=
  (iInf_le _ (Classical.arbitrary η)).trans (h.incl _)

theorem OK.fin_meet (h : b.OK) : E.length ↥(⨅ i, b.K i) ≠ ⊤ :=
  ne_top_of_le_ne_top h.fin (E.length_mono h.meet_le)

namespace Count
variable [Fintype η] {V w s : ℝ}

theorem reaches (h : b.Count V w s) (hs : s < w) : Reaches E b.W b.K :=
  h.bound.reaches hs h.ok.stone h.ok.fin h.ok.whole h.ok.compact h.ok.le h.ok.incl

theorem force (h : b.Count V w s) (hs : s < w) {x : X} (hx : ∀ i, x ∈ b.K i) :
    E.Force (V * (w - s)) (fun m => m • x ∈ b.L) :=
  (E.force_drop h.ok.fin_meet b.L ((Submodule.mem_iInf _).mpr hx)).mono (h.bound.unused hs)

theorem full (h : b.Count V 1 1) (hv : 0 ≤ V)
    (wide : ∀ s : ℝ, 0 < s → s < 1 →
      ∃ b' : Booth E X η, b'.Count V 1 s ∧ b.W ⊓ b'.L ≤ b.L ∧ b.K ≤ b'.K) :
    b.Full := by
  have d : b.Detect := by
    refine wall_detection V hv h.ok.stone h.ok.base h.ok.meet_le fun s hs lt => ?_
    obtain ⟨_,g,a,i⟩ := wide s hs lt
    exact ⟨_,_,_,g.bound,g.ok.fin_meet,a,i⟩
  exact ⟨h.ok,h.bound.reaches_of_meet h.ok.stone h.ok.fin h.ok.whole h.ok.compact d,d⟩

end Count
end Booth

/-- Reply to `v` along a ray of booths. -/
def Answers (b : ℝ → Booth E X η) (v : η → X) (y : X) : Prop :=
  ∀ᶠ t in atTop, ∀ i, y - v i ∈ (b t).K i

variable {b b' : ℝ → Booth E X η} {v w : η → X} {x y : X}

namespace Answers

theorem mono (h : Answers b v x) (le : ∀ᶠ t in atTop, (b t).K ≤ (b' t).K) :
    Answers b' v x :=
  (le.and h).mono fun _ ht i => ht.1 i (ht.2 i)

theorem zero (b : ℝ → Booth E X η) : Answers b 0 0 :=
  Eventually.of_forall fun _ i => by simp

theorem add (h : Answers b v x) (h' : Answers b w y) :
    Answers b (fun i => v i + w i) (x + y) :=
  (Filter.Eventually.and h h').mono fun _ ht i => by
    rw [add_sub_add_comm]
    exact add_mem (ht.1 i) (ht.2 i)

theorem smul (h : Answers b v x) (m : E.R) :
    Answers b (fun i => m • v i) (m • x) :=
  Eventually.mono h fun _ ht i => by rw [← smul_sub]; exact Submodule.smul_mem _ _ (ht i)

theorem agree (h : Answers b v x) (h' : Answers b v y)
    (d : ∀ᶠ t in atTop, (b t).Detect) :
    ∀ᶠ t in atTop, x - y ∈ (b t).L := by
  filter_upwards [d,h,h'] with t d i j
  refine d ((Submodule.mem_iInf _).mpr fun k => ?_)
  rw [← sub_sub_sub_cancel_right x y (v k)]
  exact sub_mem (i k) (j k)

theorem mem [Nonempty η] (h : Answers b v x) (hv : ∀ᶠ t in atTop, ∀ i, v i ∈ (b t).W)
    (ok : ∀ᶠ t in atTop, (b t).OK) :
    ∀ᶠ t in atTop, x ∈ (b t).W := by
  let i := Classical.arbitrary η
  filter_upwards [ok,h,hv] with t ok h v
  exact (Submodule.sub_mem_iff_left _ (v i)).mp (ok.incl i (h i))

end Answers

structure Ripe (b : ℝ → Booth E X η) : Prop where
  full : ∀ᶠ t in atTop, (b t).Full
  mono : Monotone (fun t => (b t).K)

theorem Ripe.detect (h : Ripe b) : ∀ᶠ t in atTop, (b t).Detect :=
  h.full.mono fun _ f => f.detect

theorem Ripe.answers (h : Ripe b) (hv : ∀ᶠ t in atTop, ∀ i, v i ∈ (b t).W) :
    ∃ x, Answers b v x :=
  let ⟨_,f,v'⟩ := (h.full.and hv).exists
  let ⟨x,_,a⟩ := f.reaches _ v'
  ⟨x, (eventually_ge_atTop _).mono fun _ hu i => h.mono hu i (by simpa using neg_mem (a i))⟩

/-- Slicing at a critical rectangle. -/
structure Pew (b : ℝ → Booth E X η) (A : Submodule E.R X) : Prop extends Ripe b where
  sect : ∀ᶠ t in atTop, (b t).W ≤ A ⊔ (b t).L ∧ A ⊓ (b t).L ≤ ⊥

namespace Pew

variable {A : Submodule E.R X}

theorem get (h : Pew b A) (hv : ∀ᶠ t in atTop, ∀ i, v i ∈ (b t).W) :
    ∃ x ∈ A, Answers b v x := by
  obtain ⟨t,⟨f,v'⟩,s,_⟩ := ((h.full.and hv).and h.sect).exists
  obtain ⟨x,m,a⟩ := f.reaches _ v'
  obtain ⟨y,my,z,mz,rfl⟩ := Submodule.mem_sup.mp (s m)
  refine ⟨y,my,(eventually_ge_atTop t).mono fun _ hu i => h.mono hu i ?_⟩
  simpa only [← sub_sub, sub_add_cancel, neg_sub] using neg_mem (add_mem (a i) (f.ok.le i mz))

theorem unique (h : Pew b A) (hx : x ∈ A) (ax : Answers b v x)
    (hy : y ∈ A) (ay : Answers b v y) : x = y :=
  let ⟨_,a,_,r⟩ := ((ax.agree ay h.detect).and h.sect).exists
  sub_eq_zero.mp (Submodule.mem_bot _ |>.mp (r ⟨sub_mem hx hy, a⟩))

theorem section_map {T : Type} [AddCommGroup T] [Module E.R T]
    (h : Pew b A) (f : η → T →ₗ[E.R] X)
    (hf : ∀ u, ∀ᶠ t in atTop, ∀ i, f i u ∈ (b t).W) :
    ∃ g : T →ₗ[E.R] X, ∀ u, g u ∈ A ∧ Answers b (fun i => f i u) (g u) := by
  choose g m a using fun u => h.get (hf u)
  refine ⟨⟨⟨g,fun u v => ?_⟩,fun c u => ?_⟩,fun u => ⟨m u,a u⟩⟩
  · refine h.unique (m _) (a _) (add_mem (m u) (m v)) ?_
    simp only [map_add]
    exact (a u).add (a v)
  · refine h.unique (m _) (a _) (A.smul_mem c (m u)) ?_
    simp only [map_smul]
    exact (a u).smul c

end Pew

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
