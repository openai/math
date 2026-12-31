module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Initial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Vial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Flag

/-!
# The proof environment after the gauge construction

Arrows of the tilted geometry. In the next files:
`Choose` supplies a Kit; `Cuts` and `Turns` give the geometry;
`Tame` gives the tameness;
`Words` expands ordinary expression semantics; etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

section

omit [Serre.Available] [Brew]

structure High (w : Wave D I) (c : ℝ) : Prop where
  pos : 0 < c
  deep : w.Deep c

variable {w : Wave D I} {c : ℝ}

lemma High.origin (h : 0 < c) : High (D := D) (I := I) .origin c := ⟨h,trivial⟩

lemma High.fixed {z : D.Pt} (h : 0 < c) (l : c ≤ D.val z) :
    High (I := I) (.fixed z) c := ⟨h, fun _ => l⟩

lemma high (hw : w.Fits c) : High w c := by
  refine ⟨hw.pos, ?_⟩
  obtain ⟨q,h,d⟩ := hw.high
  cases w
  · exact fun i => h.le.trans (d i)
  · trivial

end

def basis (h : S.Laws) (w : Wave D I) : Flag S.T :=
  ⟨S.cut w, S.incl, fun ha => h.cut_self w ha,
    fun hb ha => h.incl_cut w hb ha, fun hl hb ha => h.cut_cut w hl hb ha⟩

variable [B.Central]

structure Kit (S : Seed U G) where
  close : ∀ z z' q, q ≤ min (D.val z) (D.val z') → D.Close z z' q
  patch : D.patch 0 = {1}
  law : G.pod.Law
  sep : G.pod.Separates
  h : S.Laws
  A (c a : ℝ) : Gauge (S.T a)
  fee {c a} (hc : 0 < c) (ha : 0 < a) : (A c a).k = c*a
  raw {c a} (hc : 0 < c) (ha : 0 < a) : Raw (A c a).g ∧ Raw (A c a).h
  flag {w c a} (hw : High w c) (ha : 0 < a) :
    (basis h w).Controls c (A c a)

namespace Kit
variable (k : Kit S)

def cut (c : ℝ) (w : Wave D I) (a b : ℝ) :=
  rise (k.A c a) (k.A c b) 0 (S.cut w a b)

def incl (c b a : ℝ) :=
  rise (k.A c b) (k.A c a) 0 (S.incl b a)

def ins (c : ℝ) (w : Wave D I) (b a : ℝ) :=
  rise (k.A c b) (k.A c a) (-(c*(a-b))) (S.ins w b a)

def rad (c : ℝ) (w : Wave D I) (s a : ℝ) :=
  rise (k.A c a) (k.A c a) (-(c*s)) (S.rad w s a)

def proj (c : ℝ) (w : Wave D I) (a : ℝ) (n : ℕ) (g : D.Spin) :=
  (k.A c a).h ≫ₐ S.proj w a n g

include k

lemma rank {a : ℝ} (ha : 0 < a) : (E).W.rank (S.T a) = a :=
  rank_of_ae (k.h.rank_ae ha)

lemma rank_patch {a : ℝ} (ha : 0 < a) {n : ℕ} {g} (hg : g ∈ D.patch n) :
    (E).W.rank (S.patch n g a) = a / (D.patch n).card :=
  rank_of_ae (k.h.rank_patch_ae ha n g hg)

lemma high_close {w v : Wave D I} {c : ℝ} (hw : w.Deep c) (hv : v.Deep c) :
    w.Close v c := by
  cases w
  · cases v
    · exact fun i => k.close _ _ _ (le_min (hw i) (hv i))
    · exact hw
  · exact hv

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
