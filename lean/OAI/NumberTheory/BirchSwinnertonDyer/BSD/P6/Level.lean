module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Coord

/-!
# Finite prefixes of moderate depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open Log
variable {I J : Type*} {u : I → ℝ} {v : J → ℝ}

/-- Moderate depth (finite cutoff level) varying in a family. -/
@[ext] structure PLevel (u : I → ℝ) where
  val : I → ℕ
  moderate : Moderate u (fun i => val i)

namespace PLevel

instance : CoeFun (PLevel u) (fun _ => I → ℕ) := ⟨val⟩

lemma ext' {d e : PLevel u} (h : ∀ i, d i = e i) : d = e := PLevel.ext (funext h)

instance : PartialOrder (PLevel u) :=
  PartialOrder.lift val (fun _ _ => PLevel.ext)

instance : SemilatticeSup (PLevel u) where
  sup d e := ⟨_, by simpa only [← Nat.cast_max] using d.moderate.max e.moderate⟩
  le_sup_left _ _ _ := le_max_left ..
  le_sup_right _ _ _ := le_max_right ..
  sup_le _ _ _ h k i := max_le (h i) (k i)

@[simp] lemma sup_apply (d e : PLevel u) (i) : (d ⊔ e) i = max (d i) (e i) := rfl

def const (u : I → ℝ) (n : ℕ) : PLevel u := ⟨fun _ => n, Moderate.const ..⟩

instance : Nonempty (PLevel u) := ⟨const _ 0⟩


@[simp] lemma const_apply (u : I → ℝ) (n : ℕ) (i) : const u n i = n := rfl

def pull (d : PLevel u) (r : J → I) (hr : Poly v (fun j => u (r j))) :
    PLevel v :=
  ⟨_, (d.moderate.comp r).mono hr⟩

@[simp] lemma pull_apply (d : PLevel u) (r : J → I)
    (hr : Poly v (fun j => u (r j))) (j) :
    d.pull r hr j = d (r j) := rfl

lemma exists_bound {f : I → ℝ} (hf : Moderate u f) : ∃ d : PLevel u, ∀ i, f i ≤ d i := by
  refine ⟨⟨fun i => ⌈|f i|⌉₊, ?_⟩, fun i => (le_abs_self _).trans (Nat.le_ceil _)⟩
  refine (hf.abs.add (Moderate.const _ 1)).of_le' fun i => ?_
  rw [Nat.abs_cast]
  exact (Nat.ceil_lt_add_one (abs_nonneg _)).le

end PLevel


variable {x y z : I → RList}

abbrev PLevel.shape (d : PLevel u) (x : I → RList) : I → Log.Shape :=
  fun i => (x i).cut (d i)

namespace PCoord

abbrev Cut (d e : PLevel u) (y x : I → RList) :=
  Σ i, e.shape y i × d.shape x i

abbrev ofCut (d e : PLevel u) (p : Cut d e y x) : PCoord y x :=
  ⟨p.1, p.2.1.val, p.2.2.val⟩

lemma poly_ofCut (d e : PLevel u) :
    Poly (fun p : Cut d e y x => u p.1) (fun p => param u (ofCut d e p)) := by
  refine of_poly _ (Poly.refl _) ((d.moderate.comp Sigma.fst).of_le' ?_)
    ((e.moderate.comp Sigma.fst).of_le' ?_)
  · intro p; rw [Nat.abs_cast, Nat.cast_le]; exact p.2.2.property
  · intro p; rw [Nat.abs_cast, Nat.cast_le]; exact p.2.1.property

end PCoord

namespace PMatrix

variable {R : Type*}

def cut (F : PMatrix R y x) (d e : PLevel u) : MF (fun _ => R) (e.shape y) (d.shape x) :=
  fun i => Matrix.of fun r c => F i r.val c.val

@[simp] lemma cut_apply (F : PMatrix R y x) (d e : PLevel u) (i r c) :
    F.cut d e i r c = F i r.val c.val := rfl


variable [Ring R] [TopologicalSpace R]

/-- Product via a finite prefix is exact when omitted terms vanish. -/
lemma cut_mul (G : PMatrix R z y) (F : PMatrix R y x) (d e k : PLevel u)
    (h : ∀ i (r : k.shape z i) (c : d.shape x i) m, e i < (y i).d m →
      G i r.val m * F i m c.val = 0) :
    G.cut e k * F.cut d e = (G * F).cut d k := by
  ext i r c
  rw [MF.mul_apply, Matrix.mul_apply, cut_apply, mul_apply,
    ← tsum_fintype (L := .unconditional _)]
  rw [← (Subtype.val_injective (p := fun m => (y i).d m ≤ e i)).tsum_eq]
  · rfl
  intro m hm
  exact ⟨⟨m,le_of_not_gt fun h' => hm (h i r c m h')⟩, rfl⟩

/-- Matrix respects prefixes: the given output prefix only sees
the given input prefix. -/
def Respects (F : PMatrix R y x) (d e : PLevel u) : Prop :=
  ∀ i r c, (y i).d r ≤ e i → d i < (x i).d c → F i r c = 0

lemma Respects.cut_mul {G : PMatrix R z y} {e k : PLevel u} (hg : G.Respects e k)
    (F : PMatrix R y x) (d : PLevel u) :
    G.cut e k * F.cut d e = (G * F).cut d k :=
  PMatrix.cut_mul _ _ _ _ _ <| fun i r _ _ hm => by simp [hg i _ _ r.property hm]


lemma cut_mul_right_of_depth (G : PMatrix R z y) (F : PMatrix R y x)
    (hf : ∀ i r c, (y i).d r ≠ (x i).d c → F i r c = 0)
    {d e : PLevel u} (h : d ≤ e) (k : PLevel u) :
    G.cut e k * F.cut d e = (G * F).cut d k := by
  apply cut_mul
  intro i r c m hm
  simp [hf i m c.val (ne_of_gt (lt_of_le_of_lt (c.property.trans (h i)) hm))]

omit [TopologicalSpace R] in
lemma respects_of_depth (F : PMatrix R y x)
    (hf : ∀ i r c, (y i).d r ≠ (x i).d c → F i r c = 0)
    {d e : PLevel u} (h : e ≤ d) :
    F.Respects d e :=
  fun i r c hr hc => hf i r c (lt_of_le_of_lt (hr.trans (h i)) hc).ne

end PMatrix
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
