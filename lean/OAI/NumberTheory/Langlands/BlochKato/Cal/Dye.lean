module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Daylight
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated

/-!
# Dyeing the base table

We specify needed generic fee calls and crayon estimates.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {D : Hub} {g : Ground} {r : ℝ} {P : Pattern C D}
    {s : Score g D (Tag.shape (J := P.J) P.n)}
    {Ω : Type} {p : Run Ω}

/-- Crayon via coefficient ring. -/
abbrev Dye (D : Hub) := ℕ → ℂ → D.R

abbrev pick (m : Dye D) (k : ℕ) (z : ℂ) := D.red k (m k z)

abbrev shade (m : Dye D) (p : Run Ω) (u : Ω → ℂ) (i : Ω) :=
  D.active (m (p.k i) (u i))

structure Bright (m : Dye D) : Prop where
  unit k z : IsUnit (pick m k z)
  measurable k t : MeasurableSet (pick m k ⁻¹' t)
  close {Ω : Type} (p : Run Ω) (u : Ω → ℂ) :
    p.N 0.835 (fun i => ‖shade m p u i - u i‖)

inductive Swatch (m : Dye D) (p : Run Ω) : (Ω → D.R) → Prop where
  | const (b) : Swatch m p (fun _ => b)
  | dyed (b) {u : Ω → ℂ} {z} (h : Tendsto u p.f (𝓝 z)) :
    Swatch m p (fun i => b * m (p.k i) (u i))

lemma Bright.limit {m : Dye D} (h : Bright m)
    {u : Ω → ℂ} {z} (l : Tendsto u p.f (𝓝 z)) :
    Tendsto (shade m p u) p.f (𝓝 z) := by
  have d : Tendsto (fun i => shade m p u i - u i) p.f (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (h.close p u).limit
  simpa using d.add l

namespace Score

structure Dyed (P : Pattern C D) (s : Score g D (Tag.shape (J := P.J) P.n)) (m : Dye D) : Prop
    extends Bright m where
  scalar {Ω : Type} (p : Run Ω) (a : Kind P.R P.J)
      {n t : Fin 20} (l : n < t) {x} (h : Swatch m p x) :
    s.Pluck (clear g p) (tiny p) (.showM ⟨a,n⟩) (.showM ⟨a,t⟩)
      (fun i => D.red (p.k i) (x i) • (1 : Matrix (a.shape P.n) _ _))
      (fun i => D.active (x i) • (1 : Matrix (a.shape P.n) _ ℂ))
  column {Ω : Type} (p : Run Ω) (r : P.R) :
    s.Pluck (clear g p) (tiny p) (.showM ⟨.source,1⟩) (.showM ⟨.d r P.j₀,1⟩)
      (fun _ => colPin 1) (fun _ => colPin 1)


variable {m : Dye D} (H : s.Played r) (h : s.Dyed P m)

lemma Played.base (p : Run Ω) (h : s.Dyed P m) :
    BaseTable P p.k p.f (fun i => pick m (p.k i))
      (fun S T => Binds p.f (H.spool p) S T) where
  fixed a _ _ l b :=
    H.toTuned.law.binds H.toTuned.glazed
      (((h.scalar p a l (.const b)).weaken small_vanishing).touch)
      tendsto_const_nhds
  clear a _ _ l b u z hu := by
    have x := H.toTuned.law.binds H.toTuned.glazed
      (((h.scalar p a l (.dyed b hu)).weaken small_vanishing).touch)
      (M := (D.active b * z) • (1 : Matrix (a.shape P.n) _ ℂ)) (by
        simp only [map_mul]
        exact (tendsto_const_nhds.mul (h.toBright.limit hu)).smul tendsto_const_nhds)
    simp only [map_mul] at x
    exact x
  column r := H.toTuned.law.binds H.toTuned.glazed
    (((h.column p r).weaken small_vanishing).touch)
    tendsto_const_nhds

lemma Dyed.etches (h : s.Dyed P m) (p : Run Ω) (a : Kind P.R P.J) :
    s.cloth.Etches s.pearl p (P.stamp a 1) := by
  use P.stamp a 0
  intro u hu
  have x := h.scalar p a (show (0:Fin 20)<1 by decide) (.dyed 1 hu)
  simp only [one_mul] at x
  refine ⟨_,shade m p u,(x.weaken small_vanishing).touch,h.toBright.limit hu,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_smul,Real.norm_eq_abs, abs_of_pos (EE_pos ..)]
  exact (Run.M.self.mn ((h.close p u).weaken (by norm_num))).limit

variable {X : ℕ → Type} [∀ k, MeasurableSpace (X k)]
    {e : Look g X} {v : ∀ i, X (p.k i)}

include h in
lemma Played.rings_stamp [LongPlane] (l : Spotlit p e v)
    (a b : Kind P.R P.J) {Y M}
    (x : ∃ A, s.Pluck (noon p e v) (toLong p) (.showM ⟨a,1⟩) (.showM ⟨b,1⟩) Y A ∧
      Tendsto A p.f (𝓝 M)) :
    RingsAt p.f r (H.spool p) (fun i => e (p.k i)) v (P.stamp a 1) (P.stamp b 1) Y M :=
  let ⟨_,w,d⟩ := x
  H.rings l w.touch (h.etches p b) d

end Score

inductive Flavor | scalar | op | row

/-- Label for a request in a leg table. -/
structure Accent (P : Pattern C D) where
  flavor : Flavor
  r : P.R
  j : P.J

namespace Accent

def src : Accent P → Kind P.R P.J
| ⟨.scalar,r,j⟩ => .c r j
| ⟨.op,r,j⟩ => .d r j
| ⟨.row,r,j⟩ => .c r j

def tgt : Accent P → Kind P.R P.J
| ⟨.scalar,r,_⟩ => .t r
| ⟨.op,r,_⟩ => .t r
| ⟨.row,_,_⟩ => .target

abbrev mat (a : Accent P) := Matrix (a.tgt.shape P.n) (a.src.shape P.n)

def word {k} : (a : Accent P) → C.A k → a.mat (D.W k)
| ⟨.scalar,r,j⟩, x => P.wr j x • (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) _)
| ⟨.op,r,j⟩, x => P.wr j x • opPin ((P.τ r).V k x)
| ⟨.row,r,j⟩, x => P.wr j x • rowPin ((P.τ r).V k x⁻¹)

def arch : (a : Accent P) → TimeGroup C.base.G → a.mat ℂ
| ⟨.scalar,r,j⟩, x => P.glow j x • (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) ℂ)
| ⟨.op,r,j⟩, x => P.glow j x • opPin ((P.τ r).U x)
| ⟨.row,r,j⟩, x => P.glow j x • rowPin ((P.τ r).U x⁻¹)

end Accent

namespace Score

/-- Medium fee at requested pitches (on some scene). -/
def Displays (P : Pattern C D) (s : Score g D (Tag.shape (J := P.J) P.n))
    (d : Fogs g p) (pitch : Set ℝ) (w : ∀ i, TimeGroup (C.G (p.k i))) :=
  ∀ (z : TimeGroup C.base.G), z.1.toAdd ∈ pitch → C.paint z.2 = 1 →
    Tendsto (fun i => C.blur (p.k i) (w i)) p.f (𝓝 z) →
    ∀ a : Accent P, ∃ A,
      s.Pluck d (toLong p) (.showM ⟨a.src,1⟩) (.showM ⟨a.tgt,1⟩)
        (fun i => a.word (C.record (p.k i) (w i))) A ∧ Tendsto A p.f (𝓝 (a.arch z))

lemma Played.shows [LongPlane] (H : s.Played r) {m} (h : s.Dyed P m)
    {X : ℕ → Type} [∀ k, MeasurableSpace (X k)] {e : Look g X} {v}
    (l : Spotlit p e v) {pitch w}
    (d : s.Displays P (noon p e v) pitch w) :
    Shows P p.U p.k r (H.spool p) (fun i => e (p.k i)) v pitch w := by
  intro z b a u
  have showA (a' : Accent P) :=
    H.rings_stamp h l a'.src a'.tgt (d z b a u a')
  exact ⟨fun r j => showA ⟨.scalar,r,j⟩,
    fun r j => showA ⟨.op,r,j⟩,
    fun r j => showA ⟨.row,r,j⟩⟩

end Score

end OAI.NumberTheory.Langlands.BlochKato.Cal
