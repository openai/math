module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Glare
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Veer

/-!
# Local detection through a triangle; two sufficient conditions for resonance
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}

variable {T : Zoom E} {q : Floor K} {S : Finset (Place ℚ)} {k : ℝ}
    {L : Fabric T.target.R (Paint K)}
    {D D' : Day K E} {M : Mallet T L D.scalar} {M' : Mallet T L D'.scalar}
    {x y : ℕ} {c : ℝ} {J : Set (Paint K)} {d : Paint K}

/-- Local vein coherence: the two routes to a receptor coincide on a triple cut. -/
def Spin (D : Day K E) (L : Fabric T.target.R (Paint K))
    (S : Finset (Place ℚ)) (k : ℝ) : Prop :=
  ∀ ⦃x y c J d⦄, x ≠ y → ∀ (t : Lunge L S k x y c J d)
    (g : Gauge K) (G : Seam K) ⦃l h H l' h' H'⦄,
    Glare g l h H k c → Glare ⟨g.δ,G⟩ l' h' H' k t.a → Triad t.f.e g.F G →
      ∀ ⦃N⦄ (v : Veer t g G N), v.Turn D

def Hears (M : Mallet T L D.scalar) (M' : Mallet T L D'.scalar)
    (S : Finset (Place ℚ)) (k : ℝ) : Prop :=
  ∀ ⦃x y c d⦄, x ≠ y → ∀ (s : Spark L S k x y c d) ⦃r⦄, r ≤ fan →
    Vanish r (Audible M M' s)

lemma Hears.resonance (h : Hears M M' S k)
    (s : Spin D L S k) (s' : Spin D' L S k)
    (m : M.Aligned) (m' : M'.Aligned) (w : L.Weft)
    (a : Dawn D q k) (a' : Dawn D' q k) :
    Resonance M M' S k where
  spark ne bit f :=
    ((h ne f arc_fan).and (.glare_exists arc_fan k
      (f.f.pos.trans f.affordable).le)).imp fun _ ⟨e,_,_,_,p⟩ =>
        e.insert m m' (bit.insert (seam_nonneg p.sash.nonneg))
  lunge {x y c J d} ne bit t := by
    refine (((h t.out t.spark le_rfl |>.and
      (.glare_exists le_rfl k t.hop.source)).bend t.f t.short).and
      (.glare_exists arc_fan k (t.f.pos.trans t.hop.high).le)).imp ?_
    rintro g ⟨⟨G,tri,e,_,_,_,p⟩,_,_,_,f⟩
    let N := insert (seam t.z y G) (g.cuts x y J)
    have v : Veer t g G N :=
      ⟨toll_nn x (mul_nonneg a.pos.le t.f.pos.le),Set.subset_insert ..,
        Set.insert_subset_insert (Set.empty_subset _)⟩
    have cover {R : Type} [Ring R] {A : Fabric R (Paint K)}
        (weft : A.Weft) : A.Covers N (g.cuts x y J) := by
      apply Fabric.Covers.ofGuards
      rintro r (rfl|j) nr

      · have n : ({t.f.mark x t.z, g.tip x y} : Set _) ⊆ g.cuts x y J :=
          Set.insert_subset (Set.mem_insert_of_mem _ (t.sub rfl)) (by simp [Gauge.cuts])
        exact (A.covers_subset n).guard
          (weft.triangle t.ne ne t.out t.f.sash.nonneg f.sash.nonneg p.sash.nonneg
            t.f.sash.compact f.sash.compact p.sash.compact tri)
      · exact A.guard_mem j nr
    exact v.match_lunge (s ne t g G f p tri v) (s' ne t g G f p tri v) m m'
      ((bit.insert (seam_nonneg f.sash.nonneg)).insert (seam_nonneg p.sash.nonneg))
      (cover w)
      (fun _ => cover ((a.bulb y f.pos.le).weft _))
      (fun _ => cover ((a'.bulb y f.pos.le).weft _)) e

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
