module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recut

/-!
# Sparks on plans
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F} {I J : Type}

open Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {u : UFrame I} {a : Vista g K} {p : AbsPlan g K} {d : Donor K} {f : Fold g.d.Leg}
  {b : Spark g}

/-- Fresh starting spark at any usable position. -/
lemma AbsPlan.Fits.exists_star {t} (h : p.Fits t) (slot : ℕ) (avoid : Face) :
    ∃ s : g.clock.Star, Disjoint (s.face slot) avoid ∧ (Spark.mk slot t s).All p.Fits := by
  obtain ⟨s, hs, hs'⟩ := Spark.exists_near slot avoid t h.eventually
  have ht : (Spark.mk slot t s).All g.clock.RatLen := Spark.rat h.vista.rat
  exact ⟨s, hs, fun i => hs' i (ht i)⟩

lemma Vista.Safe.spark (h : a.Safe d f) (slot : ℕ) (avoid : Face) :
    ∃ b : Spark g, b.slot = slot ∧ Disjoint b.face avoid ∧ b.All (a.cut d f).Fits := by
  obtain ⟨t, ht⟩ := h.fits
  obtain ⟨s, hs⟩ := ht.exists_star slot avoid
  exact ⟨⟨_, _, s⟩, rfl, hs⟩

namespace Spark

lemma All.abs_pal (h : b.All p.Fits) : (b.palette u).Pal b.slot (p.Color u) :=
  b.pal u (fun i => AbsPlan.Color.const (h i))

lemma Short.vista (h : b.Short) : b.All a.Fits :=
  fun i => Vista.fits_short (h.short i) (h.rat i)

lemma Short.plain (h : b.Short) : b.All a.plain.Fits :=
  fun i => (h.vista i).plain

lemma Short.cut (h : b.Short) : b.All (a.cut d (g.d.highFold 0)).Fits :=
  fun i => Vista.cut_short (h.short i) (h.rat i)

end Spark

namespace Lander

variable {s : Stage g.d.N} {x y : Lander g K s I} {v : I → Vista g K}

lemma Meets.spin_remote (h : x.Meets y u) (hb : b.Short) :
    (b.spin u x.lag).Pal b.slot ((x.remote y v).Color u) :=
  b.spin_pal u fun i => h.remote_color v (hb.short i)

lemma Parks.atTurn_host (h : x.Parks y u v) (hb : b.Short) :
    ∀ᶠ i in u.f, (b.atTurn (x.lag i)).All (x.host y v i).Fits := by
  simp only [b.atTurn_all]
  exact b.eventually_all fun j => h.host_fits (hb.short j) (hb.rat j)

end Lander

end OAI.NumberTheory.Langlands.ArithmeticShtukas
