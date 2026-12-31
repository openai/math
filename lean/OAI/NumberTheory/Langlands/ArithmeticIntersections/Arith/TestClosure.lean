module

public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.AF.FormGenerates.WireCover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible

/-!
# Testing based maps on wires

For rank, generic subquotient density suffices. Rationality reflection
propagates by writing any bundle as generically covered by a bundle mapping
injectively into a wire.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {C : Ac} {R S : Arith} {F : AF C R.B} {G : AF C S.B}

private theorem rank_range {X Y : R.G} {f : Mor X Y} (h : f.Monic) :
    R.rank f.range.obj = R.rank X := R.rank_iso (f.range.incl_monic.iso h f.range.range_incl)

private theorem wire_scales (m : BasedAddMap F G) {r : ℝ}
    (h : (F.seq R.gen).SubquotDense)
    (hw : ∀ ⦃X⦄ (p : (F.bundle X).Cut), S.rank (m.cut p).obj = r * R.rank p.obj)
    (Y : R.G) : S.rank (m.g Y) = r * R.rank Y := by
  obtain ⟨X, Z, i, p, hi, hp⟩ := h Y
  have aux {W : R.G} (j : Mor W (F.bundle X).gen) (hj : j.Monic) :
      S.rank (m.g W) = r * R.rank W := by
    have := hw j.range
    rw [BasedAddMap.cut, m.exactG.sub_range, ← Mor.range_seq, rank_range hj,
      rank_range ((m.exactG.map_monic hj).seq (m.giso X).hom_monic)] at this
    exact this
  have s : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic, p.exact_ker, hp⟩
  have e := S.rank_exact (m.exactG s)
  rw [aux _ (p.ker.incl_monic.seq hi), aux _ hi, R.rank_exact s, mul_add] at e
  exact add_left_cancel e.symm

variable {A B : R.Bundle}

private theorem push_rat (f : Mor A.obj B.obj) {p : A.Cut} (h : A.Rational p) :
    B.Rational ((A.map B f).push p) := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨_, A.fiber_push B f U⟩

private theorem pull_rat (f : Mor A.obj B.obj) {p : B.Cut} (h : B.Rational p) :
    A.Rational ((A.map B f).pull p) := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨_, A.fiber_pull B f U⟩

private theorem reflects (m : BasedAddMap F G) {close : Bool} (h : F.FormGenerates close)
    (hw : ∀ ⦃X⦄ (p : (F.bundle X).Cut),
      (G.bundle X).Rational (m.cut p) → (F.bundle X).Rational p) :
    m.ReflectsRat := by
  intro A p hp
  obtain ⟨X, D, i, f, hi, hf⟩ := h.cover A
  have hmono := (D.monic_map_iff ..).mpr hi
  -- Pull up to D then push to a wire.
  have hq : (F.bundle X).Rational
      ((D.map (F.bundle X) i).push ((D.map A f).pull p)) := by
    apply hw
    unfold BasedAddMap.cut
    rw [m.exactG.sub_push, m.exactG.sub_pull, ← m.bundle_map, ← m.bundle_map]
    exact push_rat (A := m.bundle (F.bundle X)) (m.ciso X).hom
      (push_rat (A := m.bundle D) _ (pull_rat _ hp))
  have hr := pull_rat (A := D) i hq
  rw [hmono.pull_push] at hr
  have := push_rat (B := A) f hr
  rwa [hf.push_pull] at this

public theorem Map.cutExact_of_reflects (m : Map R S) (h : m.ReflectsRat) :
    m.CutExact := by
  intro A p
  by_cases hp : A.Rational p
  · rw [← Map.subCmp_refl, m.dilates.d_subCmp _ _ _ hp, EReal.coe_one, one_mul]
  · rw [Bundle.d_eq_bot.mpr hp]
    exact Bundle.d_eq_bot.mpr (mt (h A p) hp)

public theorem BasedTestAPI.proved : BasedTestAPI where
  scales_rank m _ hg hw := wire_scales m hg hw
  reflects_rat m _ hg hw := reflects m hg hw
  cutExact m _ hg hd :=
    Map.cutExact_of_reflects m.toMap (reflects m.toBasedAddMap hg fun _ p h => by
      by_contra hn
      apply Bundle.d_eq_bot.mp _ h
      rw [hd, Bundle.d_eq_bot.mpr hn])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
