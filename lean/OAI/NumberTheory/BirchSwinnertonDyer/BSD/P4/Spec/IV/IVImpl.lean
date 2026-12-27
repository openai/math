module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Offsets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.ServiceB
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Missing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Restricted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochGood
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.InterpolationSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
namespace IV

open BSDSpec Ports Abelian Relative Common
open _root_.CategoryTheory CategoryTheory Filter

variable (B : Basin) {S : Finset Nat.Primes}

private lemma av_entry (A : Points ℚ) (ha : A.IsAV) (S : Finset Nat.Primes) :
    Entry S ha.av.toGS.primary ↔ A.GoodOutside S :=
  (Entry.av_iff _ _).trans (goodOutside_qq ha.av S).symm

private lemma bloch (A : Points ℚ) (ha : A.IsAV) (S : Finset Nat.Primes)
    (h : A.GoodOutside S) :
    Entry S ha.av.G.primary :=
  fun p hp => ha.av.G_goodAt ((goodOutside_qq ha.av S).mp h p hp)

private lemma r_eq (A : Points ℚ) (ha : A.IsAV) (D : EulerProduct ℚ) (hD : IsEuler A D)
    (S : Finset Nat.Primes) :
    pantry.R (machine B) A D S = R B ha.av S := by
  rw [Pantry.R, (isEuler_iff ha.av _).mp hD, restore_ofCovariant]
  have h := primary_at B ha.av.toGS 1 S
  rw [map_one] at h
  exact congrArg (fun f => P5.restore ha.av.euler f S) h

private lemma gamma_eq (S : Finset Nat.Primes) :
    pantry.gamma (machine B) S = gamma B S := by
  rw [Pantry.gamma, Pantry.R, tateEuler_eq, restore_ofCovariant]
  have h := primary_at B (GS.Gm ℚ) 1 S
  rw [map_one] at h
  exact congrArg (fun f => -P5.restore (GS.Gm ℚ).euler f S) h

private lemma rel : pantry.Relative (machine B) (offsets B) := by
  intro I J _ _ X Y C E D F hx hy hd hf hr he S hs hx' hy'
  have cx i : (C i).B = (hx i).av.B := Arithmetic.B_eq (hx i).av (C i)
  have cy j : (E j).B = (hy j).av.B := Arithmetic.B_eq (hy j).av (E j)
  simp only [fun i => r_eq B _ (hx i) _ (hd i), fun j => r_eq B _ (hy j) _ (hf j), cx, cy]
  have h := relative_entry_raw B hs (fun i => (hx i).av) (fun j => (hy j).av)
    (fun i => (av_entry _ _ _).mpr (hx' i)) (fun j => (av_entry _ _ _).mpr (hy' j)) hr
    (by simpa only [fun i => offsets_eq B (hx i), fun j => offsets_eq B (hy j)] using he)
  exact ⟨near_iff.mpr h.limit, h.extend⟩

private lemma expansion : pantry.Expansion (machine B) (offsets B) := by
  intro A C D ha hd S hs hg
  have cx : C.B = ha.av.B := Arithmetic.B_eq ha.av C
  simp only [r_eq B A ha D hd, gamma_eq, cx, near_iff]
  rw [Offsets.bloch, offsets_eq B ha]
  exact regularized_limit_entry_raw B hs ha.av ((av_entry _ _ _).mpr hg)

open P3 Vol Depth

private lemma via_series {Q : Paired.Pair (EntCat (Ban ℂ B.R.P.up)) ℤ} {f}
    (h : SeriesResult Q f) :
    (promote (machine B).D Q).potential = f ∧
      ∀ z, (promote (machine B).D Q).regular z ↔ Relative.Good Q z :=
  ⟨(potential_eq B.toContext Q h.strict).trans h.formula.symm,
    regular_iff B.toContext Q h.strict⟩

private lemma via_decomp {Qm Qa Qt : Paired.Pair (EntCat (Ban ℂ B.R.P.up)) ℤ} {f g h r}
    (e : Decomposes Qm Qa Qt f g h r) :
    Pantry.Decomposes (machine B) (promote (machine B).D Qm)
      (promote (machine B).D Qa) (promote (machine B).D Qt) r := by
  obtain ⟨fm,rm⟩ := via_series B e.marked
  obtain ⟨fa,ra⟩ := via_series B e.primary
  obtain ⟨ft,rt⟩ := via_series B e.torus
  simp only [Pantry.Decomposes, fm, fa, ft, rm, ra, rt]
  obtain ⟨u, hu, ae, co⟩ := e.copolar
  exact ⟨⟨u, subharmonic_iff.mpr hu, ae, co⟩, e.ae, fun _ => e.pointwise⟩

private lemma decomp (A : AV ℚ) (hs : Guard S)
    (hg : Entry S A.G.primary) (ha : Entry S A.toGS.primary)
    (b : A.spec.Coeff) (hb : IsIdempotentElem b) :
    Pantry.Decomposes (machine B)
      (pantry.orderBloch (machine B) S hs A.spec A.spec_isAV hg b hb)
      (pantry.order (machine B) S hs A.spec (pantry_valid A.toGS) ha b hb)
      (pantry.order (machine B) S hs (GS.Gm ℚ).spec
        (pantry_valid (GS.Gm ℚ)) (Entry.gm _) 1 .one)
      (projRank A.spec b) := by
  rw [orderBloch_eq B S hs A, order_eq B S hs A.toGS, order_eq B S hs (GS.Gm ℚ),
      projRank_eq A b]
  simp only [map_one, sheet_one]
  exact via_decomp B (projected_decomposition B A hs hg ha (hb.map (coeffEquiv _)))

private lemma marked_limit (A : AV ℚ) (C : Arithmetic A.spec)
    (D : EulerProduct ℚ) (hd : IsEuler A.spec D) (hs : Guard S) (hg : A.spec.GoodOutside S) :
    Near 0 (pantry.marked (machine B) A.spec A.spec_isAV 1 S)
      (2 * (Real.log (C.B * ‖gap D S 0‖ * ‖gap tateEuler S 0‖ ^ A.spec.rank) +
        (offsets B).bloch A.spec)) := by
  rw [marked_at B A, map_one, (isEuler_iff A D).mp hd, tateEuler_eq, gap_ofCovariant,
    gap_ofCovariant, Arithmetic.B_eq A C, near_iff]
  rw [Offsets.bloch, offsets_eq B A.spec_isAV]
  obtain ⟨_, -, ht, lt⟩ := marked_central_entry_raw B A hs ((av_entry _ A.spec_isAV _).mpr hg)
  have h := lt 1 .one
  rw [ht] at h
  exact h

private lemma center (A : AV ℚ) (hs : Guard S) (hg : Entry S A.G.primary)
    (hac : Dyad.Acyclic (atCenter B A S hs hg))
    (b : A.spec.Coeff) (hb : IsIdempotentElem b) :
    ∃ τ, pantry.center (machine B) S A.spec A.spec_isAV b τ ∧
      Near 0 (pantry.marked (machine B) A.spec A.spec_isAV b S) τ := by
  have hb' := hb.map (coeffEquiv A.toGS)
  obtain ⟨_,h',e,lt⟩ := BSD.P8.Retract.projected B hs A hg hac hb'
  rw [marked_at B A]
  refine ⟨_, ?_, near_iff.mpr lt⟩
  rw [← e, center_iff B S A]
  exact ⟨hs,hg,restricted' B hs hg (hb'.map A.Gact) h'⟩

private lemma torsion : pantry.Torsion (machine B) := by
  intro A ha S hs g
  obtain ⟨hg, hac, -⟩ := marked_central_entry_raw B ha.av hs ((av_entry A ha _).mpr g)
  exact center B ha.av hs hg hac

private lemma rank (A : AV ℚ) : projRank A.spec 1 = A.rank := by
  rw [projRank_eq A, map_one, A.projRank_one_finrank, A.finrank_tensor_pts]

public theorem impl (B : Basin) : PaperIV (machine B) pantry (offsets B) where
  invariant := by
    intro I J _ _ A C ha hc h
    simp only [fun i => offsets_eq B (ha i), fun j => offsets_eq B (hc j)]
    rw [← B.degree_pi, ← B.degree_pi]
    exact B.degree_eq_of_geom ((Points.spec_geomIsogenous_iff _ _).mp h)
  relative := rel B
  expansion := expansion B
  decomposition _ ha _ := decomp B ha.av
  marked _ ha C D hd _ := marked_limit B ha.av C D hd
  torsion := torsion B
  ready := av_entry
  bloch := bloch
  footing A ha := by
    have := sha_finite ha.av
    exact footing ha.av
  rank _ ha := rank ha.av
  guarded := eventually_guarded
  prime p := ⟨_, (prime_unique p _).mpr rfl, fun _ => (prime_unique p _).mp⟩
  gap_av A ha D hD S := by
    rw [(isEuler_iff ha.av D).mp hD, gap_ofCovariant]
    exact ha.av.eulerCompatible.good.DS_ne_zero (by norm_num) S
  gap_gm S := by
    rw [tateEuler_eq, gap_ofCovariant]
    exact (GS.eulerCompatible_Gm (K := ℚ)).good.DS_ne_zero (by norm_num) S

end IV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
