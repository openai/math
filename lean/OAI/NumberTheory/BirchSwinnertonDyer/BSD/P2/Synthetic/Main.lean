module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.JetLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Drops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.PairRules
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {u : Factorial} (J : Joint u)

structure SimultaneousSections : Prop where
  full : J.Full
  /-- Availability of the full slot evaluations used to interpret drops.
  See `Wire.slotEval` (and `Wire.Standard.len_slotObj` for target length). -/
  lifts (p x) : Nonempty (Wire.SlotLift p x)
  /-- One axis, arbitrary family including infinite total mass:
  quotient by common kernel of evaluations has length equal
  to lesser of available length and total mass. -/
  drops {K : Type} (p : Pole) (c : K → Cell) (s : K → NNReal)
      (hc : Pairwise fun i j => Disjoint (c i).set (c j).set)
      (l : ∀ i, Wire.SlotLift p ((c i).dropCut (s i))) :
    ENNReal.ofReal (len (⨅ i, kernelSubobject (J.W.slotEval (l i))).quot) =
      min (ENNReal.ofReal (len (J.W.obj p))) (⨆ t : Finset K,
        ∑ i ∈ t, ENNReal.ofReal ((s i : ℝ) * (c i).mass))
  /-- Two axes: vanishing commutes with restriction, null-seam length,
  and full sharpness rules. -/
  pair : PairRules J.W.square ∧ PairRules J.W.square.swap
  /-- Concrete form of the vanishing condition (`Z`). One may use
  only the cells of any fixed level carrying the seam. -/
  tests (p) (s : Seam) (F : Level) (hs : s.AtLevel F) :
    J.W.square.vanish p s =
      ⨅ x : Tick, ⨅ y : Tick, ⨅ _ : x.cell.F = F ∧ y.cell.F = F ∧ margin s x y,
        quotTest J.W p x y
  pencil (X : Common.Curve (AlgebraicClosure ℚ)) (L : Common.LineBundle X.toSch)
      (x y : L.Section) (deg : 0 < L.degree)
      (gen : ∀ p : X.pts (AlgebraicClosure ℚ), x.app p ≠ 0 ∨ y.app p ≠ 0) :
    Nonempty (GPencilData X L x y)
  /-- Joint lengths in the ordinary-section comparison. -/
  jets : OrdinaryJets J

lemma simultaneousSections (hf : J.Full) : SimultaneousSections J where
  full := hf
  lifts := Wire.slotLift_exists
  drops p c s hc l := by
    rw [← J.W.localKernel_eq _ _ l]
    exact J.standard.len_drop_quot _ _ _ hc
  pair := pairRules_both hf.sharp
  tests p s := vanish_fixed_level J.W p s s.continuous
  pencil := GPencilData.exists
  jets := ordinaryJets J hf

/-- **Simultaneous arithmetic sections.** -/
theorem simultaneous_arithmetic_sections (u : Factorial) :
    ∃ J : Joint u, SimultaneousSections J :=
  (exists_joint u).imp simultaneousSections

structure RiemannRoch {I : Type} [Fintype I] (S : System J.W 1 I) : Prop where
  /-- Finite-diagram models by bounded complexes in the original category,
  up to natural quasi-isomorphisms. See also `FiniteModels.diagram` for
  arbitrary shapes with finitely many objects. -/
  models : FiniteModels S.R
  finite (D) (k) :
    ∃ X : J.C, Nonempty (Ind.yoneda.obj X ≅ (S.R.obj D).homology k) ∧ S.length D k = len X
  vanish (D) {k} (hk : k < 0 ∨ (Fintype.card I : ℤ) < k) :
    IsZero ((S.R.obj D).homology k)
  /-- For two axes (ordered by e), in the rectangle section identification,
  sections after imposing a compact effective seam are the joint kernel. -/
  kernel (e : Bool ≃ I) : (S.square e).Realizes
  /-- For forests the Euler characteristic is the determinant.
  `D.graph` has edges the seams of nonzero energy. `D.rrMatrix` has widths
  on the diagonal, square roots of energies off diagonal. -/
  forest [DecidableEq I] (D : Divisor I) (h : D.graph.IsAcyclic) :
    euler S.R D = D.rrMatrix.det
  /-- Special case of a star (all edges incident to i). -/
  star [DecidableEq I] (D : Divisor I) (i : I) (h : D.seam.StarOn Set.univ i) :
    euler S.R D = (∏ j, D.width j) -
      ∑ j ∈ Finset.univ.erase i, (D.seam i j).energy *
        ∏ k ∈ (Finset.univ.erase i).erase j, D.width k
  /-- For two axes, with any signed seam: the three cohomology formulas.
  `InDegree` means concentrated in the indicated degree, with the
  specified length in that degree. The outer-region formulas apply
  whenever the adjusted widths (in absolute value) reach thresholds
  a,b in the sense of an allowance. Allowances always exist. -/
  large (e : Bool ≃ I) (D : Divisor I)
      {a b} (h : Allowance (D.seam (e false) (e true)) a b)
      (ha : a ≤ D.width (e false)) (hb : b ≤ D.width (e true)) :
    InDegree S.R D 0
      (D.width (e false) * D.width (e true) - (D.seam (e false) (e true)).energy)
  mixed (e : Bool ≃ I) (D : Divisor I)
      (h : D.width (e false) * D.width (e true) ≤ 0) :
    InDegree S.R D 1
      ((D.seam (e false) (e true)).energy - D.width (e false) * D.width (e true))
  small (e : Bool ≃ I) (D : Divisor I)
      {a b} (h : Allowance (D.seam (e false) (e true)) a b)
      (ha : D.width (e false) ≤ -a) (hb : D.width (e true) ≤ -b) :
    InDegree S.R D 2
      (D.width (e false) * D.width (e true) - (D.seam (e false) (e true)).energy)
  allowance (s : Seam) : ∃ a b, Allowance s a b
  zeroAllowance {s : Seam} (h : s.energy = 0) : Allowance s 0 0

lemma riemannRoch (hf : J.Full) {I : Type} [Fintype I] (S : System J.W 1 I) :
    RiemannRoch J S where
  models := S.stat.models
  finite D k :=
    let ⟨X,⟨e⟩⟩ := S.stat.representable D k
    ⟨X, ⟨e⟩, hLength_eq e⟩
  vanish D := S.stat.degree_bounds D
  kernel e := S.realizes e (by simpa using hf.sharp)
  forest D h := (S.stat_one.forest h).trans (one_mul _)
  star D i h := (S.stat_one.star h).trans (one_mul _)
  large e D _ _ h ha hb := by simpa only [one_mul] using S.stat_one.pair_large e h ha hb
  mixed e D h := by simpa only [one_mul] using S.stat_one.pair_mixed e h
  small e D _ _ h ha hb := by simpa only [one_mul] using S.stat_one.pair_small e h ha hb
  allowance := allowance_seam
  zeroAllowance h := Allowance.of_null (Seam.energy_eq_zero.mp h)

/-- **Synthetic Riemann–Roch**, at any factorial-scale ultrafilter. -/
theorem synthetic_riemann_roch (u : Factorial) :
    ∃ J : Joint u, SimultaneousSections J ∧
      ∀ (I : Type) [Fintype I], ∃ S : System J.W 1 I, RiemannRoch J S := by
  obtain ⟨J,h⟩ := simultaneous_arithmetic_sections u
  refine ⟨J,h,fun I _ => ?_⟩
  obtain ⟨S⟩ := exists_system zero_lt_one J.standard.hasLengths (by simpa using h.full.sharp) I
  exact ⟨S,riemannRoch J h.full S⟩

/-- In particular such systems exist. -/
theorem exists_synthetic_riemann_roch :
    ∃ (u : Factorial) (J : Joint u), SimultaneousSections J ∧
      ∀ (I : Type) [Fintype I], ∃ S : System J.W 1 I, RiemannRoch J S :=
  ⟨default, synthetic_riemann_roch _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
