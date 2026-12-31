module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Glint.StageGerm
public import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcSpot

/-!
# Recovering lengths

Consider a trial with rows in a horizontal system, and columns
from the stage. By the window formula and covariance, the length
at each address can be recovered using **only** sector trials for
that stage (here: sectors invariant by N).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Glint

open _root_.MeasureTheory ArithmeticIntersections TimeGroup
open scoped Ac

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Continuous density v and its integrals A. -/
structure Report (N : Subgroup (TimeGroup G)) (v : TimeGroup G → ℝ)
    (A : Profile.Cell G → ℝ) : Prop where
  invariant (z) (g) (hg : g ∈ N) : v (z * g) = v z
  continuous : Continuous v
  score (U : Profile.Cell G) : IntegrableOn v U (kappa G) ∧ A U = ∫ z in U, v z ∂(kappa G)

variable [T2Space G] [SecondCountableTopology G]
variable {N : Subgroup (TimeGroup G)} {v v' : TimeGroup G → ℝ} {A A' : Profile.Cell G → ℝ}

theorem Report.unique (h : Report N v A) (h' : Report N v' A') (hn : ∀ g ∈ N, g.1 = 1)
    (he : ∀ U : Profile.Cell G, (∀ g ∈ N, U.right g = U) → A U = A' U)
    (z : TimeGroup G) : v z = v' z := by
  -- test on a positive-size region of strict inequality
  wlog hlt : v z < v' z
  · rcases (not_lt.mp hlt).eq_or_lt with eq | lt
    · exact eq.symm
    exact (this h' h hn (fun U hU => (he U hU).symm) z lt).symm
  obtain ⟨s, hs, hz⟩ := exists_compact_mem_nhds z.1
  let D := {x | v x < v' x} ∩ (Prod.fst ⁻¹' interior s)
  have op : IsOpen D :=
    (isOpen_lt h.continuous h'.continuous).inter (isOpen_interior.preimage continuous_fst)
  have pos : 0 < kappa G D := op.measure_pos _ ⟨z, hlt, mem_interior_iff_mem_nhds.mpr hz⟩
  have kc := hs.prod (isCompact_univ (X := G))
  have cl : IsCompact (closure D) := kc.of_isClosed_subset isClosed_closure <|
    closure_minimal (fun _ hx => ⟨interior_subset hx.2, trivial⟩) kc.isClosed
  let U : Profile.Cell G := ⟨D, op.measurableSet, cl⟩
  have inv (g) (hg : g ∈ N) : U.right g = U := by
    ext x
    rw [Profile.Cell.mem_right]
    have e (y) : y ∈ U ↔ v y < v' y ∧ y.1 ∈ interior s := Iff.rfl
    rw [e, h.invariant x _ (N.inv_mem hg), h'.invariant x _ (N.inv_mem hg), Prod.fst_mul,
      hn _ (N.inv_mem hg), mul_one]
    rfl
  obtain ⟨i, e⟩ := h.score U
  obtain ⟨i', e'⟩ := h'.score U
  have lt x (hx : x ∈ U) : 0 < v' x - v x := sub_pos.mpr hx.1
  have p : 0 < ∫ x in U, v' x - v x ∂(kappa G) :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem U.measurableSet_coe).mono fun x hx => (lt x hx).le)
      (i'.sub i)).mpr <|
      lt_of_lt_of_le pos (measure_mono fun x hx => ⟨(lt x hx).ne', hx⟩)
  rw [integral_sub i' i, ← e, ← e', he U inv, sub_self] at p
  exact False.elim ((lt_irrefl _) p)

end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {J : Type} [Finite J]
  (A : T.Atlas) [A.Valid] {N : Subgroup T.Z}
  {S : WireSys B.R.N} (j : S.Emb (T.prod J))
  {I : Type} {X : B.R.N}

/-- Tape width for the fit below. -/
def fit {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Profile.Cell G) (s : ℝ) : NNReal :=
  ⟨(U.layer s).mass, Profile.mass_nonneg _⟩

/-- Normalized sector rank at exact width: ordinary PP on a wire,
using tape inputs. -/
def sectorScore (y i : J) (s : ℝ) (t : PPTrial (RowsCols T N S) I X)
    (a : I → ℝ) (U : Profile.Cell T.K) : ℝ :=
  let w := fit U s
  let p : (T.prod J).pred (X ⊗ₒ A.tapeWire w) :=
    t.read (S := (T.prod J).toRawPP.pull (tRight (A.tapeWire w)))
      (fun k => (A.arc y i).wCut w (U.layer s) (inputs y j k))
      (fun k => (A.arc y i).den w (U.layer (a k)) _)
  rk p / A.tape.mult

variable [HaveDiagLength] [ProductLawsAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable {y i : J}

theorem sector_report [nN : N.Normal] (hn : ∀ g ∈ N, g.1 = 1)
    (hi : i ≠ y) (hj : ∀ {Y} (x : S.pred Y), (T.const y).mem (j x))
    {s : ℝ} (hs : 0 ≤ s)
    (t : PPTrial (RowsCols T N S) I X) (a : I → ℝ) (ha : ∀ k, a k ∈ Set.Icc 0 s) :
    Report N (fun z => (T.diagRead y i z s).val t (inputs y j) a)
      (sectorScore A j y i s t a) where
  -- Right N-invariance from covariance under y (columns N-fixed).
  invariant z g hg := by
    let d := z * g⁻¹ * z⁻¹
    have hd : d ∈ N := nN.conj_mem _ (N.inv_mem hg) z
    have sc : scale d = 1 := by simp [scale, hn d hd]
    have de : d⁻¹ * z = z * g := by simp [d, mul_assoc]
    have fx {Y} (k : RowsCols T N S Y) :
        T.act (T.here y d) (inputs y j k) = inputs y j k := by
      rw [← T.actAt_eq]
      rcases k with x | b
      · exact T.mem_const.mp (hj x) d
      · change T.actAt y d (T.axis y b.val) = T.axis y b.val
        rw [T.actAt_axis, b.property d hd]
    simpa only [T.here_self, T.here_ne hi, mul_one, de, sc, one_mul, fx] using
      (T.diagLaws hi).val_act (T.here y d) z s t (inputs y j) a
  continuous := ((T.diagLaws hi).continuous_val t).comp
    (continuous_id'.prodMk (continuous_const
      (y := (s, (fun _ => inputs (N := N) y j), a))))
  -- Score reads the integral by the window formula at exact fit.
  score U := by
    let w := fit U s
    have hw : ∫ z, U.layer s z ∂(kappa T.K) = w := rfl
    have eq (r) (hr : 0 ≤ r) : Arc.spot U r = (U.layer r).toFun := by
      rw [U.coe_layer, max_eq_left hr]
      rfl
    have sch := (A.diagArcLaws hi).shows (w := w) (f := U.layer s) le_rfl
    have spt : (A.arc y i).Shows (kappa T.K) w (Arc.spot U s) (T.diagRead y i) := by
      rwa [eq s hs]
    obtain ⟨inte, h⟩ := spt.count_eq (.of_forall fun z => ((T.diagLaws hi).lines z).good 0)
      t (inputs y j) a ha U.measurableSet_coe
    refine ⟨inte, ?_⟩
    have eqa := funext fun k => eq (a k) (ha k).1
    rw [← h, Arc.count, eq s hs, eqa, sch.toReady.trial_full hw, sch.den_bot hw,
      (T.prod J).rk_bot, sub_zero, (A.diagArcLaws hi).mult]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Glint
