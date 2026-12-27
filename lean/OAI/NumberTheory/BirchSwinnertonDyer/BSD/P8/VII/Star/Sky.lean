module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffChart.Cove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

open Topology
open BSDSpec.P8.VII BSD.Common Set Filter
open scoped BSD.Common.Analytic Topology

abbrev V := J.LieOver ℂ
abbrev exp : V →+ J.pts ℂ := J.expOver ℂ

abbrev AJ : Cpt ℂ → J.pts ℂ := J.α.app _

theorem AJ_flip (p : Cpt ℂ) : AJ p.flip = - AJ p := J.isJac.vertical _ p

scoped instance : TopologicalSpace (Cpt ℂ) :=
  .induced (fun p => (p.x, p.y)) inferInstance

theorem embedXY : IsEmbedding (fun p : Cpt ℂ => (p.x, p.y)) :=
  ⟨⟨rfl⟩, fun _ _ h => Cpt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

scoped instance : T2Space (Cpt ℂ) := embedXY.t2Space

theorem cx : Continuous (Cpt.x (R := ℂ)) := embedXY.continuous.fst

theorem cy : Continuous (Cpt.y (R := ℂ)) := embedXY.continuous.snd

theorem continuous_AJ : Continuous AJ := by
  let q : Cpt C(Cpt ℂ, ℂ) := ⟨⟨_, cx⟩, ⟨_, cy⟩, by
    ext p : 1
    simpa [quintic] using p.eqn⟩
  let f := algebraMap ℚ ℂ
  exact (J.space.continuous_plotEval (f := f) (J.α.app _ q)).congr fun p =>
    (J.α.naturality (ContinuousMap.evalAlgHom ℂ ℂ p).toRingHom
      (f := Sch.plotRing f _) (g := f) rfl q).symm

theorem csq (z : ℂ) : z.sqrt ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

private theorem localRoot (z : ℂ) : ∃ r : ℂ → ℂ, ContinuousAt r z ∧ ∀ w, r w ^ 2 = w := by
  rcases le_total 0 z.re with h|h
  · exact ⟨_, Complex.continuousAt_sqrt (.inl h), csq⟩
  · have := Complex.continuousAt_sqrt (z := -z) (.inl (by simpa))
    exact ⟨fun w => Complex.I * (-w).sqrt, continuousAt_const.mul (this.comp continuousAt_id.neg),
      fun w => by rw [mul_pow, Complex.I_sq, csq]; ring⟩

open Polynomial PairPt
local notation "rat" => algebraMap ℚ ℂ

private theorem symLift {A : Type} [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A]
    {g : Cpt ℂ → A} (hg : Continuous g) :
    Continuous (X := (pair ℚ).pt rat) (fun (p : PairPt ℂ) =>
      ((packet p.u p.v).map g).sum) := by
  apply (Sch.continuous_iff_plotEval (X := pair ℚ) (f := rat) _).mpr
  rintro Z _ (b : PairPt C(Z, ℂ))
  let p : Z → PairPt ℂ := (pair ℚ).plotEval rat b
  change Continuous (fun z => ((packet (p z).u (p z).v).map g).sum)
  rw [continuous_iff_continuousAt]
  intro z
  let s w := (p w).s / 2
  let D w := s w ^ 2 - (p w).t
  have hs : ContinuousAt s z := b.s.continuous.continuousAt.div_const _
  obtain ⟨r, rc, r2⟩ := localRoot (D z)
  have hr : ContinuousAt (r ∘ D) z :=
    rc.comp ((hs.pow 2).sub b.t.continuous.continuousAt)
  let x w := s w + r (D w)
  let y w := s w - r (D w)
  have fac w : (p w).u = (X - C (x w)) * (X - C (y w)) := by
    have st : (p w).s = x w + y w := by unfold x y s; ring
    have tt : (p w).t = x w * y w := by
      unfold x y; rw [← sq_sub_sq, r2]; simp [D]
    rw [u, quad, st, tt, map_add, map_mul]
    ring
  let Xp w : Cpt ℂ := ⟨x w, (p w).v.eval (x w), dvd_quintic_eval (p w).divides (by simp [fac])⟩
  let Yp w : Cpt ℂ := ⟨y w, (p w).v.eval (y w), dvd_quintic_eval (p w).divides (by simp [fac])⟩
  have pack w : Xp w ::ₘ {Yp w} = packet (p w).u (p w).v := by
    apply eq_packet
    · simp [Xp, Yp, fac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
    · simp [Xp, Yp]
  have cont (f : Z → ℂ) (hf : ContinuousAt f z) :
      ContinuousAt (fun w => (f w, (p w).v.eval (f w))) z := by
    simp [v, lin]
    exact hf.prodMk ((b.a.continuous.continuousAt.mul hf).add b.b.continuous.continuousAt)
  have cx : ContinuousAt Xp z := embedXY.continuousAt_iff.mpr (cont x (hs.add hr))
  have cy : ContinuousAt Yp z := embedXY.continuousAt_iff.mpr (cont y (hs.sub hr))
  simp [← pack]
  exact (hg.continuousAt.comp cx).add (hg.continuousAt.comp cy)

attribute [local instance] J.chart_open

private theorem hit {l : ℂ → J.pts ℂ} (hl : ∀ z, J.AnalyticPtAt l z)
    (h : l 0 ∈ range (J.chart.app rat)) :
    IsConnected (l ⁻¹' range (J.chart.app rat)) := by
  obtain ⟨c, hc⟩ := J.space.exists_affChart_contains (l 0)
  obtain ⟨s, hs, he⟩ := c.exists_away_le hc ((J.chart.range_app_local _).mp h)
  have k := ((c.away s).meromorphicOn isOpen_univ isPreconnected_univ (p := l)
    (fun z _ => hl z) (mem_univ _) ((c.contains_away_iff s hc).mpr hs)).1
  have d : l ⁻¹' range (J.chart.app rat) ∈ codiscrete ℂ :=
    mem_of_superset k fun x hx => (J.chart.range_app_local _).mpr
      (he (((c.away s).contains_iff _).mp hx))
  have ct := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (mem_codiscrete'.mp d).2
  simpa using ct.isConnected_compl_of_one_lt_rank (by simp)

abbrev Plane (L : Submodule ℤ V) := V ⧸ L.toAddSubgroup

abbrev project (L : Submodule ℤ V) : V →+ Plane L := QuotientAddGroup.mk' _

def descend {L : Submodule ℤ V} (h : L ≤ J.betti) : Plane L →+ J.pts ℂ :=
  QuotientAddGroup.lift _ exp (fun _ hx => h hx)

theorem discrete {L : Submodule ℤ V} (h : L ≤ J.betti) :
    DiscreteTopology (descend h).ker := by
  obtain ⟨U, o, e⟩ := isOpen_induced_iff.mp (isOpen_discrete ({0} : Set J.betti))
  rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
  refine ⟨project L '' U, QuotientAddGroup.isOpenMap_coe U o, ?_⟩
  apply Subset.antisymm
  · rintro ⟨_, k⟩ ⟨v, hv, rfl⟩
    have hv' : (⟨v, k⟩ : J.betti) ∈ ({0} : Set J.betti) := e ▸ hv
    have : v = 0 := congrArg Subtype.val (mem_singleton_iff.mp hv')
    exact mem_singleton_iff.mpr (Subtype.ext (by simp [this]))
  · refine singleton_subset_iff.mpr ⟨0, ?_, map_zero _⟩
    exact (show (0 : J.betti) ∈ Subtype.val ⁻¹' U from e.symm ▸ mem_singleton _)

private theorem pairExists : Nonempty (PairPt ℂ) := by
  exact ⟨⟨0, 0, 2⁻¹, 1, X^3 + X + C (3/4), by
    apply Polynomial.funext; intro x; simp [quintic, quad, lin]; ring⟩⟩

/-- If AJ lifts to Lie/L, even just on the affine curve, then L is the whole lattice:
lift pair sums, then an analytic loop through the Mumford chart. -/
theorem full {L : Submodule ℤ V} (h : L ≤ J.betti)
    (g : Cpt ℂ → Plane L) (gc : Continuous g)
    (eq : ∀ p, descend h (g p) = AJ p) : L = J.betti := by
  apply h.antisymm
  intro v hv
  obtain ⟨p₀⟩ := pairExists
  let a : J.pts ℂ := J.chart.app rat p₀
  let l (z : ℂ) := a + exp (z • v)
  have hl (z : ℂ) : J.AnalyticPtAt l z :=
    GS.analyticPtAt_const.add ((J.analyticPtAt_expOver _).comp
      (analyticAt_id.smul analyticAt_const))
  let S := l ⁻¹' range (J.chart.app rat)
  have l0 : l 0 = a := by simp [l]
  have l1 : l 1 = a := by simp [l, show exp v = 0 from hv]
  let z0 : S := ⟨0, p₀, l0.symm⟩
  let z1 : S := ⟨1, p₀, l1.symm⟩
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp (hit hl z0.property)

  choose p e using show ∀ z : S, l z ∈ range (J.chart.app rat) from fun z => z.2
  have emb := (J.chart.isOpenEmbedding_app rat).isEmbedding
  have pc : Continuous p := emb.continuous_iff.mpr
    (((continuous_iff_continuousAt.mpr fun z => (hl z).continuousAt).comp
      continuous_subtype_val).congr fun z => (e z).symm)
  have pp : p z0 = p z1 := emb.injective (by rw [e, e, l0, l1])

  let f (q : PairPt ℂ) := ((packet q.u q.v).map g).sum
  have ef (q : PairPt ℂ) : descend h (f q) = J.chart.app rat q := by
    rw [J.chart_app, mum_packet q.divides, show J.α.app rat = AJ from rfl]
    unfold f
    rw [map_multiset_sum, Multiset.map_map]
    rw [show (descend h) ∘ g = AJ from funext eq]
  let k (z : S) : (descend h).ker :=
    ⟨f (p z) - f p₀ - project L (z.val • v), by
      rw [AddMonoidHom.mem_ker, map_sub, map_sub, ef, ef, e]
      exact sub_eq_zero.mpr (add_sub_cancel_left a _)⟩
  have kc : Continuous k := continuous_induced_rng.mpr
    ((((symLift gc).comp pc).sub continuous_const).sub
      (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.smul continuous_const)))
  have := discrete h
  have w := congrArg Subtype.val
    (((IsLocallyConstant.iff_continuous _).mpr kc).apply_eq_of_preconnectedSpace z1 z0)
  simpa [k, ← pp, show z1.val = 1 from rfl, show z0.val = 0 from rfl] using w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
