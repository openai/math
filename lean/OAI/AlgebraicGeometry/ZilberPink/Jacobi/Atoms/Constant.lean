module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.Local
public import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeWeights

/-!
# Pure atoms as a constant boundary
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator

variable [DomainLaws] [PureDomainLaws]

abbrev steady (J : PointedDomain) (hp : J.Prime) : Score J J J where
  I := QGrp.id _
  p := QGrp.id _
  inj := Function.injective_id
  centerless := hp.centerless
  w := 1
  w_reg := regular_const
  w_gal σ _ := Subtype.ext (twist_one σ).symm
  realize := ⟨J.pt,fun t => ((hp.lights.seed _).weight t).symm⟩
  m := 1
  m_reg := regular_const
  m_gal _ _ := (twist_one _).symm
  n := 1
  n_reg := regular_const
  n_gal σ _ := Subtype.ext (twist_one σ).symm
  n_zero := rfl
  n_add _ _ := (one_mul _).symm
  conj_n _ _ := by simp
  m_h h := (h rfl).elim
  n_inj h := (h rfl).elim
  normalizer b _ _ := ⟨b,rfl⟩
  normal H _ _ _ := H.one_mem
  opp := 1
  opp_reg := regular_const
  opp_zero := rfl
  opp_add _ _ := (one_mul _).symm
  conj_opp _ _ := by simp
  cell _ _ _ _ := by simp
  D := J.P
  j := QGrp.id _
  red := hp.red
  finite := (finite_singleton 1).subset (fun _ h => h)
  split g _ _ := ⟨g,rfl,fun _ => g,regular_const,(one_mul _).symm, fun _ => by simp⟩

open scoped Flank
variable {s : System} (b : Flank s)

lemma little_center (a : b.P) (h : ∀ g ∈ b.Γ, Commute a g) : a = 1 := by
  have z : ZClosed {g : b.P | g * a = a * g} := Regular.zClosed_eq (by fun_prop) (by fun_prop)
  have le := zClosure_minimal (fun _ m => (h _ m).symm.eq) z
  rw [b.hp.lights.mono] at le
  have e := Subgroup.mem_center_iff.mpr (fun g => le (mem_univ g))
  rw [b.hp.centerless] at e
  exact e

abbrev still (h : b.K = blue b.toPointedDomain) : JacobiPresentation s b.toPointedDomain b b where
  toScore := steady _ b.hp
  K := b.K
  crisp := b.dress.crisp
  r := .id _
  p_mem := id
  small := h
  central := little_center b
  r_move _ _ := rfl
  arc := Prod.fst
  tube := univ
  through _ := univ_mem
  arc_open := isOpen_univ
  arc_cont := continuous_fst.continuousOn
  flag _ := Hodge.align_one_iff.mpr rfl
  insert := b.Γ.one_mem
  turn _ := (PointedDomain.act_one _).symm
  I_mem := id
  move _ := rfl
  arc_move _ _ _ _ := rfl

lemma still_passage (h : b.K = blue b.toPointedDomain) :
    ∃ k, Nonempty (Passage (still b h) k) := by
  obtain ⟨A⟩ := b.atlas
  let x := b.π b.pt
  let P := A.page (A.C.u x)
  have hx : A.C.u x ∈ P.U := A.through _
  have no (i : P.I) : i ∉ P.b :=
    fun hi => (self_of_znhds (P.chart hx).mem).mp (mem_range_self _) i hi (A.zeros _ i hi)
  let k : GeometricPeriods b := ⟨A.C,A.rational,P,fun _ => 0,fun i => by simp [no]⟩
  have u := A.rational.u.qmorphAt x
  refine ⟨k,passage _ _ OpenImm.id b.cm QMorph.id (fun _ _ e => e) x u ((P.qz hx).comp u) ?_⟩
  filter_upwards [u.tendsto.eventually (P.zo.mem_qnhds P.defined hx)] with y hy z e
  refine k.awaits _ z _ hy ?_ _ (fun _ _ => rfl)
    (fun i hi => (no i hi).elim) (fun i hi => (no i hi).elim)
  subst y
  exact (A.rational.u.morph.continuous.tendsto _).comp
    ((b.venue.cover.continuous.tendsto z).comp tendsto_fst)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
