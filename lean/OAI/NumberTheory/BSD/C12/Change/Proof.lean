module

public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.Poly.LinkAPI
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C12.Align
public import OAI.NumberTheory.BSD.C12.Change.Mono.MonoAPI
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C12.Test.Cocoon
public import OAI.NumberTheory.BSD.C12.Test.DegreeSubst
public import OAI.NumberTheory.BSD.C12.Test.Ops
public import OAI.NumberTheory.BSD.C15.Correction.Positive
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.LexCut.ShortHom
import OAI.NumberTheory.BSD.C06.Poly.DegreeMore
import OAI.NumberTheory.BSD.C12.BLex.WidthShort
import OAI.NumberTheory.BSD.C12.Change.Lift
import OAI.NumberTheory.BSD.C12.Change.Mono.Ladder
import OAI.NumberTheory.BSD.C12.Change.Pair
import OAI.NumberTheory.BSD.C12.Test.FullOps

set_option autoImplicit false
open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C12.Change
open AG EP

variable [stage.GradeAPI]

section
variable {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]
local notation "B" => (fun s => BLex (widthChart E s) A)

variable {k : A.KLin Kalg} {P : Probes E A.N}

private theorem rules [stage.SetupAPI] [LexCogenAPI] [LexMod.XPStageAPI]
    [Probes.DegreeSubstAPI] [Probes.DegreeAPI]
    (hp : P.DegreeRules k) (o : Ops E k) : Rules P k where
  hp := hp
  o := o
  slice_box {s s' d W hw T J G} sl hT hJ p hG := by
    obtain ⟨f,g,h⟩ := sl
    let x := o.isBox p hT hG
    obtain ⟨y⟩ := o.shift_left x p hw
    let z := o.isBox p hJ hG
    have h : BLex.Short f g := h
    exact ⟨_, _, h.box_left p hT.hasGood x y z⟩
  shrink hF a _ _ hi hj := hp.good.dH_shrink hF.linear a .zero (hF.exact.good .zero) .zero hi hj

variable {d : Triple}

/-- The box with a probe meets the monicity criterion's prereqs,
in particular the ray numerics by Euler extension and linking. -/
private theorem live
    [EulerAPI] [BLex.ScoreAPI] [Probes.API] [LinkAPI] [MonoAPI] [A.Conv]
    (hp : P.DegreeRules k) (o : Ops E k)
    {F : B {d.x}} {T : B d.scope} (box : BLex.IsBox₂ F (P.oneB d.t) T)
    (hF : F.IsLine k) (semi : ∀ W, GoodWidthIn {d.x} W → ∃ s, (F.eval W).Semistable s) :
    d.Live T (F.score d.x.sq) := by
  let x := o.isBox d.parts hF.regular (hp.regular_one d.t)
  obtain ⟨e⟩ := o.cmp d.parts box x
  have ix := Finset.mem_singleton_self d.x
  have hx := RealRowIn.axis ix d.color d.div_x
  have hw (c : ℝ) := (FMat.In.sq ix).smul c
  have ray (c u : ℚ) :
      d.ray c u = (5 * (c : ℝ)) • d.x.sq + d.t.diag (-(c : ℝ)) c +
        (u : ℝ) • FMat.outer (d.x.row - d.t.a.row) := by
    rw [d.ray_eq]
    unfold Triple.diag Triple.delta
    simp only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]
  refine ⟨MonoAPI.diag box hF semi (fun a b h =>
    ⟨(hp.good.good_diag _ h).push A.nC, BLex.ofNeutral_neutral ..⟩), ?_, ?_⟩
  · intro c u _ g
    rw [← T.rankEuler_eval g, e.rankEuler_eq, ray,
      rank_ray hp hF d.parts.disj hx (hw _) c u, hF.rankEuler, mul_one]
  · intro c u _ g
    have hs : AllDiv {d.x} := by simpa [AllDiv] using d.div_x
    rw [← T.degreeEuler_eval g, e.degreeEuler_eq, ray,
      degree_ray hp hs hF d.parts.disj hx (hw _) c u, hF.degreeEuler,
      map_smul, smul_eq_mul, mul_comm (u : ℝ)]

end

open Deck Screen
open scoped Quaternion

variable [EulerAPI] [BLex.ScoreAPI] [Probes.API] [LinkAPI] [TestAPI]
variable [EncodeAPI] [stage.SetupAPI] [LexCogenAPI] [stage.PDDAPI] [LexSiteAPI] [LexPSD]
variable [MonoAPI] [Probes.DegreeAPI] [Probes.DegreeSubstAPI] [OpsAPI] [DiagramAPI] [CocoonAPI]
variable [LexMod.XPStageAPI]

section
variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
    {t : Facet} {E : Geo} {P : Probes E s.B.N}

private theorem result
    (hp : P.Good s.k.N) (flag : s.Flagged P)
    (d : Triple) (L : s.Full (widthChart E {d.x}) t)
    (line : ∀ z, (L.eval z).IsLine s.k)
    (semi : ∀ z W, GoodWidthIn {d.x} W → ∃ r, ((L.eval z).eval W).Semistable r) :
    ∃ Y : s.Full (widthChart E {d.t.b}) t,
      (∀ z, (Y.eval z).IsLine s.k) ∧
      (∀ z, (Y.eval z).score d.t.b.sq = (L.eval z).score d.x.sq) ∧
      ∀ z y, y ∉ d.scope → y.div = true → ∀ H : BLex (widthChart E {y}) s.B,
        H.IsLine s.k → P.pair (Y.eval z) H = (d.t.q : ℍ) * P.pair (L.eval z) H := by
  have o := OpsAPI.ops E s.k
  have R := rules hp.degree o
  have probe := hp.degree.regular_one d.t
  obtain ⟨k⟩ := flag t d.t
  obtain ⟨c,box⟩ := L.flag_box k d.parts (fun z => (line z).regular) probe
  let box z := (box z).some
  have h z := live (d := d) hp.degree o (box z) (line z) (semi z)
  have reg z := o.regular (box z) d.parts (line z).regular probe
  have hw := d.delta_valid
  have reg' z := o.regular_shift (reg z) hw
  obtain ⟨f,hf,g,hg,n⟩ := MonoAPI.pencil E d
  -- Build cokernel at 1. Monicity, then exactness, then decorate.
  have strict := MonoAPI.strict (h 1) hf hg n
  obtain ⟨J,p,hs⟩ := ((c.eval 1).shiftMap hw hf).exists_short (reg 1).hasGood strict
  have he := (MonoAPI.finish (h 1) hf hg n (J := J) hs).1
  obtain ⟨L',q⟩ := lift_shift c.turn c.coat c.form hw hf p hs he d.ladder (d.cogen E)
    (fun i => ((h 1).diag.ladder_good i).isAcyclic)
    (fun i => ((h 1).diag.ladder_add_good i).isAcyclic)
  -- Return to the new axis.
  have a : ({d.t.b} : Scope) ⊆ d.scope :=
    Finset.singleton_subset_iff.mpr d.b_mem
  refine ⟨L'.shrink a, ?_⟩
  simp only [Full.shrink_eval, ← forall_and]
  intro z
  obtain ⟨p,hs⟩ := q z
  obtain ⟨ex,ne,rk⟩ := MonoAPI.finish (h z) hf hg n (J := L'.eval z) hs
  exact R.result d.color d.div_x (line z) d.parts (box z)
    (hw := hw) ⟨(c.eval z).shiftMap hw hf, p, hs⟩
    ⟨hs.isLinear (reg' z).linear, ex, rk, ne⟩ a

end

public theorem changeAPI : ChangeAPI where
  link {G D I s f E P} hp flag {x} cx dx L line semi q b cb db := by
    obtain ⟨a,h,ca,da⟩ := exists_fresh_axis .M true {x}
    have ne : a ≠ b := by rintro rfl; cases ca.symm.trans cb
    let t : Test := ⟨a,b,q,da,db,ne⟩
    have fresh : x ∉ t.scope := by
      intro g
      rcases Finset.mem_insert.mp g with e | g
      · exact h (Finset.mem_singleton.mpr e.symm)
      · have e : x = b := Finset.mem_singleton.mp g
        subst b
        cases cx.symm.trans cb
    let d : Triple := ⟨x, t, dx, cx.trans ca.symm, fresh⟩
    obtain ⟨Y,h⟩ := result hp flag d L line semi
    exact ⟨Y,d.scope,h⟩

end OAI.NumberTheory.BSD.C12.Change
