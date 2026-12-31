module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Shadow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.ListenUL
import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Fog
import OAI.NumberTheory.Langlands.Low.Slip
import OAI.NumberTheory.Langlands.WireSys.UL.Carry
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecIso

/-! # Faithful shadow

Though film cuts can depend even on disk position, horizontal predicates
in their generic limit have representatives depending only on the lag.
Indeed they agree there on unary axes by Solo. Thus survive late windows
faithfully.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Good

open WireSys
open FundamentalCurve Filter Topology
open scoped Ac

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
    {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
    {L : T.Lock} {J I : Type} [Finite J]
    {A : T.Atlas} {x : Option J} {y : J} {U : UFrame I}
    {s : Sampling L M J U} (h : s.Good A x y)

private abbrev grain (s : Sampling L M J U) := (s.song.V.seq (genT s.song.C)).wireSys

private abbrev fade {d} (hd : 0 < d) (i) :
    (grain s).Spec ((s.breeze.site i).sys hd) :=
  Low.slip s.song.V (mul_pos (s.pos i) hd)

include h

private theorem fades {d} (hd : 0 < d) {F D : WireSys B.R.N}
    (u : UL U (fun _ => (grain s)) F) (v : UL U (fun i => (s.breeze.site i).sys hd) D)
    {X} (p q : s.Λ → (grain s).pred X) :
    dist (v.cls (fun i => (fade (s := s) hd i).sp (p (s.index i))))
         (v.cls (fun i => (fade (s := s) hd i).sp (q (s.index i)))) =
    dist (u.cls (p ∘ s.index)) (u.cls (q ∘ s.index)) := by
  rw [← sub_eq_zero]
  refine tendsto_nhds_unique ((v.tendsto_dist ..).sub (u.tendsto_dist ..)) ?_
  rw [Metric.tendsto_nhds]
  intro ε he
  simp only [Real.dist_eq, sub_zero]
  let P l r (_ : Cyc.Pt s.song.d.p) :=
    ∀ t : 0 < r * d,
      |dist ((Low.slip s.song.V t).sp (p l)) ((Low.slip s.song.V t).sp (q l))
        - dist (p l) (q l)| < ε
  suffices H : ∀ᶠ i in U.f, P (s.index i) (s.Q i) (s.z i) by
    exact H.mono fun i hi => hi (mul_pos (s.pos i) hd)
  refine h.fog P (Eventually.of_forall fun l => ?_)
  filter_upwards [(tendsto_id.atTop_mul_const hd).eventually
    (Low.slip_limit s.song.V (p l) (q l) ε he)] with r hr
  exact fun _ _ => Eventually.of_forall fun _ => hr

public theorem shadows [RankQuotients.{0}] [L.CanFold] [T.SecantLaws]
    {J' : Type} [Finite J'] (i : J' ↪ Option J) (hi : ∀ j, i j ≠ some y) :
    s.breeze.Shadows (L.reindex i) := by
  intro d hd D v
  obtain ⟨F,⟨u⟩⟩ := (bdd_const U (grain s)).exists_ul
  obtain ⟨c,ε⟩ := u.carry v (fade hd)
  obtain ⟨e,he,_,rep⟩ :=
    s.song.r.disk_UL s.a h.escape h.residual_limit u
  let a := e.comp (L.reindex i)
  choose t ht using fun l => s.song.r.exists_lags s.a (s.k l)
  let static l := (t l).comp (L.reindex i).spec
  have eq : u.liftSpec (static ∘ s.index) = a.spec := by
    apply L.spec_ext
    intro j X p
    unfold a
    rw [UL.liftSpec_sp, Emb.comp_app, L.reindex_axis, he _ (hi j)]
    simp only [static, Function.comp_apply, Spec.comp_sp, Emb.spec_sp, L.reindex_axis]
    exact congrArg _ (funext fun k => ht _ _ p)
  have exactness {X} (p q : (L.prod J').pred X) :
      dist ((c.comp a.spec).sp p) ((c.comp a.spec).sp q) = dist p q := by
    rw [← a.dist_app p q]
    rw [Spec.comp_sp, Spec.comp_sp]
    change _ = dist (a.spec.sp p) (a.spec.sp q)
    rw [← eq, UL.liftSpec_sp, UL.liftSpec_sp, ε, ε]
    exact fades h hd u v (fun l => (static l).sp p) (fun l => (static l).sp q)
  refine ⟨c.comp e.spec, (c.comp a.spec).isoEmb exactness, ?_, fun _ => rfl⟩
  intro X p
  rw [Spec.comp_sp, Emb.spec_sp, rep s.solo h.placements, ε]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Good
