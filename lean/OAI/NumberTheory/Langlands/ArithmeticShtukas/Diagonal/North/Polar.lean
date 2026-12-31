module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Source
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Site
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Stamp
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.FlatRead
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecIso
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw

/-!
# Reference breeze from its generator trace

In a positive window ultraproduct, all trial lengths are forced by the generator lengths
(flat density on the diagonal side). This implies exact trace, exactness on the horizontal
system, and both short and long laws by distance trials.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North

open FundamentalCurve Filter WireSys Ranked
open scoped Ac Topology

section Long

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {Ω : Type} [TopologicalSpace Ω]
    {p : Ω → ℝ → WinRead S} {H : S.Sub} {r}

private theorem calLong (h : WinRead.Calendar p H r) (z : Ω) {X} (x y : S.pred X) :
    Tendsto (fun d => dist ((p z d).sp x) ((p z d).sp y) / d)
      atTop (𝓝 (rdist x y)) := by
  have term (t : PPTerm S.pred X) :
      Tendsto (fun d => rk (t.eval (p z d).sp) / d)
        atTop (𝓝 (rk (t.eval id))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.long isCompact_singleton t id (ε / 2) (half_pos hε)] with d hd
    rw [Real.dist_eq]
    exact (hd z rfl).trans_lt (half_lt_self hε)
  change Tendsto (fun d => rdist _ _ / d) _ _
  simp only [rdist_eq, sub_div]
  exact (term (.sup (.var x) (.var y))).sub (term (.inf (.var x) (.var y)))

end Long

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {J : Type} [Finite J]
  [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [HaveDiagFlat]
  {x y : J} {b : Breeze M (T.prod J)}

private theorem window (hx : x ≠ y) (hb : Source x y b)
    {d} (hd : 0 < d) {R} (u : UL b.U (fun i => (b.site i).sys hd) R) :
    (∃ g : (T.prod J).Spec R,
      (∀ {X} (p : (T.prod J).pred X), g.sp p = u.cls fun i => (b.site i).view d p) ∧
      (∀ {X} (p q : (T.prod J).pred X), d * dist (g.sp p) (g.sp q) =
        dist ((T.diagRead y x 1 d).sp p) ((T.diagRead y x 1 d).sp q))) ∧
    ∀ {V : B.R.N → Type} {I : Type} {X}
      (t : PPTrial V I X) (p : ∀ {Y}, V Y → (T.prod J).pred Y) (a : I → ℝ),
      Tendsto (fun i => (b.site i).val d t p a) b.U.f
        (𝓝 ((T.diagRead y x 1 d).val t p a)) := by
  choose f hf using fun i => hb.spec i hd
  let s (i) : Stamp ((b.site i).sys hd) d := ⟨_, (b.site i).marker_anti hd,
    (b.site i).cyl_marker hd, (b.site i).rk_marker hd⟩
  let l := Stamp.limit u s
  let g := u.liftSpec f
  have htr {V : B.R.N → Type} {I : Type} {X}
      (t : PPTrial V I X) (p : ∀ {Y}, V Y → (T.prod J).pred Y) (a : I → ℝ) :
      Tendsto (fun i => (b.site i).val d t p a) b.U.f (𝓝 ((l.read hd g).val t p a)) := by
    apply (Stamp.tendsto_trial hd u s f t p a).congr
    intro i
    rw [(b.site i).val_eq hd]
    simp only [hf]
    rfl
  have hgen : WinRead.GenSame (T.diagRead y x 1 d) (l.read hd g) (T.const y) (T.axis y).range :=
    fun t => tendsto_nhds_unique (hb.fix hd t _ _ (fun v => v.property)) (htr _ _ _)
  have hok := ((T.diagLaws hx).lines 1).good d
  have hall : (T.diagRead y x 1 d).Same (l.read hd g) := hgen.same hok (l.good hd g)
    ((T.diagFlatDense y).mono (fun _ _ h => h.1 _ ⟨x, 1, d, hx, hok, fun _ _ _ => rfl⟩))
  refine ⟨⟨g, ?_, fun p q => (l.dist_sp hd g p q).symm.trans (hall.dist_sp p q).symm⟩, ?_⟩
  · exact fun p => congrArg u.cls (funext fun i => hf i p)
  intro V I X t p a
  rw [hall t p a]
  exact htr t p a

variable [T.ProductLaws] [RankQuotients.{0}]

public theorem polar {J' : Type} [Finite J'] (hx : x ≠ y) (i : J' ↪ J)
    (hi : ∀ j, j ∈ Set.range i ↔ j ≠ y) (hb : Source x y b) (L : T.Lock) :
    ∃ r, ∃ b' : Breeze M (L.prod J), North x y i r b' := by
  let e := (L.prodSub J).incl
  obtain ⟨r,hr,hl,ht⟩ := L.exists_tie hx 1 i hi
  have hinge : Hinge x y i r :=
    ⟨hx, hi, hr, hl, fun k hk X p => by rw [ht k hk]; simp⟩
  let b' : Breeze M (L.prod J) := ⟨b.I, b.U, fun j =>
    { (b.site j) with
      picked := fun p => (b.site j).picked (e p)
      mass := fun X => ((b.site j).mass X).trans (e.mass_eq X).symm }⟩
  have dif {d} (hd : 0 < d) {X} (p q : (L.prod J).pred X) :
      b'.dif d p q =
        dist ((T.diagRead y x 1 d).sp (e p)) ((T.diagRead y x 1 d).sp (e q)) := by
    obtain ⟨_,⟨u⟩⟩ := b.exists_ul hd
    obtain ⟨g,hg,hdist⟩ := (window hx hb hd u).1
    rw [← hdist, hg, hg, mul_comm]
    exact b.dif_eq u _ _
  have htan := (T.diagLaws hx).tangent 1
  refine ⟨r, b', hinge, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro d hd D u
    obtain ⟨g,hg,hdist⟩ := (window hx hb hd u).1
    let j := e.comp (L.reindex i)
    have hm {X} (p : (L.prod J').pred X) : (T.const y).mem (j p) :=
      (L.reindex_iff i _).mp ⟨p,rfl⟩ y (by simp [hi])
    have isom {X} (p q : (L.prod J').pred X) :
        dist (g.sp (j p)) (g.sp (j q)) = dist p q := by
      apply mul_left_cancel₀ hd.ne'
      rw [hdist, (htan.lights d).dist_sp (htan.good d) (hm p) (hm q), j.dist_app,
        max_eq_left hd.le]
    exact ⟨g.comp e.spec, (g.comp j.spec).isoEmb isom, fun p => hg (e p), fun _ => rfl⟩
  · intro X p
    have h := htan.matches' (e p)
    rw [← hr] at h
    apply Tendsto.congr' _ h
    filter_upwards [self_mem_nhdsWithin] with d hd using (congrArg (· / d) (dif hd p _)).symm
  · intro X p q
    change Tendsto _ _ (𝓝 (dist p q))
    rw [← e.dist_app]
    apply (calLong (T.diagLaws hx).toCalendar 1 (e p) (e q)).congr'
    filter_upwards [eventually_gt_atTop 0] with d hd using (congrArg (· / d) (dif hd p q)).symm
  · intro V I X d hd t p a
    obtain ⟨_,⟨u⟩⟩ := b.exists_ul hd
    exact (window hx hb hd u).2 t (fun v => e (p v)) a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
