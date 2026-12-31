module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Relative
public import OAI.NumberTheory.Langlands.ChangeCoeff
public import OAI.NumberTheory.Langlands.WireSquare.ModelTI
import OAI.NumberTheory.Langlands.WireSys.AttainedBasic

/-! The relative comparison with one active axis placed at the origin. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open WireSys ArithmeticIntersections FundamentalCurve Filter Law

variable {D : Base} [D.R.NeutralTensor] {T : Tower D}
  [T.product.Valid] {J : Type} [Finite J]

theorem axes_induction
    (k : (T.prod J).Model) {S : WireSys D.R.N} (s : k.wire.wireSys.Emb S)
    {p : S.Sub} (hp : p.AttainClosed)
    (h : ∀ (j : J) {X} (q : T.unary.pred X), p.mem (s (k.cut (T.axis j q)))) :
    s.range ≤ p := by
  have l : ⊤ ≤ (s.comp k.cut).comap p := by
    rw [← T.product.generated J]
    apply Sub.attain_le _ ((s.comp k.cut).attainClosed_comap hp)
    exact iSup_le (fun j => Emb.range_le_iff.mpr (h j))
  refine Emb.range_le_iff.mpr ?_
  intro X q
  obtain ⟨w,rfl⟩ := k.surjective q
  exact @l X w trivial

section
variable {H : Type} [Finite H]
  {i : (T.prod H).Model} {m : T.unary.Model} {k : (T.prod J).Model}
  {t : Stage i.wire m.wire k.wire}

theorem axes_full {o : J} (f : H ↪ J) (cover : ∀ j, j = o ∨ j ∈ Set.range f)
    (a : t.act.cut.comp i.cut = k.cut.comp (T.reindex f))
    (b : t.low.cut.comp m.cut = k.cut.comp (T.axis o)) :
    t.Full := by
  let r := t.act.cut.range ⊔ t.low.cut.range
  have h : (Emb.id k.wire.wireSys).range ≤ r.attain := by
    refine axes_induction k _ r.attainClosed_attain ?_
    intro j X q
    rw [Emb.id_app]
    apply r.le_attain
    rcases cover j with rfl|⟨u,rfl⟩
    · rw [← Emb.comp_app, ← b]
      exact (show t.low.cut.range ≤ r from le_sup_right)
        (t.low.cut.app_mem_range (m.cut q))
    · rw [← T.reindex_axis, ← Emb.comp_app, ← a]
      exact (show t.act.cut.range ≤ r from le_sup_left)
        (t.act.cut.app_mem_range (i.cut (T.axis u q)))
  exact top_unique (fun _ p _ => h ((Emb.id _).app_mem_range p))

variable [Serre.Available.{0}] {L : Type} {U : UFrame L}
  {s : WireSquare k.wire (m.diagonal U)} {z : L → J → T.Z}

omit [T.product.Valid] in
theorem Places.reindex (hp : Places k m z s) {f : H ↪ J}
    (a : t.act.cut.comp i.cut = k.cut.comp (T.reindex f)) :
    Places i m (fun j => z j ∘ f) (t.act.seq s) := by
  intro u X p
  rw [WireSquare.seq_cut,Emb.comp_app,← Emb.comp_app t.act.cut, a,
    Emb.comp_app, T.reindex_axis]
  exact hp ..

omit [T.product.Valid] in
theorem Places.axis (hp : Places k m z s) {o : J}
    (b : t.low.cut.comp m.cut = k.cut.comp (T.axis o)) (hz : ∀ j, z j o = 1) :
    s.cut.comp t.low.cut = (m.diagonalSquare U).cut := by
  apply Emb.ext
  intro X q
  obtain ⟨p,rfl⟩ := m.surjective q
  rw [Emb.comp_app,← Emb.comp_app t.low.cut, b,Emb.comp_app,
    hp, m.diagonalSquare_cut]
  simp [hz]

end

variable [Serre.Available.{0}] {L : Type} {U : UFrame L}
  {m : T.unary.Model} (r : Room m U)

theorem Room.factor [HasWireExtensions.{0}] [PortCriterion]
    {k : (T.prod J).Model} {z : L → J → T.Z}
    {s : WireSquare k.wire (m.diagonal U)} (hp : Places k m z s)
    (hz : ∀ j, Tendsto (fun i => (z i j).1.toAdd) U.f atBot)
    (hs : s.emb.External) :
    ∃ x : WireSquare k.wire r.a, x.emb.External ∧
      (r.stage.act.seq r.v).cut.comp x.cut = (s.seq r.u).cut := by
  have h : (s.seq r.u).cut.range ≤ r.net := by
    refine axes_induction k _ r.net_closed ?_
    intro j X q
    rw [WireSquare.seq_cut, Emb.comp_app,hp]
    exact r.catches _ (hz j) q
  obtain ⟨x,hx⟩ := WireSquare.exists_cut k.dense
    ((s.seq r.u).cut.liftThrough _ (h.trans r.net_le))
  have e : (r.stage.act.seq r.v).cut.comp x.cut = (s.seq r.u).cut := by
    rw [hx,Emb.comp_liftThrough]
  rw [← WireSquare.seq_cut] at e
  obtain ⟨d,_⟩ := WireSquare.exists_ti k.dense e
  rw [WireSquare.seq_cut] at e
  exact ⟨x, ((hs.seq r.externalU).iso d.symm.toAI).of_seq (r.stage.act.seq r.v).scales, e⟩

variable [HasWireExtensions.{0}] [CaptureAPI] [RankGenerationAPI] [PortCriterion]
    [PortExtension] [Calc] [Seats T]

include r in
theorem Room.step
    {k : (T.prod J).Model} {H : Type} [Finite H] (i : (T.prod H).Model)
    {o : J} (f : H ↪ J) (cover : ∀ j, j = o ∨ j ∈ Set.range f)
    {z : L → J → T.Z}
    (ho : ∀ j, z j o = 1) (hz : ∀ j, Tendsto (fun i => (z i (f j)).1.toAdd) U.f atBot)
    (ih : ∀ s : WireSquare i.wire (m.diagonal U), Places i m (fun j => z j ∘ f) s →
      s.emb.External)
    {s : WireSquare k.wire (m.diagonal U)} (hp : Places k m z s) :
    s.emb.External := by
  obtain ⟨t₁,a⟩ := i.liftModel k (T.reindex f)
  obtain ⟨t₂,b⟩ := m.liftModel k (T.axis o)
  let t : Stage i.wire m.wire k.wire := ⟨t₁,t₂⟩
  have him := hp.reindex (t := t) a
  obtain ⟨x,hx,ex⟩ := r.factor him hz (ih _ him)
  have aligned : Aligned (r.stage.change x) t r.v (s.seq r.u) := by
    constructor
    · simpa only [Stage.change, WireSquare.seq_cut, Emb.comp_assoc] using ex
    · simpa only [Stage.change, WireSquare.seq_cut, Emb.comp_assoc,
        hp.axis (t := t) b ho] using r.coherent
  have narrow := r.power (Seats.slot i) (Seats.slot k) x hx t aligned
  exact (narrow.external (Seats.slot i) (Seats.slot k) (Seats.inter (T := T))
    (axes_full f cover a b) aligned r.externalA).of_seq r.u.scales

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
