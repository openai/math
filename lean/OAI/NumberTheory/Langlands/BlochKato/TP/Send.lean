module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scatter
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI

/-!
# Two scatterings of wires from tape Decks

Through either scattering the seam persists (assuming its clearness).
Through both, unary kernels become the corresponding axis kernels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {q : LieQuotient T.K}

/-- Dependencies to move decks. -/
class SendAPI : Prop extends LevelSourceAPI, TowerCompletionAPI, ActiveAPI where
  spec {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} {q : LieQuotient T.K}
      (e : T.Active true) [e.Valid] (X : Deck q) :
    let l := X.label.map e.m e.base.P
    (Level.lie (T := e.tower) q).IsTape l ∧
    ∀ w f, l.kernel w f = e.m.g.sub (X.label.kernel w f)

open TapeMap in
theorem sendAPI [LevelSourceAPI] [TowerCompletionAPI] [ActiveAPI]
    [LevelPersistenceAPI] [PhaseAPI] [∀ (B : Base) [B.Valid], Ambient B.R]
    (hp : ∀ (B : Base) [B.Valid], B.P.Valid) : SendAPI where
  spec {B} _ _ {T q} e _ X := by
    have hm : e.m.Matches B.P e.base.P X.tape.uses :=
      ⟨e.strong, (hp _).mono (Set.subset_univ _), (hp _).mono (Set.subset_univ _),
        fun _ ↦ e.preserves.place _ _⟩
    have : SecondCountableTopology (Level.lie q).K :=
      inferInstanceAs (SecondCountableTopology q.G)
    refine ⟨(Level.isTape_lie _).mpr ⟨TapeAPI.full_map hm X.valid.full, ?_⟩,
      (LabelAPI.map hm X.valid.tape X.valid.label).kernel⟩
    obtain ⟨m,h,hproj,hph⟩ := X.valid.compatible
    exact ⟨m.extend e.m e.base.P, (LevelPersistenceAPI.extend e.strong e.preserves _ h).1,
      hproj.extend _ _, PhaseAPI.phase_map hm hph⟩

namespace Deck

variable (e : T.Active true) (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)

/-- Wire on which cuts will be transported. -/
abbrev wire (hx : 0 ≤ X.w) := (X.valid.tape.neutral hx).inN

variable [e.Valid] [B.Valid] [SendAPI]

/-- Moved deck. -/
@[instance_reducible]
def send : Deck (T := e.tower) q where
  L := X.L
  tape := X.tape.map e.m e.base.P
  label := X.label.map e.m e.base.P
  w := X.w
  valid := (SendAPI.spec e X).1
  mult := X.mult
  uses := X.uses

lemma send_kernel (f : Profile q.G) :
    (X.send e).label.kernel (X.send e).w f = e.m.g.sub (X.label.kernel X.w f) :=
  (SendAPI.spec e X).2 _ f

/-- Escaped anchor. -/
def escape (hx : 0 ≤ X.w) (f : Profile T.K) : (X.send e).source.Cut :=
  e.cut (T.enter false (X := X.wire hx) (X.ker f))

/-- Escape scattering. -/
abbrev step (hx : 0 ≤ X.w) : Link X.source.Cut (X.send e).source.Cut :=
  Scatter.link e false (X.wire hx)

/-- Escape scattering. -/
abbrev jump (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w) :
    Link (Sb (X.space ⊗ₒ Y.space)) (Sb ((X.send e).space ⊗ₒ (Y.send e).space)) :=
  Scatter.pair e false (X.wire hx) (Y.wire hy)

variable [T.Valid] [SecondCountableTopology T.K]

lemma kernel_mem (a : Profile q.G) :
    T.D.sub.mem (X := X.wire hx) (X.label.kernel X.w a) :=
  Level.sub_le (Level.le_full _) (X.valid.mem_kernel hx a)

lemma step_ker (a : Profile T.K) :
    (X.step e hx).rel (X.ker a) (X.escape e hx a) :=
  Scatter.enter e false (X.kernel_mem hx _)

lemma active_kernel (a : Profile q.G) :
    e.cut (T.enter true (X := X.wire hx) (X.label.kernel X.w a)) =
      (X.send e).label.kernel (X.send e).w a := by
  rw [T.enter_of_mem true (X.kernel_mem hx a), X.send_kernel e]
  exact e.axis _

lemma true_kernel (a : Profile q.G) :
    (Scatter.link e true (X.wire hx)).rel (X.label.kernel X.w a)
      ((X.send e).label.kernel (X.send e).w a) := by
  rw [X.send_kernel e]
  exact Scatter.stay e (X.kernel_mem hx a)


lemma jump_J (f : Profile T.K) (hc : (X.source.tensor Y.source).Clear (X.J Y f)) :
    (X.jump e Y hx hy).rel (X.J Y f) ((X.send e).J (Y.send e) f) := by
  obtain ⟨b,hb⟩ := Scatter.pair_exists e true (X := X.wire hx) (Y := Y.wire hy) hc
  let I := {p : Profile q.G × Profile q.G // (drop q f).Rect p.1 p.2}
  have hl : X.J Y f = ⨅ i : I,
      Sb.boxPlus (X.label.kernel X.w i.val.1) (Y.label.kernel Y.w i.val.2) :=
    le_antisymm (le_iInf fun i ↦ X.J_le Y i.prop)
      ((X.le_J Y).mpr fun x y h ↦ iInf_le _ (⟨(x,y),h⟩ : I))
  have hr : (X.send e).J (Y.send e) f = ⨅ i : I, Sb.boxPlus
      ((X.send e).label.kernel (X.send e).w i.val.1)
      ((Y.send e).label.kernel (Y.send e).w i.val.2) :=
    le_antisymm (le_iInf fun i ↦ (X.send e).J_le _ i.prop)
      (((X.send e).le_J _).mpr fun x y h ↦ iInf_le _ (⟨(x,y),h⟩ : I))
  have he : b = (X.send e).J (Y.send e) f := by
    rw [hr]
    refine Link.transfer_lb _ ?_ hb (Scatter.pair_top ..) hl
    exact fun i ↦ Scatter.box e true (X.true_kernel e hx _) (Y.true_kernel e hy _)
  rw [← he]
  exact Scatter.change_pair e hb hc

end Deck

end OAI.NumberTheory.Langlands.BlochKato.TP
