module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WinRect
import OAI.NumberTheory.Langlands.WireSys.Sub.Approx.AttainRect
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arco
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Sweep

/-! Tuning pairs give interpoint crossings on AJ tape kernels. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}
variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {X : B.R.N}

open scoped Ac
open Cyc

namespace Setlist

variable (b : w.Setlist) {x : (Choir d).pred X} {f : Film d.p (Choir d) F}

include b

lemma summon {u : B.R.wires.pred X} (h : B.R.wireDeg u = 0) : ∃ x, hall d x = u := by
  obtain ⟨m,k⟩ := b.quiet u h
  refine ⟨⟨⟨u,m⟩, T.mem_atLevel.mpr ?_⟩,rfl⟩
  intro g _
  apply T.D.sub.incl.injective
  erw [← T.D.eval_incl]
  exact k _

lemma static (h : B.R.wireDeg (hall d x) = 0) :
    w.check.Plays x (fun _ => w.still.genCut ((T.atLevel d.joined).incl x)) := by
  let u := (T.atLevel d.joined).incl x
  refine ⟨fun i => ?_, (Arco.const b.valid.toValid (w.still.genCut u)).mood⟩
  have e : T.D.action.act (move i) u = u := by
    apply T.D.sub.incl.injective
    rw [← T.D.eval_incl]
    exact (b.quiet _ h).2 _
  exact congrArg w.still.genCut e.symm

lemma quiet_has (h : B.R.wireDeg (hall d x) = 0) :
    w.check.Has x := ⟨_,b.static h⟩

lemma quiet_gen (hf : w.check.Shows f) (h : B.R.wireDeg (hall d x) = 0)
    {z y} (hz : Good z) (hy : Good y) : f.genCut z x = f.genCut y x :=
  ((hf x).eq (b.static h) b.valid hz).trans ((hf x).eq (b.static h) b.valid hy).symm

variable {c : ℝ} {y : (Choir d).pred X}
  (s : SplitTune w.Tone c (hall d x) (hall d y))

include s

private lemma lift {ε : ℝ} (p : 0 < ε) :
    ∃ (Z : B.R.N) (u v : (Choir d).pred Z),
      w.check.Has v ∧ w.check.Crosses c v u ∧ 0 < rk v ∧
      ∃ G, B.R.wireDeg (hall d G) = 0 ∧ (Choir d).ten.rect x u ≤ G ∧
      let H := (Choir d).ten.lcyl X v
      CleanMeet (hall d G) (hall d H) ∧ dist (G ⊓ H) ((Choir d).ten.rect y v) ≤ ε * rk v := by
  obtain ⟨Z,_,_,⟨u,v,rfl,rfl,-,hv,k⟩,r,A,ha,g,l,e⟩ := s ε p
  obtain ⟨G,rfl⟩ := b.summon ha
  rw [← (hall d).app_rect] at g
  rw [← (hall d).app_lcyl] at l e
  rw [← (hall d).app_inf,← (hall d).app_rect,(hall d).dist_app] at e
  rw [(hall d).rk_app] at e r
  exact ⟨Z,u,v,hv,k,r,G,ha,(hall d).app_le_app.mp g,l,e⟩

lemma split_has : w.check.Has y := by
  have := b.transverse
  have := b.indep
  refine b.closed (.rect ?_)
  intro ε p
  obtain ⟨Z,u,v,hv,-,r,G,hG,-,-,e⟩ := b.lift s p
  exact ⟨Z,v,r,_,b.valid.access.inf (b.quiet_has hG) (b.valid.access.lcyl X hv),e⟩

theorem resonate [RankQuotients.{0}] : w.check.Crosses c x y := by
  intro f hf z z' hz hz' q t hc ht k
  rw [← gap_nonpos]
  refine le_of_forall_pos_le_add fun ε p => ?_
  rw [zero_add]
  obtain ⟨Z,u,v,-,cross,r,G,hG,i,hclean,e⟩ := b.lift s (div_pos p ht)
  have m : mixRect F (f.cut z t x) (f.cut z' t v) ≤ f.cut z' t (G ⊓ (Choir d).ten.lcyl X v) := by
    rw [b.cleanMeet hf hz' hclean ht.le]
    apply le_inf
    · apply (mixRect_mono F le_rfl (cross hf hz' hz hc.symm ht k)).trans
      rw [← f.cut_rect]
      have st : f.cut z t G = f.cut z' t G :=
        congrArg (genRed t) (b.quiet_gen hf hG hz hz')
      rw [← st]
      exact f.cut_mono z t i
    · rw [← (Choir d).ten.top_rect,f.cut_rect,f.cut_top]
      exact mixRect_mono F le_top le_rfl
  rw [← mul_le_mul_iff_left₀ r, ← f.gap_rect z' ht.le]
  apply (gap_mono_left m _).trans
  rw [← f.cut_rect]
  apply (f.gap_cut z' ht.le _ _).trans
  rw [dist_eq_rdist] at e
  apply (mul_le_mul_of_nonneg_left ((gap_le_rdist _ _).trans e) ht.le).trans
  rw [← mul_assoc, mul_div_cancel₀ _ ht.ne']

end Setlist
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
