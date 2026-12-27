module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Stencil.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Stencil.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic

/-!
# Integral mask generation on common trims
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

namespace Guard

open scoped ENNReal Classical

variable {F : Level} {G : Fence}

variable {P Q A B : Rx}

lemma Input.regular (h : Input F P) : P.Reg F :=
  ⟨h.nonneg,h.pin,h.y,⟨⟨⟨h.nonneg.1,h.compact⟩,h.smooth.continuous.lowerSemicontinuous⟩,
    h.smooth.bv,h.level.seam⟩,h.level⟩

private structure Pad (F : Level) (P A : Rx) : Prop where
  reg : A.Reg F
  smooth : A.seam.Smooth
  le : A ≤ P
  sub : tsupport A.seam ⊆ {z | 0 < P.seam z}

private lemma as_input (h : A.Reg F) (s : A.seam.Smooth) : Input F A :=
  ⟨h.nonneg,h.pin,h.y,s,h.reg.compact,h.level⟩

private lemma Pad.mono (h : Pad F P A) (k : P ≤ Q) : Pad F Q A :=
  ⟨h.reg,h.smooth,h.le.trans k,fun _ hz => lt_of_lt_of_le (h.sub hz) (k.1 _)⟩

private lemma Pad.add (h : Pad F P A) (k : Pad F Q B) : Pad F (P+Q) (A+B) := by
  refine ⟨h.reg.add k.reg,h.smooth.add k.smooth,add_le_add h.le k.le,
    (tsupport_add _ _).trans (union_subset (fun _ hz => ?_) (fun _ hz => ?_))⟩
  · exact add_pos_of_pos_of_nonneg (h.sub hz) ((k.reg.nonneg.trans k.le).1 _)
  · exact add_pos_of_nonneg_of_pos ((h.reg.nonneg.trans h.le).1 _) (k.sub hz)

/-- If A trims the whole partition, its part on any piece or union of pieces
is still smooth. Indeed on the support of A the partition is locally constant
(as a mask, not necessarily in depth). -/
private lemma Pad.mask (h : Pad F (P+Q) A) (hp : P.Reg F) (hq : Q.Reg F)
    (hd : P ⊓ Q = 0) : Input F (A ⊓ P) := by
  have d z : min (P.seam z) (Q.seam z) = 0 := congrArg (fun X => X.seam z) hd
  have r := h.reg.inf hp
  refine as_input r (Profile.Smooth.of_compact r.reg.compact fun g =>
    contDiff_iff_contDiffAt.mpr fun t => ?_)
  by_cases ht : (⟨t,g⟩ : TimeAxis) ∈ tsupport A.seam
  · have ht' : 0 < P.seam ⟨t,g⟩ + Q.seam ⟨t,g⟩ := h.sub ht
    by_cases pos : 0 < P.seam ⟨t,g⟩
    · apply (h.smooth.contDiff g).contDiffAt.congr_of_eventuallyEq
      filter_upwards [hp.reg.lsc.sliced g t 0 pos] with x hx
      have e : Q.seam ⟨x,g⟩ = 0 :=
        le_antisymm ((min_le_iff.mp (d _).le).resolve_left hx.not_ge) (hq.reg.nonneg _)
      have le : A.seam ⟨x,g⟩ ≤ P.seam ⟨x,g⟩ + Q.seam ⟨x,g⟩ := h.le.1 _
      rw [e,add_zero] at le
      exact min_eq_left le
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hq.reg.lsc.sliced g t 0 (by linarith)] with x hx
      exact le_antisymm ((inf_le_right (a := A) (b := P)).1 _ |>.trans
        ((min_le_iff.mp (d _).le).resolve_right hx.not_ge)) (r.reg.nonneg _)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have c : Continuous (fun x => (⟨x,g⟩ : TimeAxis)) := by fun_prop
    filter_upwards [(c.tendsto t).eventually (notMem_tsupport_iff_eventuallyEq.mp ht)] with x hx
    exact le_antisymm (le_trans (min_le_left ..) hx.le) (r.reg.nonneg _)

private lemma sup_of_sep (hd : P ⊓ Q = 0) : P + Q = P ⊔ Q := by
  rw [← inf_add_sup,hd,zero_add]

private lemma weaken (hd : P ⊓ Q = 0) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ap : A ≤ P) (bq : B ≤ Q) : A ⊓ B = 0 :=
  le_antisymm ((inf_le_inf ap bq).trans hd.le) (le_inf ha hb)

private lemma project (hd : P ⊓ Q = 0) (ha : Pad F P A) (hb : Pad F Q B) :
    A = (A+B) ⊓ P := by
  have sep := weaken hd ha.reg.nonneg hb.reg.nonneg ha.le hb.le
  have sep' := weaken hd (ha.reg.nonneg.trans ha.le) hb.reg.nonneg le_rfl hb.le
  rw [sup_of_sep sep,inf_comm,inf_sup_left,sep',inf_eq_right.mpr ha.le,
    sup_eq_left.mpr ha.reg.nonneg]

private lemma trim_stencil (m : Stencil F G) (w) (c) (a)
    (h : Spans (m.funds w c) a)
    (ha : Pad F (m.ink a) A) (hb : Pad F (m.ink aᶜ) B) :
    Marked F (Funded w c) A B := by
  have d := m.disjoint w (A := a) disjoint_compl_right
  let ink p := (A+B) ⊓ m.ink p
  have input (p) : Input F (ink p) := by
    have trim := ha.add hb
    rw [m.ink_total,← m.ink_total p] at trim
    exact trim.mask (m.steps _).toReg (m.steps _).toReg (m.disjoint w disjoint_compl_right)
  have apart (p q) (dis : Disjoint p q) : ink p ⊓ ink q = 0 :=
    weaken (m.disjoint w dis) (input _).nonneg (input _).nonneg inf_le_right inf_le_right
  refine ⟨_,inferInstance,ink,a,⟨input,apart,?_⟩,project d ha hb,?_,h.mono ?_⟩
  · intro p q dis
    rw [sup_of_sep (apart p q dis)]
    unfold ink
    rw [← m.ink_add dis, sup_of_sep (m.disjoint w dis),inf_sup_left]
  · unfold ink
    rw [add_comm]
    exact project ((inf_comm ..).trans d) hb ha
  · exact fun _ hp => Funded.mono hp inf_le_right inf_le_right

lemma mask_steps (hp : P.Steps F) (hq : Q.Steps F) (hd : P ⊓ Q = 0)
    {w : Place F} {c} (hc : c < ⊤) (h : cost F w P Q ≤ c) :
    ∃ (G : Fence) (m : Stencil F G) (a : Set m.Tiles),
      P.Trim (m.ink a) ∧ Q.Trim (m.ink aᶜ) ∧ Spans (m.funds w c) a := by
  cases w with
  | infinite w =>
    obtain ⟨G,cp,cq⟩ := hp.stepped.two hq.stepped
    obtain ⟨m,a,tr,ts⟩ := Stencil.build G (.infinite w) hp hq hd cp cq
    exact ⟨G,m,a,tr,ts,m.spans_arch hc a ((cost_mono tr.le ts.le).trans h)⟩
  | finite w =>
    obtain ⟨G,cp,r⟩ := hp.stepped.repeats hp.reg.compact (period_pos w)
    obtain ⟨H,cq,s⟩ := hq.stepped.repeats hq.reg.compact (period_pos w)
    obtain ⟨m,a,tr,ts⟩ := Stencil.build (G.union H) (.finite w) hp hq hd
      (cp.mono (G.union_left H)) (cq.mono (G.union_right H))
    exact ⟨_,m,a,tr,ts,m.spans_fin (r.union s) a ((cost_mono tr.le ts.le).trans h)⟩

private lemma prepare (hp : P.Steps F) (hq : Q.Steps F) (hd : P ⊓ Q = 0)
    (W : Finset (Place F)) (c : Place F → ℝ≥0∞)
    (h : ∀ w ∈ W, c w < ⊤ ∧ cost F w P Q ≤ c w) :
    ∃ X Y : Rx, X.Steps F ∧ Y.Steps F ∧ P.Trim X ∧ Q.Trim Y ∧
      ∀ A B, Pad F X A → Pad F Y B → ∀ w ∈ W, Marked F (Funded w (c w)) A B := by
  induction W using Finset.induction_on with
  | empty => exact ⟨_,_,hp,hq,.refl,.refl,by simp⟩
  | @insert w W _ ih =>
    simp only [Finset.forall_mem_insert] at h
    obtain ⟨G,m,a,tr,ts,sp⟩ := mask_steps hp hq hd h.1.1 h.1.2
    obtain ⟨_,_,sx,sy,tx,ty,carry⟩ := ih h.2
    refine ⟨_,_,sx.inf (m.steps _),sy.inf (m.steps _),tx.inf tr,ty.inf ts,?_⟩
    intro A B ha hb
    rw [Finset.forall_mem_insert]
    exact ⟨trim_stencil _ _ _ _ sp (ha.mono inf_le_right) (hb.mono inf_le_right),
      carry _ _ (ha.mono inf_le_left) (hb.mono inf_le_left)⟩

private lemma trim_approx {f g} (hf : P.Riser F f) (hg : Q.Riser F g)
    {ε : ℝ} (he : 0 < ε) : ∃ n, P.contact Q - (f n).contact (g n) < ε := by
  obtain ⟨n,hn⟩ := ((hf.contact hg).eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  exact ⟨n, sub_lt_comm.mp hn⟩

/-- Common trim for a finite list of places. No synchronization is
required between the masks/stencils themselves: restriction to smooth
trims preserves the Mask Lemma constants simultaneously. -/
lemma trim_steps (hp : P.Steps F) (hq : Q.Steps F) (hd : P ⊓ Q = 0)
    (W : Finset (Place F)) (c : Place F → ℝ≥0∞)
    (h : ∀ w ∈ W, c w < ⊤ ∧ cost F w P Q ≤ c w) :
    ∃ f g, P.Riser F f ∧ Q.Riser F g ∧ ∀ n,
      Input F (f n) ∧ Input F (g n) ∧
      ∀ w ∈ W, Marked F (Funded w (c w)) (f n) (g n) := by
  obtain ⟨_,_,sx,sy,tx,ty,carry⟩ := prepare hp hq hd W c h
  obtain ⟨f,hf,sf⟩ := sx.soft
  obtain ⟨g,hg,sg⟩ := sy.soft
  exact ⟨_,_,hf.untrim tx hp.toReg,hg.untrim ty hq.toReg,
    fun n => ⟨as_input (hf.reg n) (sf n).1,as_input (hg.reg n) (sg n).1,carry _ _
      ⟨hf.reg n,(sf n).1,hf.le n,(sf n).2⟩ ⟨hg.reg n,(sg n).1,hg.le n,(sg n).2⟩⟩⟩

/-- Approximate first by steps (dyadic minima), then apply the
common-trim theorem. -/
lemma trim_reg (hp : P.Reg F) (hq : Q.Reg F) (hd : P ⊓ Q = 0)
    (W : Finset (Place F)) (c : Place F → ℝ≥0∞)
    (h : ∀ w ∈ W, c w < ⊤ ∧ cost F w P Q ≤ c w) {ε : ℝ} (he : 0 < ε) :
    ∃ A B, Input F A ∧ Input F B ∧ A ≤ P ∧ B ≤ Q ∧ P.contact Q - A.contact B < ε ∧
      ∀ w ∈ W, Marked F (Funded w (c w)) A B := by
  have f := hp.riser zero_lt_one
  have g := hq.riser zero_lt_one
  obtain ⟨n,hn⟩ := trim_approx f g (half_pos he)
  have sep := weaken hd (f.reg n).nonneg (g.reg n).nonneg (f.le n) (g.le n)
  obtain ⟨A,B,a,b,tmp⟩ := trim_steps (hp.lower _) (hq.lower _) sep W c
    (fun w hw => ⟨(h _ hw).1,(cost_mono (f.le n) (g.le n)).trans (h w hw).2⟩)
  obtain ⟨m,hm⟩ := trim_approx a b (half_pos he)
  obtain ⟨ha,hb,k⟩ := tmp m
  exact ⟨_,_,ha,hb,(a.le m).trans (f.le n),(b.le m).trans (g.le n),by linarith,k⟩

end Guard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
