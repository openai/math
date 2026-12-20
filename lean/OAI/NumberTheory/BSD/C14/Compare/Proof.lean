module

public import OAI.NumberTheory.BSD.C14.Compare.Spec
public import OAI.NumberTheory.BSD.C14.Tape.Early
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C14.Compare.Inert
import OAI.NumberTheory.BSD.C14.Compare.Render
import OAI.NumberTheory.BSD.C14.Compare.Sampling
import OAI.NumberTheory.BSD.C14.Compare.Budget
import OAI.NumberTheory.BSD.C14.Register.API
import OAI.NumberTheory.BSD.C14.Cost.PurseAPI
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C03.Slope.Law

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.JM
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen BigOperators

namespace OAI.NumberTheory.BSD.C14.Loom

open AC.BarePlace Frames Compare

variable {A : AC} [A.Tensor] {w : Word A} {K : Frames w} {d : Sites A}

private lemma value_lift {Y : A.G.Obj} (e : K.Generic Y d) (U x) :
    value (e.send U) (e.lift x) = Y.vol⁻¹ * value U x := by
  have h : ind (e.send U) = e.lift (ind U) := (e.lift_indic U).symm
  rw [value, value, h, Generic.pair_lift]

private lemma fair_lift {Y : A.G.Obj} (e : K.Generic Y d)
    {U R x y} {b : ℝ}
    (h : Fair K (e.send U) (e.lift x) (e.lift y) b (e.send R)) :
    value (U ⊓ R) x - value (U ⊓ R) y ≤ b * len R := by
  rw [Fair, ← e.send_inf, inf_comm, value_lift, value_lift, e.len_send,
      ← mul_sub, mul_left_comm b] at h
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr e.pos)).mp h

private lemma incap_lift {Y : A.G.Obj} (e : K.Generic Y d) {u v : ℝ} {x} :
    InCap u v (e.lift x) ↔ InCap u v x := by
  simp only [InCap, ← e.lift_anchor, e.lift_le_lift]

variable {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r}
  {ι κ : Type} {S : X.Sector ι κ}
  {W a : Sites A} {B : Box} {Δ : ℝ}

private lemma part_send
    (e : K.Generic (X.slot B 0).fiber d)
    {N : A.Bundle} (z : K.Frame N W) (dis : Disjoint d W) {C : Box} (h : C ≤ B) :
    (e.tens z.toGeneric dis).send ((X.tensor N).part h) = e.send (X.part h) := by
  rw [part_tensor, Generic.tens_send_left]

namespace Sector.OK

variable [Fintype ι] [Fintype κ]
  (ok : X.OK) (hs : S.OK)
  {f : κ → K.B.X} (hf : ∀ k, K.B.Step W (f k))
include ok hs

include hf in
private lemma mean {N} (z : K.Frame N W) :
    (X.tensor N).mean (S.paint N (z.inputs f)) = 𝔼 i, len (f (S.key i)) := by
  rw [hs.mean_paint ok, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← z.lift_inputs hf, z.len_lift, div_eq_inv_mul]

include hf in
private lemma bounds {u v : ℝ} (h : ∀ i, InCap u v (shift (f (S.key i)) (S.score i)))
    {N} (z : K.Frame N W) :
    (X.tensor N).Above (S.paint N (z.inputs f)) u ∧
    (X.tensor N).Below (S.paint N (z.inputs f)) v := by
  have b i : InCap (u - S.score i) (v - S.score i) (z.inputs f (S.key i)) := by
    rw [← incap_lift z.toGeneric, z.lift_inputs hf]
    simpa [sub_eq_add_neg] using (h i).shift (-(S.score i))
  exact ⟨hs.above_paint ok N _ (fun i => (b i).1), hs.below_paint ok N _ (fun i => (b i).2)⟩

variable [A.Ambient] [TapeResults] [SlotAPI] [EvalGap]

section Lamp
variable (hΔ : 0 < Δ) (aux : K.Frame (X.tape Δ) a) (dis : Disjoint a W)

include hf in
private lemma trace :
    len ((S.mirror (.tape Δ hΔ.le)).render aux.toGeneric dis f) =
      𝔼 i, len (f (S.key i)) := by
  let z := K.frame W
  have hz := hs.fit_paint ok (z.inputs_fit hf)
  have ox := ok.tensor z.neutral z.pos
  let e := aux.tens z dis
  change len (e.lift ((X.tensor _).reflect (S.paint _ (z.inputs f)) (.tape Δ hΔ.le))) = _
  rw [e.len_lift, hz.len_reflect ox, mean ok hs hf]
  exact inv_mul_cancel_left₀ e.pos.ne' _

private def lamp [Nonempty ι] : Lamp K S W a where
  lam := (S.mirror (.tape Δ hΔ.le)).render aux.toGeneric dis
  on := (hs.mirror_law ok (.tape Δ hΔ.le)).on _ _
  neutral hf := by
    let z := K.frame W
    have hz := hs.fit_paint ok (z.inputs_fit hf)
    have ox := ok.tensor z.neutral z.pos
    exact ((aux.tens z dis).neutral_lift _).mpr (hz.clear_reflect ox Δ hΔ.le)
  trace hf := trace ok hs hf hΔ aux dis
  mono := (hs.mirror_law ok (.tape Δ hΔ.le)).mono _ _
  cash := (hs.mirror_law ok (.tape Δ hΔ.le)).cash _ _
  act := (hs.mirror_law ok (.tape Δ hΔ.le)).act _ _
  add {n m f b} hn hm nm hf hb := by
    symm
    refine eq_of_len_eq
      ((hs.mirror_law ok (.tape Δ hΔ.le)).add_le _ _ hn hm nm hf hb.toStep) ?_
    have hf' k := (hf k).mono hn
    rw [len_cadd, trace ok hs hf' hΔ,
      trace ok hs (fun k => (hf' k).cadd (hb.toStep.mono hm)) hΔ]
    simp only [len_cadd, Finset.expect_add_distrib]
    rw [Finset.expect_const Finset.univ_nonempty]

end Lamp

private def panel (e : K.Generic (X.slot B 0).fiber d) (dis : Disjoint d W) :
    Panel K S W e where
  Λ := (S.mirror (.slot B)).render e dis
  paint := (S.ink B).render e dis
  on := (hs.mirror_law ok (.slot B)).on e dis
  cap hf h := by
    let z := K.frame W
    obtain ⟨l,r⟩ := bounds ok hs hf h z
    have hz := hs.fit_paint ok (z.inputs_fit hf)
    have ox := ok.tensor z.neutral z.pos
    exact (incap_lift (e.tens z.toGeneric dis)).mpr (hz.reflect_cap ox l r (.slot B))
  mono := (hs.mirror_law ok (.slot B)).mono e dis
  cash := (hs.mirror_law ok (.slot B)).cash e dis
  act := (hs.mirror_law ok (.slot B)).act e dis
  edge hf _ h := by
    let z := K.frame W
    have hz := hs.fit_paint ok (z.inputs_fit hf)
    have ox := ok.tensor z.neutral z.pos
    rw [← part_send e z dis h, Rule.render, value_lift, Generic.len_send,
      mirror, hz.value_reflect_slot ox h (ox.len_incl h), mean ok hs hf, mul_assoc]
  paint_on := (hs.ink_law ok B).on e dis
  paint_cap hf h := by
    let z := K.frame W
    obtain ⟨l,r⟩ := bounds ok hs hf h z
    exact (incap_lift (e.tens z.toGeneric dis)).mpr ⟨l B, r B⟩
  rect hf i t := by
    rw [Rule.render, ink, Generic.cut_lift, hs.cut_paint ok, ← (K.frame W).send_inputs hf,
      ← e.tens_send _ dis, Generic.send_le_send]
    exact le_iSup_of_le i (by rw [add_sub_cancel_left])

end Sector.OK

/-! ## Realizing the marker -/

variable {σ : Type} [Fintype σ]

namespace Scene

variable (R : Scene K W (V.place p) σ)

private lemma box_good {N M : A.Bundle} {x y}
    (h : N.DGood x) (k : M.DGood y) : (N ⊗ᵦ M).DGood (x ⊗ᵈ y) :=
  h.good.cross k.good

private lemma dot_good : R.bundle.DGood R.dot := by
  refine R.bundle.dgood_iSup fun j => box_good (R.block_good j) ?_
  obtain ⟨e, _, h⟩ := R.exists_gate j
  rw [← e.fiber.dcomap_dmap (R.orb j), h]
  exact (box_good R.N.dgood_top R.good).dcomap e.hom

private lemma n_sub : R.n ⊆ R.sites :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right

private def mark [SlotAPI] (ok : X.OK) (B : Box) :
    (X.tensor R.bundle).Marker B where
  θ := len R.marker
  slot := ⊤ ⊗ᵈ R.dot
  tape _ := ⊤ ⊗ᵈ R.dot
  split :=
    { toFixed := (ok.split_top B).toFixed.tensor ok R.dot
      dgood := box_good (X.slot B 0).dgood_top (dot_good R) }
  fraction u := by
    change len ((⊤ : (X.tape u).DCut) ⊗ᵈ R.dot) =
      _ * (X.tape u ⊗ᵦ R.bundle).rank
    rw [DCut.len_tens, DCut.len_top, R.len_dot, AC.Bundle.rank_tens (X.tape u),
      mul_left_comm]
    rfl
  eval u := by
    rw [ok.read_tensor, eval_tensor]
    exact DCut.tens_mono le_top le_rfl
  rad q _ _ h := by
    rw [trad_tensor]
    exact DCut.tens_mono le_top le_rfl

end Scene

namespace Scene

variable (R : Scene K W (V.place p) σ)
  {f : κ → K.B.X} (hf : ∀ k, K.B.Step R.n (f k))
  (fix : ∀ j k, K.B.act (R.g j) (f k) = f k)
include hf

private theorem here_steps (k : κ) : K.B.Step R.sites (f k) :=
  (hf k).mono R.n_sub

include fix

/-- Mix and turn a render, marking by scalar P: this is the lift of
the rule plus P times the marker. -/
private theorem mix_render {D : A.Bundle} {L : Rule D κ} (h : L.Law)
    (e : K.Generic D.fiber d) (dis : Disjoint d W) (P : ℝ) :
    R.b.mix (fun j =>
      K.B.act (R.g j) (cadd (L.render e dis f) (dil P (indic R.marker)))) =
    (R.extend e dis).lift
      (cadd (L R.bundle (R.frame.inputs f)) (dil P (indic (⊤ ⊗ᵈ R.dot)))) := by
  have hn := Finset.Subset.trans R.n_sub R.sub
  have hz : R.z ⊆ W := Finset.Subset.trans Finset.subset_union_left R.sub
  have hd : Disjoint R.z (d ∪ R.n) :=
    Finset.disjoint_union_right.mpr
      ⟨dis.symm.mono_left hz, R.zni.mono_right Finset.subset_union_left⟩
  have bitsW : bits R.s ⊆ W :=
    Finset.Subset.trans R.support (Finset.Subset.trans Finset.subset_union_right R.sub)
  have fixed j : K.B.act (R.g j) (L.render e dis f) = L.render e dis f := by
    rw [← h.act e dis (fun k => (hf k).mono hn) (R.on j) bitsW, funext (fix j)]
  rw [R.mix_dot hd (h.on e dis hn hf) fixed,
    h.render_eq e dis R.frame R.sub (R.here_steps hf), extend, Generic.lift_cadd,
    Generic.lift_dil, Generic.lift_indic, Generic.tens_send_right]

variable [Fintype ι] [Fintype κ]
  [A.Ambient] [TapeResults] [SlotAPI] [EvalGap]
  (ok : X.OK) (hs : S.OK)
include ok hs

private theorem measures (B : Box) (c : ℝ) :
    (R.mark ok B).Measures
      ((X.tensor R.bundle).raise (S.paint R.bundle (R.frame.inputs f)) c) := by
  rw [← hs.paint_shift ok, ← R.frame.inputs_shift (R.here_steps hf)]
  have fix' j k : K.B.act (R.g j) (shift (f k) c) = shift (f k) c := by
    rw [Bank.act_shift, fix]
  have h s := R.samples (hs.probe_law ok s) (fun k => (hf k).shift c) fix'
  exact
    { level := fun t => h (.input B t)
      early := fun w => h (.start w)
      tail := fun w d => h (.tail w d)
      pulse := fun d hd t => h (.dial (.tape d hd) t) }

private theorem fairness
    (e : K.Generic (X.slot B 0).fiber d) (dis : Disjoint d W)
    {U : (X.tensor R.bundle).Core B} {P b : ℝ}
    (fair : ∀ {C : Box} (h : Divide.Sub C B),
      Fair K ((R.slotFrame (X:=X) e dis).send U)
        ((S.mirror (.slot B)).render e dis f)
        (turned K R.b R.g ((S.ink B).render e dis f) P R.marker)
        b (e.send (X.part h.le))) :
    (R.mark ok B).Fair (S.paint R.bundle (R.frame.inputs f)) P U b := by
  intro C h
  apply fair_lift (R.slotFrame (X:=X) e dis)
  specialize fair h
  simp only [turned, Bank.act_shift, ← R.b.shift_mix] at fair
  rw [R.mix_render hf fix (hs.ink_law ok B), ← Generic.lift_shift,
    (hs.mirror_law ok (.slot B)).render_eq e dis R.frame R.sub (R.here_steps hf),
    ← part_send e R.frame (dis.mono_right R.sub)] at fair
  exact fair

private theorem turn_eq
    (hΔ : 0 < Δ) (aux : K.Frame (X.tape Δ) a) (dis : Disjoint a W)
    (B : Box) {purse : Purse K.B} (hp : purse.Sound) :
    purse.turn R.b R.g
      (cadd (dil B.m⁻¹
        ((S.mirror (.tape Δ hΔ.le)).render aux.toGeneric dis f)) (indic R.marker)) =
      purse.cost
        ((R.extend aux.toGeneric dis).lift
          ((R.mark ok B).target (S.paint R.bundle (R.frame.inputs f)) Δ hΔ.le)) / B.m := by
  rw [eq_div_iff_mul_eq B.m_pos.ne', mul_comm, ← hp.turn_dil R.b R.g B.m_pos.le, dil_cadd,
    dil_dil B.m_pos.le (inv_nonneg.mpr B.m_pos.le), mul_inv_cancel₀ B.m_pos.ne', dil_one,
    Purse.turn, R.mix_render hf fix (hs.mirror_law ok (.tape Δ hΔ.le))]
  rfl

end Scene

section
variable [A.Ambient] [TapeResults] [SlotAPI] [SharpAPI] [EvalGap]
  [Fintype ι] [Nonempty ι] [Fintype κ]

private def build
    (ok : X.OK) (hs : S.OK)
    (hΔ : 0 < Δ) (aux : K.Frame (X.tape Δ) a) (dis : Disjoint a W) :
    Comparison K S W Δ a where
  toLamp := hs.lamp ok hΔ aux dis
  slot := hs.panel ok
  turn := by
    intro T purse hp B P hP depth σ _ R f hf fix d e h_dis U hU b hb fair
    have ox := ok.tensor R.frame.neutral R.frame.pos
    have fit := R.frame.inputs_fit (R.here_steps hf)
    have budget := (R.mark ok B).pay ox (hs.fit_paint ok fit) hU hp hΔ
      (aux.tens R.frame (dis.mono_right R.sub)) hP depth
      (fun c _ => R.measures hf fix ok hs B c)
      hb (R.fairness hf fix ok hs e h_dis fair)
    have l : len ((R.slotFrame (X:=X) e h_dis).send U) =
        len U / ((X.tensor R.bundle).rho * B.m) := by
      rw [Generic.len_send, div_eq_inv_mul, ← ox.slot_rank B 0]
      rfl
    rw [l]
    exact (R.turn_eq hf fix ok hs hΔ aux dis B hp.sound).trans_le budget

end

public theorem comparison [TapeResults] [SlotAPI] [SharpAPI] [EvalGap] : CompareThm where
  compare_slots := by
    intro A _ _ pr V p r X ok w K ι κ _ _ _ S hs Δ hΔ a W aux dis
    exact ⟨build ok hs hΔ aux dis⟩

end OAI.NumberTheory.BSD.C14.Loom
