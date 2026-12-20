module
public import OAI.NumberTheory.BSD.C08.Split.Measure
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.C08.Slot.Transfer
public import OAI.NumberTheory.BSD.Prob.Label
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.MRP.Catalyst.Slot
import OAI.NumberTheory.BSD.Prob.Label.Basic

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage Obj Filter MRP

variable {C : Stage}

/-- Absorb residual in a single outcome. -/
private theorem complete {X : C.Obj} {L : ℕ} (hL : 0 < L) {p : Fin L → (X ⟶ₒ X)}
    (h : Ortho p) :
    ∃ q : Fin L → (X ⟶ₒ X), Ortho q ∧ ∑ j, q j = 1 ∧ ∀ j, (p j).range ≤ (q j).range := by
  let r := 1 - ∑ j, p j
  have hl (j) : r * p j = 0 := by
    unfold r
    rw [sub_mul, one_mul, Finset.sum_mul,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun k _ => h.mul), h.sq, sub_self]
  have hr (j) : p j * r = 0 := by
    unfold r
    rw [mul_sub, mul_one, Finset.mul_sum,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun k _ ne => h.mul ne.symm),
      h.sq, sub_self]
  have hs : r * r = r := by
    calc
      _ = (1 - ∑ j, p j) * r := rfl
      _ = _ := by rw [sub_mul, one_mul, Finset.sum_mul,
        Finset.sum_eq_zero (fun j _ => hr j), sub_zero]
  let z : Fin L := ⟨0,hL⟩
  refine ⟨fun j => p j + if j = z then r else 0, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    split_ifs <;> simp [add_mul, mul_add, h.sq, hl, hr, hs]
  · intro j k hjk
    split_ifs with hj hk
    · exact (hjk (hj.trans hk.symm)).elim
    all_goals simp [add_mul, mul_add, hl, hr, h.mul hjk]
  · simp [Finset.sum_add_distrib, r]
  · intro j
    dsimp only
    split_ifs
    · have e : (p j + r) * p j = p j := by rw [add_mul, h.sq, hl, add_zero]
      calc
        _ = ((p j + r) * p j).range := by rw [e]
        _ ≤ _ := by rw [← Hom.map_top, Hom.mul_map]; exact Hom.map_le_range ..
    · rw [add_zero]

/-- Given split complements to meet and join, split off the 'pure U'
part by a projector killing V. -/
private theorem pureProj [C.Full] {X : C.Obj} (U V : X.Cut)
    {A B : X.Cut} (hi : IsCompl (U ⊓ V) A) (hs : IsCompl (U ⊔ V) B) :
    ∃ p : X ⟶ₒ X, p * p = p ∧ p.range ≤ U ∧ V ≤ p.ker ∧ U ≤ p.range ⊔ U ⊓ V := by
  let R := U ⊓ A
  have hR : R ≤ U := inf_le_left
  have hU : U ≤ R ⊔ U ⊓ V := by
    rw [show R = U ⊓ A from rfl, inf_sup_assoc_of_le _ inf_le_left,
      hi.symm.sup_eq_top, inf_top_eq]
  have hVR : V ⊓ R = ⊥ :=
    (inf_left_comm V U A).trans (by rw [← inf_assoc, hi.inf_eq_bot])
  have hc : IsCompl R (V ⊔ B) := by
    refine ⟨disjoint_iff.mpr (le_bot_iff.mp ?_), codisjoint_iff.mpr (top_le_iff.mp ?_)⟩
    · calc
        _ ≤ ((V ⊔ B) ⊓ (U ⊔ V)) ⊓ R :=
          le_inf (le_inf inf_le_right (inf_le_left.trans (hR.trans le_sup_left))) inf_le_left
        _ = _ := by rw [sup_inf_assoc_of_le _ le_sup_right, hs.symm.inf_eq_bot, sup_bot_eq, hVR]
    · have h : U ⊔ V ≤ R ⊔ V :=
        sup_le (hU.trans (sup_le_sup le_rfl inf_le_right)) le_sup_right
      rw [← sup_assoc, ← hs.sup_eq_top]
      exact sup_le_sup h le_rfl
  obtain ⟨p, hp, hk⟩ := Hom.IsProj.exists_of_isCompl hc
  refine ⟨p, hp.sq, hp.range.trans_le hR, hk.symm ▸ le_sup_left, ?_⟩
  rw [hp.range]
  exact hU

variable [C.Full] [C.Tensor] [C.TensorVol] [C.TensorFlat] [Catalyst C]

private theorem eventually_pureProj {X : C.Obj} (U V : (X ⊗ₒ X).Cut) :
    ∀ᶠ S in catalysts C,
      let s := (Slot.left X S).tens (Slot.left X S)
      ∃ p, p * p = p ∧ Hom.range p ≤ s.cut U ∧ s.cut V ≤ p.ker ∧
        s.cut U ≤ p.range ⊔ s.cut (U ⊓ V) := by
  have hd : Tendsto (fun S => S ⊗ₒ S) (catalysts C) (catalysts C) :=
    Catalyst.tendsto_tens_right tendsto_id (eventually_vol_one C)
  filter_upwards [hd.eventually (Catalyst.eventually_proj (U ⊓ V)),
    hd.eventually (Catalyst.eventually_proj (U ⊔ V))] with S hi hs s
  have hb := (Slot.backed_left X S).tens (Slot.backed_left X S)
  obtain ⟨_, hi⟩ := hi _ s hb
  obtain ⟨_, hs⟩ := hs _ s hb
  rw [s.cut_inf] at hi ⊢
  rw [s.cut_sup] at hs
  exact pureProj _ _ hi.isCompl hs.isCompl

variable {L : ℕ} {K : Type}

/-- Coordinatewise step: the intersection with the other colors
is the only allowed loss. -/
private theorem catalyze {X : C.Obj} (hX : X.vol = 1)
    (hL : 0 < L) (val : Fin L → K) (U : Fin L → (X ⊗ₒ X).Cut) :
    ∃ (T : C.Obj) (p : Slot X T) (M : Measurement (T ⊗ₒ T) L K),
      T.vol = 1 ∧ M.val = val ∧ ∀ j,
      (p.tens p).cut (U j) ≤
        (M.p j).range ⊔ (p.tens p).cut (U j ⊓ ⨆ k, ⨆ (_ : j ≠ k), U k) := by
  let V := fun j => ⨆ k, ⨆ (_ : j ≠ k), U k
  obtain ⟨S, hS, hex⟩ := ((eventually_vol_one C).and
    (eventually_all.mpr (fun j => eventually_pureProj (U j) (V j)))).exists
  choose r hr hu hv hmem using hex
  let p := Slot.left X S
  have ho : Ortho r := by
    refine ⟨hr, fun {j k} hjk => ?_⟩
    have h : (r k).range ≤ (r j).ker :=
      (hu k).trans (((p.tens p).cut_mono (le_iSup₂_of_le k hjk le_rfl :
        U k ≤ V j)).trans (hv j))
    exact Hom.ext fun x => Hom.mem_ker.mp (h ((r k).range_mem x))
  obtain ⟨q, hq, ht, h⟩ := complete hL ho
  exact ⟨_, p, ⟨q, hq, ht, val⟩, by simp [hX,hS], rfl, fun j =>
    (hmem j).trans (sup_le_sup (h j) le_rfl)⟩

end OAI.NumberTheory.BSD.C08.Split

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage Obj Filter MRP

variable {I : Type} {C D : Stage} {u : Ultrafilter I}

public theorem limit_vol {P : Transport (fun _ : I => C) D}
    (h : P.Limit u) {X : I → C.Obj} {x : D.Obj}
    (l : P.Link X x) (hX : ∀ i, (X i).vol = 1) :
    x.vol = 1 :=
  tendsto_nhds_unique (h.tendsto_vol_one l) (tendsto_const_nhds.congr fun i => (hX i).symm)

public theorem get_link {P : Transport (fun _ : I => C) D} [P.Exact] (h : P.Ultra u)
    {X : I → C.Obj} (hX : ∀ i, (X i).vol = 1) :
    ∃ (x : D.Obj) (_ : P.Link X x), x.vol = 1 :=
  let ha : P.adm X := h.adm ⟨1, Eventually.of_forall fun i => by simp [hX]⟩
  ⟨_, P.root ha, limit_vol h.toLimit (P.root ha) hX⟩

variable [C.Full] [C.Tensor] [C.TensorVol] [C.TensorFlat] [Catalyst C]
variable [D.Full] [D.Tensor] [D.TensorVol]
variable {P : Transport (fun _ : I => C) D} [P.Exact] [P.Monoidal]
variable {X : I → C.Obj} {x : D.Obj}
variable {L : ℕ} {K : Type} [MeasurableSpace K]

/-- Lift a finite measurement through a rank-ultra transport.

One-sided inclusion in the conclusion suffices (in fact the outcome
ranges agree since both are complete measurements). -/
public theorem lift_measurement (h : P.Ultra u) (l : P.Link X x)
    (hX : ∀ i, (X i).vol = 1) (Z : Label (x ⊗ₒ x).Cut K)
    (hL : 0 < L) (val : Fin L → K) {f : K → Fin L} (hf : Measurable f) :
    ∃ (T : I → C.Obj) (t : D.Obj) (m : P.Link T t)
      (p : ∀ i, Slot (X i) (T i)) (q : Slot x t)
      (M : ∀ i, Measurement (T i ⊗ₒ T i) L K),
      (∀ i, (T i).vol = 1) ∧ l.relSlot m p q ∧ (∀ i, (M i).val = val) ∧ ∀ j,
        (q.tens q).cut (Z.ev (f ⁻¹' {j})) ≤ (m.tens m).cut (fun i => ((M i).p j).range) := by
  let W (j) := Z.ev (f ⁻¹' {j})
  choose U hU using fun j => h.cut_surj (l.tens l) (W j)
  change ∀ j, (l.tens l).relCut (U j) (W j) at hU
  choose T p M hT hv hmem using fun i => catalyze (hX i) hL val (fun j => U j i)
  obtain ⟨t,m,_⟩ := get_link h hT
  obtain ⟨q,hq⟩ := h.exists_relSlot l m p (by rw [limit_vol h.toLimit l hX]; exact one_pos)
  refine ⟨T,t,m,p,q,M,hT,hq,hv, fun j => ?_⟩
  -- In the limit there is no intersection with other colors.
  have hdis : W j ⊓ (⨆ k, ⨆ (_ : j ≠ k), W k) = ⊥ := by
    have ho : (⨆ k, ⨆ (_ : j ≠ k), W k) ≤ Z.ev (f ⁻¹' {j})ᶜ :=
      iSup_le fun _ => iSup_le fun hjk => Z.ev_mono fun a ha hj =>
        hjk ((hj : f a = _).symm.trans ha)
    refine le_bot_iff.mp ((inf_le_inf le_rfl ho).trans ?_)
    rw [inf_comm, ← Z.ev_inter (hf (measurableSet_singleton j)), Set.compl_inter_self, Z.ev_empty]
  have hu : (l.tens l).relCut (fun i => U j i ⊓ ⨆ k, ⨆ (_ : j ≠ k), U k i) ⊥ := by
    rw [← hdis]
    apply (hU j).inf
    apply Transport.Link.rel_iSup
    intro k
    apply Transport.Link.rel_iSup
    exact fun _ => hU k
  have hu' := (hq.tens hq).cut hu
  rw [Slot.cut_bot] at hu'
  exact (((hq.tens hq).cut (hU j)).le (((m.tens m).rel_cut _).sup hu')
    (fun i => hmem i j)).trans_eq (sup_bot_eq _)

end OAI.NumberTheory.BSD.C08.Split
