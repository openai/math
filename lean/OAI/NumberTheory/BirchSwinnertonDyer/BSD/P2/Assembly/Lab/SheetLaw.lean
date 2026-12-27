module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab.Ember
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register.PrimaryRegisterLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab.Stencil


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Assembly.Lab
open Primary SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    {r : Option Level → ℝ}
    (l : Lab p r)


variable {A P : Pole}

/-- Good lifts through the first prior. -/
def Expressed (A : Pole) (z : ∀ n, Score (l.reg n).L) :=
  l.tr.Rec z ∧ ∃ e : Term (Marker p.P), ∀ᶠ n in l.u,
    (z n).restrict ((l.reg n).cut A) = e.eval ((l.reg n).score A)

namespace Expressed

variable {l} {z z' : ∀ n, Score (l.reg n).L}

lemma zero : l.Expressed A 0 := by
  exact ⟨.zero _,.const 0,.of_forall fun n => Score.map_zero ..⟩

lemma inf (hz : l.Expressed A z) (hz' : l.Expressed A z') :
    l.Expressed A (z ⊓ z') := by
  obtain ⟨h,e,he⟩ := hz
  obtain ⟨h',e',he'⟩ := hz'
  refine ⟨h.inf h',e.inf e',?_⟩
  filter_upwards [he,he'] with n hn hn'
  rw [Term.eval, ← hn, ← hn']
  ext t : 1
  exact Subtype.ext (by
    let a := (l.reg n).cut A
    let x := (z n).level t
    let y := (z' n).level t
    change x ⊓ y ⊓ a = x ⊓ a ⊓ (y ⊓ a)
    rw [inf_inf_inf_comm, inf_idem])

lemma shift (hz : l.Expressed A z) (u) :
    l.Expressed A (fun n => (z n).shift u) := by
  obtain ⟨h,e,he⟩ := hz
  refine ⟨h.shift u,e.shift u,?_⟩
  filter_upwards [he] with n hn
  rw [Term.eval, ← hn]
  exact Score.map_shift ..

lemma scale (hz : l.Expressed A z) (v) :
    l.Expressed A (fun n => (z n).scale v) := by
  obtain ⟨h,e,he⟩ := hz
  refine ⟨h.scale v,e.scale v,?_⟩
  filter_upwards [he] with n hn
  rw [Term.eval, ← hn]
  exact Score.map_scale ..

end Expressed

variable [∀ i, (p.P i).IsArith]

lemma expressed_pin (ha : 0 ≤ A) (anch : A.IsAnchor)
    (hp : 0 < P) (pin : P.IsPin) :
    l.Expressed A (fun n => (l.reg n).depth P) := by
  refine ⟨l.ember hp, .atom (.pin P), ?_⟩
  filter_upwards [l.growsPole A, l.growsPole P] with n hn hn'
  rw [Term.eval, Register.score, _root_.ite_eq_left ⟨pin, hp⟩]
  ext t : 1
  refine Subtype.ext ?_
  change ((l.reg n).depth P).level t ⊓ _ = _
  rw [Register.depth_level _ hp hn', Register.slice_level _ ha hn hp hn',
    add_comm, splitCut _ (pin.smul _) anch]

lemma split_expressed (ha : 0 ≤ A) {M : Type}
    {z : M → ∀ n, Score (l.reg n).L}
    (hz : ∀ i, l.Expressed A (z i))
    (e : Term M) : ∀ᶠ n in l.u,
      (e.eval (fun i => (z i n).restrict ((l.reg n).cut A))).Split := by
  choose s hs using fun i => (hz i).2
  filter_upwards [l.growsPole A,
    eventually_all.mpr (fun m : (e.bind s).vars => l.growsMarker m),
    eventually_all.mpr (fun i : e.vars => hs i)] with n hl hn hn'
  rw [e.eval_congr (w := fun i => (s i).eval _) (fun i hi => hn' ⟨i,hi⟩), ← Term.eval_bind]
  exact Register.eval_split _ ha hl (fun m hm => hn ⟨m,hm⟩)

lemma lift_marker (ha : 0 ≤ A) (m : Marker p.P) :
    ∃ z, l.Expressed A.anchor z ∧ ∀ᶠ n in l.u,
      (z n).restrict ((l.reg n).cut A) = (l.reg n).score A m := by
  cases m with
  | jet i x =>
      exact ⟨_, ⟨l.jet i x,.atom (.jet i x),.of_forall fun n => rfl⟩,
        .of_forall fun n => rfl⟩
  | pin d =>
      by_cases h : d.IsPin ∧ 0 < d
      · have pin (c : Cell) (hc : 0 < d c.center) : c.pole.IsPin := by
          cases c with
          | place => exact Cell.isPin_place _ _
          | time x => exact False.elim (hc.ne' (h.1 _))
        obtain ⟨z,hz,eq⟩ := l.stencil ha h.2 (l.Expressed A.anchor)
          (fun _ hf _ hg => hf.inf hg)
          (fun c hc u v => ((l.expressed_pin (Pole.anchor_nonneg ha) (by simp)
            c.pole_pos (pin c hc)).shift u).scale v)
        refine ⟨z, hz, ?_⟩
        filter_upwards [eq,l.growsPole A,l.growsPole d] with n he hn hn'
        rw [Register.score, _root_.ite_eq_left h]
        ext t : 1
        exact Subtype.ext ((he t).trans (Register.slice_level _ ha hn h.2 hn' _).symm)
      exact ⟨_, .zero, .of_forall fun n => by simp [Register.score,h,Score.restrict]⟩

lemma gate_pin (ha : 0 ≤ A) :
    ∃ z, l.Expressed A.anchor z ∧
      (l.tr.bar z).level 0 = l.tr.cut (fun n => (l.reg n).cut A.pin) := by
  rcases (Pole.pin_nonneg ha).eq_or_lt with e|hp
  · refine ⟨_, .zero, ?_⟩
    change (l.tr.bar (fun _ => 0)).level 0 = _
    simp [← e, Register.cut_zero, l.tr.cut_top]
  refine ⟨_, (l.expressed_pin (Pole.anchor_nonneg ha) (by simp) hp (by simp)).shift (-1), ?_⟩
  rw [l.tr.bar_shift (l.uniform_depth hp), Score.level_shift, zero_sub, neg_neg]
  refine (l.tr.level_bar_stable (l.uniform_depth hp)
    (fun t => (p.W - (t⁺ • A.pin).width)⁺) ?_ 1).1.symm.trans (l.tr.cut_congr ?_)
  · filter_upwards [l.growsPole A.pin] with n hl t
    rw [Register.depth_level _ hp hl]
    exact Register.size_cut _ (smul_nonneg (posPart_nonneg _) hp.le) (hl.smul _)
  · filter_upwards [l.growsPole A.pin] with n hl
    simpa using (l.reg n).depth_level hp hl 1

lemma sheet_law (ha : 0 ≤ A) :
    Law (reference p.u p.P p.a (p.W-A.width)) (l.sheet.cut A) (l.sheet.raw A) := by
  obtain ⟨Z,hZ,gate⟩ := l.gate_pin ha
  choose z hz hl using l.lift_marker ha
  let f (m) := Option.elim m Z z
  have hf (m) : l.Expressed A.anchor (f m) := by
    cases m
    · exact hZ
    · exact hz _
  have hn := Pole.anchor_nonneg ha
  refine (l.cut_lever hn).law f (fun m => (hf m).1) (l.split_expressed hn hf)
    ?_ (l.cut_pair ha) (fun n => (l.reg n).score A) ?_ hl ?_
  · change (l.tr.bar Z).level 0 ⊓ _ = _
    rw [gate, ← l.tr.cut_inf]
    apply l.tr.cut_congr
    refine .of_forall fun n => ?_
    rw [← splitCut _ (by simp) (by simp), Pole.pin_add_anchor]
  · intro e
    filter_upwards [l.growsPole A,eventually_all.mpr
      (fun m : e.vars => l.growsMarker m)] with n ha' he
    exact Register.size_eval _ ha ha' (fun m hm => he ⟨m,hm⟩)
  · intro m t
    have hp : l.tr.Pair (fun n => (l.reg n).table.raw A m t) (l.sheet.raw A m t) := by
      cases m with
      | jet i x => exact (l.jet_pair i x t).inf (l.cut_pair ha)
      | pin d =>
        simp only [Table.raw]
        split_ifs with h
        · exact l.cut_pair (add_nonneg ha (smul_nonneg (posPart_nonneg _) h.2.le))
        · exact l.cut_pair ha
        · exact .bot _
    apply hp.congr
    filter_upwards [l.growsPole A,l.growsMarker m] with n ha' hm
    exact (Register.score_level _ ha ha' hm t).symm

public lemma sheet_model : l.sheet.Models (reference p.u p.P p.a) p.W where
  sup {A B} ha hb := by
    refine (l.cut_pair (ha.trans le_sup_left)).eq ((l.cut_pair ha).inf (l.cut_pair hb)) ?_
    filter_upwards [l.growsPole A,l.growsPole B] with n hl hl'
    exact Register.cut_sup _ ha hl hb hl'
  size_eq {A} ha :=
    (l.cut_pair ha).size_eq ((l.growsPole A).mono fun _ => Register.size_cut _ ha)
  jet_le _ _ _ := l.sheet_zero ▸ le_top
  law ha := l.sheet_law ha

end BSD.P2.Assembly.Lab

end OAI.NumberTheory.BirchSwinnertonDyer
