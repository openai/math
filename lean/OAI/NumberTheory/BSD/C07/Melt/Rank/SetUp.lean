module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Leg
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Couple
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Twin
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep

/-!
# Matching marker setting

Geometry to match coupled widths to those of the scene at a
single trial or a pair.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank
open Trial

variable {κ η : Type}

namespace Leg
variable (L : Leg κ)

abbrev set₁ (a₀ : κ → ℚ) := oneSet L.r L.i a₀
abbrev c₁ : Unit → ℚ := fun _ => L.d.cq
abbrev c₁' : Unit → ℚ := fun _ => L.d.hotCQ

abbrev diag := L.r.diag L.d.a L.d.c

lemma parts : FParts₂ L.r.base L.r.probe L.r.scope :=
  .of_disjoint L.r.disj

variable (b : Bool) (L' : Leg κ)

abbrev c₂ := lead b L.d.cq L'.d.cq
abbrev c₂' := lead b L.d.hotCQ L'.d.cq

end Leg

variable [RFClosed] {S : ArithSys} {E : Geo} [Finite κ] [Finite η]

namespace Scene

variable (s : Scene S E κ) (L L' : Leg κ)

abbrev C (f : SetUp κ η) := f.run s.T s.B s.w

lemma hot_step : AxisStep L.i s.a (s.hot L) :=
  fun _ hi => (L.d.hot_of_ne hi s.a).symm

lemma hot_self : s.hot L L.i = L.d.hotAQ := L.d.hot_self ..

/-- One active (though potentially among more), with the right
markers and widths in the coupled system. -/
structure Active (f : SetUp κ η) (b : η) (c c' : η → ℚ) : Prop where
  valid : (s.C f).Valid
  base : (s.C f).Fit s.a c
  y : L.r.y ∈ f.Y
  v : f.view.e ⟨L.r.y, y⟩ = L.i
  z : (f.z b).val = L.r.z
  va : s.a L.i = L.d.aq
  hz : c b = L.d.cq
  hz' : c' b = L.d.hotCQ
  step : AxisStep b c c'

namespace Active

variable {s L} {f : SetUp κ η} {b : η} {c c' : η → ℚ}
  (h : s.Active L f b c c')

include h

lemma mid : (s.C f).Fit (s.hot L) c := by
  classical
  refine ⟨?_, h.base.horiz⟩
  have hv : f.view.Fit _ := h.base.vert.update ⟨L.r.y, h.y⟩ L.d.hotAQ_pos
  rw [h.v] at hv
  exact hv

lemma high : (s.C f).Fit (s.hot L) c' := by
  refine ⟨h.mid.vert, fun j => ?_⟩
  rcases eq_or_ne j b with rfl | ne
  · rw [h.hz']
    exact L.d.hotCQ_pos
  rw [← h.step j ne]
  exact h.base.horiz _

lemma wt_y :
    (s.C f).wt (s.hot L) c - (s.C f).wt s.a c = L.r.inkY L.d := by
  rw [Coupled.wt, Coupled.wt, add_sub_add_right_eq_sub]
  have hy : AxisStep (f.view.e ⟨L.r.y, h.y⟩) s.a (s.hot L) := by rw [h.v]; exact s.hot_step L
  have e := (hy.comp f.view.e.injective).diagW_sub
  rw [Function.comp_apply, Function.comp_apply, h.v, hot_self, h.va] at e
  exact e

lemma wt_z :
    (s.C f).wt (s.hot L) c' - (s.C f).wt (s.hot L) c = L.r.inkZ L.d := by
  rw [Coupled.wt, Coupled.wt, add_sub_add_left_eq_sub]
  have e := (h.step.comp_symm f.z).diagW_sub
  rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply, h.z,
    h.hz, h.hz'] at e
  exact e

lemma wt :
    (s.C f).wt (s.hot L) c' - (s.C f).wt s.a c = L.r.inkY L.d + L.r.inkZ L.d := by
  rw [add_comm, ← h.wt_y, ← h.wt_z, sub_add_sub_cancel]

/-- Used at a paired trial, `V` also including the spectator probe. -/
lemma plus {V V' : Width} (he : V' - V = L.r.inkP) :
    ((s.C f).wt (s.hot L) c' + V') - ((s.C f).wt s.a c + V) =
      L.high - L.start := by
  rw [add_sub_add_comm, he, h.wt]
  exact L.r.ink_all _

end Active

section Solo

abbrev Solo (a₀ : κ → ℚ) :=
  s.Active L (L.set₁ a₀) () L.c₁ L.c₁'

lemma wt₁ (a₀ a : κ → ℚ) (c : Unit → ℚ) :
    (s.C (L.set₁ a₀)).wt a c = L.r.diag (a L.i) (c ()) := by
  rw [Coupled.wt, Rig.diag_rat]
  exact congrArg₂ (· + ·) (View.wt_one ..) (diagW_singleton _)

variable {s L} {a₀ : κ → ℚ}

lemma solo {m : PktMode} {c K : ℝ}
    (h : s.T.Valid m c K) (ha : ∀ k, 0 < s.a k)
    (hi : s.a L.i = L.d.aq) (hf : ∀ k ≠ L.i, s.a k = a₀ k) :
    s.Solo L a₀ where
  valid := {
    packet := ⟨_,_,_,h.pkt⟩
    marker := h.marks
    view := View.valid_one L.r.color_y L.r.div_y (fun k hk => hf k hk ▸ ha k)
    geo := rfl
    uni := show Uniform {L.r.z} .E by simp [Uniform, AllDiv]
    parts := show FParts₂ {L.r.y} {L.r.z} L.r.base by
      constructor <;> simp [Rig.base]
  }
  base := ⟨View.fit_one ha hf, fun _ => L.d.cq_pos⟩
  y := Finset.mem_singleton_self _
  v := rfl
  z := Finset.mem_singleton.mp ((L.set₁ a₀).z ()).property
  va := hi
  hz := rfl
  hz' := rfl
  step := by intro j hj; cases j; exact (hj rfl).elim

namespace Solo
variable (h : s.Solo L a₀)
include h

lemma width : (s.C (L.set₁ a₀)).wt s.a L.c₁ = L.diag := by
  rw [wt₁, h.va]
  rfl

set_option linter.unusedSectionVars false in
lemma width' : (s.C (L.set₁ a₀)).wt (s.hot L) L.c₁' = L.r.highB L.d := by
  rw [wt₁, hot_self]
  rfl

lemma widths {a c : ℚ} (ha : 0 < a) (hc : 0 < c) :
    ∃ b : κ → ℚ,
      (s.C (L.set₁ a₀)).Fit b (fun _ => c) ∧ b L.i = a ∧
      (s.C (L.set₁ a₀)).wt b (fun _ => c) = L.r.diag a c := by
  let b := (s.C (L.set₁ a₀)).view.fill (fun _ => a)
  have e : b L.i = a := (s.C (L.set₁ a₀)).view.fill_e (fun _ => a) ⟨_, h.y⟩
  exact ⟨b, ⟨h.valid.view.fit_fill (fun _ => ha), fun _ => hc⟩, e,
    by rw [wt₁, e]⟩

end Solo
end Solo

structure Pairing (v K : ℝ) : Prop where
  valid : s.T.Valid .full v K
  pos : ∀ k, 0 < s.a k
  ne : L.i ≠ L'.i
  left : s.a L.i = L.d.aq
  right : s.a L'.i = L'.d.aq
  twin : Twin L.r L'.r

namespace Pairing

variable {s L L'} {v K : ℝ} (h : s.Pairing L L' v K)

abbrev set₂ : SetUp κ Bool :=
  ⟨{L.r.y, L'.r.y}, {L.r.z, L'.r.z}, L.r.base ∪ L'.r.base,
    h.twin.view h.ne s.a, h.twin.z⟩

abbrev couple := s.C h.set₂

lemma ok : h.couple.Valid where
  packet := ⟨_,_,_,h.valid.pkt⟩
  marker := h.valid.marks
  view := h.twin.valid h.ne s.a h.pos
  geo := rfl
  uni := Twin.uniform_z _ _
  parts := h.twin.axes

lemma wt (a : κ → ℚ) (c : Bool → ℚ) :
    h.couple.wt a c = L.r.diag (a L.i) (c false) + L'.r.diag (a L'.i) (c true) :=
  h.twin.width h.ne s.a ..

lemma width :
    h.couple.wt s.a (L.c₂ false L') = L.diag + L'.diag := by
  rw [h.wt, h.left, h.right]
  rfl

lemma base : h.couple.Fit s.a (L.c₂ false L') :=
  ⟨⟨h.pos, fun _ _ => rfl⟩, vec_pos L.d.cq_pos L'.d.cq_pos⟩

lemma active :
    s.Active L h.set₂ false (L.c₂ false L') (L.c₂' false L') where
  valid := h.ok
  base := h.base
  y := Finset.mem_insert_self ..
  v := h.twin.e_left h.ne s.a ..
  z := rfl
  va := h.left
  hz := rfl
  hz' := rfl
  step := by
    rintro (_ | _) hn
    · exact (hn rfl).elim
    · rfl

lemma active' :
    s.Active L' h.set₂ true (L'.c₂ true L) (L'.c₂' true L) where
  valid := h.ok
  base := h.base
  y := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  v := h.twin.e_right h.ne s.a ..
  z := rfl
  va := h.right
  hz := rfl
  hz' := rfl
  step := by
    rintro (_ | _) hn
    · rfl
    · exact (hn rfl).elim

lemma widths {x y c d : ℚ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hd : 0 < d) :
    ∃ b : κ → ℚ,
      h.couple.Fit b (vec c d) ∧ b L.i = x ∧ b L'.i = y ∧
      h.couple.wt b (vec c d) = L.r.diag x c + L'.r.diag y d := by
  obtain ⟨b,hb,hi,hj,hk⟩ := h.twin.widths h.ne s.a hx hy h.pos
  refine ⟨b, ⟨⟨hb,hk⟩, vec_pos hc hd⟩, hi, hj, ?_⟩
  rw [h.wt, hi, hj]

lemma start :
    L.start + L'.start =
      h.couple.wt s.a (L.c₂ false L') + (L.r.shaft + L'.r.shaft) := by
  rw [h.width]
  exact add_add_add_comm ..

end Pairing
end Scene
end OAI.NumberTheory.BSD.C07.Rank
