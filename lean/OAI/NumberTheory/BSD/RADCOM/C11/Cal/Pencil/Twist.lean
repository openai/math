module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Gain
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy CAL

variable {C : Sheet} {V : C.Ob}

namespace CAL.Mask

lemma project (m : Mask V) (X : Lat V) :
    (X ⊔ m.space) ⊓ mᶜ.space = act mᶜ.p X := by
  have hs : Stable m.p (X ⊔ m.space) := (m.le_space _).trans le_sup_right
  rw [← mᶜ.act_of_stable (m.stable_compl hs), act_sup, m.kills_compl le_rfl, sup_bot_eq]

lemma positive {m : Mask V} {d : Deg (Lat V) ℝ}
    (l : d.Law) (hl : d.Reg m.space) (hr : d.Reg mᶜ.space)
    (e : d.deg m.space + d.deg mᶜ.space = d.deg ⊤) :
    m.Positive d where
  left hx := l.inf hx hl
  right hx := m.project _ ▸ l.inf (l.sup hx hl) hr
  le hx := by
    have h := l.supermod (l.sup hx hl) hr
    rw [project, sup_assoc, cover, sup_top_eq] at h
    linarith only [l.supermod hx hl, h, e]

lemma coe_space (m : Mask V) : (m.space : C.Cut) = m.p.arr.im := by
  change m.p.arr.map V.full = _
  exact Arr.map_full m.p.on.src

end CAL.Mask

namespace Grid

variable [C.Linear KB] {Λ I : Type} (g : Grid V I Λ)

def tint (s : Set Λ) : Mask V where
  p := g.lane s
  idem := g.lane.mul_self s

lemma tint_p (s) : (g.tint s).p = g.lane s := rfl

lemma tint_compl (s) : g.tint sᶜ = (g.tint s)ᶜ :=
  Mask.ext (g.lane.event_compl s)

lemma tint_space (s) : ((g.tint s).space : C.Cut) = g.lane.cut s :=
  (g.tint s).coe_space

lemma tint_inter (s t) : (g.tint (s ∩ t)).space = (g.tint s).space ⊓ (g.tint t).space := by
  ext : 1
  simp [tint_space, g.lane.cut_inter]

@[simp] lemma tint_univ : (g.tint Set.univ).space = ⊤ :=
  Subtype.ext ((g.tint_space _).trans g.lane.cut_univ)

@[simp] lemma tint_empty : (g.tint ∅).space = ⊥ :=
  Subtype.ext ((g.tint_space _).trans g.lane.cut_empty)

lemma tint_mono : Monotone (fun s => (g.tint s).space) := by
  intro s t h
  rw [Subtype.mk_le_mk]
  rw [tint_space, tint_space]
  exact g.lane.cut_mono h

def Zoned (Y : Lat V) : Prop := ∀ f, Stable (g.zone f) Y

variable [C.Length] [Fintype I] [DecidableEq I] (A : Atlas I Λ)

/-- Scalar degree for a test of the section block. -/
abbrev price (X : (1 : Beta).Form I) : Deg (Lat V) ℝ :=
  (g.dLat A).test X

lemma price_deg (X Y) : (g.price A X).deg Y = X.dot ((g.d A).deg Y) := rfl

variable [C.Complete]

def ZonedF (x : V.Flag) : Prop := ∀ t, g.Zoned (cut x t)

variable [C.Ab] [SectionBasic] [Fintype Λ] {X : (1 : Beta).Form I}

lemma section_base : (g.dLat A).EBase where
  inf h k := (g.dFacts A).law.inf h k
  sup h k := (g.dFacts A).law.sup h k
  bot := (g.dFacts A).law.bot
  deg_bot := (g.dFacts A).law.deg_bot
  supermod h k := (g.dFacts A).law.supermod h k
  top := (g.dFacts A).reg_full

lemma price_base (hX : 0 ≤ X) : (g.price A X).EBase :=
  (g.section_base A).test hX

lemma reg_tint (X) (s) : (g.price A X).Reg (g.tint s).space := by
  change (g.d A).Reg _
  rw [tint_space]
  exact (g.dFacts A).reg_lane _

lemma price_top (X) :
    (g.price A X).deg ⊤ = X.dot (∑ l, len (g.lane.cut {l}) • A.cost l) :=
  congrArg X.dot (g.dFacts A).deg_full

lemma price_tint (X) (s : Set Λ) [Fintype s] :
    (g.price A X).deg (g.tint s).space =
      X.dot (∑ l : s, len (g.lane.cut {l.1}) • A.cost l.1) := by
  rw [price_deg, tint_space, (g.dFacts A).deg_lane]

lemma positive_tint (hX : 0 ≤ X) (s) :
    (g.tint s).Positive (g.price A X) := by
  classical
  refine Mask.positive (g.price_base A hX).toLaw (g.reg_tint A X _) ?_ ?_
  · rw [← tint_compl]
    exact g.reg_tint A X _
  rw [← tint_compl, price_tint, price_tint, price_top, ← map_add]
  exact congrArg X.dot (Fintype.sum_subtype_add_sum_subtype (· ∈ s)
    (fun l => len (g.lane.cut {l}) • A.cost l))

/-- The line and cost difference depends only on the mask values,
and the scalar cost difference is the constant `c`. -/
structure UniformTwist (A A' : Atlas I Λ) (X : (1 : Beta).Form I) (c : ℝ)
    {J : Type*} (r : J → Set Λ) : Prop where
  depends (l l') : (∀ j, l ∈ r j ↔ l' ∈ r j) →
    A'.L l - A.L l = A'.L l' - A.L l' ∧
    A'.cost l - A.cost l = A'.cost l' - A.cost l'
  scalar (l) : X.dot (A'.cost l - A.cost l) = c

variable {A} {A' : Atlas I Λ} {J : Type*} {r : J → Set Λ} {c : ℝ}

private lemma twist_constant (tw : UniformTwist A A' X c r)
    {s : Set Λ} (hs : s.Nonempty) (hc : ∀ l ∈ s, ∀ l' ∈ s, ∀ j, l ∈ r j ↔ l' ∈ r j)
    {Y} (hy : (g.price A X).Reg Y) (hz : g.Zoned Y) (hle : Y ≤ (g.tint s).space) :
    (g.price A' X).Reg Y ∧ (g.price A' X).deg Y = (g.price A X).deg Y + c * len Y := by
  obtain ⟨l, hl⟩ := hs
  have k : (Y : C.Cut) ≤ g.lane.cut s := g.tint_space s ▸ hle
  obtain ⟨hy', e⟩ := (g.dFacts A).shift A' hy k hz
    (fun a ha b hb => (tw.depends a b (hc a ha b hb)).1) _
    (fun a ha => (tw.depends a l (hc a ha l hl)).2)
  refine ⟨hy', ?_⟩
  rw [price_deg, price_deg, e, map_add, map_smul, tw.scalar l, mul_comm c]
  rfl

lemma twist_cut (hX : 0 ≤ X) (tw : UniformTwist A A' X c r)
    {Y} (hy : (g.price A X).Reg Y) (hz : g.Zoned Y)
    (hst : ∀ j, Stable (g.tint (r j)).p Y) :
    (g.price A' X).Reg Y ∧ (g.price A' X).deg Y = (g.price A X).deg Y + c * len Y := by
  obtain ⟨s, hle⟩ : ∃ s, Y ≤ (g.tint s).space := ⟨Set.univ, by simp⟩
  induction s using WellFoundedLT.induction generalizing Y with
  | _ s ih =>
    rcases Set.eq_empty_or_nonempty s with rfl | hs
    · rw [tint_empty, le_bot_iff] at hle
      subst Y
      exact ⟨(g.price_base A' hX).bot, by rw [(g.price_base A' hX).deg_bot,
        (g.price_base A hX).deg_bot, len_bot_eq, mul_zero, zero_add]⟩
    by_cases hc : ∀ a ∈ s, ∀ b ∈ s, ∀ j, a ∈ r j → b ∈ r j
    · exact twist_constant g tw hs
        (fun a ha b hb j => ⟨hc a ha b hb j, hc b hb a ha j⟩) hy hz hle
    push Not at hc
    obtain ⟨a,ha,b,hb,j,haj,hbj⟩ := hc
    have step (t : Set Λ) (ht : s ∩ t ⊂ s) :=
      ih _ ht ((g.positive_tint A hX t).left hy)
        (fun f => (hz f).inf ((g.tint t).stable_space (g.commute_B ..)))
        (fun i => (hst i).inf ((g.tint t).stable_space (g.commute_B ..)))
        (by rw [tint_inter]; exact inf_le_inf hle le_rfl)
    obtain ⟨hl,el⟩ := step (r j) ⟨Set.inter_subset_left, fun h => hbj (h hb).2⟩
    obtain ⟨hr,er⟩ := step (r j)ᶜ ⟨Set.inter_subset_left, fun h => (h ha).2 haj⟩
    rw [tint_compl] at hr er
    let m := g.tint (r j)
    have k := m.of_stable (hst j)
    have hy' : (g.price A' X).Reg Y := (congrArg (g.price A' X).Reg k).mp
      ((g.price_base A' hX).sup hl hr)
    have len' : len Y = len (Y ⊓ m.space) + len (Y ⊓ mᶜ.space) :=
      (congrArg len k).symm.trans (len_pair (m.disjoint_of_le inf_le_right inf_le_right))
    refine ⟨hy', ?_⟩
    rw [(g.positive_tint A hX _).eq_of_stable (g.price_base A hX).toLaw hy (hst j),
      (g.positive_tint A' hX _).eq_of_stable (g.price_base A' hX).toLaw hy' (hst j),
      el, er, len', mul_add]
    exact add_add_add_comm ..

lemma twist_flag (hX : 0 ≤ X) (tw : UniformTwist A A' X c r)
    {x} (hx : (g.price A X).FinReg x) (hz : g.ZonedF x)
    (hst : ∀ j, StableF (g.tint (r j)).p x) :
    (g.price A' X).FinReg x ∧ (g.price A' X).fd x = (g.price A X).fd x + c * len x := by
  have h t := g.twist_cut hX tw (hx.reg t) (hz t) (fun j => hst j t)
  have k := (g.twist_cut hX tw hx.top (fun _ => le_top) (fun _ => le_top)).2
  refine ⟨⟨hx.simple, fun t => (h t).1⟩, ?_⟩
  rw [← ((g.price_base A hX).adm hx).shift_fd, Deg.fd, Deg.fd]
  refine congrArg (MeasureTheory.integral _) (funext fun t => ?_)
  simp only [Deg.slab, Deg.deg_shift, k, (h t).2]

lemma zero_flag (X) {x : V.Flag} (hx : Simple x) (hs : ∀ a, StableF (g.σ a) x) :
    (g.price 0 X).FinReg x ∧ (g.price 0 X).fd x = 0 := by
  have h (t) := g.d_zero (show (cut x t).val ≤ V.full from (cut x t).property)
    (fun a => hs a t)
  refine ⟨⟨hx, fun t => (h t).1⟩, ?_⟩
  have e (t) : (g.price 0 X).deg (cut x t) = 0 := by rw [price_deg, (h t).2, map_zero]
  simp [Deg.fd, Deg.slab, e, price_top]

lemma top_of_zero (h : ∀ l, X.dot (A.cost l) = 0) :
    (g.price A X).deg ⊤ = 0 := by
  simp [price_top, map_sum, h]

lemma deg_nonpos_of_zero (hX : 0 ≤ X) (h : ∀ l, X.dot (A.cost l) = 0)
    {Y} (hy : (g.price A X).Reg Y) :
    (g.price A X).deg Y ≤ 0 := by
  simpa only [mul_zero, price_deg] using (g.dFacts A).bound hy hX (fun l => (h l).le)

lemma price_nonpos (hX : 0 ≤ X) (h : ∀ l, X.dot (A.cost l) = 0)
    {x} (hx : (g.price A X).FinReg x) :
    (g.price A X).fd x ≤ 0 := by
  refine MeasureTheory.integral_nonpos fun t => ?_
  simpa only [Pi.zero_apply, Deg.slab, g.top_of_zero h, ite_self, sub_zero] using
    g.deg_nonpos_of_zero hX h (hx.reg t)

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
