module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Sections
import OAI.NumberTheory.Langlands.BlochKato.Section.Euler
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Hilbert difference in two widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

open Filter Topology

variable {D : DivSys} {F : Fam D}

/-- Cash difference. -/
def cash (m n : F.Model) (w : Width) : ℝ :=
  (F.ell w m.val ⊥).toReal - (F.ell w n.val ⊥).toReal

variable [F.Sound] {m n : F.Model}

lemma tendsto_cash (hm : m.FiniteChi) (hn : n.FiniteChi) (h : m.charges = n.charges) :
    Tendsto (cash m n) atTop (𝓝 (m.chi.toReal - n.chi.toReal)) := by
  have g (x : F.Model) (hx : x.FiniteChi) :
      Tendsto (fun w => (x.resid ⊥ ⊤ w).toReal) atTop (𝓝 x.chi.toReal) :=
    (EReal.tendsto_toReal x.chi_ne_top hx).comp x.chi_limit
  refine ((g m hm).sub (g n hn)).congr (fun w => ?_)
  simp only [resid_all,h,cash,EReal.toReal_coe]
  ring

/-- Any iterated limit of cash agrees. -/
lemma iterated_cash (hm : m.FiniteChi) (hn : n.FiniteChi) (h : m.charges = n.charges)
    {α β : Type*} {l : Filter α} {f : Filter β} [f.NeBot]
    (i) {a : α → ℝ} {b : β → ℝ} (ha : Tendsto a l atTop) (hb : Tendsto b f atTop)
    {g : α → ℝ}
    (lim : ∀ᶠ p in l, Tendsto (fun q => cash m n (wp i (a p) (b q))) f (𝓝 (g p))) :
    Tendsto g l (𝓝 (m.chi.toReal - n.chi.toReal)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨w,hw⟩ := eventually_atTop.mp
    ((tendsto_cash hm hn h).eventually (Metric.closedBall_mem_nhds _ (half_pos he)))
  filter_upwards [lim, ha.eventually (eventually_ge_atTop (w i))] with p hp ha
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply Metric.isClosed_closedBall.mem_of_tendsto hp
  filter_upwards [hb.eventually (eventually_ge_atTop (w (!i)))] with q hb
  apply hw
  intro j
  cases i <;> cases j <;> assumption

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Viewer

open Section Fam Model ArithmeticIntersections Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : Space} {ι : Type} {B : Surface G} {A : Slots G ι S} {F : Fam B.D} [Scene F]
  (V : Viewer A F) {P : Post G ι}

lemma ell_box {x} (hx : Apart P x) (ix : x ≤ F.scalar 0) :
    (F.ell P.w x ⊥).toReal =
      (P.box A).size (P.box A).hi - (P.box A).size (V.eval P x) := by
  have d : Apart P (⊥ : F) := by
    obtain ⟨s,t,a,b,c,_,e⟩ := hx
    exact ⟨s,t,a,b,c,fun g _ => map_bot (F.ren g).iso,e⟩
  rw [V.ell hx d ix bot_le, V.eval_bot, ENNReal.toReal_ofReal (Cut.gap_nonneg ..),
    Ivl.gap_eq_size_sub_size (P.box A), inf_eq_right.mpr (V.has P x).2]

lemma cash_box {m n : F.Model} (hm : Apart P m.val) (hn : Apart P n.val)
    (im : m.val ≤ F.scalar 0) (ine : n.val ≤ F.scalar 0) :
    cash m n P.w =
      (P.box A).size (V.eval P n.val) - (P.box A).size (V.eval P m.val) := by
  rw [cash,V.ell_box hm im,V.ell_box hn ine]
  ring

end OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
