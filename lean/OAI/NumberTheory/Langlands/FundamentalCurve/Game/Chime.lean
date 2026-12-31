module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Gap
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Hue
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology
import OAI.NumberTheory.Langlands.BracketMarks
import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOrders
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Unary good unit comparison between chart and pool depths
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context HeckeLFunctions.Align Sites TopologicalSpace
open scoped CompactlySupported

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
variable {g : Game G k} {σ : Scores A g.R}
local notation "C" => free G.Z 1

@[expose] public section

/-- Lower/upper slack criterion relating unary chart and pool units. -/
structure Chime (g : Game G k) (σ : Scores A g.R) : Prop where
  law : (g.xOrders σ).Law
  find {s} {p q : C_c(G.Pt, ℝ)} (h : Gap s p q) (hp : 0 ≤ p) :
    ∃ (a : (g.origin (C)).base.unop) (u : g.Rˣ), g.read (c := C) 1 a = u ∧
      σ.Sounds u p q ∧ Stamp (g.xOrders σ) (g.origin (C)) s a p q
  stamp {s} {p q r t : C_c(G.Pt, ℝ)}
    (h : Gap s p r) (k : Gap s r t) (l : Gap s t q) (hp : 0 ≤ p)
    (a : (g.origin (C)).base.unop) (u : g.Rˣ) :
    g.read (c := C) 1 a = u → σ.Sounds u r t → Stamp (g.xOrders σ) (g.origin (C)) s a p q

end


variable [G.Top] [σ.Play g.model]
variable (hl : (g.stage (free G.Z 1)).Localizes 1 σ)
include hl

lemma ord_one (F) :
    ((g.single σ).ord F).on (g.origin (C)) = (g.stage (C)).unaryIdeal 1 σ F :=
  (g.stage (C)).stackEq_origin _ (fun w => hl.rowMap_unaryIdeal w F)

variable (fr : (g.single σ).Fracs)
include fr
variable {s : Compacts G.Pt} {p q : C_c(G.Pt, ℝ)}

/-- Bounds from a gate whose lower depth has slack. -/
lemma gate_stamp (h : Gap s p q) (hp : 0 ≤ p) {F}
    (e : (Pattern.bulge s p).Envelope F) {a : (g.origin (C)).base.unop}
    (hg : (g.stage (C)).Gate 1 σ F (.bulge s q) a) :
    Stamp (g.xOrders σ) (g.origin (C)) s a p q := by
  have a1 : a ∈ ((g.single σ).ord (.bulge s p)).on (g.origin (C)) := by
    rw [ord_one hl]
    exact Shadow.Stage.pass_mem (hg.pass e)
  have a2 : ∀ y ∈ ((g.single σ).ord (.bulge s q)).on (g.origin (C)), a ∣ y := by
    rw [ord_one hl]
    exact fun _ => hl.dvd_of_mem hg
  have hpch := fr.patch_le_basic a2
  rw [Pattern.foot_bulge h.right] at hpch
  obtain ⟨v,hv⟩ : IsUnit ((g.xOrders σ).inc s _ a) := Reg.inc_unit hpch
  refine ⟨v,hv,?_,fr.upper_bound h.right (hp.trans h.le) a2 ?_⟩
  · rw [hv]; exact fr.lower_bound h.left hp a1
  · rw [← hv]; simp

public theorem chime : g.Chime σ where
  law := fr.orders_law
  find {s p q} h hp := by
    obtain ⟨r,h₁,h₂⟩ := h.middle
    obtain ⟨a,ha⟩ := hl.gate (h₁.envelope hp).cutoff (h₂.envelope (hp.trans h₁.le))
    obtain ⟨u,eu,hu,ku⟩ := ha.2
    have st : σ.Strict ↑u := eu ▸ hl.strict a
    refine ⟨a,u,eu,⟨⟨st.rat,?_,fun v _ => st.ok v⟩,
      ⟨(σ.unit u).rat st.rat,?_,ku⟩⟩,
      gate_stamp hl fr h hp (h₁.envelope hp) ha⟩
    · intro x
      rw [← eu]
      exact (EReal.coe_le_coe_iff.mpr
        ((h₁.le x).trans (le_max_left ..))).trans (ha.1 x)
    · intro x
      simpa only [Pi.neg_apply,EReal.coe_neg,
        Pattern.bulge_of_nonneg s (hp.trans h.le)] using hu x
  stamp h k l hp a u e d := by
    apply gate_stamp hl fr (h.trans (k.trans l)) hp (h.envelope hp)
    have dq := d.adjust le_rfl l.le
    refine ⟨?_,u,e,?_,dq.2.wand⟩
    · intro x
      rw [Pattern.bulge_of_nonneg _ (hp.trans h.le)]
      erw [e]
      exact d.1.depth x
    · intro x
      rw [Pattern.bulge_of_nonneg _ (hp.trans (h.trans (k.trans l)).le), ← EReal.coe_neg]
      exact dq.2.depth x

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
