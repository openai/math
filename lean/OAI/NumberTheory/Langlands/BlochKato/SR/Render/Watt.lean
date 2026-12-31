module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Render.SmallLoss
public import OAI.NumberTheory.Langlands.BlochKato.SR.Loud
public import OAI.NumberTheory.Langlands.BlochKato.SR.Quiet
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# A word-level criterion for faithfulness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Render

open Langlands

variable (r : Render a) (i : T.I)

abbrev prev := T.keep r.o i a

/-- Split cost identity. -/
structure Printed : Prop where
  cont b : Continuous (r.tune b i)
  dom b x : r.engage i x ∈ ((r.score i).side b).dom ↔ x ∈ ((r.prev i).side b).dom
  val b x : x ∈ ((r.prev i).side b).dom →
    (r.score i).side b (r.engage i x) = (r.prev i).side b x + r.tune b i x

def power (u v : ℝ) (d : r.Tag) :=
  r.charge u v d + (u+v) * T.dust i

/-- Pin-cost bounds. -/
def Wired : Prop :=
  ∀ b, r.Loads i ((r.score i).side b)
    (r.power i (if b then 0 else 1) (if b then 1 else 0))

lemma power_add (u v d) :
    r.power i u v d = u * r.power i 1 0 d + v * r.power i 0 1 d := by
  rcases d with (⟨b,_⟩|(_|_))
  · cases b <;> simp [power,charge] <;> ring
  all_goals simp [power,charge]; ring

variable {r i}

lemma Printed.side (h : r.Printed i) (b) :
    Switch ((r.prev i).side b) ((r.desk i).side b) (r.tune b i) := by
  rw [desk,bump_side]
  refine ⟨rfl,Concave.perturb_apply _ (h.cont b) ?_⟩
  have c := ((r.prev i).side b).concave
  refine ⟨c.1,?_⟩
  intro x hx y hy t t₀ t₁
  dsimp only
  rw [← h.val b x hx, ← h.val b y hy, ← h.val _ _ (c.1 hx hy t₀ t₁),
    (r.engage_iso i).interp]
  exact ((r.score i).side b).concave.2 ((h.dom ..).mpr hx) ((h.dom ..).mpr hy) t₀ t₁


lemma Wired.mix (w : r.Wired i) {u v} (hu : 0 < u) (hv : 0 < v) :
    r.Loads i ((r.score i).mix u v) (r.power i u v) := by
  intro d p x hx
  obtain ⟨a,ha⟩ := w false d p x hx.1
  obtain ⟨b,hb⟩ := w true d p x hx.2
  refine ⟨⟨a,b⟩, ?_⟩
  simp only [DegreePair.side_false,DegreePair.side_true,Bool.false_eq_true, ↓reduceIte] at ha hb
  rw [DegreePair.mix_apply _ hu hv,DegreePair.mix_apply _ hu hv,power_add]
  linear_combination u * ha + v * hb


lemma Printed.desk_dom (h : r.Printed i) (b x) :
    r.engage i x ∈ ((r.score i).side b).dom ↔ x ∈ ((r.desk i).side b).dom := by
  rw [(h.side b).dom,h.dom]

lemma Printed.desk_val (h : r.Printed i) (b x) (hx : x ∈ ((r.desk i).side b).dom) :
    (r.score i).side b (r.engage i x) = (r.desk i).side b x := by
  rw [(h.side b).val]
  rw [(h.side b).dom] at hx
  exact h.val b x hx


lemma faithful (hr : T.Running)
    (net : ∀ᶠ i in T.U.f, r.Printed i ∧ r.Wired i) :
    r.Faithful := by
  have bd (u v) :
      Tendsto (fun i => ∑ d, r.power i u v d ^ 2) T.U.f (𝓝 (r.tax u v)) := by
    apply r.total_limit u v (errors := fun i _ => (u+v)*T.dust i)
    intro _
    simpa using hr.dust_small.const_mul (u+v)
  have side (b : Bool) :
      Taxed T.U r.engage (fun i => (r.score i).side b) (fun i => (r.desk i).side b)
        (r.tax (if b then 0 else 1) (if b then 1 else 0)) := by
    refine ⟨_,bd _ _,?_⟩
    filter_upwards [net] with i h
    let := hr.split i
    exact (h.2 b).restricts _ (h.1.desk_dom b) (h.1.desk_val b)
  refine ⟨net.mono (fun _ h => ⟨h.1.side false,h.1.side true⟩), side false, side true, ?_⟩
  intro u v hu hv
  refine ⟨_,bd _ _,?_⟩
  filter_upwards [net] with i h
  let := hr.split i
  apply (h.2.mix hu hv).restricts
  · exact fun x => and_congr (h.1.desk_dom false x) (h.1.desk_dom true x)
  · intro x hx
    rw [DegreePair.mix_apply _ hu hv,DegreePair.mix_apply _ hu hv]
    exact congrArg₂ (· + ·) (congrArg (u * ·) (h.1.desk_val false x hx.1))
      (congrArg (v * ·) (h.1.desk_val true x hx.2))

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
