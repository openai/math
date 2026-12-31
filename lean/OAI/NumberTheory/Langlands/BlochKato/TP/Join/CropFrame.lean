module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Average
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.RawGrid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Crops to frames

Capture raw subobjects as slices in the ranked UL. Apply to cropped twists.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Twist Script Filter

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {U : UFrame I}

section

variable {P : Type} [SemilatticeSup P] [Nonempty P]
  {a : ∀ i, Raw (C i) P} {g : Grid (U.ranked C).cat P}
  (c : Raw.Coding a g)

def Captured (x : ∀ i, Sb (a i).Y) (s : g.Slice) : Prop :=
  ∀ᶠ p in atTop, ∃ y,
    g.send ((U.ranked C).sub (g.obj p) y) = s ∧
      ∀ᶠ i in U.f, (c.out p i).push (y i) = x i

namespace Captured

variable {c} {x y : ∀ i, Sb (a i).Y} {s t : g.Slice}

theorem of {p} (z) (hs : g.send ((U.ranked C).sub (g.obj p) z) = s)
    (h : ∀ᶠ i in U.f, (c.out p i).push (z i) = x i) :
    Captured c x s := by
  filter_upwards [eventually_ge_atTop p] with q k
  obtain ⟨f,e,hf⟩ := c.map k
  refine ⟨fun i => (f i).push (z i), ?_, ?_⟩
  · rw [ULPlan.sub_push, e, g.send_push_inc, hs]
  · filter_upwards [h,hf] with i hi ei
    rw [← Mor.seq_push, ei, hi]

theorem piece (c : Raw.Coding a g) (p) :
    Captured c (fun i => (a i).w p) (g.piece p) := by
  refine of (p := p) (fun _ => ⊤) ?_ ?_
  · rw [ULPlan.sub_top, g.send_top]
  · exact (c.onto p).mono fun _ hi => (Mor.push_top _).trans hi.2

theorem bot (c : Raw.Coding a g) : Captured c (fun _ => ⊥) ⊥ := by
  refine Eventually.of_forall fun p => ⟨fun _ => ⊥, ?_, ?_⟩
  · rw [ULPlan.sub_bot, g.send_bot]
  · exact Eventually.of_forall fun _ => Mor.push_bot _

theorem exists_of_le (c : Raw.Coding a g) (p) (h : ∀ᶠ i in U.f, x i ≤ (a i).w p) :
    ∃ s, Captured c x s := by
  refine ⟨_,of (fun i => (c.out p i).pull (x i)) rfl ?_⟩
  filter_upwards [c.onto p,h] with i hi he
  simp [Mor.push_pull,hi.2,he]

theorem sup (h : Captured c x s) (k : Captured c y t) :
    Captured c (fun i => x i ⊔ y i) (s ⊔ t) := by
  filter_upwards [h,k] with p ⟨u,e,hu⟩ ⟨v,d,hv⟩
  refine ⟨fun i => u i ⊔ v i, ?_, ?_⟩
  · rw [ULPlan.sub_sup, g.send_sup, e,d]
  · filter_upwards [hu,hv] with i hi di
    rw [Mor.push_sup,hi,di]

theorem inf (h : Captured c x s) (k : Captured c y t) :
    Captured c (fun i => x i ⊓ y i) (s ⊓ t) := by
  filter_upwards [h,k] with p ⟨u,e,hu⟩ ⟨v,d,hv⟩
  refine ⟨fun i => u i ⊓ v i, ?_, ?_⟩
  · rw [ULPlan.sub_inf, g.send_inf, e,d]
  · filter_upwards [hu,hv,c.onto p] with i hi di he
    rw [he.1.push_inf,hi,di]

theorem mono (h : Captured c x s) (k : Captured c y t) (l : ∀ᶠ i in U.f, x i ≤ y i) :
    s ≤ t := by
  obtain ⟨p,⟨u,e,hu⟩,v,d,hv⟩ := (Eventually.and h k).exists
  rw [← e, ← d, g.send_le_send]
  apply ULPlan.sub_mono_ae
  filter_upwards [hu,hv,c.onto p,l] with i hi di he li
  exact he.1.push_le_push.mp (by rwa [hi,di])

theorem eq (h : Captured c x s) (k : Captured c y t) (l : ∀ᶠ i in U.f, x i = y i) :
    s = t :=
  (h.mono k (l.mono fun _ hi => hi.le)).antisymm (k.mono h (l.mono fun _ hi => hi.ge))

theorem rank (h : Captured c x s) :
    Tendsto (fun i => rk (x i)) U.f (nhds s.rank) := by
  obtain ⟨p,u,e,hu⟩ := Eventually.exists h
  rw [← e, g.rank_send]
  apply ((U.ranked_transfers C).sb _ _).congr'
  filter_upwards [hu,c.onto p] with i hi he
  rw [← hi, rk_push he.1, Sb.rk_eq]

theorem term {μ : Type} {b : ∀ i, Base μ × Tw μ → Sb (a i).Y}
    {w : Base μ × Tw μ → g.Slice} (h : ∀ z, Captured c (fun i => b i z) (w z))
    (d : Term μ) :
    Captured c (fun i => d.eval (b i)) (d.eval w) := by
  induction d with
  | box => exact h _
  | bot => exact bot _
  | sup _ _ ih ik => exact ih.sup ik
  | inf _ _ ih ik => exact ih.inf ik

end Captured
end

theorem Crop.frame {A : Anch} {μ : Type} {q : ∀ i, Raw (C i) (Context A μ)}
    (c : Crop U q) (snd : Raw.Sound U vol q) :
    Nonempty (Frame snd.grid 1) := by
  have h (z) : ∃ s, Captured snd.coding (fun i => c.box i z) s :=
    Captured.exists_of_le _ _ (c.bound z.1 z.2)
  choose box hb using h
  exact ⟨{
    rect := {
      length _ := by rw [one_mul, snd.len_eq]
      inf := snd.meet
    }
    box := box
    empty p := (hb _).eq (.piece _ _) (c.empty p)
    anchor p t a := by
      rw [one_mul]
      exact tendsto_nhds_unique
        ((hb _).inf (.piece _ _)).rank
        (tendsto_const_nhds.congr' ((c.anchor p t a).mono fun _ e => e.symm))
    obey h := (Captured.term hb _).mono (Captured.term hb _) (c.obey h)
  }⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
