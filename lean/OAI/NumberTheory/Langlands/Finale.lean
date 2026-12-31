module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arco
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Warm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Refrain
import OAI.CategoryTheory.Langlands.SaturatedDown
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-! Warmth and harmonic accompaniment. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
  {X Y : N} {s : Soundcheck p S F}

namespace Soundcheck

open Jensen Rack BLine Set Filter Topology

variable [Subsingleton (Eval C)] [NatTransferWorks.{0,0}]
  {x : S.pred X} {a : K p → Sb (gen C (F X))} {f : Film p S F}

lemma Plays.arco (h : s.Plays x a) (vS : s.Valid) : Arco s.toMixer a :=
  ⟨h.mood,_,fun _ hz => h.rank vS hz⟩

/-- A constant generic cut moves. -/
lemma Has.static (vS : s.Valid) (y : Sb (gen C (F X)))
    (hs : ∀ i, y = (s.still i).genCut x) :
    s.Has x :=
  ⟨fun _ => y,hs,(Arco.const vS.toValid y).mood⟩

lemma Shows.refrain (h : s.Shows f) (vS : s.Valid) {U g} (w : s.watch U g) : f.Refrain U g := by
  intro V sub ho d hd X x
  exact ((h x).arco vS).mark vS.toValid w sub ho hd

omit [LengthComplete C] [GenericKit.{0}] [TensorMeasured (FG C)] [NatTransferWorks.{0,0}] in
lemma _root_.OAI.NumberTheory.Langlands.Jensen.MarkW.cont {A : FB C} {U : Set (BLine (K p))} {g} {d : ℝ}
    {x : K p → Sb (win d A)} (h : MarkW U g (d := fun _ => d) x)
    (ho : IsOpen U) {z} (hz : pt z ∈ U) : ContinuousAt x z := by
  rcases le_total d 0 with w|w
  · exact (continuousAt_const (y := x z)).congr (Eventually.of_forall fun _ => sb_win_nonpos w ..)
  have wd := Height.const (U := U) w
  have k := (MarkW.const (U := U) (g := g) (x z))
  have c : ContinuousAt (fun u => dist (x u) (x z)) z := by
    simp only [dist_eq_rdist,rdist,gap]
    exact (((h.signed .neg).cont_rank ho wd hz).sub
      (((h.signed _).inf (k.signed _) ho wd).cont_rank ho wd hz)).add
      (continuousAt_const.sub (((k.signed _).inf (h.signed _) ho wd).cont_rank ho wd hz))
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa using c.tendsto)

lemma Shows.warm (h : s.Shows f) (vS : s.Valid) : f.Warm := by
  obtain ⟨g,w⟩ := vS.some_watch
  constructor
  · intro X x d z hz
    apply ContinuousAt.continuousWithinAt
    rcases le_total d 0 with hd|hd
    · exact (continuousAt_const (y := f.cut z d x)).congr
        (Eventually.of_forall fun _ => sb_win_nonpos hd ..)
    exact (h.refrain vS w Subset.rfl (isOpen_punct _) (Height.const hd) x).cont
      (isOpen_punct _) (pt_mem_punct.mpr hz)
  · intro X x y U ho hu d hd hn
    have wd : Height U d := ⟨hd,hn⟩
    have m := h.refrain vS w hu ho wd x
    have n := (Arco.const vS.toValid y).mark vS.toValid w hu ho wd
    have g := (vS.on w).mono hu
    have eq : (fun z => -f.ink x y z (d z)) = (fun z =>
        rk (f.cut z (d z) x ⊔ genRed (d z) y) +
        -(rk (f.cut z (d z) x) + rk (genRed (d z) y))) := by
      funext z
      rw [Film.ink, ← rk_sup_add_rk_inf]
      ring
    rw [eq]
    exact (((m.signed _).sup (n.signed _) ho wd).rank ho g wd).add
      ((m.rank ho g wd).add (n.rank ho g wd)).neg.wpshOn
  · intro X x y _ b ha z hz
    choose Z good high large using ha
    have peaks : Peaks Z := ⟨good,fun _ => ⟨_,high _⟩⟩
    have q i : gap (f.genCut (Z i) x) y ≤ rk x - b :=
      sub_le_sub ((h x).rank vS (good i)).le (large i)
    have t := ((h x).arco vS).sustain (.const vS.toValid y) vS.toValid peaks _ q z hz
    rw [gap, (h x).rank vS hz] at t
    exact (sub_le_sub_iff_left _).mp t

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
