module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Prep
public import OAI.NumberTheory.Langlands.DisplayAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Corel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Precompose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.SplitSlot
import OAI.NumberTheory.Langlands.Wires.Free
import Mathlib.Tactic.LinearCombination

/-!
# Preparation via K±
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {X Y Z : B.N} {d ε : ℝ}

open scoped Topology

/-- Denseness of a test set for formula lengths. -/
def Probes (P : Pod B D) (x : a.Ends ℕ) : Prop :=
  ∀ z : a.End, ∃ W : UFrame ℕ, ∀ {d X} (f : Form P X d),
    Tendsto (fun n => rk (f.spot (x n))) W.f (𝓝 (rk (f.spot z)))

lemma exists_probes (sep : Separable a P) : ∃ x : a.Ends ℕ, Probes P x := by
  obtain ⟨x,hx⟩ := sep
  refine ⟨x, fun z => ?_⟩
  obtain ⟨W,hW⟩ := hx z z.2
  refine ⟨W, fun f => ?_⟩
  simp only [Form.spot_length, Form.bill_paid]
  exact (hW _ f.charges.poly _).sub (hW _ f.M.poly _)

namespace Form

variable (f : Form P (bip X Y) d) (m : B.W.Mat Y X)

/-- Precompose with m. -/
private def feed := f.pull (Y := bip X Y)
  (((Ink.neu (@fst _ Y Y)).seq (.const m)).pair (.neu snd))

private lemma pre (z : D.Pt) :
    Pre (B.W.eval d) (f.spot z) ((feed f m).spot z) (B.W.coeff m d) := by
  intro u v
  rw [spot, feed, val_pull]
  erw [Mor.mem_pull, Reading.co_pair, Reading.co_seq, Reading.co_neu,
    Reading.co_neu, Mor.seq_apply, AF.fst_pair, AF.snd_pair]
  rfl

private lemma column_feed (h : Column a f ε) : Column a (feed f m) (5 * ε) := by
  rw [show 5 * ε = ε + 2 * (2 * ε) by ring]
  apply Slack.column
  · intro z y
    simp only [feed, bill_pull]
    linear_combination h.flat.bill z y
  · exact fun z => (f.pre m z).almost (h.almost z)

lemma normalize (g : Form P Y d) (sep : Separable a P) (h : Prepares a f g ε) :
    ∃ j : Form P (bip Y Y) d, Prepares a j g (5 * ε) := by
  obtain ⟨x,hx⟩ := exists_probes sep
  have bd := B.W.depthBounded
  obtain ⟨n,hn⟩ := mds_quot (W := B.W) Y X (fun _ => d)
    (fun i => hori (B.W.eval d) (f.spot (x i)))
  refine ⟨_, f.column_feed n h.col, (h.hits.adjust (b := ε) (c := 0) ?_ ?_).weaken ?_⟩
  · intro z
    constructor
    · rw [spot_proj, spot_proj]
      exact (f.pre n z).snd_le
    · obtain ⟨W,hW⟩ := hx z
      refine le_of_tendsto_of_tendsto' (hW f.proj)
        ((hW (f.feed n).proj).add tendsto_const_nhds) (fun i => ?_)
      rw [spot_proj, spot_proj]
      refine ((f.pre n (x i)).mds (B.W.killed_eval d X) (B.W.profile_eval_le d Y)
        (hn i)).trans ?_
      exact add_le_add le_rfl (h.col.almost (x i)).dom
  · simp
  · linarith [Osc.nn h.col.flat.bill]

end Form

theorem preparation (kp : KPlus P a) (km : KMinus P a) (sep : Separable a P) :
    Preparation P a := by
  intro X d g ε e
  have e' : 0 < ε / 5 := by positivity
  obtain ⟨Y,f,h⟩ := g.tall kp km e'
  simpa only [show 5 * (ε / 5) = ε by ring] using f.normalize g sep h

theorem prep_of_slots [Serre.Available.{0}] [Brew] [ExtensionKit.{0,0}]
    {I : Type} {U : UFrame I} {S : Slots B D U}
    (v : S.Valid P) (sep : Separable a P) : Preparation P a :=
  preparation ((Orchard.crop a v).plus v.law) (Orchard.crop a v).minus sep

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
