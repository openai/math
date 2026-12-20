module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Attack
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Has
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Powers

/-!
# Transport of graph samples

We bundle all power registers and the concatenation gates into `Powers`,
so their identification in the expanded frame becomes a single rewrite.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR C02 Exp Filter Graph
open scoped Topology

variable {F : Frame}

variable [Copies F] {τ : Type} {D : τ → Slots}

private abbrev plainPowers (D : τ → Slots) (A : F) : Powers (Exp.frame F D) where
  obj n := plain D (powReg A n)
  glue n m k h := plainGate D (powGlue A n m k h)

private theorem plainPowers_eq (D : τ → Slots) (A : F) :
    plainPowers D A = usual (plain D A) := by
  refine (plainPowers D A).eq_usual _ rfl (fun _ => rfl) (fun m => ?_) (fun n m k h => ?_)
  · exact heq_of_eq (plain_ext _ _ rfl)
  · exact heq_of_eq (plain_ext _ _ rfl)

variable {K : Type} [Field K]

lemma swap_gate (A : F) (n m k : ℕ) (h : n + m = k) :
    plainGate D (swapGate A n m k h) =
      General.swapGate (plainPowers D A) n m k h := by
  apply plain_ext
  unfold swapGate General.swapGate
  change F.ctrl .two _ = F.ctrl .two _
  congr 1
  funext i
  cases i <;> rfl

lemma promote_pair {U : Web F} [Lat U] [BlockData U]
    {V : Web (Exp.frame F D)} [Lat V] [BlockData V] (p : Promote U V)
    {A : F} (x y : U A) :
    p.up (x ⊕ᵍ y) = p.up x ⊕ᵍ p.up y := by
  unfold pairStack
  rw [p.up_stack]
  congr 1
  funext i
  cases i <;> rfl

lemma promote_laws {U : Web F} [Lat U] [BlockData U]
    {V : Web (Exp.frame F D)} [Lat V] [BlockData V] (p : Promote U V)
    {A : F} (t : ℝ) (g : Plots K U A) (h : Laws t g) :
    General.Laws (W := V) (A := plainPowers D A) t (fun c => p.up (g c)) where
  range c := by
    obtain ⟨l,u⟩ := h.range c
    exact ⟨(p.up_anchor _).symm.trans_le (p.up_mono l),
      (p.up_mono u).trans_eq (p.up_zero _)⟩
  shape c := by rw [p.size_up, p.len_up]; exact h.shape c
  axes c hc := by
    rw [h.axes c hc, p.up_stack]
    apply congrArg
    funext i
    split
    · exact p.up_anchor _
    · exact p.up_zero _
  sum J I L n e c u hu := by
    have eg : plainGate D (sumGate A J I L n e) =
        General.sumGate (plainPowers D A) J I L n e := plain_ext _ _ rfl
    rw [h.sum J I L n e c u hu, p.up_act, p.up_stack, eg]
  cyl I n m k a c u hu := by
    have eg : plainGate D (cylGate A I n m k a) =
        General.cylGate (plainPowers D A) I n m k a := plain_ext _ _ rfl
    rw [h.cyl I n m k a c u hu, p.up_act, p.up_ten, p.up_zero, eg]
  swap n m k a u hu := by
    rw [h.swap n m k a u hu, p.up_act, p.up_mix, promote_pair, p.up_anchor, p.up_zero, swap_gate]

variable {σ : Type*} {P : Type} {v : P → K → ℝ} {pl : σ → P}
  {S : Signals F} {T : Signals (Exp.frame F D)}
  {r : σ → Room S} {r' : σ → Room T}

def general_sample {c : ℝ} (e : Gain r r') (w : Sample K v pl r c) :
    General.Sample K v pl r' c (plainPowers D w.A) where
  U := w.U
  fine := w.fine
  signal x := e.put (w.signal x)
  bound x := (e.cost _).trans_le (w.bound x)
  laws a t ht := by
    simp_rw [e.play]
    exact promote_laws _ _ _ (w.laws a t ht)
  rank x y := by
    obtain ⟨z,B,hz,h⟩ := w.rank x y
    refine ⟨z,B,hz,fun a t ht => ?_⟩
    rw [e.play, e.play, ← (e.p a).up_sup, (e.p a).len_up]
    exact h a t ht
  spec a {_ _} x y d t h h₁ h₂ := by
    rw [e.play, e.play, w.spec a x y d t h h₁ h₂]

public theorem Gain.hasSample (e : Gain r r') (h : HasSample K v pl r) :
    HasSample K v pl r' := by
  intro c hc
  obtain ⟨w⟩ := h c hc
  have : General.Sample K v pl r' c (usual (plain D w.A)) := by
    rw [← plainPowers_eq]
    exact general_sample e w
  exact ⟨{
    this with
    A := plain D w.A
    laws := fun a t ht => { this.laws a t ht with }
  }⟩

end OAI.NumberTheory.BSD.RADCOM.Enlarge
