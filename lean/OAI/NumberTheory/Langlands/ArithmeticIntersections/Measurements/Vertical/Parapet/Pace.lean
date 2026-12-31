module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Postage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldSteps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails.Fare

/-!
Actual readings on a ribbon. Use a slow enough diverging step index.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls} {r : Ribbon}
variable {d b τ : ℝ} {F G : Plane → ℝ}

lemma legal_iSup {ι : Type} [Finite ι] {S : ι → D.Basket} (h : ∀ i, w.Legal (S i)) :
    w.Legal (⨆ i, S i) := by
  filter_upwards [eventually_all.mpr h] with n k
  rw [iSup_apply]
  rintro g hg
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hg
  exact k i g hi

variable {m : Ω → ℕ}

/-- When m tends to infinity, Easy is a condition ensuring it
is slow enough (low enough request is cheap). -/
def Easy (w : World D) (m : Ω → ℕ) (x : Book N) (X : Raw p Ls) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b, w.Afford (D.varStep x X b m) ε

lemma Easy.extend {x} (h : Easy w m x X) (hv : w ≤ v) : Easy v m x X :=
  fun ε e => (h ε e).imp fun _ k => k.extend hv

section
variable [Engine]

lemma Rides.easy (hx : Rides w X r d) (a : Apt N) (z : Plane) :
    ∀ᶠ m in D.diagonal, Easy w m (a.site z) X := by
  have h (q : ℚ) (hq : 0 < (q:ℝ)) :
      ∀ᶠ m in D.diagonal, ∃ b, w.Afford (D.varStep (a.site z) X b m) q := by
    obtain ⟨t,ht⟩ := ((toll_low r.l r.u (z,0)).eventually (ge_mem_nhds hq)).exists
    have h (k) : w.Afford (D.step (a.site z) X (d+(0-t)) k) q := by
      simpa [vert] using (hx.buy_step (.inl r.away) a k).mono ht
    exact (World.afford_varStep_slow (.of_forall fun _ => h _)).mono fun _ k => ⟨_,k⟩
  filter_upwards [eventually_countable_forall.mpr fun q =>
    eventually_countable_forall.mpr (h q)] with m k ε e
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn e
  exact (k q hq).imp fun _ h => h.mono hq'.le

lemma Rides.actual (hx : Rides w X r d) (hm : Tendsto m D.U atTop)
    {f : Price} (k : Easy w m (a.site f.1) X) :
    w.Has (D.varStep (a.site f.1) X f.2 m) ↔ w.Read (a.site f.1) X f.2 :=
  ⟨fun h => (h.varStep_firm (hx.live 0).isOpen hm).read,fun h =>
    World.Firm.varStep_of_slow (World.has_step_strict (f := f) (hx.high r.away a _) h)
       hm k⟩

end

namespace Clause
variable (s : Clause)

/-- Purchase of the clause; τ is a tax shift. -/
def lot (D : Stage p N κ) (a : Apt N) (m : Ω → ℕ) (X : Raw p Ls) (τ : ℝ) : D.Basket :=
  ⨆ f : s.rules, D.varStep (a.site f.val.1) X (f.val.2+τ) m

lemma legal (hx : Rides w X r d) : w.Legal (s.lot D a m X τ) :=
  legal_iSup fun _ => (hx.live 0).isOpen.legal_varStep

def Late (w : World D) (a : Apt N) (m : Ω → ℕ) (X : Raw p Ls) : Prop :=
  ∀ f ∈ s.rules, Easy w m (a.site f.1) X

lemma Late.extend {s : Clause} (h : s.Late w a m X) (hv : w ≤ v) : s.Late v a m X :=
  fun _ hf => (h _ hf).extend hv

variable [Engine]

lemma late (hx : Rides w X r d) (a : Apt N) :
    ∀ᶠ m in D.diagonal, s.Late w a m X :=
  s.rules.eventually_all.mpr fun _ _ => hx.easy a _

variable [Nontrivial N] [Good M]

lemma yields (M : Model D.rawData) [Good M] (hx : Rides w X r (d+τ))
    (hm : Tendsto m D.U atTop) (h : w.Has (s.lot D a m X τ)) :
    Posted M a w X (fun q => s.ask d q + τ) := by
  intro q
  obtain ⟨f,hf,e⟩ := s.highest q
  simp only [ask]; rw [e,← max_add_add_right,WithTop.coe_max]
  have p := h.subset (le_iSup _ (⟨f,hf⟩ : s.rules))
  have k := World.Has.varStep_firm p (hx.live 0).isOpen hm
  refine max_le (hx.post M a q) ?_
  simpa [eval, ← add_assoc] using
    ((posted_read_iff (M := M) hx.compact (f.1,f.2+τ)).mpr k.read q)

lemma has (hx : Rides w X r d) (hm : Tendsto m D.U atTop) (hl : s.Late w a m X)
    (h : Posted M a w X (s.ask d)) : w.Has (s.lot D a m X 0) := by
  apply World.has_iSup
  rintro ⟨f,hf⟩
  simp only [add_zero]
  exact (hx.actual (f := f) hm (hl _ hf)).mpr ((posted_read_iff hx.compact f).mp
    (h.mono fun q => (s.eval_le hf q).trans (le_max_right ..)))

end Clause

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
