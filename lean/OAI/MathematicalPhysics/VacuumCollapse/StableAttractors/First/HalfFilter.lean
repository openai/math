module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Unit scalar symbols and dyadic operators on packets

* `SoundOp`: package of standard scalar PDO hypotheses (unit cost).
* `low`, `high`, `dy` packet bands intersect with cutoff region by the
  PDO bounds of `Unary`. Same for Price, no extra cost.
* Same for the Pass operators (linear extensions).
* Also continuity in parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

open scoped Accelerate FastAdditive

public section
noncomputable section
set_option autoImplicit false

open scoped Dominance

variable [Run]
attribute [local instance] Run.curr

open Stat

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {a b r : ℝ} {m : Mode} {e : ℝ} {k : ℋ ℕ} {t : ℋ ℝ}

open DSS

/-- Standard scalar symbol of order r, cost 1, with reality and echo symmetry. -/
structure SoundOp (r : ℝ) (α : ℋ (PDO.Symb 4)) : Prop where
  sym : (standard N.g).S r 1 α
  re : Ev (realSym α)
  echo : Ev (echoSym per α)

namespace SoundOp

variable {r' : ℝ} {α β : ℋ (PDO.Symb 4)}

lemma packet (h : SoundOp r α) {f : ℋ (X 4 → E)} (hf : Packet a b f) :
    Packet a b (op α f) := /-impl-/
  hf.op h.sym (by dominance only) h.re h.echo

lemma «price» (h : SoundOp r α) (hA : Few N A) (hB : Few N B)
    {f : ℋ (P → A → B → X 4 → E)} (hf : Price a b m e f) :
    Price a b m (e + max (r*a) (r*b)) (fun p i j => op α (f p i j)) := /-impl-/ by
  simpa only [add_zero] using hf.op (s := 0) hA hB h.sym (by dominance only) h.re h.echo

lemma mono (h : SoundOp r α) (hr : r ≤ r') : SoundOp r' α := /-impl-/
  ⟨h.sym.mono hr (by dominance only), h.re, h.echo⟩

lemma mul (h : SoundOp r α) (k : SoundOp r' β) :
    SoundOp (r+r') (α * β) := /-impl-/
  ⟨by simpa only [mul_one] using h.sym.mul k.sym,
    (h.re.and k.re).mono fun h => h.1.mul h.2,
    (h.echo.and k.echo).mono fun h => h.1.mul h.2⟩

lemma space {w : ℋ (X 4 → ℝ)} (hw : Cost 0 0 .sup 0 w) :
    SoundOp 0 (fun z => (w z.1 : ℂ)) := /-impl-/ by
  have hc := hw.clm Complex.ofRealCLM
  refine ⟨?_, Ev.all (fun _ _ _ => by simp),
    hc.packet.echo.mono (fun h _ => h)⟩
  intro z hz
  simp only [Real.rpow_zero, mul_one]
  exact (standard N.g).lift_x_slow
    (by simpa only [Real.rpow_zero, one_div] using! hc.packet.sym hc.bd hz)

lemma low (ht : Ev (1 ≤ t)) : SoundOp 0 (lowSym t) := /-impl-/
  ⟨by simpa using (standard N.g).low (d := 4) ht le_rfl,
    Ev.all (low_real _), Ev.all (low_echo _ _)⟩

lemma dy (k : ℋ ℕ) : SoundOp 0 (dySym k) := /-impl-/
  ⟨by simpa using (standard N.g).dy (d := 4) k 0,
    Ev.all (dy_real _), Ev.all (dy_echo _ _)⟩

end SoundOp

-- begin internal

omit [Run] in
private lemma ready9 : Ready 4 0 9 := by norm_num [Ready]

-- end internal

namespace Packet

variable {f : ℋ (X 4 → E)}

theorem low (hf : Packet a b f) (ht : Ev (1 ≤ t)) (hr : N.Mag r t) :
    Packet a (min b r) (DSS.low t f) := /-impl-/
  hf.op_upper
    (ht.mono fun h => lt_of_lt_of_le zero_lt_one h) hr (fun _ hm => (standard N.g).low ht hm)
    (SoundOp.low ht).re (SoundOp.low ht).echo

theorem high (hf : Packet a b f) (ht : Ev (1 ≤ t)) (hr : N.Mag r t) :
    Packet (max a r) b (f - DSS.low t f) := /-impl-/ by
  apply (hf.op_lower (ht.mono fun h => lt_of_lt_of_le zero_lt_one h) hr
    (fun _ hm => (standard N.g).high ht hm)
    (Ev.all (realSym.sub (fun _ _ _ => by simp) (low_real t)))
    (Ev.all (echoSym.sub (fun _ _ => rfl) (low_echo _ _)))).congr
  have h1 : Temper 0 1 (1 : PDO.Symb 4) :=
    ⟨fun _ _ => continuousAt_const, fun _ _ => by simp⟩
  evt [ht, hf.zero, hf.has 9] with ht hz hf
  rw [h1.sub_op (low_temp t ht) ready9 hf, op_id' ready9 hf hz]
  rfl

theorem dy (hf : Packet a b f) (hr : N.Mag r (DSS.level k)) :
    Packet (max a r) (min b r) (DSS.dy k f) := /-impl-/ by
  have hp := Ev.all (lt_of_lt_of_le zero_lt_one (level_one k))
  have h := SoundOp.dy k
  have hl := hf.op_lower hp hr (fun _ _ => (standard N.g).dy k _) h.re h.echo
  have hu := hf.op_upper hp hr (fun _ _ => (standard N.g).dy k _) h.re h.echo
  simpa using! hl.inter hu

theorem loPass_eq (hf : Packet a b f) (ht : Ev (1 ≤ t)) :
    Ev (DSS.loPass t f = DSS.low t f) := /-impl-/ by
  evt [ht, hf.has 9] with ht hf
  exact DSS.loPass_eq ht ready9 hf

theorem dyPass_eq (hf : Packet a b f) (k : ℋ ℕ) :
    Ev (DSS.dyPass k f = DSS.dy k f) := /-impl-/ by
  evt [hf.has 9] with hf
  exact DSS.dyPass_eq k ready9 hf

theorem sum_dyPass (hf : Packet a b f) (k : ℋ ℕ) :
    Ev (∑ j ∈ Finset.range (k+1), DSS.dyPass j f = DSS.loPass (DSS.level k) f) := /-impl-/ by
  evt [hf.has 9] with hf
  simp only [DSS.dyPass_eq _ ready9 hf, DSS.loPass_eq (level_one k) ready9 hf,
    sum_dy ready9 hf]

theorem loPass (hf : Packet a b f) (ht : Ev (1 ≤ t)) (hr : N.Mag r t) :
    Packet a (min b r) (DSS.loPass t f) := /-impl-/
  (hf.low ht hr).congr ((hf.loPass_eq ht).mono Eq.symm)

theorem hiPass (hf : Packet a b f) (ht : Ev (1 ≤ t)) (hr : N.Mag r t) :
    Packet (max a r) b (f - DSS.loPass t f) := /-impl-/
  (hf.high ht hr).congr ((hf.loPass_eq ht).mono fun h => by rw [h])

theorem dyPass (hf : Packet a b f) (hr : N.Mag r (DSS.level k)) :
    Packet (max a r) (min b r) (DSS.dyPass k f) := /-impl-/
  (hf.dy hr).congr ((hf.dyPass_eq k).mono Eq.symm)

theorem loPass_any (hf : Packet a b f) (ht : Ev (1 ≤ t)) :
    Packet a b (DSS.loPass t f) := /-impl-/
  ((SoundOp.low ht).packet hf).congr ((hf.loPass_eq ht).mono Eq.symm)

theorem dyPass_any (hf : Packet a b f) (k : ℋ ℕ) :
    Packet a b (DSS.dyPass k f) := /-impl-/
  ((SoundOp.dy k).packet hf).congr ((hf.dyPass_eq k).mono Eq.symm)

end Packet

namespace Price

variable {f : ℋ (P → A → B → X 4 → E)}

theorem low (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (ht : Ev (1 ≤ t)) (hr : N.Mag r t) :
    Price a (min b r) m e (fun p i j => DSS.low t (f p i j)) := /-impl-/ by
  have h := (SoundOp.low ht).price hA hB hf
  simp only [zero_mul, max_self, add_zero] at h
  exact ⟨fun p i j => (hf.packet p i j).low ht hr, h.tone⟩

theorem high (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (ht : Ev (1 ≤ t)) (hr : N.Mag r t) :
    Price (max a r) b m e (fun p i j => (f p i j) - DSS.low t (f p i j)) := /-impl-/ by
  have h := (hf.low hA hB ht hr).band_mono le_rfl (min_le_left ..)
  exact ⟨fun p i j => (hf.packet p i j).high ht hr, (hf.sub h).tone⟩

theorem dy (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (hr : N.Mag r (DSS.level k)) :
    Price (max a r) (min b r) m e (fun p i j => DSS.dy k (f p i j)) := /-impl-/ by
  have h := (SoundOp.dy k).price hA hB hf
  simp only [zero_mul, max_self, add_zero] at h
  exact ⟨fun p i j => (hf.packet p i j).dy hr, h.tone⟩

theorem loPass (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (ht : Ev (1 ≤ t)) (hr : N.Mag r t) :
    Price a (min b r) m e (fun p i j => DSS.loPass t (f p i j)) := /-impl-/
  (hf.low hA hB ht hr).congr (array_ext fun p i j =>
    ((hf.packet p i j).loPass_eq ht).mono Eq.symm)

theorem hiPass (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (ht : Ev (1 ≤ t)) (hr : N.Mag r t) :
    Price (max a r) b m e (fun p i j => (f p i j) - DSS.loPass t (f p i j)) := /-impl-/
  (hf.high hA hB ht hr).congr (array_ext fun p i j =>
    ((hf.packet p i j).loPass_eq ht).mono fun he => by rw [he])

theorem dyPass (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (hr : N.Mag r (DSS.level k)) :
    Price (max a r) (min b r) m e (fun p i j => DSS.dyPass k (f p i j)) := /-impl-/
  (hf.dy hA hB hr).congr (array_ext fun p i j =>
    ((hf.packet p i j).dyPass_eq k).mono Eq.symm)

end Price

variable [∀ [Cur], TopologicalSpace P] {f : ℋ (P → X 4 → E)}

open TopologicalSpace

-- begin internal

private lemma continuous_pass (hp : Ev (FirstCountableTopology P))
    (hf : ∀ p : ℋ P, Packet a b (f p)) (hc : Ev (Continuous f))
    {u : ℋ (PDO.Symb 4)} (hu : (standard N.g).S 0 1 u) {g : ℋ (P → X 4 → E)}
    (he : ∀ p : ℋ P, Ev (g p = DSS.op u (f p))) :
    Ev (Continuous g) := by
  have h := op_continuous (u := fun _ => u) hp 0 (fun _ => ⟨_, by dominance only, hu⟩)
    (Ev.all (fun _ _ _ => continuous_const)) (fun p => (hf p).reg) hc
  have he : Ev (∀ p, g p = DSS.op u (f p)) := Ev.forall_dep.mpr he
  evt [he, h]
  exact h.congr fun p => (he p).symm

-- end internal

theorem continuous_loPass (hp : Ev (FirstCountableTopology P)) (ht : Ev (1 ≤ t))
    (hf : ∀ p : ℋ P, Packet a b (f p)) (hc : Ev (Continuous f)) :
    Ev (Continuous (fun p => DSS.loPass t (f p))) := /-impl-/
  continuous_pass hp hf hc (SoundOp.low ht).sym fun p => (hf p).loPass_eq ht

theorem continuous_dyPass (hp : Ev (FirstCountableTopology P)) (k : ℋ ℕ)
    (hf : ∀ p : ℋ P, Packet a b (f p)) (hc : Ev (Continuous f)) :
    Ev (Continuous (fun p => DSS.dyPass k (f p))) := /-impl-/
  continuous_pass hp hf hc (SoundOp.dy k).sym fun p => (hf p).dyPass_eq k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
