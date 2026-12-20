module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Algebra

/-! Reading section coordinates by twisted dual sections. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

variable {B : Board k d q} {A T : ℕ} {E : (B.D (q*A)).TB ι}


variable (B A T)

/-- Laurent jets at full thickness. -/
abbrev RJet (_B : Board k d q) (A : ℕ) := Jet k (Mark d) (q*A)
/-- One of our three coordinate powers. -/
abbrev pMu (t : Fin 3) : B.RJet A := Jet.mu T t

/-- Vacuum data plus expanded sections and chosen duals. -/
structure Readers (E : (B.D (q*A)).TB ι) (σ : Type) [DecidableEq σ] where
  neutral : E.Neutral
  eval : B.EvalGood A T E
  v : σ → ι → B.RJet A
  sec_v (a) : B.GlobalJet E (v a)
  read : Fin 3 → σ → ι → B.RJet A
  sec_read (t a) : B.GlobalJet (B.more T E.dual) (read t a)
  pairs (t a b) : read t a ⬝ᵥ v b = if b = a then Jet.mu T t else 0

variable {B A T} {σ : Type} [DecidableEq σ]

lemma EvalGood.readers [Panel.ExpansionLaw] [Fintype σ]
    (ev : B.EvalGood A T E) (he : E.Neutral)
    (b : Module.Basis σ k ↥(E.sec (B.baseD (q*A)))) :
    ∃ D : B.Readers A T E σ, D.v = fun a => B.secExp E (b a) := by
  choose f hf e using ev.sections b
  exact ⟨{
    neutral := he
    eval := ev
    v a := B.secExp E (b a)
    sec_v a := .of_reg _ (b a).property
    read t a i := B.expn _ (f a t i)
    sec_read t a := .of_reg _ (hf a t)
    pairs t a c := by
      change (B.expn _ ∘ f a t) ⬝ᵥ (B.expn _ ∘ (b c).val) = _
      rw [← RingHom.map_dotProduct, e]
      split
      · exact B.expn_coeffR0 ..
      · exact map_zero _
  }, rfl⟩

namespace Readers

variable (D : B.Readers A T E σ)

/-- Scale the reader for use with the cubic powers. -/
def probe (t a) := (B.pMu A T t)^2 • D.read t a

lemma probe_v (t a b) :
    D.probe t a ⬝ᵥ D.v b = if b = a then Jet.mu (3*T) t else 0 := by
  rw [probe, smul_dotProduct, pairs, smul_eq_mul, pMu]
  split
  · rw [← pow_succ, Jet.pow_mu]
  · rw [mul_zero]

lemma sec_probe [Panel.ExpansionLaw] (t a) :
    B.GlobalJet (B.more (3*T) E.dual) (D.probe t a) := by
  rw [probe, pMu, Jet.pow_mu, show 3*T = T+2*T by omega, ← B.rec_more_more]
  exact (D.sec_read t a).mu _ _

lemma probe_cut [Panel.ExpansionLaw] (h : n ≤ q*A) (t a)
    {x : ι → B.RJet A} (hx : cutVec h x ∈ B.vrel (B.thin h E)) :
    Jet.cut h (D.probe t a ⬝ᵥ x) ∈ B.srel n (3*T) := by
  simp only [dotProduct, map_sum, map_mul]
  exact ((D.sec_probe t a).cut_dual h).dot hx

variable [Fintype σ]

def combine (f : σ → B.RJet A) : ι → B.RJet A :=
  ∑ a, f a • D.v a

lemma probe_combine (t a f) :
    D.probe t a ⬝ᵥ D.combine f = Jet.mu (3*T) t * f a := by
  simp [combine, dotProduct_sum, dotProduct_smul, probe_v, mul_comm]

lemma combine_cmp [Panel.ExpansionLaw] {t f g}
    (h : ∀ a, f a - B.pMu A (3*T) t * g a ∈ B.srel (q*A) (3*T)) :
    D.combine f - B.pMu A (3*T) t • D.combine g ∈ B.vrel (B.more (3*T) E) := by
  rw [combine, combine, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ (fun a _ => ?_)
  rw [smul_smul, ← sub_smul]
  exact (D.sec_v a).smul (h a)

end Readers

namespace Symbols

variable (s : B.Symbols A)

/-- Expand a scalar class written in symbols. -/
def expand (c : s.Z → k) : B.RJet A :=
  ∑ z, c z • s.ζ z

lemma expand_cut (c) : Jet.cut (B.base_le A) (s.expand c) = 0 := by
  rw [expand, map_sum]
  refine Finset.sum_eq_zero (fun z _ => ?_)
  rw [map_smul, (Jet.cut_eq_zero ..).mpr
    ((s.high z).mono (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left A (s.pos z)))), smul_zero]

end Symbols

namespace Readers

variable (D : B.Readers A T E σ) (s : B.Symbols A)

lemma v_inside {m} (hm : ∀ i, 0 ≤ m i) (a) : D.v a ∈ inside m :=
  vertical_le_inside hm (D.sec_v a).vert

def label (m : ι → ℤ) (w : ℕ) (a : σ) := tip m w (D.v a)

variable [Fintype σ]

lemma combine_expand_tip {m} (hm : ∀ i, 0 ≤ m i) (w) (c : s.Z → σ → k) :
    let x := D.combine (fun a => s.expand (fun z => c z a))
    x ∈ inside m ∧
    tip m w x = ∑ z, ∑ a, c z a • (Jet.paint w (s.ζ z) • D.label m w a) := by
  simp only [combine, Symbols.expand, Finset.sum_smul, smul_assoc, map_sum, map_smul]
  constructor
  · exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun z _ =>
      Submodule.smul_mem _ _ (smul_inside (s.hor z) (D.v_inside hm a))
  · rw [Finset.sum_comm]
    simp only [tip_smul _ (s.hor _) (D.v_inside hm _), label]

end Readers
end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
