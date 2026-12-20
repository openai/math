module

public import OAI.NumberTheory.BSD.C14.Separate.Separator
public import OAI.NumberTheory.BSD.C14.Separate.Label
public import OAI.NumberTheory.BSD.C14.Signed.Key
public import OAI.NumberTheory.BSD.C14.Register.Frames
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Statistic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Separator

open ShaFiniteness HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w} {u : Param}

variable (s : Separator u F.B)

/-- Rationality and fee on any frame containing the support. -/
def Cheap : Prop :=
  ∀ {K S} (f : F.Frame K S), bits s.I ⊆ S →
    K.DGood (f.back s.X) ∧ K.fee (f.back s.X) ≤ 3 * K.rank

/-! ## Small -/

variable {m : ℕ}

/-- Probe along one direction. (Take disjoint probe word.) -/
def probed {σ : Type*} {B : Bank σ} (s : Separator u B) (b : Reg (Fin m)) (t : u.Γ) : B.L :=
  s.translate (fun a => (b a).val • t)

def shot (b : Reg (Fin m)) (t : u.Γ) : (w.page (s.I ∪ b.bits)).DCut :=
  (F.page _).back (s.probed b t)

/-- Span in the small test. -/
def screen (V : A.Bundle) (pkt : u.Γ → V.DCut) (b : Reg (Fin m)) :
    (V ⊗ᵦ w.page (s.I ∪ b.bits)).DCut :=
  ⨆ t, pkt t ⊗ᵈ s.shot b t

structure Small (m : ℕ) (V : A.Bundle) (pkt : u.Γ → V.DCut) : Prop where
  cheap (b : Reg (Fin m)) : Disjoint s.I b.bits →
    (V ⊗ᵦ w.page (s.I ∪ b.bits)).DGood (s.screen V pkt b) ∧
    (V ⊗ᵦ w.page (s.I ∪ b.bits)).fee (s.screen V pkt b) ≤
      3 * (V ⊗ᵦ w.page (s.I ∪ b.bits)).rank
  len (b : Reg (Fin m)) : Disjoint s.I b.bits →
    len (s.screen V pkt b) ≤ (len s.X + 0.0005) * (V ⊗ᵦ w.page (s.I ∪ b.bits)).rank

/-! ## Many -/

/-- Span in the large test (horizontal statistic). -/
def wideCut (V : A.Bundle) (pkt : Fin u.d → Dyad → ℝ → V.DCut)
    (x : Reg u.Box) {K S} (f : F.Frame K S) (v : ℝ) : (V ⊗ᵦ K).DCut :=
  C07.statistic pkt (fun (z : Key u) i => u.asDyad (z i))
    (fun z => f.back (s.translate (fun a => horiz z (x a)))) v

structure Many (V : A.Bundle) (pkt : Fin u.d → Dyad → ℝ → V.DCut) : Prop where
  cheap (x : Reg u.Box) : Disjoint s.I x.bits →
    ∀ {K S} (f : F.Frame K S), bits (s.I ∪ x.bits) ⊆ S →
    ∀ v ≤ 2*u.P^(-0.5:ℝ),
      (V ⊗ᵦ K).DGood (s.wideCut V pkt x f v) ∧
      (V ⊗ᵦ K).fee (s.wideCut V pkt x f v) ≤ 3 * (V ⊗ᵦ K).rank
  len (x : Reg u.Box) : Disjoint s.I x.bits →
    ∀ {K S} (f : F.Frame K S), bits (s.I ∪ x.bits) ⊆ S →
    ∀ v ≤ 2*u.P^(-0.5:ℝ),
      len (s.wideCut V pkt x f v) ≤ (len s.X + 1/u.X^10) * (V ⊗ᵦ K).rank

end OAI.NumberTheory.BSD.C14.Separator
