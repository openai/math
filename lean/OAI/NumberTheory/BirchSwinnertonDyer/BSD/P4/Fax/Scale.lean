module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Desk

/-!
# Multiplying the denominator
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Fax
open P2 SharedCat

variable {I : Type} [Finite I] [LinearOrder I] {R : Realization} [R.World]
  {ℓ : Nat.Primes} {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))}
  {K : WKey I → Prop} {x y : Wrd I}

lemma Visible.nsmul {f : S.slot x ps ⟶ S.slot y ps} {M} (h : Visible K f M) (n : ℕ) :
    Visible K (n • f) (n • M) := by
  rw [Visible, show Sat.ofNat (n • f) = n • Sat.ofNat f by
    ext : 1; simp [Sat.nsmul_app]]
  exact h.shows.nsmul n

lemma Page.read_nsmul (p : Page S) (t) (f : p.slot x ⟶ p.slot y) (n : ℕ) :
    p.read t (n • f) = n • p.read t f :=
  map_nsmul (AddMonoidHom.mk' _ (p.read_add _)) _ _

namespace Msg
open P3 Common.Hodge

variable {m : Msg} {i : I} {s : Cut ℝ} {c : ℝ} {d : ℕ}

lemma Loaded.mul (h : m.Loaded s c d) (n : ℕ) : m.Loaded s c (n*d) := by
  refine ⟨h.paid.mul n,?_⟩
  simpa [Clear,period,mul_smul,Nat.cast_smul_eq_nsmul] using h.clear.smul n

lemma send_mul_away (h : m.Paid d) (e : ℓ ≠ m.p) (l : S.Listens ps (m.key i 0)) (n : ℕ) :
    m.send S ps i c (n*d) = n • m.send S ps i c d := by
  apply Visible.eq (accurate e l)
    (visible_send (h.mul n) e l c (scene_pin ..))
    ((visible_send h e l c (scene_pin ..)).nsmul n)
  intro g _
  rw [h.column_mul e]
  exact Matrix.ext fun _ _ => map_nsmul (PadicInt.toZModPow _) _ _

lemma send_mul (h : m.Loaded s c d) (k : m.Dials S ps i s) (n : ℕ) :
    m.send S ps i c (n*d) = n • m.send S ps i c d := by
  by_cases e : ℓ = m.p
  · subst ℓ
    obtain ⟨u,a⟩ := h.clear
    have b : m.localRep.Shines c (m.depth s) (m.period (n*d)) (n • u) := by
      simpa [period,mul_smul,Nat.cast_smul_eq_nsmul] using a.smul n
    have v : Brume.ofMist m.p ∘ (n • u) = n • (Brume.ofMist m.p ∘ u) :=
      funext fun _ => map_nsmul (Brume.ofMist _) _ _
    rw [send_here k.flood b,send_here k.flood a,v]
    exact map_nsmul _ _ _

  · exact send_mul_away h.paid e k.listens n

variable {C : Context} {W : WX C}

lemma tx_mul {i : W.I} {p : Sheet W} (h : m.Loaded s c d) (k : m.DialsAll p i s)
    (t : W.T) (n : ℕ) :
    m.tx p i t c (n*d) = n • m.tx p i t c d :=
  funext fun w => (congrArg _ (send_mul h (k w) n)).trans (Page.read_nsmul ..)

lemma fax_mul [Airy W] (h : m.Loaded s c d) (i : W.I) (t : W.T) (n : ℕ) :
    m.fax i s t c (n*d) = n • m.fax i s t c d := by
  rw [fax,fax,tx_mul h (m.dials_line i s),Preadditive.comp_nsmul]

end Msg
end BSD.P4.Fax

end OAI.NumberTheory.BirchSwinnertonDyer
