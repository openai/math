module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.CanSend.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Guide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Construct

/-!
# Choosing edges at successive scales

An edge used with a given prior repetition count must allow a
multiple of its repetitions small enough to keep its length errors
negligible. Deal includes this condition along with the transport fee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 Log BSD.Bound Filter

variable {α : Type} {b : Budget α}

lemma Shares.fits (E : Shares b.bump.u) : Many.Fits b.bump E.n := by
  change ScaledModerate _ _ (fun i => (Fintype.card (Fin (E.n i)) : ℝ))
  simpa only [Fintype.card_fin] using b.bump.scaledModerate_of_expLin E.small

structure Deal (R : Realization) (b : Budget α) (n : α × ℕ → ℕ)
    (w : α × ℕ → Wrd Unit) (E : Edge b.bump.u) : Prop where
  multiplies : E.Multiplies R.b
  gust : Gust b (n * E.n) E
  send : ∀ {I : Type} (o : Ends I), ∃ C : Courier w o E, C.Light


def Paddable (b : Budget α) (E : Edge b.bump.u) : Prop :=
  ∀ δ : Amount b, UnitScale b.bump.u δ → Nonempty (E.Pad δ)

variable {sign : α × ℕ → Bool} {w : α × ℕ → Wrd Unit}
    {n : α × ℕ → ℕ}

theorem CanSend.deal (R : Realization)
    (h : CanSend b.bump.u sign w)
    (hn : ExpLin b.bump.u (fun i => (n i : ℝ))) (a : Amount b) :
    ∀ᶠ ε in tiny b.bump.u, ∃ E : Edge b.bump.u,
      E.ε = ε ∧ Deal R b n w E ∧ E.Near a ∧ Paddable b E := by
  filter_upwards [hasEdges b.bump.u green sign R.b_pos, Edge.near_tiny _ a,
    Gust.frequent hn R.b, h _ zero_lt_one] with ε he ha hg hc
  obtain ⟨E,rfl,hm,hf,hp⟩ := he
  refine ⟨E,rfl,⟨hm,hg _ rfl hm,?_⟩,ha _ rfl,hp⟩
  intro I o
  obtain ⟨C,hC⟩ := hc E rfl hf o
  exact ⟨C, fun i => (hC i).trans (one_mul _).le⟩


namespace Net
variable {N : Net b}

abbrev Pt.ed (i : N.Pt) (E : Edge b.bump.u) : Edge i.full.u :=
  E.comp i.rr

lemma Pt.ed_ε (i : N.Pt) (E : Edge b.bump.u) : (i.ed E).ε = i.amt E.ε := rfl
lemma Pt.ed_w (i : N.Pt) (E : Edge b.bump.u) : (i.ed E).w = i.amt E.w := rfl

end Net

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
