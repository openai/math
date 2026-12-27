module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Field
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Speaker

/-!
# Low score
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
open SharedCat Log P2 _root_.CategoryTheory CategoryTheory Filter

variable (C : Context) (m : Msg) (l : Cut ℝ) (d : ℕ) (q : Nat.Primes)


private theorem soloist (k : m.Loaded l 0 d)
    (x : C.model.axes) (b : m.Mill C.R (flat x) l.val d q) :
    m.Hum (W := (solo x).W) () l (evening _) 0 d q := by
  obtain ⟨⟨r⟩,⟨a⟩⟩ := ready_evening (W := (solo x).W) m () l 0
  exact ⟨r,a, fun _ => seed_tempo (tempo b k) k r a⟩

private theorem tally (k : m.Loaded l 0 d)
    (b : ∀ y : ℝ, Nonempty (m.Mill C.R y l.val d q)) :
    Score C m l d := by
  refine ⟨q, ?_⟩
  intro W _ _ i _ _ _
  let o : W.α := Classical.arbitrary _
  let x := W.beadX i o
  let s := W.beadStep W.b.light_finite i
  let t : (solo x).W.Step W :=
    { e := s.e
      r := fun _ => ()
      sub := fun j => by rw [Subsingleton.elim j o]; exact s.sub o
      linLe := Budget.linLe_finite .. }
  obtain ⟨u⟩ := b (flat x)
  rewrite [evening, ← t.tm_base]
  exact (soloist C m l d q k x u).up t k

open Common

lemma score_low {Y : GS ℚ} [Y.IsSplitSemiAV] (M : OneMotive Y .one)
    (p : Nat.Primes) (h : M.point () ∈ Y.boundedAt p)
    (f : FormIn M.primary p) (k : f.Safe) (hf : f.v = fun ℓ => M.primAway p ℓ ())
    (s : Cut ℝ) (hs : (1 : ℝ) ≤ s.val) :
    ∀ᶠ d in clears, Score C (f.msg k) s d := by
  obtain ⟨q,b⟩ := (mill_low C.R M p h f k hf s.val (one_pos.trans_le hs)).exists
  exact ((load (f.msg k) s 0).mono (fun d k => tally C _ s d q k (b d k.paid)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
