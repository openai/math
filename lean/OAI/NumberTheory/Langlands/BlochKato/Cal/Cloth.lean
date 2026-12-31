module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Envelope
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Atelier
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Floats.EchoMoves

/-!
# Cloth for weaving
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Lab Grant Probability.Langlands.Cov

variable {κ : Type}

structure Cloth (g : Ground) (E : κ → Type) [∀ a, Finite (E a)]
    (W : ℕ → Type) [∀ k, Finite (W k)] [∀ k, CommRing (W k)] where
  atel k : Atelier E (g.G k) (W k)

variable {E : κ → Type} [∀ a, Finite (E a)] [∀ a, Nonempty (E a)]
    {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}

namespace Cloth
variable (c : Cloth g E W)

abbrev u (k : ℕ) := (c.atel k).u
abbrev note (a : κ) (k : ℕ) := (c.atel k).notes a

variable {I C : Type} [Finite I] [Fintype C]

abbrev ideal (L : Layout E I C) (k : ℕ) := (c.atel k).ideal ((c.atel k).tier L)
abbrev stack (L : Layout E I C) (k : ℕ) := chorus (c.atel k).notes L.stack
abbrev raw (L : Layout E I C) (k : ℕ) (Q : Point C) := once L.loc (c.stack L k) (c.ideal L k Q)
abbrev made (L : Layout E I C) (k : ℕ) (Q : Point C) :=
  echo L.loc (c.u k) (c.stack L k) (c.ideal L k Q)
abbrev weave (L : Layout E I C) (k : ℕ) := (c.atel k).weave L

structure Law : Prop where
  sound (k) : (c.atel k).Sound
  heat : ∀ᶠ k in home.f, 0 ≤ c.u k
  toast (I C : Type) [Finite I] [Finite C] :
    g.Lit (fun k => toast (g.G k) (Ribbon (W k) C) (Ribbon (W k) I) (Ribbon (W k) I) (c.u k))
  note (a : κ) : Envelope g c.u (c.note a)
  ideal {I C : Type} [Finite I] [Fintype C] (L : Layout E I C) (Q : ℕ → Point C) :
    Envelope g c.u (fun k => c.ideal L k (Q k))
  wash {A : ℕ → Lab finiteKit} (x : ∀ k, State (g.G k) (A k)) (hx : g.Lit x) :
    g.Lit (fun k => (c.atel k).wash (x k)) ∧
    (tiny home).Pays (fun k => dist (x k) ((c.atel k).wash (x k)))

namespace Law
variable {c} (H : c.Law) (L : Layout E I C) (Q : ℕ → Point C)
include H

omit [Fintype C] in lemma stack : Envelope g c.u (c.stack L) :=
  Envelope.stack H.heat _ H.note _

lemma raw : Envelope g c.u (fun k => c.raw L k (Q k)) :=
  (H.stack L).once (H.ideal L Q) _

lemma made : Trimly g (fun k => c.made L k (Q k)) where
  lit := ((H.raw L Q).lit.add (H.toast I C)).keep
  size := ((H.stack L).size.add (H.ideal L Q).size).pay (.of_forall fun _ => echo_size ..)

lemma paid : (tiny home).Pays (fun k => dist (c.made L k (Q k)) (c.weave L k (Q k))) :=
  (H.wash _ (H.made L Q).lit).2

lemma weave : Trimly g (fun k => c.weave L k (Q k)) where
  lit := (H.wash _ (H.made L Q).lit).1
  size := ((tiny_linear (H.paid L Q)).add (H.made L Q).size).pay (.of_forall fun _ =>
    (dist_triangle ..).trans_eq (congrArg (· + _) (dist_comm ..)))

lemma external [IsEmpty I] :
    (tiny home).Pays (fun k => dist (c.ideal L k (Q k)) (c.weave L k (Q k))) := by
  simpa only [Cloth.made,echo_outer] using H.paid L Q

lemma floats (R : ℕ → Point C) {Ω : Type} {p : Run Ω} {d w : Fogs g p} (s : Scene d w) :
    ∀ᶠ i in p.f,
      Floats L.loc (c.u (p.k i)) (d i) (w i) (dapple (p.k i)) (c.stack L (p.k i))
        (c.ideal L (p.k i) (Q (p.k i))) (c.ideal L (p.k i) (R (p.k i))) :=
  s.slides (H.raw L Q).lit (H.raw L R).lit (H.toast I C)
end Law
end Cloth

end OAI.NumberTheory.Langlands.BlochKato.Cal
