module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave.WaveTurn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.LeafSeed

/-!
# Concrete seed

Assembly of powers of the cubic over the packet ring,
including the full-level modular curve.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y

open CategoryTheory
open Garden Edge Polar BSD.Common BSD.Plate

/-- Concrete seed. -/
def concrete (D : ℕ) [Tall D] : Seed D :=
  (Wave.leaf D).seed (fun m => (Wave.keeps_deck m).turn)

namespace Wave

lemma terrace (D : ℕ) [Tall D] :
    ∃ e : ((concrete D).vine 0).space.Func ≃+* Shore D,
      ∀ r M (z : ℂ), 0 < z.im → ∀ a,
        ((concrete D).vine 0).space.eval ((concrete D).ch r M z 0) a =
          Shore.eval M z (e a) :=
  ⟨x0equiv (model D),fun _ _ _ _ _ => x0val_eval (model D) _ _⟩

lemma param {D : ℕ} [Tall D] {E : QP ℚ} (hp : E.Proj)
    {r} {f : Label D → ℂ → E.space.pt r} (h : Covariant E.space r f) :
    ∃ g : (concrete D).vine 0 ⟶ E, ∀ M (z : ℂ), 0 < z.im →
      g.hom.app r ((concrete D).ch r M z 0) = f M z := by
  obtain rfl : r = algebraMap ℚ ℂ := Subsingleton.elim ..
  obtain ⟨φ,e⟩ := Shore.param h
  exact ⟨⟨π (model D) 0 ≫ φ⟩,e⟩

lemma level {D L : ℕ} [Tall D] [Tall L] {d : Label L → Label D}
    (h : Keeps d) (t) :
    ∃ f : (concrete L).vine t ⟶ (concrete D).vine t,
      ∀ r M (z : ℂ), 0 < z.im → ∀ x,
       f.hom.app r ((concrete L).ch r M z x) = (concrete D).ch r (d M) z x :=
  ⟨⟨h.turn.hom t⟩,fun _ _ _ hz _ => h.turn.entry _ _ hz _⟩

open BSD.Modular Auto

lemma keeps_reduction {D L : ℕ} [Tall D] [Tall L] (d : D ∣ L) :
    Keeps (fun M => (GL2.map (ZMod.castHom d _) (GL2.gl.symm M)).gl) :=
  fun _ _ h => h.lift d

end Wave

/-- Opaque handle: expose the equality as a property rather than relying on unfolding. -/
noncomputable opaque capsule (D : ℕ) [Tall D] :
    {s : Seed D // s = concrete D} := ⟨_,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y
