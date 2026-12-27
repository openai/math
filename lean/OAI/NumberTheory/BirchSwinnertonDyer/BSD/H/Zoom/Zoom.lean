module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Output

/-!
# Moving the center in a live context
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField Filter

namespace Zoom
variable {K ι L D : Type} [Finite L] [Nonempty L]
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

lemma Live.moves {z : Zoom ι} {F : Reel ι K L} {c c' : ι → Base} {d : Base} {s : L → D}
    (v : z.Live F) (h : z.Holds F (locs c) s) (k : z.Holds F (locs c') s)
    (e : ∀ᶠ i in z.ul, c' i = c i + d) :
    Listener.Moves (Base.plane d) (z.mic F c s) (z.mic F c' s) :=
  (v.shuttle e).imp (fun _ r x P _ _ => r (h.comp x) (k.comp x) P)

variable {p : Nat.Primes} (z : Zoom ι) (F : Reel ι (CPlus p) L) (c : ι → Base) (s : L → D)
variable {M : Type} [Field M] [NumberField M]

lemma mic_font (x : D → Ink p) :
    (z.mic F c s).font x = (z.eval F c).font (fun l => x (s l)) := by simp [mic]

lemma mic_readZ (x : D → ℤ) :
    (z.mic F c s).readZ x = (z.eval F c).readZ (fun l => x (s l)) := by simp [mic]

lemma mic_twist (x : D → Twist (Ink p) M) :
    (z.mic F c s).twist x = (z.eval F c).twist (fun l => x (s l)) := by simp [mic]

lemma mic_readK (x : D → 𝓞 M) :
    (z.mic F c s).readK x = (z.eval F c).readK (fun l => x (s l)) := by simp [mic]

end Zoom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
