module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Selector

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates


structure ScaleInk (R : Type) [CommRing R] [Spectra R] where
  ink : ℕ → Ink R
  mix (m n) : (ink m).Mix (ink n) (ink (m+n))

variable {R : Type} [CommRing R] [Spectra R]

instance : CoeFun (ScaleInk R) (fun _ => ℕ → Ink R) := ⟨ScaleInk.ink⟩

lemma ScaleInk.pow (g : ScaleInk R) {x} (hx : g 1 x) {p : ℕ} (hp : 0 < p) :
    g p (x^p) := by
  induction p, hp using Nat.le_induction with
  | base => simpa
  | succ n _ ih => rw [pow_succ]; exact g.mix n 1 ih hx

/-- Input band J sufficiently wide for output I. -/
def Spans (p : ℕ) (h : ℝ) (I J : Band) :=
  J.a ≤ (1/(p:ℝ) - 1000*h)*I.a ∧
  (1/(p:ℝ) + 1000*h)*I.a ≤ J.b

def Power (p : ℕ) (h : ℝ) (x v : R) :=
  ∀ I, Thin h I → ∀ J, Spans p h I J →
    ∀ g : ScaleInk R, g 1 (listen J x) → ∃ z, g p z ∧
      listen I v = listen I ((listen J x)^p + (p:R)*z)

lemma Power.ink {p h} {x v : R} (q : Power p h x v) (hp : 0 < p)
    {I J} (hi : Thin h I) (hj : Spans p h I J)
    {g : ScaleInk R} (hx : g 1 (listen J x)) :
    g p (listen I v) := by
  obtain ⟨z,hz,e⟩ := q I hi J hj g hx
  rw [e]
  exact (g p).listen ((g p).add (g.pow hx hp) ((g p).natCast_mul hz p)) _

def Fine (h : ℝ) := 0 < h ∧ h ≤ 1/1000000

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
