module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Arch
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Mirror
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open Sheet Real

variable {W : Coh} [W.Zonal] {G : Type} [AddCommGroup G]
  {D : ℕ} {σ : Type}

structure Source (L : W.C.Ob) {ι : Type} (op : ι → W.C.Back.Arr)
    (admitSite : ι → Prop) (X : W.G.Back.Cut) (t : ℝ) where
  T : W.C.Ob
  f : W.C.Back.Arr
  affordable : W.Affordable T t (W.H T).full
  typed : f :ₒ T.back ⟶ L.back
  image : (W.Harr f).im = X
  vanishes (j) : ¬ admitSite j → op j ⊚ redArr W f = (red W T).zero (red W L)

/-- Lamps shining with constant J at width w. -/
structure Shines (J : ℝ) (Z : σ → Zone none) (c : σ → Chart G D)
    (w : ℝ) (l : Lamp W G) : Prop where
  reg : W.Register l.host
  grid {n : ℕ} [NeZero n] {U : Type} [AddCommGroup U] [Fintype U]
    (e : Grid G n U) (hn : n ∣ D) (t : G) :
    Sector.Even ⟨l.host, fun u => l.packet (e.val u + t) (w / (n : ℝ)^2)⟩
  blocks : ∃ (ι : Type) (_ : Fintype ι) (D : Blocks W Z l.host ι)
    (A : G → ι → Prop),
    (∀ g h j, A g j → A h j →
      dist ((c (D.parent j)).val g) ((c (D.parent j)).val h) ≤ J / √w) ∧
    ∀ g, ∀ b ∈ Set.Ioc 0 0.1,
      Nonempty (Source l.host D.op (A g) (l.packet g b) (J*b*log (2*w/b)))

class Lit : Prop where
  illuminates {W : Coh} [W.Zonal] {G : Type} [AddCommGroup G] [Fintype G]
    {D : ℕ} [NeZero D] {σ : Type} [Fintype σ] [Nonempty σ]
    {J : ℝ} (hJ : 1 ≤ J) (Z : σ → Zone none)
    (orth : Pairwise (Function.onFun Disjoint Z))
    (sup : Finset.univ.sup Z = ⊤)
    (c : σ → Chart G D)
    (shines : ∀ w : ℝ, 1 ≤ w → ∃ l : Lamp W G, Shines J Z c w l) :
    ∃ p : Polar W G D σ, p.Ready J ∧
      ∀ {d} (_ : 0 < d) {w : ℝ}, 1 ≤ w →
        ∀ (l : Fin d → Lamp W G),
        (∀ i, Shines J Z c w (l i)) →
        p.Lights J w (lens l)

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
