module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Delta
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Framed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PicDescent

/-! # Kummer first Chern class -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

open CategoryTheory NumberTheory.Langlands.AG

variable {X Y : Spc} {n m : ℕ} [NeZero n] [NeZero m] [Concrete]
  (hn : InvertibleOn X n) (hm : InvertibleOn X m)

/-- First Chern class. Like `Gm.c`, requires local framings; defined as zero if lacking. -/
def c : Pic X →+ (Mu X n).H 2 := (δ hn 1).comp (Gm.c etale)

lemma c_apply (x : Pic X) : c hn x = δ hn 1 (Gm.c etale x) := rfl

lemma pull_c_of (h : Gm.Framed etale X) (h' : Gm.Framed etale Y) (f : Y ⟶ X) (x : Pic X) :
    (Mu X n).pullH f 2 (c hn x) = c (hn.pull f) (Pic.pull f x) :=
  (pullH_δ hn f 1 (Gm.c etale x)).trans (congrArg _ (h.pull_c h' f x))

lemma pull_c [IsScheme X] [IsScheme Y] (f : Y ⟶ X) (x : Pic X) :
    (Mu X n).pullH f 2 (c hn x) = c (hn.pull f) (Pic.pull f x) :=
  pull_c_of hn (Gm.framedEt _) (Gm.framedEt _) f x

lemma down_c (h : m ∣ n) (x : Pic X) : (down X h).H 2 (c hn x) = c hm x :=
  down_δ hn hm h 1 _

variable [PicDescent]

lemma c_eq_zero_of (h : Gm.Framed etale X) (x : Pic X) :
    c hn x = 0 ↔ ∃ y, n • y = x := by
  obtain ⟨hi, hs⟩ := PicDescent.bijective h
  rw [c_apply, δ_eq_zero, hs.exists]
  simp only [← map_nsmul, hi.eq_iff]

lemma c_eq_zero [IsScheme X] (x : Pic X) :
    c hn x = 0 ↔ ∃ y, n • y = x := c_eq_zero_of hn (Gm.framedEt _) x

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
