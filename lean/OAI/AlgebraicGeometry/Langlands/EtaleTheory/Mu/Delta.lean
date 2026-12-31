module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SES
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh

/-! # Connecting map for the Kummer sequence -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

open CategoryTheory

variable {X Y : Spc} {n m : ℕ} [NeZero n] [NeZero m] [Concrete]
  (hn : InvertibleOn X n) (hm : InvertibleOn X m)

include hn in
/-- Connecting map. -/
def δ (i : ℕ) : (Gm X).H etale i →+ (Mu X n).H (i + 1) :=
  (ses hn).R.δ i

lemma pullH_δ (u : Y ⟶ X) (i x) :
    (Mu X n).pullH u (i + 1) (δ hn i x) = δ (hn.pull u) i ((Gm X).pullH etale u i x) :=
  ((ses hn).R.naturality (ses (hn.pull u)).R
    ((Mu X n).psh.pullR etale u) ((Gm X).pullR etale u) ((Gm X).pullR etale u)
    (fun i y => ((inclusion hn).pullR etale u i y).symm)
    (fun i y => ((Gm.power X n).pullR etale u i y).symm)
    x).symm

lemma δ_eq_zero (i x) :
    δ hn i x = 0 ↔ ∃ y, n • y = x := by
  have e : δ hn i x = 0 ↔ ∃ y, (Gm.power X n).H etale i y = x :=
    (ses hn).R.exact_right i x
  simpa only [Gm.power_H] using e

lemma inclusion_down (h : m ∣ n) :
    (inclusion hm).comp (down X h).psh = (Gm.power X (n / m)).comp (inclusion hn) := by
  ext Y u s
  exact asUnit_power (hn.pull u) (hm.pull u) (n/m) (by rw [Nat.div_mul_cancel h]) s

lemma down_δ (h : m ∣ n) (i x) :
    (down X h).H (i + 1) (δ hn i x) = δ hm i x := by
  have h1 := congrArg (Psh.Hom.R etale) (inclusion_down hn hm h)
  rw [Psh.Hom.comp_R, Psh.Hom.comp_R] at h1
  have hg : (Gm.power X m).comp (Gm.power X (n / m)) = Gm.power X n := by
    ext Y u s
    change m • ((n / m) • s) = n • s
    rw [← mul_smul, Nat.mul_div_cancel' h]
  have h2 := congrArg (Psh.Hom.R etale) hg
  rw [Psh.Hom.comp_R] at h2
  have e := (ses hn).R.naturality (ses hm).R
    ((down X h).psh.R etale) ((Gm.power X (n / m)).R etale) (Cx.id _)
    (fun i a => congrArg (fun t => t.f i a) h1)
    (fun i a => congrArg (fun t => t.f i a) h2)
    (i := i) x
  rw [Cx.Hom.id_H] at e
  exact e.symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
