module

public import OAI.NumberTheory.BSD.C04.Canon.CA
public import OAI.NumberTheory.BSD.C04.G.S.Lift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C04

open HeckeWeil.AR ShaFiniteness ProbabilityTheory C02
open BSD.C04.G (IsoGauss IsoGaussPi)

/-- Gaussian lift comparison between two arithmetic ambients. -/
structure Pair {K : NF} (A B : CA K) where
  rank_left : total A.L = 1
  G : F A.L → F B.L
  isoGauss : IsoGauss G
  dist_R (v f g) : dist (B.R v (G f)) (B.R v (G g)) = dist (A.R v f) (A.R v g)
  height (f) : B.h (G f) = A.h f
  height_cut (f) (hf : 0 < size f) (t : ℝ) :
    B.ht (cut (G f) (t * size f)) = ↑(gaussianPDFReal 0 1 t / size f) * A.h f
  optim (s f z) : G (A.opt s f z) = B.opt s (G f) (G z)
  tuple (r : ℕ) (hr : 0 < r) : (Fin r → F A.L) → F B.L
  tuple_diag (r hr f) : tuple r hr (fun _ => f) = G f
  isoGaussPi (r hr) : IsoGaussPi (tuple r hr)

lemma Pair.rank_right {K : NF} {A B : CA K} (P : Pair A B) : total B.L = 1 :=
  P.isoGauss.rank

end OAI.NumberTheory.BSD.C04
