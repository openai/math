module

public import OAI.NumberTheory.BSD.C09.Vol.Section
public import OAI.NumberTheory.BSD.C08.Diag.Def

public section

namespace OAI.NumberTheory.BSD.C09

open HeckeWeil.AR

variable {A : AC} [A.Tensor] {G : PhaseGroup}

structure Silks (T : Kernel A G) where
  K' (w : ℝ) (p : Profile G) : (T.tape w).Cut
  clear (w p) : (T.tape w).Clear (K' w p)
  len_K' (w p) : len (K' w p) = max (w - p.mass) 0
  K'_zero (w) : K' w 0 = ⊤
  K'_sup (w p q) : K' w (p ⊔ q) = K' w p ⊓ K' w q
  diag (w v p) (hp : T.cost.Regular p) :
    T.diag w T v p = ⨅ F, ⨅ H, ⨅ (_ : p.Rect F H), (K' w F).cross (K' v H)
  add {p F H} (hp : T.cost.Regular p) (h : p.Rect F H) (w v U V) :
    T.diag w T v p ⊓ (K' w U ⊗ₛ K' v V) ≤ (K' w (U+F)).cross (K' v (V+H))
  delete {ι : Type} [Fintype ι] (a : Arena T ι) (P : PGraph G ι)
    (p q : ι → Profile G)
    (hP : ∀ i j, T.cost.Regular (P i j))
    (hp : ∀ i, T.cost.Regular (p i))
    (hq : ∀ i, T.cost.Regular (q i)) :
    len (a.opp P p ⊓ ⨅ i, a.cyl i (K' (a.w i) (q i))) =
      T.volume P (fun i => P.eff a.w i - (p i).mass - (q i).mass)

lemma Silks.K'_anti {T : Kernel A G} (s : Silks T) (w) : Antitone (s.K' w) := by
  intro p q h
  rw [← sup_eq_right.mpr h, s.K'_sup]
  exact inf_le_left

end OAI.NumberTheory.BSD.C09
