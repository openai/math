module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X

/-! # Ports on a full model -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory

variable (R : Realization) [R.World]
variable {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {a : Budget α} {b : Budget β}
    {A : α → AxBlock ℝ I} {B : β → AxBlock ℝ J}

variable {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
namespace Model

variable {R} (M : Model R)
variable {w : α → Wrd I} (hw : M.Valid a A w)

lemma pulls (r : β → α) (le : (a.comp r).LinLe b) :
    (M.scan hw).Pulls r le (M.scan (hw.reindex r le)) :=
  ⟨M.reindex hw r le, M.reindex_test hw r le⟩

lemma fits_grow (r : β → α) (le : (a.comp r).LinLe b) (e : I ↪ J)
    (h : ∀ i, (A (r i)).Sub e (B i)) (hB : ∀ i, M.Allows (B i)) :
    (growPort R r le e h w).Fits (M.scan hw)
      (M.scan ((hw.reindex r le).reaxis hB (fun _ => e)))
      (M.grow hw r le e h hB) :=
  M.catalog.fits_grow hw r le e h hB

lemma fits_inflate (e : I ↪ J)
    (h : ∀ i, (A i).Sub e (C i)) (hC : ∀ i, M.Allows (C i)) :
    (inflatePort R a e h w).Fits (M.scan hw)
      (M.scan (hw.reaxis hC (fun _ => e))) (M.inflate hw e h hC) :=
  M.catalog.fits_inflate hw e h hC

lemma fits_stack {v : α → Wrd J} (hv : M.Valid a C v)
    (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (A i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (A i).s (C i).s)
    (hD : ∀ i, M.Allows (D i)) :
    (stackPort R a e f h k hd w v).Fits
      (M.scan hw) (M.scan hv) (M.scan (M.stack_valid hw hv e f hD)) (M.stack hw hv e f h k hd hD) :=
  M.catalog.fits_stack hw hv e f h k hd (M.stack_valid hw hv e f hD)

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
