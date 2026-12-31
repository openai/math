module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Text
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Leg.LegBraid
public import OAI.NumberTheory.Langlands.BlochKato.TP.MULBraid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy

/-!
# Intertwining raw equalizers
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] {η : ℝ} {A : Set ℕ} {M : Roll F J} {spin : F.Spin}
  {L : Type} [Fintype L] {N : Roll F L} {C : Matrix J L (F.Op F ∅ 0)}

/-- Minimal geometric hypotheses for intertwining. -/
structure CardWise (S : Finset (Place ℚ)) (F : Fabric R (HD I K)) : Prop where
  envoy {x y} {e : Seam K} : x ≠ y → Postcard e → Envoy S x y (HS.const I e) (toll S x)
  monic {x y e} : x ≠ y → Postcard e → ∀ {d : HD I K},
    0 ≤ d → d.2 = 0 → F.Monic (edge x y e) d

def letters (C : Matrix J L (F.Op F ∅ 0)) :
    pages S F L d →ₗ[R] pages S F J d :=
  LinearMap.pi fun x => LinearMap.pi fun n =>
    cxMap C _ ∘ₗ LinearMap.proj n ∘ₗ LinearMap.proj x

lemma fair_letters (h : CardWise S F) (b : M.Braid N (Envoy S) C)
    (st : ∀ j l, (C j l).Stirs spin spin I.e)
    {u : pages S F L d} (hu : Fair S η A N spin d u) :
    Fair S η A M spin d (letters C u) where
  outside x hx := by
    funext n
    change cxMap _ _ (u x n) = 0
    rw [hu.outside x hx]; exact map_zero _
  keeps x _ _ k := by
    have eq := cxMap_up C k (u x _)
    rw [funext (hu.keeps x k)] at eq
    exact congrFun eq.symm
  dot x n := cxMap_dot st (hu.dot x n)
  ride x y e hx hy xy he n m r f hf flat := by
    have monic := h.monic xy he.1 (sub_nonneg.mpr hf.cost) (by simp [depth, pike, flat])
    exact (hu.ride x y e hx hy xy he n m f hf flat).braid hf monic (by simp)
      (b _ _ _ _ (h.envoy xy he.1))

variable (h : CardWise S F) (b : M.Braid N (Envoy S) C)
    (st : ∀ j l, (C j l).Stirs spin spin I.e)

def braid : Volume S η A N spin d →ₗ[R] Volume S η A M spin d :=
  (letters C).restrict fun _ => fair_letters h b st

lemma braid_apply (u : Volume S η A N spin d) (x n) :
    (braid h b st u).val x n = cxMap C _ (u.val x n) := rfl

lemma view_braid (u : Volume S η A N spin d) (x δ) :
    view x δ (braid h b st u) = cxMap C _ (view x δ u) :=
  (cxMap_up C (seen S d x δ) (u.val x 6)).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
