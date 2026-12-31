module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Seats
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze

/-!
# Observer readout via a local probe

At a vertex y, use only the y port. Insert a heavy card x←y,
transfer to the x stamp on that card and read at the usual x depths.
Use every meromorphic representative (they will agree).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream Fabric.Op

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] {η : ℝ} {A : Set ℕ} {M : Roll F J} {spin : F.Spin}

def selectLeaf (y : ℕ) :
    Volume S η A M spin d →ₗ[E.R] Leaf S F J d y where
  toFun u := u.leaf y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (S M d)

structure Look (x y : ℕ) (e : Seam K) where
  n : ℕ
  s : HD I K
  g : Mat F J (edge x y e) s
  same : Same pureFees (bus S M x y e) g
  pays : nest S d y n + s ≤ nest S d x 6

namespace Look

variable {S M d} {x y : ℕ} {e : Seam K}

def ferry (l : Look S d M x y e) :
    Leaf S F J d y →ₗ[E.R] J → (F.slot (edge x y e) (nest S d x 6)).H 1 :=
  mh l.g 1 l.pays ∘ₗ LinearMap.proj l.n ∘ₗ (port ..).subtype ∘ₗ inc F _

def see (l : Look S d M x y e) (δ : ℝ) (j : J) :
    Leaf S F J d y →ₗ[E.R] (F.slot (edge x y e) (glimpse S d x δ)).H 1 :=
  (F.up _ (seen ..)).H 1 ∘ₗ LinearMap.proj j ∘ₗ l.ferry

lemma anti (l : Look S d M x y e) {δ ε : ℝ} (le : δ ≤ ε) (j : J) :
    (l.see ε j).ker ≤ (l.see δ j).ker := by
  intro u hu
  rw [LinearMap.mem_ker] at *
  have : (F.up _ (glimpse_anti S d x le)).H 1 (l.see ε j u) = l.see δ j u :=
    up_comp _ _ _
  rw [← this, hu, map_zero]

end Look

def probe (M : Roll F J) (x y : ℕ) (e : Seam K) : Crown.Gaze E (Leaf S F J d y) where
  ker δ := ⨅ l : Look S d M x y e, ⨅ j, (l.see δ j).ker
  anti _ _ h := iInf_mono fun l => iInf_mono (l.anti h)

variable {S M d} {x y : ℕ} {e : Seam K}

lemma Look.after (l : Look S d M x y e) (seats : Seats S F x y e)
    (u : Volume S η A M spin d) (h : Match S M e (u.leaf x) (u.leaf y)) (δ : ℝ) (j : J) :
    l.see δ j (u.leaf y) =
      (F.res (Set.empty_subset _) _).H 1 (view x δ u j) := by
  have ferr : l.ferry (u.leaf y) = (inc F _ (u.leaf x)).val 6 :=
    Step.eval (nest_anti ..) seats.strong h l.same l.pays
  change (F.up _ _).H 1 (l.ferry _ j) = _
  rw [ferr]
  exact (cov_up (F.covers_subset (Set.empty_subset _)) _ _).symm

lemma Seats.look (s : Seats S F x y e) : Nonempty (Look S d M x y e) := by
  obtain ⟨_, _, _, eq, pays⟩ := s.feasible (d:=d) (M:=M) 6
  exact ⟨⟨_, _, _, eq, pays⟩⟩

lemma probe_leaf (s : Seats S F x y e)
    (u : Volume S η A M spin d) (h : Match S M e (u.leaf x) (u.leaf y)) (δ : NNReal)
    (inj : Function.Injective ((F.res (Set.empty_subset (edge x y e)) (glimpse S d x δ)).H 1)) :
    u.leaf y ∈ (probe S d M x y e).ker δ ↔ view x δ u = 0 := by
  change (u.leaf y ∈ ⨅ l : Look S d M x y e, ⨅ j, (l.see δ j).ker) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · obtain ⟨l⟩ := s.look (d:=d) (M:=M)
    intro k
    funext j
    apply inj
    rw [Pi.zero_apply, map_zero, ← l.after s u h]
    exact k _ _
  · intro k l j
    rw [l.after s u h, k, Pi.zero_apply, map_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
