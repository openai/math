module

public import OAI.AlgebraicGeometry.Langlands.Betti.Opposed
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Cohom

/-!
# Hodge decomposition in the smooth forms model

Definitions and elementary functorial properties; not the proof of opposition.
On smooth proper schemes over ℂ these are the usual Hodge filtration
and Hodge summands on complex Betti cohomology. "Decomposition" will
mean that the filtrations are opposed.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Form

open EtaleTheory

variable (X Y Z : Type) [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z]
  {p q i j k : ℕ}


/-- Hodge filtration indexed by ℤ. -/
def F (i : ℕ) (a : ℤ) : Submodule ℂ (H X i) := filH X i a.toNat

/-- Conjugate Hodge filtration. -/
def barF (i : ℕ) (b : ℤ) : Submodule ℂ (H X i) :=
  (F X i b).comap (ccH X i)

/-- (a, i − a) summand. -/
def hodge (i : ℕ) (a : ℤ) := F X i a ⊓ barF X i (i-a)

def Decomposition : Prop := ∀ i, Opposed i (F X i) (barF X i)

variable {X Y Z} {a b : ℤ} {x : H X i} {f : X → Y}

lemma F_anti (h : a ≤ b) : F X i b ≤ F X i a := filH_anti (by omega)

lemma barF_anti (h : a ≤ b) : barF X i b ≤ barF X i a :=
  fun _ hx => F_anti h hx

lemma F_zero : F X i 0 = ⊤ := filH_zero

lemma mem_barF : x ∈ barF X i b ↔ ccH X i x ∈ F X i b := Iff.rfl


lemma barF_zero : barF X i 0 = ⊤ :=
  top_unique fun _ _ => mem_barF.mpr (by rw [F_zero]; trivial)

lemma ccH_barF (hx : x ∈ F X i a) : ccH X i x ∈ barF X i a := by
  rwa [mem_barF, ccH_ccH]

lemma decomposition (h : ∀ i a, IsCompl (F X i a) (barF X i (i+1-a))) :
    Decomposition X := fun i =>
  ⟨fun _ _ => F_anti, fun _ _ => barF_anti, F_zero, barF_zero, h i⟩

lemma pullH_F (hf : Holo f) {y} (hy : y ∈ F Y i a) : pullH hf i y ∈ F X i a :=
  pullH_fil hf hy

lemma pullH_barF (hf : Holo f) {y} (hy : y ∈ barF Y i a) :
    pullH hf i y ∈ barF X i a := by
  rw [mem_barF, ← pullH_ccH]
  exact pullH_F hf hy

lemma pullH_hodge (hf : Holo f) {y} (hy : y ∈ hodge Y i a) :
    pullH hf i y ∈ hodge X i a :=
  ⟨pullH_F hf hy.1, pullH_barF hf hy.2⟩

lemma ccH_hodge (hx : x ∈ hodge X i a) : ccH X i x ∈ hodge X i (i-a) :=
  ⟨hx.2, by rw [sub_sub_cancel]; exact ccH_barF hx.1⟩

lemma antiPullH_hodge (hf : Anti f) {y} (hy : y ∈ hodge Y i a) :
    antiPullH hf i y ∈ hodge X i (i-a) := by
  constructor
  · have h := antiPullH_fil hf hy.2
    rwa [antiPullH_ccH, ccH_ccH] at h
  · rw [sub_sub_cancel]
    exact antiPullH_fil hf hy.1


lemma cup_F (e : i+j=k) {y} (hx : x ∈ F X i a) (hy : y ∈ F X j b) :
    (H X).cup e x y ∈ F X k (a+b) :=
  filH_anti (by omega) (cup_filH e hx hy)

lemma cup_hodge (e : i+j=k) {y} (hx : x ∈ hodge X i a) (hy : y ∈ hodge X j b) :
    (H X).cup e x y ∈ hodge X k (a+b) := by
  refine ⟨cup_F e hx.1 hy.1, ?_⟩
  apply mem_barF.mpr
  rw [ccH_cup, show (k:ℤ)-(a+b) = (i-a)+(j-b) by omega]
  exact cup_F e hx.2 hy.2

lemma hodge_zero : hodge X 0 0 = ⊤ := by
  simp [hodge, F_zero, barF_zero]

namespace Decomposition

def colors (h : Decomposition X) (i : ℕ) : Colors i (H X i) :=
  (h i).colors

variable (h : Decomposition X)

@[simp] lemma sector (i a) : (h.colors i).sector a = hodge X i a :=
  (h i).sector a

include h in
@[elab_as_elim] lemma induction {P : H X i → Prop} (x : H X i)
    (pure : ∀ a x, x ∈ hodge X i a → P x)
    (add : ∀ x y, P x → P y → P (x+y)) : P x :=
  (h.colors i).induction x (fun a y hy => pure a y (by rwa [sector] at hy)) add


/-- Weil operator. -/
def C (h : Decomposition X) (i : ℕ) : Module.End ℂ (H X i) :=
  (h.colors i).scale (fun a => Complex.I ^ (2*a-i))

/-- Conjugation followed by the Weil operator. -/
def J (h : Decomposition X) (i : ℕ) : H X i →ₗ⋆[ℂ] H X i :=
  (h.C i).comp (ccH X i)

lemma C_hodge (hx : x ∈ hodge X i a) :
    h.C i x = Complex.I ^ (2*a-i) • x :=
  (h.colors i).scale_sector (fun t => Complex.I ^ (2*t-i))
    (by rwa [sector])

lemma J_hodge (hx : x ∈ hodge X i a) :
    h.J i x = Complex.I ^ ((i:ℤ)-2*a) • ccH X i x := by
  rw [J, LinearMap.comp_apply, h.C_hodge (ccH_hodge hx),
    show 2*((i:ℤ)-a)-i = (i:ℤ)-2*a by omega]

lemma J_one : h.J 0 (H X).one = (H X).one := by
  rw [h.J_hodge (a := 0) (by rw [hodge_zero]; trivial), ccH_one]
  simp

lemma J_fix_two {u} (hcc : ccH X 2 u = u) (hf : u ∈ filH X 2 1) :
    h.J 2 u = u := by
  have hu : u ∈ hodge X 2 1 := ⟨hf, by apply mem_barF.mpr; rw [hcc]; exact hf⟩
  rw [h.J_hodge hu, hcc]
  simp


lemma J_pull (hy : Decomposition Y) (hf : Holo f) (y : H Y i) :
    h.J i (pullH hf i y) = pullH hf i (hy.J i y) := by
  induction y using hy.induction with
  | pure a y h' =>
    rw [h.J_hodge (pullH_hodge hf h'), hy.J_hodge h', map_smul, pullH_ccH]
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

lemma J_cup (e : i+j=k) (x : H X i) (y : H X j) :
    h.J k ((H X).cup e x y) = (H X).cup e (h.J i x) (h.J j y) := by
  induction x using h.induction with
  | pure a x hx =>
    induction y using h.induction with
    | pure b y hy =>
      rw [h.J_hodge (cup_hodge e hx hy), h.J_hodge hx, h.J_hodge hy, ccH_cup,
        show (k:ℤ)-2*(a+b) = (i-2*a)+(j-2*b) by omega,
        zpow_add₀ Complex.I_ne_zero, map_smul ((H X).cup e), LinearMap.smul_apply, map_smul, smul_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

end Decomposition
end OAI.AlgebraicGeometry.Langlands.Betti.Form
