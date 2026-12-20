module
public import OAI.NumberTheory.BSD.C12.Diag.ZSeq
public import OAI.NumberTheory.BSD.C10.Indice
public import OAI.NumberTheory.BSD.UltrafilterSum

/-!
# Two query choices and two ultrafilter indices

A pick on a site chooses a fixed probe and compact sequence of
translations, and decides whether to use the vertical or horizontal
list of fresh anchors. Implementation of a query additionally uses
an inner index in the horizontal case.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Quaternion

namespace OAI.NumberTheory.BSD.C10

@[ext] structure Pick (G : PhaseGroup) (ι : Type) where
  mode : Facet
  x : ℍ
  z : ZSeq ι G

namespace Pick

variable {G : PhaseGroup} {ι κ : Type} (c : Pick G ι)

def actual (i : ι) : ℍ := c.x * Z.mark (c.z i)

def probe (u : Ultrafilter ι) : ℍ := c.x * (c.z.lim u).mark

theorem tendsto (u : Ultrafilter ι) : Tendsto c.actual u (𝓝 (c.probe u)) :=
  tendsto_const_nhds.mul (Z.continuous_mark.continuousAt.tendsto.comp (c.z.tendsto_lim u))

def plain (m : Facet) (x : ℍ) : Pick G ι := ⟨m, x, 1⟩

@[simp] theorem plain_mode (m x) : (plain m x : Pick G ι).mode = m := rfl
@[simp] theorem plain_x (m x) : (plain m x : Pick G ι).x = x := rfl
@[simp] theorem plain_z (m x) : (plain m x : Pick G ι).z = 1 := rfl

@[simp] theorem plain_actual (m x i) : (plain m x : Pick G ι).actual i = x := by
  simp [actual]

@[simp] theorem plain_probe (m x u) : (plain m x : Pick G ι).probe u = x := by
  simp [probe]

def tr (s : ZSeq ι G) : Pick G ι := { c with z := c.z * s }

variable (s s' : ZSeq ι G)

@[simp] theorem tr_mode : (c.tr s).mode = c.mode := rfl
@[simp] theorem tr_x : (c.tr s).x = c.x := rfl
@[simp] theorem tr_z : (c.tr s).z = c.z * s := rfl

@[simp] theorem tr_actual (i) : (c.tr s).actual i = c.actual i * Z.mark (s i) := by
  simp [actual, mul_assoc]

@[simp] theorem tr_probe (u) : (c.tr s).probe u = c.probe u * (s.lim u).mark := by
  simp [probe, mul_assoc]

@[simp] theorem tr_one : c.tr 1 = c := by simp [tr]

@[simp] theorem tr_tr : (c.tr s).tr s' = c.tr (s * s') := by simp [tr, mul_assoc]

/-- Reindex (e.g., at a fixed selection and quadrature index). -/
def comp (f : κ → ι) : Pick G κ := { c with z := c.z.comp f }

@[simp] theorem comp_mode (f : κ → ι) : (c.comp f).mode = c.mode := rfl
@[simp] theorem comp_x (f : κ → ι) : (c.comp f).x = c.x := rfl
@[simp] theorem comp_z (f : κ → ι) : (c.comp f).z = c.z.comp f := rfl
@[simp] theorem comp_actual (f : κ → ι) (i) : (c.comp f).actual i = c.actual (f i) := rfl

end Pick

variable {ι : Type*}

/-- Joint ultrafilter with inner index j. -/
abbrev plusJ (u : Ultrafilter ι) : Ultrafilter (Σ _ : ι, ℕ) :=
  uSum u fun _ => free

/-- Selection argument for uniformity. -/
theorem eventually_of_selections {l : Filter ι} {α : ι → Sort*} [∀ i, Nonempty (α i)]
    {P : (i : ι) → α i → Prop}
    (h : ∀ f : ∀ i, α i, ∀ᶠ i in l, P i (f i)) :
    ∀ᶠ i in l, ∀ a, P i a := by
  refine (h (fun i => Classical.epsilon fun a => ¬ P i a)).mono fun i hi a => ?_
  by_contra ha
  exact (Classical.epsilon_spec (show ∃ x, ¬ P i x from ⟨a, ha⟩)) hi

variable {u : Ultrafilter ι}

theorem eventually_plusJ {P : (Σ _ : ι, ℕ) → Prop} :
    (∀ᶠ k in plusJ u, P k) ↔ ∀ᶠ i in u, ∀ᶠ j in free, P ⟨i,j⟩ :=
  Iff.rfl

theorem eventually_plusJ_of_selections {P : (Σ _ : ι, ℕ) → Prop}
    (h : ∀ f : ι → ℕ, ∀ᶠ i in u, P ⟨i, f i⟩) :
    ∀ᶠ k in plusJ u, P k :=
  eventually_plusJ.mpr ((eventually_of_selections (P := fun i j => P ⟨i,j⟩) h).mono
    fun _ hi => .of_forall hi)

theorem tendsto_plusJ_of_selections {β : Type*} {l : Filter β}
    {g : (Σ _ : ι, ℕ) → β}
    (h : ∀ f : ι → ℕ, Tendsto (fun i => g ⟨i, f i⟩) u l) :
    Tendsto g (plusJ u) l :=
  fun s hs => eventually_plusJ_of_selections (P := fun k => g k ∈ s) fun f => h f hs

end OAI.NumberTheory.BSD.C10
