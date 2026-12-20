module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Defs

/-! A pair of marker axes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Equiv (Perm swap)

/-- Input and output axes of an edge. -/
@[ext]
structure Face where
  a : ℕ
  b : ℕ
  ne : a ≠ b
  deriving DecidableEq

/-- Color data. -/
@[ext]
structure Shape where
  src : Color
  tgt : Color
  deriving DecidableEq

namespace Face

instance : Inhabited Face := ⟨⟨0,1,by simp⟩⟩

variable (e f : Face)

def supp : Finset ℕ := {e.a, e.b}

def shape : Shape := ⟨color e.a, color e.b⟩

def rv : Face := ⟨e.b,e.a,e.ne.symm⟩

/-- Diagonal width. -/
def diag (x y : ℝ) : HMat ℕ := x • HMat.diagId {e.a} + y • HMat.diagId {e.b}

@[simp] lemma shape_src : e.shape.src = color e.a := rfl
@[simp] lemma shape_tgt : e.shape.tgt = color e.b := rfl

@[simp] lemma rv_a : e.rv.a = e.b := rfl
@[simp] lemma rv_b : e.rv.b = e.a := rfl
@[simp] lemma rv_rv : e.rv.rv = e := rfl

lemma mem_supp (i) : i ∈ e.supp ↔ i = e.a ∨ i = e.b := by simp [supp]

@[simp] lemma a_mem : e.a ∈ e.supp := (e.mem_supp _).mpr (.inl rfl)
@[simp] lemma b_mem : e.b ∈ e.supp := (e.mem_supp _).mpr (.inr rfl)

@[simp] lemma card_supp : e.supp.card = 2 := by simp [supp,e.ne]

@[simp] lemma supp_rv : e.rv.supp = e.supp := by
  ext; simp [mem_supp, or_comm]

@[simp] lemma diag_rv (x y) : e.rv.diag x y = e.diag y x := by
  simp [diag, add_comm]

lemma ne_of_disjoint {e f : Face} (d : Disjoint e.supp f.supp) : e ≠ f := by
  rintro rfl
  exact Finset.disjoint_left.mp d e.a_mem e.a_mem

lemma disjoint_left {s : Finset ℕ} : Disjoint e.supp s ↔ e.a ∉ s ∧ e.b ∉ s := by
  simp [supp]

lemma disjoint_right {s : Finset ℕ} : Disjoint s e.supp ↔ e.a ∉ s ∧ e.b ∉ s :=
  disjoint_comm.trans e.disjoint_left

lemma exists_axis (c : Color) (s : Finset ℕ) : ∃ i, color i = c ∧ i ∉ s := by
  have h : Set.Infinite {i | color i = c} :=
    Set.infinite_coe_iff.mp (inferInstanceAs (Infinite {i // color i = c}))
  exact h.exists_notMem_finset s

lemma fresh (s : Finset ℕ) (g : Shape) :
    ∃ e : Face, e.shape = g ∧ Disjoint e.supp s := by
  obtain ⟨i,hi,ni⟩ := exists_axis g.src s
  obtain ⟨j,hj,nj⟩ := exists_axis g.tgt (insert i s)
  simp only [Finset.mem_insert, not_or] at nj
  exact ⟨⟨i,j,Ne.symm nj.1⟩, Shape.ext hi hj, (disjoint_left _).mpr ⟨ni,nj.2⟩⟩

/-- Reassignment of axes. -/
structure Maps (σ : ℕ → ℕ) : Prop where
  a : σ e.a = f.a
  b : σ e.b = f.b

/-- Canonical permutation between faces, moving as few axes as possible. -/
def perm : Perm ℕ :=
  (swap e.a f.a).trans (swap ((swap e.a f.a) e.b) f.b)

lemma perm_b : e.perm f e.b = f.b :=
  Equiv.swap_apply_left _ _

lemma perm_a : e.perm f e.a = f.a := by
  refine Eq.trans (Equiv.swap_apply_of_ne_of_ne ?_ ?_) (Equiv.swap_apply_left ..)
  · exact (swap e.a f.a).injective.ne e.ne
  · simp [f.ne]

lemma maps_perm : e.Maps f (e.perm f) :=
  ⟨e.perm_a f, e.perm_b f⟩

@[simp] lemma perm_self : e.perm e = Equiv.refl _ := by simp [perm]

variable {e f}

lemma perm_outside {i} (hi : i ∉ e.supp) (hi' : i ∉ f.supp) : e.perm f i = i := by
  simp only [mem_supp, not_or] at hi hi'
  have h := Equiv.swap_apply_of_ne_of_ne hi.1 hi'.1
  exact Eq.trans (Equiv.swap_apply_of_ne_of_ne ((swap e.a f.a).injective.ne hi.2)
    (h.symm ▸ hi'.2)) h

private lemma color_swap {a b} (h : color a = color b) (i) :
    color (swap a b i) = color i := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all


lemma color_perm (h : e.shape = f.shape) (i) : color (e.perm f i) = color i :=
  let h₁ : color e.a = color f.a := congrArg Shape.src h
  let h₂ : color e.b = color f.b := congrArg Shape.tgt h
  (color_swap ((color_swap h₁ _).trans h₂) _).trans (color_swap h₁ i)

namespace Maps

variable {σ : ℕ → ℕ}

lemma on (h : e.Maps f σ) {i} (hi : i ∈ e.supp) : σ i ∈ f.supp := by
  rcases (e.mem_supp i).mp hi with rfl|rfl <;> simp [h.a,h.b]

lemma mapsTo (h : e.Maps f σ) : Set.MapsTo σ e.supp f.supp :=
  fun _ => h.on

lemma bijOn (h : e.Maps f σ) : Set.BijOn σ e.supp f.supp := by
  refine ⟨h.mapsTo, ?_, ?_⟩
  · intro i hi j hj
    rcases (e.mem_supp i).mp hi with rfl|rfl <;>
      rcases (e.mem_supp j).mp hj with rfl|rfl <;> simp [h.a,h.b,f.ne,f.ne.symm]
  · intro i hi
    rcases (f.mem_supp i).mp hi with rfl|rfl
    · exact ⟨e.a,e.a_mem,h.a⟩
    · exact ⟨e.b,e.b_mem,h.b⟩

lemma shape (h : e.Maps f σ) (hc : ∀ i, color (σ i) = color i) :
    e.shape = f.shape :=
  Shape.ext ((hc _).symm.trans (congrArg color h.a)) ((hc _).symm.trans (congrArg color h.b))


lemma eqOn {τ} (h : e.Maps f σ) (h' : e.Maps f τ) : Set.EqOn σ τ e.supp := by
  intro i hi
  rcases (e.mem_supp i).mp hi with rfl|rfl <;> simp [h.a,h.b,h'.a,h'.b]

lemma self : e.Maps e id := ⟨rfl,rfl⟩

lemma trans {g τ} (h : e.Maps f σ) (h' : f.Maps g τ) : e.Maps g (τ ∘ σ) :=
  ⟨(congrArg τ h.a).trans h'.a, (congrArg τ h.b).trans h'.b⟩

lemma symm {σ : Perm ℕ} (h : e.Maps f σ) : f.Maps e σ.symm :=
  ⟨by rw [← h.a, σ.symm_apply_apply], by rw [← h.b, σ.symm_apply_apply]⟩

lemma rv (h : e.Maps f σ) : e.rv.Maps f.rv σ := ⟨h.b,h.a⟩

end Maps

lemma maps_perm_outside {g : Face} (de : Disjoint e.supp g.supp)
    (df : Disjoint f.supp g.supp) : g.Maps g (e.perm f) :=
  let h {i} (hi : i ∈ g.supp) : e.perm f i = i :=
    perm_outside (Finset.disjoint_left.mp de.symm hi)
      (Finset.disjoint_left.mp df.symm hi)
  ⟨h g.a_mem, h g.b_mem⟩

end Face
end OAI.NumberTheory.BSD.RADCOM.Ori
