module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# A ladder calculation
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Ladder operators along a set of simple roots, with indexing coroot data. -/
structure Ladder (s : Set H) (c : H → H) (V : Type) [AddCommGroup V] [Module ℂ V] where
  ht : H → Module.End ℂ V
  up : s → Module.End ℂ V
  dn : s → Module.End ℂ V
  ht_up (x a v) : ht x (up a v) = up a (ht x v) + (⟪(a:H),x⟫ : ℂ) • up a v
  ht_dn (x a v) : ht x (dn a v) = dn a (ht x v) - (⟪(a:H),x⟫ : ℂ) • dn a v
  diag (a v) : up a (dn a v) = dn a (up a v) + ht (c a) v
  off {a b} : a ≠ b → ∀ v, up a (dn b v) = dn b (up a v)

variable {s : Set H} {c : H → H} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Ladder
variable (L : Ladder s c V)

/-- A simultaneous eigenspace. -/
def space (m : H) : Submodule ℂ V :=
  ⨅ x : H, (L.ht x).eigenspace (⟪m,x⟫ : ℂ)

def Weight (m : H) (v : V) : Prop := ∀ x, L.ht x v = (⟪m,x⟫ : ℂ) • v

structure High (m : H) (v : V) : Prop where
  wt : L.Weight m v
  up (a) : L.up a v = 0

def Has (m : H) : Prop := ∃ v, L.Weight m v ∧ v ≠ 0

variable {m : H} {v : V}

theorem mem_space : v ∈ L.space m ↔ L.Weight m v := by
  simp [space,Weight,Submodule.mem_iInf]

variable {L} in
theorem Weight.up (hv : L.Weight m v) (a : s) : L.Weight (m+a) (L.up a v) := by
  intro x
  rw [L.ht_up,hv,map_smul,inner_add_left,Complex.ofReal_add,add_smul]

variable {L} in
theorem Weight.dn (hv : L.Weight m v) (a : s) : L.Weight (m-a) (L.dn a v) := by
  intro x
  rw [L.ht_dn,hv,map_smul,inner_sub_left,Complex.ofReal_sub,sub_smul]

structure Stable (W : Submodule ℂ V) : Prop where
  ht (x) : ∀ {v}, v ∈ W → L.ht x v ∈ W
  up (a) : ∀ {v}, v ∈ W → L.up a v ∈ W
  dn (a) : ∀ {v}, v ∈ W → L.dn a v ∈ W

def Simple : Prop := ∀ W, L.Stable W → W = ⊥ ∨ W = ⊤

def word : List s → Module.End ℂ V
  | [] => 1
  | a :: l => L.dn a * word l

@[simp] theorem word_nil : L.word [] = 1 := rfl

theorem word_cons (a : s) (l : List s) : L.word (a :: l) = L.dn a * L.word l := rfl

variable {L} in
theorem Weight.word (hv : L.Weight m v) (l : List s) :
    L.Weight (m - (l.map (↑)).sum) (L.word l v) := by
  induction l with
  | nil => simpa using hv
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,add_comm,←sub_sub]
    exact ih.dn a

/-- Span after lowering. -/
def down (S : Set V) : Submodule ℂ V :=
  Submodule.span ℂ {u | ∃ l, ∃ v ∈ S, L.word l v = u}

variable {S : Set V}

theorem down_le {W : Submodule ℂ V} (h : ∀ l v, v ∈ S → L.word l v ∈ W) :
    L.down S ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨l,v,hv,rfl⟩; exact h l v hv)

theorem word_down (l : List s) (hv : v ∈ S) : L.word l v ∈ L.down S :=
  Submodule.subset_span ⟨l,v,hv,rfl⟩


theorem mem_down (hv : v ∈ S) : v ∈ L.down S :=
  L.word_down [] hv

theorem stable_down
    (hh : ∀ x v, v ∈ S → L.ht x v ∈ L.down S)
    (hu : ∀ a v, v ∈ S → L.up a v ∈ L.down S) : L.Stable (L.down S) := by
  have dn (a : s) : L.down S ≤ (L.down S).comap (L.dn a) :=
    L.down_le fun l v hv => L.word_down (a :: l) hv
  have ht (x : H) : L.down S ≤ (L.down S).comap (L.ht x) := by
    apply L.down_le
    intro l v hv
    change L.ht x _ ∈ L.down S
    induction l with
    | nil => exact hh x _ hv
    | cons a l ih =>
      rw [word_cons,Module.End.mul_apply,L.ht_dn]
      exact sub_mem (dn a ih) (Submodule.smul_mem _ _ (L.word_down (a::l) hv))
  refine ⟨fun x _ h => ht x h, ?_, fun a _ h => dn a h⟩
  intro a
  change L.down S ≤ (L.down S).comap (L.up a)
  apply L.down_le
  intro l v hv
  change L.up a _ ∈ L.down S
  induction l with
  | nil => exact hu a _ hv
  | cons b l ih =>
    rw [word_cons,Module.End.mul_apply]
    by_cases h : a = b
    · subst b
      rw [L.diag]
      exact add_mem (dn a ih) (ht _ (L.word_down l hv))
    rw [L.off h]
    exact dn b ih


variable {L}

theorem High.stable (hv : L.High m v) : L.Stable (L.down {v}) :=
  L.stable_down
    (by rintro x _ rfl; rw [hv.wt]; exact Submodule.smul_mem _ _ (L.mem_down rfl))
    (by rintro a _ rfl; rw [hv.up]; exact zero_mem _)

theorem High.cyclic (hv : L.High m v) (simple : L.Simple) (nz : v ≠ 0) :
    L.down {v} = ⊤ :=
  (simple _ hv.stable).resolve_left fun e =>
    nz (Submodule.mem_bot ℂ |>.mp (e ▸ L.mem_down rfl))

variable (L)

/-- Eigenspaces below a height. -/
def below (x : H) (t : ℝ) : Submodule ℂ V :=
  ⨆ z ∈ {z : ℂ | z.re < t}, (L.ht x).eigenspace z

variable {L} {x : H} {t : ℝ}

theorem Weight.below (hv : L.Weight m v) (lt : ⟪m,x⟫ < t) : v ∈ L.below x t :=
  Submodule.mem_iSup_of_mem (⟪m,x⟫ : ℂ) (Submodule.mem_iSup_of_mem
    (show (⟪m,x⟫ : ℂ).re < t from lt) (Module.End.mem_eigenspace_iff.mpr (hv x)))

theorem Weight.zero (hv : L.Weight m v) (le : t ≤ ⟪m,x⟫) (low : v ∈ L.below x t) : v = 0 :=
  Submodule.disjoint_def.mp
    ((L.ht x).eigenspaces_iSupIndep.disjoint_biSup (show (⟪m,x⟫ : ℂ) ∉ {z : ℂ | z.re < t} by simpa using le)) v
    (Module.End.mem_eigenspace_iff.mpr (hv x)) low


def Strict (s : Set H) (x : H) : Prop := ∀ a : s, 0 < ⟪(a:H),x⟫

theorem Weight.word_below (hv : L.Weight m v) (hx : Strict s x) (l : List s)
    (lt : ⟪m,x⟫ ≤ t) (strong : l = [] → ⟪m,x⟫ < t) :
    L.word l v ∈ L.below x t := by
  apply (hv.word l).below
  rw [inner_sub_left]
  have nn (r : List s) : 0 ≤ ⟪(r.map (↑)).sum,x⟫ := by
    induction r with
    | nil => simp
    | cons a r ih =>
      rw [List.map_cons,List.sum_cons,inner_add_left]
      exact add_nonneg (hx a).le ih
  cases l with
  | nil => simpa using strong rfl
  | cons a l =>
    rw [List.map_cons,List.sum_cons,inner_add_left]
    exact (sub_lt_self _ (add_pos_of_pos_of_nonneg (hx a) (nn l))).trans_le lt

theorem Weight.top (hv : L.Weight m v) (hx : Strict s x)
    {w : V} (hw : L.Weight m w) (hw' : w ∈ L.down {v}) : w ∈ ℂ ∙ v := by
  have : L.down {v} ≤ (ℂ ∙ v) ⊔ L.below x ⟪m,x⟫ := by
    apply L.down_le
    rintro l y (h : y = v)
    subst y
    by_cases h : l = []
    · subst l
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    exact Submodule.mem_sup_right (hv.word_below hx l le_rfl fun e => (h e).elim)
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (this hw')
  have ha' : a ∈ L.space m :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (L.mem_space.mpr hv) ha
  have : b ∈ L.space m := by
    rw [← eq] at hw
    simpa using (L.space m).sub_mem (L.mem_space.mpr hw) ha'
  rw [← eq,(L.mem_space.mp this).zero le_rfl hb,add_zero]
  exact ha

theorem High.bound (hv : L.High m v) (hx : Strict s x) (simple : L.Simple) (nz : v ≠ 0)
    {b : H} (hb : L.Has b) : ⟪b,x⟫ ≤ ⟪m,x⟫ := by
  by_contra! lt
  obtain ⟨w,hw,w0⟩ := hb
  have : L.down {v} ≤ L.below x ⟪b,x⟫ := by
    apply L.down_le
    rintro l _ rfl
    exact hv.wt.word_below hx l lt.le fun _ => lt
  rw [hv.cyclic simple nz] at this
  exact w0 (hw.zero le_rfl (this Submodule.mem_top))

end Ladder
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
