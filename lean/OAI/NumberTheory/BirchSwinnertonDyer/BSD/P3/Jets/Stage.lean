module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Union
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs

/-!
# Global jets in a finite test

We package the unary wire and jet cuts at a finite modulus in `Stage`. Throughout
we frequently use the Freyd–Mitchell union module of all global sections of this wire;
it is the most convenient place for verifying equations of operators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P2 BSD.SharedCat FM _root_.CategoryTheory CategoryTheory
open Classical

/-- A joint vanishing requirement, allowing several different pencils, points, etc. -/
abbrev Job := Finset (JetIndex × ℝ)

variable {ι : Type*} [Finite ι]

def Job.family (j : ι → JetIndex) (d : ι → ℝ) : Job :=
  letI := Fintype.ofFinite ι
  Finset.univ.image fun i => (j i, d i)

@[simp] theorem Job.mem_family (j : ι → JetIndex) (d : ι → ℝ) (z) :
    z ∈ family j d ↔ ∃ i, (j i, d i) = z := by
  let := Fintype.ofFinite ι
  simp [family]

universe v u

structure Stage (C : Type u) [Category.{v} C] [Abelian C] where
  W : Sheet Pole C
  jet (p : Pole) (j : JetIndex) (s : ℝ) : Subobject (W.obj p)
  pull_jet {p q : Pole} (h : p ≤ q) (j s) : (jet q j s).pull (W.incl h) = jet p j s
  jet_anti (p j) : Antitone (jet p j)
  jet_zero (p j) : jet p j 0 = ⊤

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Stage

variable (T : Stage C) {p q : Pole}

/-- Cut by a joint vanishing requirement. -/
def cut (p) (A : Job) : Subobject (T.W.obj p) :=
  A.inf (fun z => T.jet p z.1 z.2)

theorem le_cut_iff (A) (X : Subobject (T.W.obj p)) :
    X ≤ T.cut p A ↔ ∀ z ∈ A, X ≤ T.jet p z.1 z.2 := Finset.le_inf_iff

theorem mem_cut (A) (x : El (T.W.obj p)) :
    x ∈ T.cut p A ↔ ∀ z ∈ A, x ∈ T.jet p z.1 z.2 := by
  unfold cut
  induction A using Finset.induction_on <;> simp_all

theorem mem_cut_family (j : ι → JetIndex) (d : ι → ℝ) (x : El (T.W.obj p)) :
    x ∈ T.cut p (.family j d) ↔ ∀ i, x ∈ T.jet p (j i) (d i) := by
  simp only [mem_cut, Job.mem_family]
  exact ⟨fun h i => h _ ⟨i,rfl⟩, by rintro h _ ⟨i,rfl⟩; exact h i⟩

@[simp] theorem cut_empty (p) : T.cut p ∅ = ⊤ := rfl
@[simp] theorem cut_singleton (p j s) : T.cut p {(j,s)} = T.jet p j s := by simp [cut]
@[simp] theorem cut_union (p A B) : T.cut p (A ∪ B) = T.cut p A ⊓ T.cut p B :=
  Finset.inf_union

@[simp] theorem pull_cut (h : p ≤ q) (A) :
    (T.cut q A).pull (T.W.incl h) = T.cut p A := by
  rw [FM.ext_iff]; intro x
  simp only [mem_pull, mem_cut]
  simp_rw [← mem_pull, T.pull_jet]

/-- Kernel in the union. -/
def kernel (A : Job) : Submodule (FM.R C) T.W.Union :=
  ⨆ p, (T.W.put (T.cut p A)).sub

@[simp] theorem emb_mem_kernel (x : El (T.W.obj p)) (A) :
    T.W.emb p x ∈ T.kernel A ↔ x ∈ T.cut p A := by
  have mono : Monotone fun q => (T.W.put (T.cut q A)).sub := by
    intro p q h
    rw [Sheet.Patch.sub_le_sub, ← T.W.put_push h, T.W.put_le_put, FM.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_push ..).mp hy
    rwa [← mem_pull, T.pull_cut]
  rw [kernel, Submodule.mem_iSup_of_directed _ mono.directed_le]
  refine ⟨?_, fun hx => ⟨p, by simpa⟩⟩
  rintro ⟨q,hq⟩
  obtain ⟨r,hp,hq'⟩ := exists_ge_ge p q
  rw [← T.pull_cut hp, mem_pull, ← T.W.emb_mem_put, T.W.emb_incl]
  exact mono hq' hq

/-- Union kernel of a single jet. -/
def van (j s) := T.kernel {(j,s)}

@[simp] theorem emb_mem_van (x : El (T.W.obj p)) (j s) :
    T.W.emb p x ∈ T.van j s ↔ x ∈ T.jet p j s := by simp [van]

theorem mem_kernel (x : T.W.Union) (A) :
    x ∈ T.kernel A ↔ ∀ z ∈ A, x ∈ T.van z.1 z.2 := by
  obtain ⟨p,x,rfl⟩ := T.W.exists_emb x
  simp [mem_cut]

theorem mem_kernel_family (x : T.W.Union) (j : ι → JetIndex) (d : ι → ℝ) :
    x ∈ T.kernel (.family j d) ↔ ∀ i, x ∈ T.van (j i) (d i) := by
  obtain ⟨p,x,rfl⟩ := T.W.exists_emb x
  simp [mem_cut_family]

theorem van_anti (j) : Antitone (T.van j) := by
  intro s t h x
  obtain ⟨p,x,rfl⟩ := T.W.exists_emb x
  rw [T.emb_mem_van, T.emb_mem_van]
  exact fun hx => mem_of_le (T.jet_anti p j h) hx

@[simp] theorem van_zero (j) : T.van j 0 = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨p,x,rfl⟩ := T.W.exists_emb x
  simp [T.jet_zero]

@[simp] theorem kernel_empty : T.kernel ∅ = ⊤ := by ext; simp [mem_kernel]

@[simp] theorem kernel_singleton (j s) : T.kernel {(j,s)} = T.van j s := rfl

@[simp] theorem kernel_union (A B) : T.kernel (A ∪ B) = T.kernel A ⊓ T.kernel B := by
  ext x
  obtain ⟨p,x,rfl⟩ := T.W.exists_emb x
  simp

theorem kernel_le_iff (A B) :
    T.kernel A ≤ T.kernel B ↔ ∀ p, T.cut p A ≤ T.cut p B := by
  simp only [FM.le_iff, ← T.emb_mem_kernel]
  refine ⟨fun h _ _ hx => h hx, ?_⟩
  intro h x
  obtain ⟨p,x,rfl⟩ := T.W.exists_emb x
  exact h p

theorem kernel_eq_bot_iff (A) :
    T.kernel A = ⊥ ↔ ∀ p, T.cut p A = ⊥ := by
  constructor
  · intro h p; rw [FM.ext_iff]
    intro x
    simp only [← T.emb_mem_kernel, h, Submodule.mem_bot, FM.mem_bot]
    simpa using (T.W.emb_injective p).eq_iff (a := x) (b := 0)
  · intro h; ext x
    obtain ⟨p,x,rfl⟩ := T.W.exists_emb x
    simpa [h] using (T.W.emb_injective p).eq_iff (a := x) (b := 0) |>.symm

theorem disjoint_kernel_iff (A B) :
    Disjoint (T.kernel A) (T.kernel B) ↔ ∀ p, Disjoint (T.cut p A) (T.cut p B) := by
  simp only [disjoint_iff, ← T.kernel_union, ← T.cut_union, kernel_eq_bot_iff]

/-- Splitting in global sections, with pole control. -/
structure Split (A B : Job) (c : Pole) : Prop where
  nonneg : 0 ≤ c
  disjoint : Disjoint (T.kernel A) (T.kernel B)
  cover (p : Pole) :
    T.W.cut (le_add_of_nonneg_right nonneg) ≤ T.cut (p+c) A ⊔ T.cut (p+c) B

abbrev Action := Module.End (FM.R C) T.W.Union

/-- Characterization of the associated projector. -/
structure Factors (f : T.Action) (A B : Job) : Prop where
  disjoint : Disjoint (T.kernel A) (T.kernel B)
  hit (x) : f x ∈ T.kernel A
  miss (x) : x - f x ∈ T.kernel B

/-- Shift estimate. -/
def Allows (f : T.Action) (c : Pole) : Prop :=
  ∀ p x, x ∈ T.W.span p → f x ∈ T.W.span (p+c)

variable {T} {f : T.Action} {A B : Job} {c : Pole}

theorem Split.symm (S : T.Split A B c) : T.Split B A c :=
  ⟨S.nonneg, S.disjoint.symm, fun p => sup_comm (T.cut (p+c) A) _ ▸ S.cover p⟩

namespace Factors
variable (F : T.Factors f A B)
include F

theorem eq_iff (x y) : f x = y ↔ y ∈ T.kernel A ∧ x-y ∈ T.kernel B := by
  refine ⟨fun e => e ▸ ⟨F.hit x, F.miss x⟩, ?_⟩
  rintro ⟨hy,h⟩
  have h' : f x - y ∈ T.kernel A ⊓ T.kernel B :=
    ⟨sub_mem (F.hit x) hy, by simpa using sub_mem h (F.miss x)⟩
  simpa [F.disjoint.eq_bot, sub_eq_zero] using h'

theorem fixed (x) : f x = x ↔ x ∈ T.kernel A := by simp [F.eq_iff x x]

theorem zero (x) : f x = 0 ↔ x ∈ T.kernel B := by simp [F.eq_iff]

theorem ext {g : T.Action} (G : T.Factors g A B) : f = g :=
  LinearMap.ext fun x => (F.eq_iff ..).mpr ⟨G.hit x, G.miss x⟩

theorem commute (g : T.Action)
    (ha : ∀ x ∈ T.kernel A, g x ∈ T.kernel A)
    (hb : ∀ x ∈ T.kernel B, g x ∈ T.kernel B) :
    Commute f g :=
  LinearMap.ext fun x => (F.eq_iff (g x) (g (f x))).mpr
    ⟨ha _ (F.hit x), by rw [← map_sub]; exact hb _ (F.miss x)⟩

theorem allows (S : T.Split A B c) : T.Allows f c := by
  intro p x hx
  rw [← T.W.put_cut (le_add_of_nonneg_right S.nonneg)] at hx
  have h := T.W.put_mono (S.cover p) hx
  rw [T.W.put_sup, Sheet.Patch.mem_sup] at h
  obtain ⟨y,hy,z,hz,rfl⟩ := h
  suffices f (y+z) = y by
    rw [this]; exact T.W.put_le_span _ hy
  rw [F.eq_iff, add_sub_cancel_left]
  obtain ⟨y,hy,rfl⟩ := hy
  obtain ⟨z,hz,rfl⟩ := hz
  rw [T.emb_mem_kernel, T.emb_mem_kernel]
  exact ⟨hy,hz⟩

end Factors

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
