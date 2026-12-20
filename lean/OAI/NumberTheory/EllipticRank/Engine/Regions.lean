module
public import OAI.NumberTheory.EllipticRank.Engine.Core

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}

@[internal] def regions (s : AlphabetH) : NSA.Obj.{1} := ★(Set s.Store)
/-- A region of memory. -/
abbrev Region (s : AlphabetH) : Type 1 := regions s

instance : Membership (Store s) (Region s) := ⟨fun U j => ★(j ∈ U)⟩
instance : HasSubset (Region s) := ⟨fun U V => ∀ ⦃i⦄, i ∈ U → i ∈ V⟩
instance : Compl (Region s) := ⟨fun U => ★(Uᶜ)⟩

@[simp] theorem mem_compl {U : Region s} {i} : i ∈ Uᶜ ↔ i ∉ U := by standardize; rfl

@[simp] theorem compl_compl_region (U : Region s) : Uᶜᶜ = U := by standardize; simp

theorem flip_compl {U V : Region s} (h : U ⊆ Vᶜ) : V ⊆ Uᶜ :=
  fun _ v => mem_compl.mpr (fun u => mem_compl.mp (h u) v)

@[internal] def Socket.fn (f : Socket s) (j : Store s) : Store s := ★(f j)
instance : CoeFun (Socket s) (fun _ => Store s → Store s) := ⟨Socket.fn⟩

namespace Socket
variable (f g : Socket s)

@[internal] def range : Region s := ★(Set.range f)
theorem mem_range {j} : j ∈ f.range ↔ ∃ i, f i = j := by standardize; rfl
@[simp] theorem mem (i) : f i ∈ f.range := f.mem_range.mpr ⟨_,rfl⟩

@[internal] def comp : Socket s := ★(g.trans f)
@[simp] theorem comp_apply (i) : f.comp g i = f (g i) := by standardize; rfl

@[internal] def id (s : AlphabetH) : Socket s := ★(Function.Embedding.refl _)
@[simp] theorem id_apply (i) : id s i = i := by standardize; rfl

theorem injective : Function.Injective f := by
  intro x y h
  standardize with h
  exact f.injective h

@[ext] theorem ext (h : ∀ i, f i = g i) : f = g := by
  standardize with h; exact Function.Embedding.ext h

@[internal] def Apart : Prop := f.range ⊆ g.rangeᶜ
theorem Apart.symm {f g : Socket s} (h : f.Apart g) : g.Apart f := flip_compl h

end Socket

namespace Key

@[internal] def tag (k : Key s) : Tag s := ★(k.tag)
@[internal] def time (k : Key s) : ℝˢ := ★(k.time)
@[internal] def store (k : Key s) : Store s := ★(k.store)
@[internal] def rename (f : Socket s) (d : ℝˢ) (k : Key s) : Key s := ★(k.rename f d)

variable (f g : Socket s) (d e : ℝˢ) (k : Key s)

@[simp] theorem tag_rename : (k.rename f d).tag = k.tag := by standardize; rfl
@[simp] theorem time_rename : (k.rename f d).time = k.time + d := by standardize; rfl
@[simp] theorem store_rename : (k.rename f d).store = f k.store := by standardize; rfl

end Key
