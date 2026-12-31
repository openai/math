module

public import OAI.NumberTheory.Langlands.SbFactor
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.GaloisConnection.Basic

/-! # Basic subobject lattice -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac
variable {C : Ac} [Abel C] {X Y Z W : C}

namespace Sb

@[simp] theorem neg_mem_iff {S : Sb X} {x} : -x ∈ S ↔ x ∈ S :=
  ⟨fun h => by simpa using S.neg_mem h, fun h => S.neg_mem h⟩

instance : IsModularLattice (Sb X) where
  sup_inf_le_assoc_of_le := by
    intro S T U h
    rintro _ ⟨⟨x,hx,y,hy,rfl⟩,hz⟩
    have hy' : y ∈ U := by simpa using U.sub_mem hz (h hx)
    exact ⟨x,hx,y,⟨hy,hy'⟩,rfl⟩

theorem mem_sup_iff {S T : Sb X} {x} : x ∈ S ⊔ T ↔ ∃ y ∈ S, x - y ∈ T := by
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩; exact ⟨y,hy,by simpa⟩
  · rintro ⟨y,hy,h⟩; exact ⟨y,hy,_,h,by simp⟩

end Sb

namespace Mor

theorem push_le_iff {f : Mor X Y} {S T} : f.push S ≤ T ↔ S ≤ f.pull T :=
  sends_iff_push.symm.trans sends_iff_pull

variable (f : Mor X Y)

theorem gc : GaloisConnection f.push f.pull := fun _ _ => push_le_iff

theorem push_mono : Monotone f.push := f.gc.monotone_l

theorem pull_mono : Monotone f.pull := f.gc.monotone_u

theorem push_sup (S T : Sb X) : f.push (S ⊔ T) = f.push S ⊔ f.push T := f.gc.l_sup

theorem pull_inf (S T : Sb Y) : f.pull (S ⊓ T) = f.pull S ⊓ f.pull T := f.gc.u_inf

@[simp] theorem push_bot : f.push ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem pull_top : f.pull ⊤ = ⊤ := f.gc.u_top

@[simp] theorem push_top : f.push ⊤ = f.range := by ext; simp [mem_push, mem_range]
@[simp] theorem pull_bot : f.pull ⊥ = f.ker := by ext; simp

@[simp] theorem range_aid (X : C) : (aid X).range = ⊤ := by ext; simp [mem_range]
@[simp] theorem ker_aid (X : C) : (aid X).ker = ⊥ := by ext; simp
@[simp] theorem range_zero (X Y : C) : (0 : Mor X Y).range = ⊥ := by
  ext y
  rw [mem_range, Sb.mem_bot]
  constructor
  · rintro ⟨x,rfl⟩; simp
  · rintro rfl; exact ⟨0,by simp⟩
@[simp] theorem ker_zero (X Y : C) : (0 : Mor X Y).ker = ⊤ := by ext; simp

theorem push_le_range (S : Sb X) : f.push S ≤ f.range :=
  f.push_top ▸ f.push_mono le_top

theorem ker_le_pull (S : Sb Y) : f.ker ≤ f.pull S :=
  f.pull_bot ▸ f.pull_mono bot_le

theorem push_pull (S : Sb Y) : f.push (f.pull S) = S ⊓ f.range := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨hx,x,rfl⟩
  · rintro ⟨h,x,rfl⟩; exact ⟨x,h,rfl⟩

theorem pull_push (S : Sb X) : f.pull (f.push S) = S ⊔ f.ker := by
  ext x
  rw [mem_pull, mem_push, Sb.mem_sup_iff]
  simp only [mem_ker, map_sub, sub_eq_zero, eq_comm (a := f x)]

theorem push_inf_pull (S : Sb X) (T : Sb Y) :
    f.push (S ⊓ f.pull T) = f.push S ⊓ T := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,hx'⟩
  · rintro ⟨⟨x,hx,rfl⟩,hx'⟩; exact ⟨x,⟨hx,hx'⟩,rfl⟩

theorem pull_sup_push (S : Sb X) (T : Sb Y) :
    f.pull (f.push S ⊔ T) = S ⊔ f.pull T := by
  ext x
  rw [mem_pull, Sb.mem_sup_iff, Sb.mem_sup_iff]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,h⟩; exact ⟨y,hy,by simpa⟩
  · rintro ⟨y,hy,h⟩; exact ⟨_,⟨y,hy,rfl⟩,by simpa using h⟩

@[simp] theorem aid_push (S : Sb X) : (aid X).push S = S := by ext; simp [mem_push]
@[simp] theorem aid_pull (S : Sb X) : (aid X).pull S = S := by ext; simp

@[simp] theorem zero_pull (X : C) (T : Sb Y) : (0 : Mor X Y).pull T = ⊤ := by ext; simp

@[simp] theorem zero_push (Y : C) (S : Sb X) : (0 : Mor X Y).push S = ⊥ := by
  rw [← le_bot_iff, push_le_iff, zero_pull]
  exact le_top

theorem seq_pull (g : Mor Y Z) (T : Sb Z) :
    (f ≫ₐ g).pull T = f.pull (g.pull T) := by ext; simp
theorem seq_push (g : Mor Y Z) (S : Sb X) :
    (f ≫ₐ g).push S = g.push (f.push S) := by
  apply eq_of_forall_ge_iff
  intro T
  rw [push_le_iff, seq_pull, push_le_iff, push_le_iff]

theorem range_seq (g : Mor Y Z) :
    (f ≫ₐ g).range = g.push f.range := by rw [← push_top, seq_push, push_top]

theorem ker_seq (g : Mor Y Z) :
    (f ≫ₐ g).ker = f.pull g.ker := by rw [← pull_bot, seq_pull, pull_bot]

@[simp] theorem neg_pull (T : Sb Y) : (-f).pull T = f.pull T := by ext; simp

@[simp] theorem neg_push (S : Sb X) : (-f).push S = f.push S := by
  apply eq_of_forall_ge_iff
  intro T
  rw [push_le_iff, neg_pull, push_le_iff]

@[simp] theorem range_neg : (-f).range = f.range := by rw [← push_top, neg_push, push_top]
@[simp] theorem ker_neg : (-f).ker = f.ker := by rw [← pull_bot, neg_pull, pull_bot]

@[simp] theorem push_ker : f.push f.ker = ⊥ := by
  rw [← le_bot_iff, push_le_iff, pull_bot]
@[simp] theorem pull_range : f.pull f.range = ⊤ := by
  rw [← top_le_iff, ← push_le_iff, push_top]

variable {f}

theorem Monic.ker (hf : f.Monic) : f.ker = ⊥ := monic_iff_ker.mp hf

theorem Monic.pull_push (hf : f.Monic) (S : Sb X) :
    f.pull (f.push S) = S := by rw [Mor.pull_push, hf.ker, sup_bot_eq]

theorem Monic.push_le_push (hf : f.Monic) {S T : Sb X} :
    f.push S ≤ f.push T ↔ S ≤ T := by rw [push_le_iff, hf.pull_push]

theorem Monic.push_injective (hf : f.Monic) : Function.Injective f.push :=
  Function.LeftInverse.injective hf.pull_push

theorem Monic.push_inf (hf : f.Monic) (S T : Sb X) :
    f.push (S ⊓ T) = f.push S ⊓ f.push T := by
  simpa only [hf.pull_push] using f.push_inf_pull S (f.push T)

theorem Epic.range (hf : f.Epic) : f.range = ⊤ := epic_iff_range.mp hf

theorem Epic.push_pull (hf : f.Epic) (S : Sb Y) :
    f.push (f.pull S) = S := by rw [Mor.push_pull, hf.range, inf_top_eq]

theorem Epic.pull_le_pull (hf : f.Epic) {S T : Sb Y} :
    f.pull S ≤ f.pull T ↔ S ≤ T := by rw [← push_le_iff, hf.push_pull]

theorem Epic.pull_injective (hf : f.Epic) : Function.Injective f.pull :=
  Function.LeftInverse.injective hf.push_pull

theorem Epic.pull_sup (hf : f.Epic) (S T : Sb Y) :
    f.pull (S ⊔ T) = f.pull S ⊔ f.pull T := by
  simpa only [hf.push_pull] using f.pull_sup_push (f.pull S) T

def correspondence (f : Mor X Y) : Set.Ici f.ker ≃o Set.Iic f.range where
  toFun S := ⟨f.push S, f.push_le_range _⟩
  invFun T := ⟨f.pull T, f.ker_le_pull _⟩
  left_inv S := Subtype.ext <| (f.pull_push S).trans (sup_eq_left.mpr S.property)
  right_inv T := Subtype.ext <| (f.push_pull T).trans (inf_eq_left.mpr T.property)
  map_rel_iff' := by
    intro S S'
    change f.push S ≤ f.push S' ↔ _
    rw [push_le_iff, pull_push, sup_eq_left.mpr S'.property]; rfl

end Mor

namespace IsoA

def sub (e : IsoA X Y) : Sb X ≃o Sb Y where
  toFun := e.hom.push
  invFun := e.hom.pull
  left_inv := e.hom_monic.pull_push
  right_inv := e.hom_epic.push_pull
  map_rel_iff' := e.hom_monic.push_le_push

theorem push_eq_pull (e : IsoA X Y) (S : Sb X) : e.hom.push S = e.inv.pull S := by
  apply e.hom_epic.pull_injective
  rw [e.hom_monic.pull_push, ← Mor.seq_pull, e.hom_inv, Mor.aid_pull]

theorem pull_eq_push (e : IsoA X Y) (T : Sb Y) : e.hom.pull T = e.inv.push T :=
  (e.symm.push_eq_pull T).symm

theorem mem_sub (e : IsoA X Y) (S : Sb X) (y) :
    y ∈ e.sub S ↔ e.inv y ∈ S := by
  change y ∈ e.hom.push S ↔ _
  rw [e.push_eq_pull]
  rfl

theorem trans_sub (e : IsoA X Y) (e' : IsoA Y Z) (S : Sb X) :
    (e.trans e').sub S = e'.sub (e.sub S) := Mor.seq_push ..

end IsoA

namespace Sb

noncomputable def objSub (S : Sb X) : Sb S.obj ≃o Set.Iic S where
  toFun T := ⟨S.incl.push T, by simpa using S.incl.push_le_range T⟩
  invFun T := S.incl.pull T
  left_inv := S.incl_monic.pull_push
  right_inv T := Subtype.ext <| by
    change S.incl.push (S.incl.pull T) = T
    rw [Mor.push_pull, S.range_incl, inf_eq_left.mpr T.property]
  map_rel_iff' := S.incl_monic.push_le_push

noncomputable def quotSub (S : Sb X) : Sb S.quot ≃o Set.Ici S where
  toFun T := ⟨S.proj.pull T, by simpa using S.proj.ker_le_pull T⟩
  invFun T := S.proj.push T
  left_inv := S.proj_epic.push_pull
  right_inv T := Subtype.ext <| by
    change S.proj.pull (S.proj.push T) = T
    rw [Mor.pull_push, S.ker_proj, sup_eq_left.mpr T.property]
  map_rel_iff' := S.proj_epic.pull_le_pull

end Sb

end OAI.NumberTheory.Langlands
