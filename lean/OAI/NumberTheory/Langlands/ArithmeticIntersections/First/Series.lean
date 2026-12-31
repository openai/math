module

public import OAI.NumberTheory.Langlands.ArrayScore

/-!
# Repeat a tape

Thin wrapper around an identification of a larger object with
copies of a given object.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open scoped Ac

structure Series (I : Type*) [Finite I] {C : Ac} (X Y : C) where
  iso : IsoA Y (copies I X)

namespace Series
variable {I : Type*} [Finite I] {C D : Ac} {X Y U V : C} (S : Series I X Y)

def proj (i : I) : Mor Y X := S.iso.hom ≫ₐ bipro.proj _ i
def incl (i : I) : Mor X Y := bipro.incl (fun _ => X) i ≫ₐ S.iso.inv

def map (F : AF C D) : Series I (F X) (F Y) where
  iso := (F.iso S.iso).trans (F.biproIso _)

variable {S} {T : Series I U V}

/-- The large arrow is copies of the small arrow. -/
def Pairs (S : Series I X Y) (T : Series I U V) (f : Mor X U) (g : Mor Y V) : Prop :=
  ∀ i, g ≫ₐ T.proj i = S.proj i ≫ₐ f

variable (S)

@[simp] theorem proj_map (F : AF C D) (i : I) :
    (S.map F).proj i = F.map (S.proj i) := by
  simp [proj, map, AF.iso]

@[simp] theorem incl_map (F : AF C D) (i : I) :
    (S.map F).incl i = F.map (S.incl i) := by
  simp [incl, map, AF.iso]

variable {S} {f : Mor X U} {g : Mor Y V}

theorem Pairs.map (h : S.Pairs T f g) (F : AF C D) :
    (S.map F).Pairs (T.map F) (F.map f) (F.map g) := by
  intro i
  rw [proj_map, proj_map, ← F.map_seq, ← F.map_seq, h]

theorem Pairs.square (h : S.Pairs T f g) :
    g ≫ₐ T.iso.hom = S.iso.hom ≫ₐ bipro.map (fun _ : I => f) :=
  bipro.ext_in fun i => by simpa [proj] using h i

variable [Abel C] [Measured C]

def up (S : Series I X Y) : RankHom (Sb X) (Sb Y) :=
  S.iso.symm.rankHom.comp (copies.rankHom I X)

theorem scale (S : Series I X Y) : S.up.scale = Nat.card I := by
  simp [up]

theorem hom_up (S : Series I X Y) (A : Sb X) :
    S.iso.hom.push (S.up A) = Sb.prodPi (fun _ => A) := by
  change S.iso.hom.push (S.iso.inv.push (Sb.prodPi (fun _ => A))) = _
  simp [← Mor.seq_push]

theorem mem_up {A : Sb X} {y : El Y} :
    y ∈ S.up A ↔ ∀ i, S.proj i y ∈ A := by
  change y ∈ S.iso.symm.sub (Sb.prodPi _) ↔ _
  simp [proj, IsoA.mem_sub]

theorem le_up {A : Sb X} {B : Sb Y} :
    B ≤ S.up A ↔ ∀ i, (S.proj i).push B ≤ A := by
  simp_rw [Mor.push_le_iff]
  exact ⟨fun h i _ hy => (mem_up.mp (h hy)) i,
    fun h _ hy => mem_up.mpr fun i => h i hy⟩

theorem Pairs.pull (h : S.Pairs T f g) (A : Sb U) :
    g.pull (T.up A) = S.up (f.pull A) := by
  apply Sb.ext; intro
  rw [Mor.mem_pull, mem_up, mem_up]
  apply forall_congr'; intro i
  rw [Mor.mem_pull, ← Mor.seq_apply, h, Mor.seq_apply]

theorem Pairs.push (h : S.Pairs T f g) (A : Sb X) :
    g.push (S.up A) = T.up (f.push A) := by
  apply T.iso.sub.injective
  change T.iso.hom.push _ = T.iso.hom.push _
  rw [hom_up, ← Mor.seq_push, h.square, Mor.seq_push, hom_up]
  exact bipro.push_prodPi _ _

theorem up_le {A : Sb X} {B : Sb Y} :
    S.up A ≤ B ↔ ∀ i, (S.incl i).push A ≤ B := by
  change S.iso.inv.push (Sb.prodPi _) ≤ B ↔ _
  simp_rw [incl, Mor.push_le_iff, Mor.seq_pull, Sb.prodPi_le_iff]

end Series
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
