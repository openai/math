module

public import OAI.NumberTheory.EllipticRank.LEX.Shuffle
public import Mathlib.Logic.Equiv.Fintype

/-! Requesting ordinary desks in the universal stock. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

open Function

/-- Reindex a station to a color. -/
structure Code (E : Env) {A : Type} (d : Station E.C A) where
  color : E.Color
  read : color.Sym ≃ A
  back : color.st.Ω ≃ d.Ω
  iso : color.st.reel.Iso d.reel read back

lemma succ_code (X : Type) [Finite X] [Nonempty X] : ∃ n, Nonempty (Fin (n+1) ≃ X) := by
  let := Fintype.ofFinite X
  exact ⟨_, ⟨(Fintype.equivFinOfCardEq
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := X))).symm).symm⟩⟩

def code (E : Env) {A : Type} (d : Station E.C A) : E.Code d :=
  Classical.choice (by
    have := d.finite
    have := d.nonempty
    obtain ⟨n,⟨read⟩⟩ := succ_code A
    obtain ⟨h,⟨back⟩⟩ := succ_code d.Ω
    have i := d.reel.rename_iso read back
    exact ⟨⟨⟨n,h,_,i.ready d.ready⟩,read,back,i⟩⟩)

/-- Root request (issued by number); names distinct via `Seat.root`. -/
@[ext] structure Seat (E : Env) {A : Type} (d : Station E.C A) where
  index : ℕ

namespace Seat

variable {A : Type} {d : Station E.C A} (x : E.Seat d)

def root : E.Root := ⟨(E.code d).color,x.index⟩

def read : x.root.Sym ≃ A := (E.code d).read

/-- The requested signal. -/
def sym : E.Ω → A := x.read ∘ x.root.sym

lemma support {s : Set E.Root} (h : x.root ∈ s) : On s x.sym :=
  (On.root h).map _

lemma uses {u : Set E.Spot} (h : Spot.root x.root ∈ u) : Uses u x.sym :=
  (Uses.root h).map _

lemma iso : x.root.st.reel.Iso d.reel x.read (E.code d).back := (E.code d).iso

@[simp] lemma e : x.root.e = E.rate d :=
  congrArg (· * (E.D / E.Z)) (x.iso.e d.ready.roll)

@[simp] lemma ht : x.root.ht = E.ht d :=
  congrArg (· / E.Z) (x.root.st.ready.ht_iso d.ready x.iso)

lemma root_injective : Injective (root (d := d)) :=
  fun _ _ h => Seat.ext (congrArg Root.index h)

def perm (π : E.Perm) : E.Seat d := ⟨(π.root x.root).index⟩

@[simp] lemma root_perm (π) : (x.perm π).root = π.root x.root := rfl
@[simp] lemma sym_perm (π) : (x.perm π).sym = x.sym ∘ π.act := rfl

lemma perm_of_root (π : E.Perm) (y : E.Seat d) (h : π.root x.root = y.root) :
    x.perm π = y := root_injective h

lemma sym_of_root (π : E.Perm) (y : E.Seat d) (h : π.root x.root = y.root) :
    x.sym ∘ π.act = y.sym := congrArg sym (x.perm_of_root π y h)

end Seat

theorem Perm.exists_map {ι : Type*} [Finite ι] (x y : ι → E.Root) (hx : Injective x)
    (hy : Injective y) (same : ∀ i, (x i).color = (y i).color) :
    ∃ π : E.Perm, ∀ i, π.root (x i) = y i := by
  let parts (c : E.Color) := {i // (x i).color = c}
  have inj {c : E.Color} {z : ι → E.Root} (iz : Injective z)
      (s : ∀ i, (x i).color = (z i).color) :
      Injective (fun i : parts c => (z i.1).index) :=
    fun i j h => Subtype.ext (iz (Root.ext
      (by rw [← s, ← s, i.2, j.2]) h))
  choose π eq using fun c : E.Color => Equiv.Perm.exists_extending_pair _ _
    (@inj c x hx (fun _ => rfl)) (@inj c y hy same)
  exact ⟨Perm.of π, fun i => Root.ext (same i) (eq _ ⟨i,rfl⟩)⟩

theorem Perm.exists_map_avoiding {ι : Type*} [Finite ι] (s : Finset E.Root)
    (x y : ι → E.Root) (hx : Injective x) (hy : Injective y)
    (sx : ∀ i, x i ∉ s) (sy : ∀ i, y i ∉ s)
    (same : ∀ i, (x i).color = (y i).color) :
    ∃ π : E.Perm, (∀ i, π.root (x i) = y i) ∧ Set.EqOn π.root id s := by
  have inj {z : ι → E.Root} (h : Injective z) (m : ∀ i, z i ∉ s) :
      Injective (Sum.elim z (fun r : s => r.val)) := by
    rintro (i|a) (j|b) e
    · exact congrArg _ (h e)
    · change z i = b at e; exact (m i (e.symm ▸ b.2)).elim
    · change a.val = z j at e; exact (m j (e ▸ a.2)).elim
    · exact congrArg _ (Subtype.ext e)
  obtain ⟨π,g⟩ := Perm.exists_map _ _ (inj hx sx) (inj hy sy)
    (by rintro (i|a); exact same i; rfl)
  exact ⟨π,fun i => g (.inl i), fun r m => g (.inr ⟨r,m⟩)⟩

/-- Request a family of ordinary desks. -/
@[ext]
structure Batch (E : Env) {I : Type} {α : I → Type} (d : (i : I) → Station E.C (α i)) where
  seat (i) : E.Seat (d i)
  inj : Injective (fun i => (seat i).root)

namespace Batch

variable {I : Type} {α : I → Type} {d : (i : I) → Station E.C (α i)}
  (x : E.Batch d)

def root (i : I) : E.Root := (x.seat i).root
def sym (ω : E.Ω) : ∀ i, α i := fun i => (x.seat i).sym ω

def perm (π : E.Perm) : E.Batch d where
  seat i := (x.seat i).perm π
  inj := π.root.injective.comp x.inj

@[simp] lemma root_perm (π) (i) : (x.perm π).root i = π.root (x.root i) := rfl
@[simp] lemma sym_perm (π) : (x.perm π).sym = x.sym ∘ π.act := rfl

variable [Finite I]

def roots : Finset E.Root := (Set.finite_range x.root).toFinset

@[simp] lemma coe_roots : (x.roots : Set E.Root) = Set.range x.root := by simp [roots]

lemma mem (i) : x.root i ∈ x.roots :=
  Set.Finite.mem_toFinset _ |>.mpr ⟨_,rfl⟩

lemma on_roots : On x.roots x.sym :=
  On.pi (fun i => (x.seat i).support (x.mem i))

lemma uses : Uses (Chart.roots x.roots) x.sym :=
  Uses.pi fun i => (x.seat i).uses (Chart.mem_roots.mpr (x.mem i))

lemma exists_fresh (d : (i : I) → Station E.C (α i)) (s : Finset E.Root) :
    ∃ y : E.Batch d, Disjoint s y.roots := by
  let m := s.sup Root.index
  let := Fintype.ofFinite I
  let b (i) : E.Seat (d i) := ⟨(Fintype.equivFin I i).val + (m+1)⟩
  have j : Injective fun i => (b i).root := fun i k h =>
    (Fintype.equivFin I).injective (Fin.ext (Nat.add_right_cancel
      (show _ + (m+1) = _ from congrArg Root.index h)))
  let y : E.Batch d := ⟨b,j⟩
  refine ⟨y,Finset.disjoint_left.mpr ?_⟩
  intro r hr t
  obtain ⟨i,rfl⟩ := y.coe_roots ▸ (show r ∈ (y.roots : Set _) from t)
  exact Nat.not_lt_of_le (show (y.root i).index ≤ m from Finset.le_sup hr)
    (show m < _ + (m+1) from Nat.le_add_left ..)

lemma exists_perm {s : Finset E.Root} (y : E.Batch d)
    (hx : Disjoint s x.roots) (hy : Disjoint s y.roots) :
    ∃ π : E.Perm, x.perm π = y ∧ Set.EqOn π.root id s := by
  obtain ⟨π,h,w⟩ := Perm.exists_map_avoiding s x.root y.root x.inj y.inj
    (fun i => Finset.disjoint_right.mp hx (x.mem i))
    (fun i => Finset.disjoint_right.mp hy (y.mem i)) (fun _ => rfl)
  exact ⟨π, Batch.ext (funext fun i => Seat.root_injective (h i)),w⟩

end Batch
end Env
end OAI.NumberTheory.EllipticRank.LEX
