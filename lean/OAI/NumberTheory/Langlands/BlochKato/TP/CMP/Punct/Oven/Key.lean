module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Box

/-!
# Commuting idempotents, with support control
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)

abbrev Site := Submodule F.target.R F.Y
abbrev Op := Module.End F.target.R F.Y

def Safe (u : F.Op) := ∀ ⦃d⦄, F.Good F.I d → ∀ ⦃x⦄, x ∈ F.box F.I d → u x ∈ F.box F.I d

/-- Central safe idempotent. -/
@[ext]
structure Key where
  op : F.Op
  safe : F.Safe op
  idem (x) : op (op x) = op x
  center (u) : F.Safe u → ∀ x, op (u x) = u (op x)

variable {F}

namespace Key

variable (e f : F.Key) {g : F.Key} {x y : F.Y} {p q : F.Site}

theorem swap (x) : e.op (f.op x) = f.op (e.op x) := e.center _ f.safe x

instance : Mul F.Key where
  mul e f := {
    op := e.op * f.op
    safe := fun _ h _ t => e.safe h (f.safe h t)
    idem x := by simp only [Module.End.mul_apply]; rw [f.swap e,f.idem,e.idem]
    center _ h _ := by simp only [Module.End.mul_apply]; rw [f.center _ h,e.center _ h] }

instance : One F.Key := ⟨⟨1,fun _ _ _ t => t,fun _ => rfl,fun _ _ _ => rfl⟩⟩

instance : Zero F.Key := ⟨⟨0,fun _ _ _ _ => Submodule.zero_mem _,fun _ => rfl,
  fun u _ _ => (map_zero u).symm⟩⟩

@[simp] theorem one_apply (x) : (1 : F.Key).op x = x := rfl

@[simp] theorem zero_apply (x) : (0 : F.Key).op x = 0 := rfl

theorem mul_apply (x) : (e*f).op x = e.op (f.op x) := rfl

theorem ext_op {e f : F.Key} (h : ∀ x, e.op x = f.op x) : e = f :=
  Key.ext (LinearMap.ext h)

instance : CommMonoidWithZero F.Key where
  mul_one _ := ext_op fun _ => rfl
  one_mul _ := ext_op fun _ => rfl
  mul_assoc _ _ _ := ext_op fun _ => rfl
  mul_comm e f := ext_op (e.swap f)
  zero_mul _ := ext_op fun _ => rfl
  mul_zero e := ext_op fun _ => map_zero e.op

@[simp] theorem self : e * e = e := ext_op e.idem

instance : LE F.Key where
  le e f := e * f = e

theorem le : e ≤ f ↔ e * f = e := Iff.rfl

instance : PartialOrder F.Key where
  le_refl _ := self _
  le_trans e f g h k := by
    rw [le] at *
    rw [← h,mul_assoc,k]
  le_antisymm e f h k := h.symm.trans ((mul_comm e f).trans k)

theorem mul_left : e*f ≤ e := by rw [le,mul_comm _ e,← mul_assoc,self]
theorem mul_right : e*f ≤ f := by rw [le,mul_assoc,self]

variable {e f}

theorem le_mul (he : g ≤ e) (hf : g ≤ f) : g ≤ e*f := by
  rw [le] at *
  rw [← mul_assoc,he,hf]

theorem through (h : e ≤ f) (x) : e.op (f.op x) = e.op x := by rw [← mul_apply,(le ..).mp h]

theorem after (h : e ≤ f) (x) : f.op (e.op x) = e.op x := by rw [f.swap,through h]

variable (e)

abbrev part (p : F.Site) := p.map e.op

def Keeps (p : F.Site) := ∀ ⦃x⦄, x ∈ p → e.op x ∈ p

theorem mem_part (hx : x ∈ p) : e.op x ∈ e.part p := ⟨x,hx,rfl⟩

theorem shows {x} (hx : x ∈ e.part p) : e.op x = x := by
  obtain ⟨_,_,rfl⟩ := hx; exact e.idem _

theorem part_mul (f) (p) : (e*f).part p = e.part (f.part p) :=
  Submodule.map_comp f.op e.op p

theorem mono (h : p ≤ q) : e.part p ≤ e.part q := Submodule.map_mono h

variable {e}

theorem keeps_iff : e.Keeps p ↔ e.part p ≤ p := Submodule.map_le_iff_le_comap.symm

theorem Keeps.le (h : e.Keeps p) : e.part p ≤ p := keeps_iff.mp h

theorem Keeps.mem (h : e.Keeps p) : x ∈ e.part p ↔ x ∈ p ∧ e.op x = x :=
  ⟨fun hx => ⟨h.le hx,e.shows hx⟩, fun hx => ⟨x,hx.1,hx.2⟩⟩

theorem Keeps.le_part (h : e.Keeps p) (a : e ≤ f) : e.part p ≤ f.part p := by
  rw [← (Key.le ..).mp a,mul_comm,part_mul]
  exact f.mono h.le

theorem Keeps.mul (h : e.Keeps p) (k : f.Keeps p) : (e*f).Keeps p :=
  fun _ hx => h (k hx)

theorem Keeps.part (h : e.Keeps p) (f : F.Key) : e.Keeps (f.part p) := by
  rw [keeps_iff,← part_mul,mul_comm,part_mul]
  exact f.mono h.le

theorem Keeps.comap (h : e.Keeps p) (f : F.Key) : e.Keeps (p.comap f.op) := by
  intro x hx
  change f.op (e.op x) ∈ p
  rw [f.swap]
  exact h hx

theorem Keeps.sup (h : e.Keeps p) (k : e.Keeps q) : e.Keeps (p ⊔ q) := by
  rw [keeps_iff,Key.part,Submodule.map_sup]
  exact sup_le_sup h.le k.le

theorem Keeps.inf (h : e.Keeps p) (k : e.Keeps q) : e.Keeps (p ⊓ q) :=
  fun _ hx => ⟨h hx.1,k hx.2⟩

theorem keeps_iSup {ι : Sort*} {p : ι → F.Site} (h : ∀ i, e.Keeps (p i)) :
    e.Keeps (⨆ i, p i) := by
  rw [keeps_iff,part,Submodule.map_iSup]
  exact iSup_mono fun i => (h i).le

theorem keeps_bot (e : F.Key) : e.Keeps ⊥ := by rw [keeps_iff,part,Submodule.map_bot]

variable {A B : Finset ℕ}

/-- Keeps each box on this particular set of axes. -/
def Fits (e : F.Key) (A : Finset ℕ) := ∀ ⦃d⦄, F.Good A d → e.Keeps (F.box A d)

/-- Fits here and above (always with permanent axis active). -/
def Tuned (e : F.Key) (A : Finset ℕ) :=
  ∀ ⦃B⦄, A ⊆ B → F.z ∈ B → e.Fits B

theorem fits_I (e : F.Key) : e.Fits F.I := e.safe

theorem Fits.mul (h : e.Fits A) (k : f.Fits A) : (e*f).Fits A :=
  fun _ t => (h t).mul (k t)

theorem Tuned.mul (h : e.Tuned A) (k : f.Tuned A) : (e*f).Tuned A :=
  fun _ p z => (h p z).mul (k p z)

theorem Tuned.mono (h : e.Tuned A) (p : A ⊆ B) : e.Tuned B :=
  fun _ q => h (p.trans q)

theorem tuned_one : (1 : F.Key).Tuned A := fun _ _ _ _ _ _ t => t

theorem Fits.nib (h : e.Fits A) {d} (go : F.Good A d) (p : B ⊆ A) (a) :
    e.Keeps (F.nib A d B a) := by
  induction B using Finset.induction_on with
  | empty => rw [F.nib_empty]; exact keeps_bot _
  | @insert i B _ ih =>
    have k := ih ((Finset.subset_insert _ _).trans p)
    have hi := p (Finset.mem_insert_self ..)
    by_cases t : i = F.z
    · subst i; rwa [go.nib_perm hi]
    rw [go.nib_insert]
    exact (h (go.less (F.nail_pass hi (go.sub hi) t _))).sup k

end Key

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
