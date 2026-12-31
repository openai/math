module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Loc
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Complete Boolean envelope

The projections in the bicommutant of a commuting family form a complete
Boolean algebra, if the commutant supplies enough compact pieces (to realize
the projections) and finite-length detectors (to separate kernels).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open scoped ENNReal

/-- Commuting family with covers and detectors. -/
structure Prism (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] where
  base : Set (Module.End E.R X)
  comm (f) : f ∈ base → f ∈ Set.centralizer base
  cover (x : X) : ∃ f ∈ Set.centralizer base, Solid f.range ∧ x ∈ f.range
  detect (x : X) : (∀ f ∈ Set.centralizer base, wt f.range < ⊤ → f x = 0) → x = 0

namespace Prism

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] (D : Prism E X)

/-- Commutant. -/
abbrev cent := Set.centralizer D.base

/-- Bicommutant. -/
def double := Subring.centralizer D.cent

instance : IsMulCommutative D.double :=
  ⟨⟨fun f g => Subtype.ext <| g.2 f (fun a h => f.2 a (D.comm a h))⟩⟩

/-- The Boolean algebra. -/
def B := {x : D.double // IsIdempotentElem x}

open scoped IsMulCommutative in
instance : BooleanAlgebra D.B := by unfold B; infer_instance

namespace B

variable {D}

/-- Operator attached to a Boolean value. -/
def op (b : D.B) : Module.End E.R X := b.1.1

/-- A bicommuting idempotent. -/
def make (f : Module.End E.R X) (hf : f ∈ D.double) (hi : IsIdempotentElem f) : D.B :=
  ⟨⟨f, hf⟩, Subtype.ext hi⟩

@[simp] theorem op_top : (⊤ : D.B).op = 1 := rfl
@[simp] theorem op_bot : (⊥ : D.B).op = 0 := rfl
@[simp] theorem op_inf (a b : D.B) : (a ⊓ b).op = a.op * b.op := rfl
@[simp] theorem op_compl (a : D.B) : aᶜ.op = 1 - a.op := rfl

theorem idem (b : D.B) : IsIdempotentElem b.op := congrArg Subtype.val b.2

theorem commute (b : D.B) {f} (hf : f ∈ D.cent) : Commute b.op f :=
  (b.1.2 f hf).symm

theorem le_iff {a b : D.B} : a ≤ b ↔ b.op * a.op = a.op := by
  rw [← inf_eq_right]
  exact ⟨fun h => congrArg op h, fun h => Subtype.ext (Subtype.ext h)⟩

theorem range_le {a b : D.B} : a.op.range ≤ b.op.range ↔ a ≤ b :=
  (LinearMap.IsIdempotentElem.comp_eq_right_iff b.idem a.op).symm.trans le_iff.symm

theorem mem_range {b : D.B} {x : X} : x ∈ b.op.range ↔ b.op x = x :=
  LinearMap.IsIdempotentElem.mem_range_iff b.idem

theorem ker_eq_range_compl (a : D.B) : a.op.ker = aᶜ.op.range :=
  LinearMap.IsIdempotentElem.ker_eq_range_one_sub a.idem

theorem ker_le {a b : D.B} : b.op.ker ≤ a.op.ker ↔ a ≤ b := by
  rw [ker_eq_range_compl, ker_eq_range_compl, range_le, compl_le_compl_iff_le]

theorem range_inf (a b : D.B) : (a ⊓ b).op.range = a.op.range ⊓ b.op.range := by
  refine le_antisymm (le_inf (range_le.mpr inf_le_left) (range_le.mpr inf_le_right))
    (fun x hx => mem_range.mpr ?_)
  rw [op_inf, Module.End.mul_apply, mem_range.mp hx.2, mem_range.mp hx.1]

variable [Loc E X]

theorem shut_range (a : D.B) : Shut a.op.range := by
  rw [← compl_compl a, ← ker_eq_range_compl]
  exact shut_ker _

private theorem exists_inf_directed {ι : Type} [Nonempty ι]
    (b : ι → D.B) (hd : Directed (· ≥ ·) b) :
    ∃ a : D.B, a.op.range = ⨅ i, (b i).op.range := by
  let P := ⨅ i, (b i).op.range
  let Q := ⨆ i, (b i).op.ker
  have pres (f) (hf : f ∈ D.cent) :
      P ≤ P.comap f ∧ Q ≤ Q.comap f := by
    have h (i) : (b i).op.range ≤ ((b i).op.range).comap f ∧
        (b i).op.ker ≤ ((b i).op.ker).comap f := by
      simpa only [Module.End.mem_invtSubmodule] using
        (LinearMap.IsIdempotentElem.commute_iff (b i).idem).mp ((b i).commute hf)
    unfold P Q
    rw [Submodule.comap_iInf]
    exact ⟨iInf_mono (fun i => (h i).1), iSup_le fun i =>
      ((h i).2).trans (Submodule.comap_mono (le_iSup (fun i => (b i).op.ker) i))⟩
  have dj : P ⊓ Q = ⊥ := by
    have dd : Directed (· ≤ ·) (fun i => (b i).op.ker) :=
      fun i j => (hd i j).imp fun _ h => ⟨ker_le.mpr h.1, ker_le.mpr h.2⟩
    apply bot_unique
    rintro x ⟨hx, hx'⟩
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ dd).mp hx'
    exact (mem_range.mp (show x ∈ (b i).op.range from
      (show P ≤ _ from iInf_le _ i) hx)).symm.trans hi
  have dis : P ⊓ shut Q = ⊥ := by
    apply bot_unique
    rintro x ⟨hx, hy⟩
    refine D.detect x (fun f hf hlen => ?_)
    have hw : wt (Q.map f) < ⊤ :=
      (wt_mono (show Q.map f ≤ f.range from fun _ h => by obtain ⟨x,_,rfl⟩ := h; exact ⟨x,rfl⟩)).trans_lt hlen
    have hay : f x ∈ shut (Q.map f) := map_shut_le Q f ⟨_, hy, rfl⟩
    rw [shut_close hw] at hay
    have hh : f x ∈ E.close P ⊓ E.close Q :=
      ⟨E.le_close P ((pres f hf).1 hx),
       E.close_mono (Submodule.map_le_iff_le_comap.mpr (pres f hf).2) hay⟩
    rw [← E.close_inf, dj, shut_bot.close] at hh
    exact hh
  have sup : shut Q ⊔ P = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨f, hf, hs, y, rfl⟩ := D.cover x
    let R i := f.range ⊓ (b i).op.range
    have h (i) : Solid (R i) := hs.inf (b i).shut_range
    have d : Directed (· ≥ ·) R := fun i j =>
      (hd i j).imp fun _ hij =>
        ⟨inf_le_inf_left _ (range_le.mpr hij.1), inf_le_inf_left _ (range_le.mpr hij.2)⟩
    suffices f y ∈ shut Q ⊔ ⨅ i, R i from
      (show shut Q ⊔ (⨅ i, R i) ≤ shut Q ⊔ P from
        sup_le_sup le_rfl (iInf_mono (fun _ => inf_le_right))) this
    rw [sup_iInf_of_solid shut_shut R (fun i => (h i).shut)
      ⟨Classical.arbitrary _, h _⟩ d, Submodule.mem_iInf]
    intro i
    refine Submodule.mem_sup.mpr
      ⟨f y - (b i).op (f y), ?_, _, ⟨⟨(b i).op y, ?_⟩, f y, rfl⟩, sub_add_cancel _ _⟩
    · refine (show (b i).op.ker ≤ shut Q from (le_iSup (fun i => (b i).op.ker) i).trans le_shut) ?_
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun (b i).idem.eq (f y)).symm
    · exact DFunLike.congr_fun ((b i).commute hf).symm.eq y
  have c : IsCompl P (shut Q) := ⟨disjoint_iff.mpr dis,
    codisjoint_iff.mpr ((sup_comm ..).trans sup)⟩
  have idem := Submodule.isIdempotentElem_projection c
  refine ⟨make _ ?_ idem, Submodule.range_projection c⟩
  intro f hf
  suffices Commute (P.projection _ c) f from this.symm
  rw [LinearMap.IsIdempotentElem.commute_iff idem, Submodule.ker_projection,
    Submodule.range_projection, Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule]
  exact ⟨(pres f hf).1, (shut_shut.comap f).min
    ((pres f hf).2.trans (Submodule.comap_mono le_shut))⟩

theorem exists_cut (P : Submodule E.R X) :
    ∃ a : D.B, ∀ b : D.B, a ≤ b ↔ P ≤ b.op.range := by
  let ι := {b : D.B // P ≤ b.op.range}
  have : Nonempty ι :=
    ⟨⟨⊤, fun _ _ => mem_range.mpr (by rw [op_top]; rfl)⟩⟩
  obtain ⟨a, ha⟩ := exists_inf_directed (D := D) (fun i : ι => i.val)
    (fun i j => ⟨⟨i.val ⊓ j.val, by rw [range_inf]; exact le_inf i.property j.property⟩,
      inf_le_left, inf_le_right⟩)
  refine ⟨a, fun b => ?_⟩
  rw [← range_le, ha]
  exact ⟨fun h => (le_iInf fun i => i.property).trans h,
    fun h => iInf_le (fun i : ι => i.val.op.range) ⟨b,h⟩⟩

/-- Boolean support. -/
def hull (P : Submodule E.R X) : D.B := (exists_cut P).choose

theorem hull_gc :
    GaloisConnection hull (fun b : D.B => b.op.range) :=
  fun P b => (exists_cut P).choose_spec b

instance : CompleteBooleanAlgebra D.B where
  __ := (inferInstance : BooleanAlgebra D.B)
  __ := show CompleteLattice D.B from by
    letI : SupSet D.B := ⟨fun s => hull (⨆ b ∈ s, b.op.range)⟩
    refine completeLatticeOfSup _ (fun s => ⟨fun b hb => ?_, fun b h => ?_⟩)
    · exact range_le.mp ((le_iSup₂ (f := fun b (_ : b ∈ s) => b.op.range) b hb).trans
        (hull_gc.le_u_l _))
    · exact (hull_gc _ _).mpr (iSup₂_le fun b hb => range_le.mpr (h hb))

theorem range_iInf {ι : Sort*} (b : ι → D.B) :
    (⨅ i, b i).op.range = ⨅ i, (b i).op.range :=
  (hull_gc (D := D)).u_iInf (f := b)

end B

variable {D}

/-- Boolean value for each generating projection. -/
def ofBase {f} (hf : f ∈ D.base) (hi : IsIdempotentElem f) : D.B :=
  B.make f (fun _ hg => (hg _ hf).symm) hi

@[simp] theorem op_ofBase {f} (hf : f ∈ D.base) (hi : IsIdempotentElem f) :
    (ofBase hf hi).op = f := rfl

end Prism
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
