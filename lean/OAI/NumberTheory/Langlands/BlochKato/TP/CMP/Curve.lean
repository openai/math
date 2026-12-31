module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob
public import OAI.NumberTheory.Langlands.PlacesDefs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Data for principal parts

Arithmetical curves attached to stars (cf. Synthetic Arithmetic Cohomology II,
"Completions and principal parts"). Used at finite coefficients. Explicit
global and local carriers independent of the chosen depth filtration; on
change of envelope the filtrations interleave.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

abbrev VPlace := Place ℚ

/-- Meromorphic sections (all places) and their expansion at each place. -/
structure Curve (R : Type) [Ring R] where
  A : Ob R
  L : VPlace → Ob R
  ev (v) : A →ₗ[R] L v

/-- Depth vector; positive = zero condition, negative = allowed pole. -/
abbrev Holes := VPlace →₀ ℝ

/-- Total depth. -/
def charge : Holes →+ ℝ := Finsupp.liftAddHom fun _ => AddMonoidHom.id _

@[simp] lemma charge_single (v : VPlace) (x : ℝ) :
    charge (Finsupp.single v x) = x := by simp [charge]

/-- Supported on S. -/
def Here (S : Finset VPlace) (d : Holes) := ∀ v ∉ S, d v = 0

variable {R : Type} [Ring R]

namespace Curve

variable {C D E : Curve R}

structure Hom (C D : Curve R) where
  glob : C.A →ₗ[R] D.A
  loc (v) : C.L v →ₗ[R] D.L v
  comm (v x) : loc v (C.ev v x) = D.ev v (glob x)

def Hom.id (C : Curve R) : Hom C C :=
  ⟨LinearMap.id, fun _ => LinearMap.id, fun _ _ => rfl⟩

def Hom.comp (g : Hom D E) (f : Hom C D) : Hom C E :=
  ⟨g.glob ∘ₗ f.glob, fun v => g.loc v ∘ₗ f.loc v, fun _ _ => by simp [Hom.comm]⟩

structure Fil (C : Curve R) where
  tail (v) : ℝ → Submodule R (C.L v)
  anti (v) : Antitone (tail v)

variable (F : C.Fil)

namespace Fil

/-- Sections at specified depths. -/
def reg (d : Holes) : Submodule R C.A := ⨅ v, (F.tail v (d v)).comap (C.ev v)

lemma mem_reg {x d} : x ∈ F.reg d ↔ ∀ v, C.ev v x ∈ F.tail v (d v) := Submodule.mem_iInf _

lemma reg_anti : Antitone F.reg := fun _ _ h _ k =>
  F.mem_reg.mpr fun v => F.anti v (h v) (F.mem_reg.mp k v)

/-- Freedom to paint one principal part at a time. -/
def Hot (d : Holes) :=
  ∀ v (y : C.L v), ∃ x, y - C.ev v x ∈ F.tail v (d v) ∧
    ∀ w ≠ v, C.ev w x ∈ F.tail w (d w)

structure Rates (c : ℝ) : Prop where
  hot : ∀ d, charge d ≤ -c → F.Hot d
  cold : ∀ d, c ≤ charge d → F.reg d = ⊥

structure Complete : Prop where
  dense : ∀ v t y, ∃ x, y - C.ev v x ∈ F.tail v t
  sep : ∀ v y, (∀ t, y ∈ F.tail v t) → y = 0
  complete : ∀ v (y : ℝ → C.L v), (∀ t s, t ≤ s → y s - y t ∈ F.tail v t) →
    ∃ z, ∀ t, z - y t ∈ F.tail v t

structure Good : Prop extends Complete F where
  inj (v) : Function.Injective (C.ev v)
  finite : ∀ x, ∃ d, x ∈ F.reg d
  rates : ∃ c, Rates F c

/-- Meromorphic sections with poles restricted to S. -/
def mer (S : Finset VPlace) : Submodule R C.A :=
  ⨅ v, ⨅ _h : v ∉ S, (F.tail v 0).comap (C.ev v)

lemma mem_mer {x S} :
    x ∈ F.mer S ↔ ∀ v ∉ S, C.ev v x ∈ F.tail v 0 := by simp [mer]

end Fil

variable {F} {G : D.Fil} (S : Finset VPlace)

/-- Denominator defining principal parts. Factored out to facilitate using
different filtrations defining the same meromorphic sections. -/
def waste (M : Submodule R C.A) : Submodule R (∀ v : ↥S, C.L v) :=
  M.map (LinearMap.pi fun v => C.ev v)

lemma mem_waste {M : Submodule R C.A} (x) :
    x ∈ waste S M ↔ ∃ z ∈ M, ∀ v, C.ev v.val z = x v := by
  simp only [waste, Submodule.mem_map, funext_iff]; rfl

variable (C)
abbrev P (M : Submodule R C.A) := (∀ v : ↥S, C.L v) ⧸ waste S M

abbrev mkP (M) : (∀ v : ↥S, C.L v) →ₗ[R] C.P S M := (waste S M).mkQ

variable {C S} {M : Submodule R C.A} {N : Submodule R D.A}

lemma mkP_surj : Function.Surjective (C.mkP S M) := Submodule.mkQ_surjective _

lemma mkP_zero {x} :
    C.mkP S M x = 0 ↔ ∃ z ∈ M, ∀ v, C.ev v.val z = x v :=
  Submodule.Quotient.mk_eq_zero _ |>.trans (mem_waste S x)

def Hom.onP (f : Hom C D) (S : Finset VPlace) (h : M ≤ N.comap f.glob) :
    C.P S M →ₗ[R] D.P S N :=
  Submodule.mapQ _ _ (LinearMap.pi fun v => f.loc v ∘ₗ LinearMap.proj v) (by
    intro x hx
    obtain ⟨z, hz, e⟩ := (mem_waste S x).mp hx
    refine (mem_waste S _).mpr ⟨_, h hz, ?_⟩
    intro v; simp [← f.comm, e])

lemma Hom.onP_mk (f : Hom C D) (h : M ≤ N.comap f.glob) (x) :
    f.onP S h (C.mkP S M x) = D.mkP S N fun v => f.loc v (x v) := rfl

namespace Fil

variable (F) (S : Finset VPlace)

/-- Principal parts for the poles in S. -/
abbrev P := C.P S (F.mer S)

def stack (M) (d : Holes) : (∀ v : ↥S, F.tail v (d v)) →ₗ[R] C.P S M :=
  C.mkP S M ∘ₗ LinearMap.pi fun v => (F.tail v _).subtype ∘ₗ LinearMap.proj v

def onTails (d : Holes) : F.reg d →ₗ[R] ∀ v : ↥S, F.tail v (d v) :=
  LinearMap.pi fun v =>
    (C.ev v ∘ₗ (F.reg d).subtype).codRestrict _ (fun x => F.mem_reg.mp x.prop v)

variable {S} {d : Holes}

lemma reg_mer (hd : Here S d) : F.reg d ≤ F.mer S :=
  fun _ h => F.mem_mer.mpr fun v hv => hd v hv ▸ F.mem_reg.mp h v

lemma stack_exact (eq : M = F.mer S) (hd : Here S d) :
    Function.Exact (F.onTails S d) (F.stack S M d) := by
  subst M
  intro x
  rw [show F.stack S _ d x = C.mkP S _ (fun v => x v) from rfl, mkP_zero]
  constructor
  · rintro ⟨z, hz, e⟩

    refine ⟨⟨z, F.mem_reg.mpr fun v => ?_⟩, funext fun v => Subtype.ext (e v)⟩
    by_cases hv : v ∈ S
    · exact e ⟨v, hv⟩ ▸ (x ⟨v, hv⟩).prop
    rw [hd v hv]
    exact F.mem_mer.mp hz v hv
  · rintro ⟨x, rfl⟩
    exact ⟨_, F.reg_mer hd x.prop, fun _ => rfl⟩

lemma stack_inj (eq : M = F.mer S) (hd : Here S d) (cold : F.reg d = ⊥) :
    Function.Injective (F.stack S M d) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (F.stack_exact eq hd x).mp hx
  have hy : y = 0 := Subtype.ext (show y.val ∈ (⊥ : Submodule R C.A) from cold ▸ y.prop)
  rw [hy, map_zero]

lemma stack_surj (eq : M = F.mer S) (hd : Here S d) (hot : F.Hot d) :
    Function.Surjective (F.stack S M d) := by
  subst M
  intro x
  obtain ⟨x, rfl⟩ := mkP_surj x
  choose z ok oth using fun v : ↥S => hot v (x v)
  have mz (v) : z v ∈ F.mer S := F.mem_mer.mpr fun w hw =>
    hd _ hw ▸ oth v w (by rintro rfl; exact hw v.prop)
  have ok' (v : ↥S) : x v - C.ev v (∑ w, z w) ∈ F.tail v (d v) := by
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), sub_add_eq_sub_sub]
    exact Submodule.sub_mem _ (ok v)
      (Submodule.sum_mem _ fun w hw => oth w _ (by
        intro e; exact (Finset.mem_erase.mp hw).1 (Subtype.ext e.symm)))

  refine ⟨fun v => ⟨_, ok' v⟩, eq_of_sub_eq_zero ?_⟩
  change C.mkP _ _ _ - _ = 0
  rw [← map_sub, mkP_zero]
  exact ⟨-(∑ w, z w), Submodule.neg_mem _ (Submodule.sum_mem _ fun _ _ => mz _),
    fun v => by
      change _ = x v - _ - x v
      rw [map_neg, sub_right_comm, sub_self, zero_sub]⟩

variable {F}
lemma Good.exhaust (good : Good F) (v) (y : C.L v) : ∃ t, y ∈ F.tail v t := by
  obtain ⟨x, h⟩ := good.dense v 0 y
  obtain ⟨d, k⟩ := good.finite x
  refine ⟨min 0 (d v), ?_⟩
  rw [← sub_add_cancel y (C.ev v x)]
  exact Submodule.add_mem _ (F.anti v (min_le_left ..) h)
    (F.anti v (min_le_right ..) (F.mem_reg.mp k v))

lemma Good.onTails_inj (good : Good F) (ne : S.Nonempty) :
    Function.Injective (F.onTails S d) := by
  obtain ⟨v, hv⟩ := ne
  intro x y e
  exact Subtype.ext (good.inj v (congrArg Subtype.val (congrFun e ⟨v, hv⟩)))

/-- Principal parts separated by arbitrarily deep stacks. -/
lemma Good.stack_sep (good : Good F) (dc : F.reg d = ⊥) (here : Here S d)
    (x : F.P S)
    (h : ∀ d' ≥ d, Here S d' → x ∈ (F.stack S (F.mer S) d').range) : x = 0 := by
  obtain ⟨y, rfl⟩ := h d le_rfl here
  suffices y = 0 by rw [this, map_zero]
  funext v
  refine Subtype.ext (good.sep _ _ fun t => ?_)
  let d' := d ⊔ Finsupp.single v.val t
  have le : d ≤ d' := le_sup_left
  have here' : Here S d' := by
    intro w hw
    have ne : v.val ≠ w := (by rintro rfl; exact hw v.prop)
    simp [d', ne, here w hw]
  obtain ⟨z, hz⟩ := h d' le here'
  have e : (fun v => ⟨_, F.anti _ (le v.val) (z v).prop⟩) = y :=
    F.stack_inj rfl here dc hz

  rw [← e]
  have tv : t ≤ d' v := by simp [d']
  exact F.anti _ tv (z v).prop

/-- Local band as submodule; for `u<t` it is zero. -/
def band (F : C.Fil) (v : VPlace) (t u : ℝ) : Submodule R (C.L v ⧸ F.tail v u) :=
  (F.tail v t).map (F.tail v u).mkQ

end Fil
end Curve
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
