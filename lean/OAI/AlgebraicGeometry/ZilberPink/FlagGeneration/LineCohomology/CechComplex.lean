module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CupProduct
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.MomentDuality
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Two-patch complex

Filtered Čech cochains need not be finite dimensional.
-/
open LaurentPolynomial Matrix
variable {K : Type} [Field K]
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex K d n)

abbrev Trio (n K : Type) [Field K] := Col n K × Col n K × Col n K

/-- Cochain of step p. -/
structure Notes (p : ℤ) (a b f : Col n K) : Prop where
  plus : Plus a
  minus : Wt U.δ b d
  ha : a ∈ U.step (p-1)
  hb : b ∈ U.step (p-1)
  hf : f ∈ U.step p

def chords (p : ℤ) : Submodule K (Trio n K) where
  carrier := {x | U.Notes p x.1 x.2.1 x.2.2}
  zero_mem' := ⟨Caps.zero, Caps.zero, Submodule.zero_mem _,
    Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,e,f⟩ ⟨a',b',c',e',f'⟩
    exact ⟨a.add a', b.add b', Submodule.add_mem _ c c',
      Submodule.add_mem _ e e', Submodule.add_mem _ f f'⟩
  smul_mem' := by
    rintro r _ ⟨a,b,c,e,f⟩
    exact ⟨a.smul r, b.smul r, Submodule.smul_of_tower_mem _ _ c,
      Submodule.smul_of_tower_mem _ _ e, Submodule.smul_of_tower_mem _ _ f⟩

def gap (p : ℤ) : U.chords p →ₗ[K] Col n K where
  toFun x := x.1.1 - x.1.2.1 - U.D x.1.2.2
  map_add' x y := by simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add,
    map_add, add_sub_add_comm]
  map_smul' c x := by simp [smul_sub]

def test (p : ℤ) (a f : Col n K) : U.chords p →ₗ[K] K where
  toFun x := U.chord a x.1.2.2 - U.chord f x.1.2.1
  map_add' x y := by simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add,
    map_add, add_sub_add_comm]
  map_smul' c x := by simp [mul_sub]

/-- Equality ℓ∘gap=test. -/
def Contact (q : ℤ) (a f : Col n K) (ℓ : Dual n K) : Prop :=
  ∀ ⦃c b g⦄, U.Notes q c b g →
    ℓ (c-b-U.D g) = U.chord a g - U.chord f b

variable {U} {p q : ℤ} {a f : Col n K} {ℓ : Dual n K}

namespace Contact

lemma plus (h : U.Contact q a f ℓ) (c) (h₁ : c ∈ U.step (q-1)) (h₂ : Plus c) :
    ℓ c = 0 := by
  simpa using h ⟨h₂, Caps.zero, h₁, Submodule.zero_mem _, Submodule.zero_mem _⟩

lemma minus (h : U.Contact q a f ℓ) (b) (h₁ : b ∈ U.step (q-1)) (h₂ : Wt U.δ b d) :
    ℓ b = U.chord f b := by
  simpa using h ⟨Caps.zero, h₂, Submodule.zero_mem _, h₁, Submodule.zero_mem _⟩

lemma d_test (h : U.Contact q a f ℓ) (g) (hg : g ∈ U.step q) :
    - ℓ (U.D g) = U.chord a g := by
  simpa using h ⟨Caps.zero, Caps.zero, Submodule.zero_mem _, Submodule.zero_mem _, hg⟩

lemma short (h : U.Contact q a f ℓ) (y) (hy : y ∈ U.step (q-1)) :
    Short ℓ y := by
  obtain ⟨w,hw⟩ := U.chord_short f y
  apply short_of (ceiling U.δ y + radius y + width w + 1 : ℤ)
  intro k hk
  have hstep := (U.step _).smul_mem (T k) hy
  rcases hk with hk|hk
  · rw [h.minus _ hstep (((wt_ceiling U.δ y).wt_scale (Bound.T k)).wt_mono (by omega)),
      hw, up_width w _ (by omega), neg_zero]
  · exact h.plus _ hstep (((radius_cap y).1.scale (Bound.T k)).mono (by intro; omega))

end Contact

namespace Sound
variable [Algebra ℚ K] (s : U.Sound)
include s

lemma refine_cycle (hpq : p+q = U.w+2)
    (hc : U.Cycle a f) (h : U.Contact q a f ℓ) :
    ∃ x g, Plus x ∧ (∀ y ∈ U.step (q-1), U.chord x y = ℓ y) ∧
      U.At p (a-U.D x) g := by
  obtain ⟨x,hx,rep⟩ := s.represent_plus h.short h.plus
  have hz : ∀ y ∈ U.step (q-1), Wt U.δ y d → U.chord (f-x) y = 0 := by
    intro y h₁ h₂
    rw [map_sub, LinearMap.sub_apply, rep _ h₁, h.minus _ h₁ h₂, sub_self]
  obtain ⟨g,hg,hm⟩ := s.split_minus (p := p) (by omega) hz
  refine ⟨x,g,hx,rep, ⟨hc.plus.sub (s.toReg.D_plus hx), ?_⟩,
    s.step_of (q := q) (by omega) ?_, hg⟩
  · have hd := s.toReg.D_minus.mpr hm
    rw [map_sub, map_sub] at hd
    convert hc.minus.add hd using 1
    abel
  · intro y hy
    rw [map_sub, LinearMap.sub_apply, s.by_parts, rep _ (s.D_step hy),
      h.d_test _ hy, sub_self]

lemma gap_surj (y) (hy : y ∈ U.step (q-1)) :
    ∃ c b g, U.Notes q c b g ∧ c-b-U.D g = y := by
  suffices y ∈ LinearMap.range (U.gap q) by
    obtain ⟨⟨⟨c,b,g⟩,h⟩,e⟩ := this
    exact ⟨c,b,g,h,e⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro ℓ h
  rw [Submodule.mem_dualAnnihilator] at h
  have hz : U.Contact q 0 0 ℓ := by
    intro c b g hc
    simpa using h _ (show c-b-U.D g ∈ LinearMap.range (U.gap q)
      from ⟨⟨(c,b,g),hc⟩,rfl⟩)
  obtain ⟨x,g,hx,rep,ha⟩ := s.refine_cycle (p := U.w+2-q) (by omega) Cycle.zero hz
  rw [zero_sub, ← map_neg] at ha
  have hi := s.strict hx.neg ha
  rw [Submodule.neg_mem_iff] at hi
  rw [← rep _ hy]
  exact s.chord_step (by omega) hi hy

lemma contact_of_orth (hc : U.Cycle a f)
    (h : ∀ v ∈ U.F q, U.cupForm (U.cl a) v = 0) :
    ∃ ℓ, U.Contact q a f ℓ := by
  suffices U.test q a f ∈ LinearMap.range (U.gap q).dualMap by
    obtain ⟨ℓ,he⟩ := this
    exact ⟨ℓ, fun c b g hh => LinearMap.congr_fun he ⟨(c,b,g),hh⟩⟩
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  rintro ⟨⟨c,b,g⟩,hh⟩ e
  change c-b-U.D g = 0 at e
  rw [sub_right_comm, sub_eq_zero] at e
  subst b
  change U.Notes q c _ g at hh
  have hat : U.At q c g := ⟨⟨hh.plus, hh.minus⟩, hh.ha, hh.hf⟩
  change U.cup a f c g = 0
  rw [← s.duet_cup hc hat.toCycle]
  exact h _ (s.toReg.cl_mem hat)

/-- Exact orthogonality. -/
lemma exact_orth (hpq : p+q = U.w+2) {v} :
    v ∈ U.F p ↔ ∀ w ∈ U.F q, U.cupForm v w = 0 := by
  refine ⟨fun hv _ => s.duet_zero hpq hv, fun h => ?_⟩
  have hc := s.toReg.cycle_pack v
  obtain ⟨ℓ,hℓ⟩ := s.contact_of_orth (q := q) hc (by rw [s.toReg.cl_pack]; exact h)
  obtain ⟨x,g,hx,_,ha⟩ := s.refine_cycle hpq hc hℓ
  have := s.toReg.cl_mem ha
  rwa [s.toReg.cl_sub, s.toReg.cl_pack, s.toReg.cl_D hx, sub_zero] at this

lemma exact_orth' (hpq : p+q = U.w+2) {v} :
    v ∈ U.F p ↔ ∀ w ∈ U.F q, U.cupForm w v = 0 := by
  refine ⟨fun h w hw => s.duet_zero (by omega) hw h, fun h => (s.exact_orth hpq).mpr ?_⟩
  intro w hw; rw [s.duet_swap, h w hw, mul_zero]

open LinearMap.BilinForm

lemma duet_nondegenerate : U.cupForm.Nondegenerate := by
  let p : ℤ := amp U.grade + 2
  let q := U.w+2-p
  have hpq : p+q = U.w+2 := by dsimp [q]; omega
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro v hv
  have : v ∈ U.F p := (s.exact_orth hpq).mpr fun w _ => hv w
  rw [s.toReg.F_bot (fun i => by have := amp_bound U.grade i; unfold p; omega)] at this
  exact this

lemma J_unit : IsUnit U.J := by
  rw [J, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.nondegenerate_iff_det_ne_zero,
    nondegenerate_toMatrix'_iff]
  exact s.duet_nondegenerate

lemma J_swap : U.Jᵀ = ((-1:K)^(U.w+1)) • U.J := by
  ext
  rw [transpose_apply, Matrix.smul_apply, J_eq, J_eq]
  exact s.duet_swap _ _

lemma dim_sum (hpq : p+q = U.w+2) :
    Module.finrank K (U.F p) + Module.finrank K (U.F q) = Fintype.card (Idx n d) := by
  have eq : U.F p = orthogonal U.cupForm (U.F q) := by
    ext; rw [s.exact_orth' hpq, mem_orthogonal_iff]
  rw [eq, finrank_orthogonal s.duet_nondegenerate,
    Nat.sub_add_cancel (U.F q).finrank_le, Module.finrank_fintype_fun_eq_card]
