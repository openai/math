module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Finite
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Orientation on a finite-dimensional real vector space. We require
existence of a positively oriented basis (so disallow negative orientation
on a point).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module Function
open scoped ComplexOrder ComplexConjugate

namespace BSD.Plate

variable {E F G K : Type}
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
variable {m n : ℕ}

/-- Orientation of a finite-dimensional real vector space. -/
structure Axis (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] where
  /-- Which top forms (blades, via top part) are positive. -/
  Pos : Blade E → Prop
  basis' : ∃ n, ∃ b : Basis (Fin n) ℝ E,
    ∀ a, Pos a ↔ 0 < Blade.eval (List.ofFn b) a

namespace Axis

variable {o o' : Axis E} {p : Axis F} {q : Axis G}
variable {a b : Blade E} {vs ws : List E}

@[ext]
theorem ext (h : ∀ a, o.Pos a ↔ o'.Pos a) : o = o' := by
  cases o; cases o'
  congr
  exact funext fun a => propext (h a)

def ofBasis (e : Basis (Fin n) ℝ E) : Axis E where
  Pos a := 0 < Blade.eval (List.ofFn e) a
  basis' := ⟨n,e,fun _ => Iff.rfl⟩

theorem pos_ofBasis (e : Basis (Fin n) ℝ E) :
    (ofBasis e).Pos a ↔ 0 < Blade.eval (List.ofFn e) a := Iff.rfl

theorem exists_ofBasis (o : Axis E) :
    ∃ e : Basis (Fin (finrank ℝ E)) ℝ E, o = ofBasis e := by
  obtain ⟨n,e,h⟩ := o.basis'
  have hlen : finrank ℝ E = n := by simp [finrank_eq_card_basis e]
  subst n
  exact ⟨e, ext h⟩

theorem exists_pos (o : Axis E) : ∃ a, o.Pos a := by
  obtain ⟨e,rfl⟩ := o.exists_ofBasis
  refine ⟨Blade.wedge _ (Blade.realDual e), (pos_ofBasis _).mpr ?_⟩
  rw [← Blade.alt_apply, Blade.alt_realDual e]
  exact zero_lt_one

/-- Positively oriented basis, as a list. -/
structure Frame (o : Axis E) (vs : List E) : Prop where
  length : vs.length = finrank ℝ E
  pos_iff (a : Blade E) : o.Pos a ↔ 0 < Blade.eval vs a

theorem frame_ofBasis (e : Basis (Fin n) ℝ E) :
    (ofBasis e).Frame (List.ofFn e) where
  length := by simp [finrank_eq_card_basis e]
  pos_iff _ := Iff.rfl

theorem Frame.eq_ofBasis {e : Basis (Fin n) ℝ E} (h : o.Frame (List.ofFn e)) : o = ofBasis e :=
  ext h.pos_iff

theorem basis (o : Axis E) :
    ∃ e : Basis (Fin (finrank ℝ E)) ℝ E, o.Frame (List.ofFn e) := by
  obtain ⟨e,rfl⟩ := o.exists_ofBasis
  exact ⟨e,frame_ofBasis e⟩

theorem exists_frame (o : Axis E) : ∃ vs, o.Frame vs :=
  o.basis.imp' _ (fun _ h => h)

theorem Pos.eval (ha : o.Pos a) (h : o.Frame vs) : 0 < Blade.eval vs a :=
  (h.pos_iff _).mp ha

theorem Frame.unique (h : o.Frame vs) (h' : o'.Frame vs) : o = o' :=
  ext fun a => (h.pos_iff a).trans (h'.pos_iff a).symm

private theorem list_repr {E : Type} (vs : List E) (h : vs.length = n) :
    ∃ v : Fin n → E, vs = List.ofFn v := by
  subst n
  exact ⟨_, (List.ofFn_get _).symm⟩

theorem basis_of_eval_ne (hlen : vs.length = finrank ℝ E) (ha : Blade.eval vs a ≠ 0) :
    ∃ e : Basis (Fin (finrank ℝ E)) ℝ E, vs = List.ofFn e := by
  obtain ⟨v,rfl⟩ := list_repr _ hlen
  have hv : LinearIndependent ℝ v := by
    by_contra h
    rw [← Blade.alt_apply] at ha
    exact ha (AlternatingMap.map_linearDependent _ _ h)
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v hv (by simp), by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']⟩

theorem Frame.basis (h : o.Frame vs) :
    ∃ e : Basis (Fin (finrank ℝ E)) ℝ E, vs = List.ofFn e := by
  obtain ⟨a,ha⟩ := o.exists_pos
  exact basis_of_eval_ne h.length (ha.eval h).ne'

theorem Frame.ratio (h : o.Frame vs) (hlen : ws.length = finrank ℝ E) :
    ∃ c : ℝ, ∀ a, Blade.eval ws a = c • Blade.eval vs a := by
  obtain ⟨e,rfl⟩ := h.basis
  obtain ⟨v,rfl⟩ := list_repr _ hlen
  exact ⟨e.det v, fun a => by rw [← Blade.alt_apply, ← Blade.alt_apply]; exact Blade.alt_basis_det ..⟩

theorem Frame.frame_iff_ratio (h : o.Frame vs) (hlen : ws.length = finrank ℝ E)
    {c : ℝ} (hc : ∀ a, Blade.eval ws a = c • Blade.eval vs a) :
    o.Frame ws ↔ 0 < c := by
  constructor
  · intro hw
    obtain ⟨a,ha⟩ := o.exists_pos
    have he := ha.eval hw
    rwa [hc, smul_pos_iff_of_pos_right (ha.eval h)] at he
  · exact fun hc' => ⟨hlen, fun a => by rw [hc, smul_pos_iff_of_pos_left hc', h.pos_iff]⟩

theorem Frame.ratio_pos (h : o.Frame vs) (hw : o.Frame ws) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, Blade.eval ws a = c • Blade.eval vs a := by
  obtain ⟨c,hc⟩ := h.ratio hw.length
  exact ⟨c,(h.frame_iff_ratio hw.length hc).mp hw,hc⟩

theorem Frame.frame_iff_det {e : Basis (Fin n) ℝ E} (h : o.Frame (List.ofFn e))
    (v : Fin n → E) : o.Frame (List.ofFn v) ↔ 0 < e.det v := by
  apply h.frame_iff_ratio (by simpa using h.length)
  intro a
  rw [← Blade.alt_apply, ← Blade.alt_apply]
  exact Blade.alt_basis_det ..

theorem Pos.frame_iff (ha : o.Pos a) (hlen : vs.length = finrank ℝ E) :
    o.Frame vs ↔ 0 < Blade.eval vs a := by
  obtain ⟨ws,h⟩ := o.exists_frame
  obtain ⟨c,hc⟩ := h.ratio hlen
  rw [hc, smul_pos_iff_of_pos_right (ha.eval h), h.frame_iff_ratio hlen hc]

theorem Pos.unique (ha : o.Pos a) (ha' : o'.Pos a) : o = o' := by
  obtain ⟨vs,h⟩ := o.exists_frame
  exact h.unique ((ha'.frame_iff h.length).mpr (ha.eval h))

theorem Frame.part_eq_iff (h : o.Frame vs) :
    Blade.part (finrank ℝ E) a = Blade.part (finrank ℝ E) b ↔
      Blade.eval vs a = Blade.eval vs b := by
  obtain ⟨e,rfl⟩ := h.basis
  rw [Blade.part_eq_iff_basis e, Blade.alt_apply, Blade.alt_apply]

theorem Frame.part_eq_zero (h : o.Frame vs) :
    Blade.part (finrank ℝ E) a = 0 ↔ Blade.eval vs a = 0 := by
  simpa using h.part_eq_iff (a := a) (b := 0)

theorem Pos.part_ne_zero (ha : o.Pos a) : Blade.part (finrank ℝ E) a ≠ 0 := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [Ne, h.part_eq_zero]
  exact (ha.eval h).ne'

theorem Pos.ne_zero (ha : o.Pos a) : a ≠ 0 := fun h => ha.part_ne_zero (by rw [h,map_zero])

theorem Pos.congr (ha : o.Pos a) (e : Blade.part (finrank ℝ E) a = Blade.part (finrank ℝ E) b) :
    o.Pos b := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [h.pos_iff, ← h.part_eq_iff.mp e]
  exact ha.eval h

/-- Nonnegative top part. -/
def Nonneg (o : Axis E) (a : Blade E) : Prop :=
  Blade.part (finrank ℝ E) a = 0 ∨ o.Pos a

theorem Frame.nonneg_iff (h : o.Frame vs) (a) :
    o.Nonneg a ↔ 0 ≤ Blade.eval vs a := by
  rw [Nonneg, h.part_eq_zero, h.pos_iff, le_iff_eq_or_lt, eq_comm]

theorem Nonneg.eval (ha : o.Nonneg a) (h : o.Frame vs) : 0 ≤ Blade.eval vs a :=
  (h.nonneg_iff _).mp ha

theorem Nonneg.congr (ha : o.Nonneg a)
    (e : Blade.part (finrank ℝ E) a = Blade.part (finrank ℝ E) b) : o.Nonneg b := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [h.nonneg_iff, ← h.part_eq_iff.mp e]
  exact ha.eval h

theorem nonneg_zero (o : Axis E) : o.Nonneg 0 := Or.inl (map_zero _)

theorem Pos.nonneg (ha : o.Pos a) : o.Nonneg a := Or.inr ha

theorem Nonneg.pos (ha : o.Nonneg a) (hn : Blade.part (finrank ℝ E) a ≠ 0) : o.Pos a :=
  ha.resolve_left hn

theorem Pos.add_nonneg (ha : o.Pos a) (hb : o.Nonneg b) : o.Pos (a+b) := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [h.pos_iff, map_add]
  exact add_pos_of_pos_of_nonneg (ha.eval h) (hb.eval h)

theorem Nonneg.add (ha : o.Nonneg a) (hb : o.Nonneg b) : o.Nonneg (a+b) := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [h.nonneg_iff, map_add]
  exact add_nonneg (ha.eval h) (hb.eval h)

theorem Pos.smul (ha : o.Pos a) {c : ℂ} (hc : 0 < c) : o.Pos (c • a) := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [h.pos_iff, map_smul]
  exact mul_pos hc (ha.eval h)

theorem Pos.real_smul (ha : o.Pos a) {c : ℝ} (hc : 0 < c) : o.Pos (c • a) :=
  ha.smul (Complex.zero_lt_real.mpr hc)

theorem Nonneg.smul (ha : o.Nonneg a) {c : ℂ} (hc : 0 ≤ c) : o.Nonneg (c • a) := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [h.nonneg_iff, map_smul]
  exact mul_nonneg hc (ha.eval h)

theorem Nonneg.real_smul (ha : o.Nonneg a) {c : ℝ} (hc : 0 ≤ c) : o.Nonneg (c • a) :=
  ha.smul (Complex.zero_le_real.mpr hc)

/-- Positive real part. -/
def Warm (o : Axis E) (a : Blade E) : Prop :=
  ∀ vs, o.Frame vs → 0 < (Blade.eval vs a).re

theorem Frame.warm_iff (h : o.Frame vs) (a) :
    o.Warm a ↔ 0 < (Blade.eval vs a).re := by
  refine ⟨fun ha => ha vs h, fun ha ws hw => ?_⟩
  obtain ⟨c,hc,e⟩ := h.ratio_pos hw
  rw [e, Complex.smul_re]
  exact mul_pos hc ha

theorem Pos.warm (ha : o.Pos a) : o.Warm a := fun _ h => (Complex.pos_iff.mp (ha.eval h)).1

theorem warm_iff (o : Axis E) (a) : o.Warm a ↔ o.Pos (a + Blade.bar a) := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [h.warm_iff, h.pos_iff, map_add, Blade.eval_bar, Complex.pos_iff]
  simp

theorem Warm.unique (ha : o.Warm a) (ha' : o'.Warm a) : o = o' :=
  Pos.unique ((o.warm_iff _).mp ha) ((o'.warm_iff _).mp ha')

theorem Warm.frame_iff (ha : o.Warm a) (hlen : vs.length = finrank ℝ E) :
    o.Frame vs ↔ 0 < (Blade.eval vs a).re := by
  rw [warm_iff] at ha
  rw [ha.frame_iff hlen, map_add, Blade.eval_bar, Complex.pos_iff]
  simp

theorem Warm.pos (ha : o.Warm a)
    (he : Blade.part (finrank ℝ E) (Blade.bar a) = Blade.part (finrank ℝ E) a) :
    o.Pos a := by
  obtain ⟨vs,h⟩ := o.exists_frame
  rw [h.part_eq_iff, Blade.eval_bar, Complex.conj_eq_iff_im] at he
  exact (h.pos_iff _).mpr (Complex.pos_iff.mpr ⟨ha vs h,he.symm⟩)

/-- Zero dimensional: positive orientation at the point. -/
theorem frame_nil (o : Axis E) (h : finrank ℝ E = 0) : o.Frame [] := by
  obtain ⟨vs,hv⟩ := o.exists_frame
  have : vs = [] := List.length_eq_zero_iff.mp (hv.length.trans h)
  rwa [← this]

/-- The positive axis on ℝ. -/
def line : Axis ℝ := ofBasis (Basis.singleton (Fin 1) ℝ)

theorem frame_line : line.Frame [1] := by
  simpa [line] using frame_ofBasis (Basis.singleton (Fin 1) ℝ)

/-- The coordinate orientation. -/
def tuple (n : ℕ) : Axis (Fin n → ℝ) := ofBasis (Pi.basisFun ℝ (Fin n))

theorem frame_tuple (n : ℕ) : (tuple n).Frame (List.ofFn (Pi.basisFun ℝ (Fin n))) :=
  frame_ofBasis _

instance : Nonempty (Axis E) := ⟨ofBasis (finBasis ℝ E)⟩

instance [Subsingleton E] : Subsingleton (Axis E) :=
  ⟨fun o p => (o.frame_nil (by exact Module.finrank_zero_of_subsingleton)).unique (p.frame_nil (by exact Module.finrank_zero_of_subsingleton))⟩

end Axis

namespace Axis

variable {o o' : Axis E} {p : Axis F} {q : Axis G}
variable {a b : Blade E} {vs ws : List E}

variable {s t : ℝ} {f : E →ₗ[ℝ] F} {g : F →ₗ[ℝ] G} {u : F →ₗ[ℝ] E}
variable {us : List F}

/-- Linear map of specified orientation sign. -/
structure Signed (o : Axis E) (p : Axis F) (f : E →ₗ[ℝ] F) (s : ℝ) : Prop where
  bijective : Bijective f
  abs : |s| = 1
  pos {c : Blade F} : p.Pos c → o.Pos (s • Blade.pull f c)

abbrev Preserves (o : Axis E) (p : Axis F) (f : E →ₗ[ℝ] F) : Prop :=
  o.Signed p f 1

theorem Signed.dim_eq (h : o.Signed p f s) : finrank ℝ E = finrank ℝ F :=
  (LinearEquiv.ofBijective f h.bijective).finrank_eq

theorem Frame.pull_ratio (h : o.Frame vs) (k : p.Frame us)
    (f : E →ₗ[ℝ] F) (hd : finrank ℝ E = finrank ℝ F) :
    ∃ d : ℝ, ∀ c, Blade.eval vs (Blade.pull f c) = d • Blade.eval us c := by
  simp only [Blade.eval_pull]
  exact k.ratio (by rw [List.length_map, h.length, hd])

section
variable (h : o.Frame vs) (k : p.Frame us) (hd : finrank ℝ E = finrank ℝ F)
    {d : ℝ} (hr : ∀ c, Blade.eval vs (Blade.pull f c) = d • Blade.eval us c)
include h k hd hr

theorem Frame.bijective_iff :
    Bijective f ↔ d ≠ 0 := by
  constructor
  · intro hf he
    let inv := (LinearEquiv.ofBijective f hf).symm.toLinearMap
    have hi : inv ∘ₗ f = LinearMap.id := by
      ext x
      exact (LinearEquiv.ofBijective f hf).symm_apply_apply _
    obtain ⟨a,ha⟩ := o.exists_pos
    have e := hr (Blade.pull inv a)
    rw [Blade.pull_pull, hi, Blade.pull_id, he, zero_smul] at e
    exact (ha.eval h).ne' e
  · intro hne
    suffices hs : Surjective f from
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩
    rw [← LinearMap.range_eq_top]
    by_contra hlt
    obtain ⟨c,hc⟩ := p.exists_pos
    have hz : Blade.eval vs (Blade.pull f c) = 0 := by
      rw [← h.part_eq_zero, ← Blade.pull_part]
      apply Blade.pull_eq_zero_of_rank _ _ (Blade.deg_part ..)
      rw [hd]
      exact_mod_cast Submodule.finrank_lt hlt
    rw [hr] at hz
    exact smul_ne_zero hne (hc.eval k).ne' hz

theorem Frame.signed_iff_ratio (hs : |s| = 1) :
    o.Signed p f s ↔ 0 < s * d := by
  constructor
  · intro hf
    obtain ⟨c,hc⟩ := p.exists_pos
    have he := (hf.pos hc).eval h
    rwa [LinearMap.map_smul_of_tower, hr, smul_smul, smul_pos_iff_of_pos_right (hc.eval k)] at he
  · intro he
    refine ⟨(h.bijective_iff k hd hr).mpr (right_ne_zero_of_mul he.ne'),hs,fun {c} hc => ?_⟩
    rw [h.pos_iff, LinearMap.map_smul_of_tower, hr, smul_smul, smul_pos_iff_of_pos_left he]
    exact hc.eval k
end

theorem exists_signed (o : Axis E) (p : Axis F) (hf : Bijective f) :
    ∃ s, o.Signed p f s := by
  obtain ⟨vs,h⟩ := o.exists_frame
  obtain ⟨us,k⟩ := p.exists_frame
  have hd := (LinearEquiv.ofBijective f hf).finrank_eq
  obtain ⟨d,hr⟩ := h.pull_ratio k f hd
  cases ((h.bijective_iff k hd hr).mp hf).lt_or_gt with
  | inl hneg =>
    exact ⟨-1,(h.signed_iff_ratio k hd hr (by simp)).mpr (by simpa)⟩
  | inr hpos =>
    exact ⟨1,(h.signed_iff_ratio k hd hr (by simp)).mpr (by simpa)⟩

theorem Signed.cases (hf : o.Signed p f s) : s = 1 ∨ s = -1 :=
  (abs_eq zero_le_one).mp hf.abs

theorem Signed.sq (hf : o.Signed p f s) : s * s = 1 := by
  rcases hf.cases with rfl | rfl <;> simp

theorem Signed.unique (hf : o.Signed p f s) (ht : o.Signed p f t) : s = t := by
  obtain ⟨vs,h⟩ := o.exists_frame
  obtain ⟨us,k⟩ := p.exists_frame
  obtain ⟨d,hr⟩ := h.pull_ratio k f hf.dim_eq
  have h₁ := (h.signed_iff_ratio k hf.dim_eq hr hf.abs).mp hf
  have h₂ := (h.signed_iff_ratio k hf.dim_eq hr ht.abs).mp ht
  rcases hf.cases with rfl | rfl <;> rcases ht.cases with rfl | rfl <;> linarith

variable {c : Blade F}

theorem Warm.signed_iff (hc : p.Warm c) (hd : finrank ℝ E = finrank ℝ F) (hs : |s| = 1) :
    o.Signed p f s ↔ o.Warm (s • Blade.pull f c) := by
  obtain ⟨vs,h⟩ := o.exists_frame
  obtain ⟨us,k⟩ := p.exists_frame
  obtain ⟨d,hr⟩ := h.pull_ratio k f hd
  rw [h.signed_iff_ratio k hd hr hs, h.warm_iff, LinearMap.map_smul_of_tower,
    hr, smul_smul, Complex.smul_re, smul_eq_mul, mul_pos_iff_of_pos_right (hc _ k)]

theorem Pos.signed_iff (hc : p.Pos c) (hd : finrank ℝ E = finrank ℝ F) (hs : |s| = 1) :
    o.Signed p f s ↔ o.Pos (s • Blade.pull f c) :=
  ⟨fun h => h.pos hc, fun ha => (hc.warm.signed_iff hd hs).mpr ha.warm⟩

theorem Pos.preserves_iff (hc : p.Pos c) (hd : finrank ℝ E = finrank ℝ F) :
    o.Preserves p f ↔ o.Pos (Blade.pull f c) := by
  rw [Preserves, hc.signed_iff hd (by simp), one_smul]

theorem Signed.warm (hf : o.Signed p f s) (hc : p.Warm c) :
    o.Warm (s • Blade.pull f c) :=
  (hc.signed_iff hf.dim_eq hf.abs).mp hf

theorem preserves_id (o : Axis E) : o.Preserves o LinearMap.id := by
  obtain ⟨a,ha⟩ := o.exists_pos
  rwa [ha.preserves_iff rfl, Blade.pull_id]

theorem Signed.trans (hf : o.Signed p f s) (hg : p.Signed q g t) :
    o.Signed q (g ∘ₗ f) (s*t) := by
  refine ⟨hg.bijective.comp hf.bijective, by rw [abs_mul,hf.abs,hg.abs,mul_one], ?_⟩
  intro c hc
  have h := hf.pos (hg.pos hc)
  rwa [AlgHom.map_smul_of_tower, Blade.pull_pull, smul_smul] at h

theorem Preserves.trans (hf : o.Preserves p f) (hg : p.Preserves q g) :
    o.Preserves q (g ∘ₗ f) := by
  simpa using Signed.trans hf hg

theorem Signed.pos_iff (hf : o.Signed p f s) : p.Pos c ↔ o.Pos (s • Blade.pull f c) := by
  obtain ⟨vs,h⟩ := o.exists_frame
  obtain ⟨us,k⟩ := p.exists_frame
  obtain ⟨d,hr⟩ := h.pull_ratio k f hf.dim_eq
  have hd := (h.signed_iff_ratio k hf.dim_eq hr hf.abs).mp hf
  rw [h.pos_iff, k.pos_iff, LinearMap.map_smul_of_tower, hr, smul_smul,
    smul_pos_iff_of_pos_left hd]

theorem Signed.nonneg_iff (hf : o.Signed p f s) : p.Nonneg c ↔ o.Nonneg (s • Blade.pull f c) := by
  obtain ⟨vs,h⟩ := o.exists_frame
  obtain ⟨us,k⟩ := p.exists_frame
  obtain ⟨d,hr⟩ := h.pull_ratio k f hf.dim_eq
  have hd := (h.signed_iff_ratio k hf.dim_eq hr hf.abs).mp hf
  rw [h.nonneg_iff, k.nonneg_iff, LinearMap.map_smul_of_tower, hr, smul_smul,
    le_iff_eq_or_lt, le_iff_eq_or_lt, smul_pos_iff_of_pos_left hd]
  simp only [eq_comm (a := (0:ℂ)), smul_eq_zero, hd.ne', false_or]

theorem Preserves.pos_iff (hf : o.Preserves p f) : p.Pos c ↔ o.Pos (Blade.pull f c) := by
  simpa using Signed.pos_iff (c := c) hf

theorem Preserves.pos (hf : o.Preserves p f) (hc : p.Pos c) : o.Pos (Blade.pull f c) :=
  hf.pos_iff.mp hc

theorem Preserves.nonneg_iff (hf : o.Preserves p f) : p.Nonneg c ↔ o.Nonneg (Blade.pull f c) := by
  simpa using Signed.nonneg_iff (c := c) hf

theorem Preserves.nonneg (hf : o.Preserves p f) (hc : p.Nonneg c) : o.Nonneg (Blade.pull f c) :=
  hf.nonneg_iff.mp hc

theorem Signed.symm (hf : o.Signed p f s) (hu : u ∘ₗ f = LinearMap.id) : p.Signed o u s := by
  obtain ⟨a,ha⟩ := o.exists_pos
  rwa [ha.signed_iff hf.dim_eq.symm hf.abs, hf.pos_iff, AlgHom.map_smul_of_tower,
    Blade.pull_pull, hu, Blade.pull_id, smul_smul, hf.sq, one_smul]

theorem Preserves.symm (hf : o.Preserves p f) (hu : u ∘ₗ f = LinearMap.id) :
    p.Preserves o u :=
  Signed.symm hf hu

theorem Frame.preserves_iff (h : o.Frame vs) : o.Preserves p f ↔ p.Frame (vs.map f) := by
  obtain ⟨c,hc⟩ := p.exists_pos
  by_cases hd : finrank ℝ E = finrank ℝ F
  · rw [hc.preserves_iff hd, h.pos_iff, Blade.eval_pull, hc.frame_iff (by
      rw [List.length_map,h.length,hd])]
  · exact iff_of_false (fun hf => hd hf.dim_eq) (fun k => hd (by simpa [h.length] using k.length))

theorem Preserves.frame (hf : o.Preserves p f) (h : o.Frame vs) : p.Frame (vs.map f) :=
  h.preserves_iff.mp hf

theorem Frame.preserves_equiv {e : Basis (Fin n) ℝ E} {e' : Basis (Fin n) ℝ F}
    (h : o.Frame (List.ofFn e)) (k : p.Frame (List.ofFn e')) :
    o.Preserves p (e.equiv e' (.refl _)).toLinearMap := by
  rw [h.preserves_iff]
  simpa [Function.comp_def] using k

theorem equiv (o : Axis E) (p : Axis F) (hd : finrank ℝ E = finrank ℝ F) :
    ∃ e : E ≃ₗ[ℝ] F, o.Preserves p e.toLinearMap := by
  have h := o.basis
  rw [hd] at h
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := p.basis
  exact ⟨_,h.preserves_equiv k⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem eval_basis_pull (e : Basis (Fin n) ℝ E) (e' : Basis (Fin n) ℝ F)
    (f : E →ₗ[ℝ] F) (c : Blade F) :
    Blade.eval (List.ofFn e) (Blade.pull f c) =
      e'.det (f ∘ e) • Blade.eval (List.ofFn e') c := by
  rw [Blade.eval_pull, List.map_ofFn, ← Blade.alt_apply, ← Blade.alt_apply]
  exact Blade.alt_basis_det ..

theorem Frame.signed_iff_det {e : Basis (Fin n) ℝ E} {e' : Basis (Fin n) ℝ F}
    (h : o.Frame (List.ofFn e)) (k : p.Frame (List.ofFn e')) (hs : |s| = 1) :
    o.Signed p f s ↔ 0 < s * e'.det (f ∘ e) :=
  h.signed_iff_ratio k (by rw [finrank_eq_card_basis e, finrank_eq_card_basis e'])
    (eval_basis_pull e e' f) hs

theorem Frame.preserves_iff_det {e : Basis (Fin n) ℝ E} {e' : Basis (Fin n) ℝ F}
    (h : o.Frame (List.ofFn e)) (k : p.Frame (List.ofFn e')) :
    o.Preserves p f ↔ 0 < e'.det (f ∘ e) := by
  rw [Preserves, h.signed_iff_det k (by simp), one_mul]

omit [FiniteDimensional ℝ E] in
theorem eval_basis_pull_end (e : Basis (Fin n) ℝ E) (f : E →ₗ[ℝ] E) (a : Blade E) :
    Blade.eval (List.ofFn e) (Blade.pull f a) = f.det • Blade.eval (List.ofFn e) a := by
  rw [eval_basis_pull e e, Basis.det_comp, Basis.det_self, mul_one]

theorem signed_end (o : Axis E) (f : E →ₗ[ℝ] E) (hs : |s| = 1) :
    o.Signed o f s ↔ 0 < s * f.det := by
  obtain ⟨e,h⟩ := o.basis
  exact h.signed_iff_ratio h rfl (eval_basis_pull_end e f) hs

theorem preserves_end (o : Axis E) (f : E →ₗ[ℝ] E) :
    o.Preserves o f ↔ 0 < f.det := by
  rw [Preserves, o.signed_end f (by simp), one_mul]

theorem Preserves.eq_target {p' : Axis F} (hf : o.Preserves p f) (h : o.Preserves p' f) :
    p = p' := by
  obtain ⟨vs,hv⟩ := o.exists_frame
  exact (hf.frame hv).unique (h.frame hv)

theorem Signed.eq_source (hf : o.Signed p f s) (h : o'.Signed p f s) : o = o' := by
  obtain ⟨c,hc⟩ := p.exists_pos
  exact (hf.pos hc).unique (h.pos hc)

theorem exists_map (o : Axis E) (e : E ≃ₗ[ℝ] F) :
    ∃ p, o.Preserves p e.toLinearMap := by
  obtain ⟨b,h⟩ := o.basis
  refine ⟨ofBasis (b.map e), h.preserves_iff.mpr ?_⟩
  simpa [Basis.coe_map] using frame_ofBasis (b.map e)

def map (o : Axis E) (e : E ≃ₗ[ℝ] F) : Axis F := (exists_map o e).choose

theorem preserves_map (o : Axis E) (e : E ≃ₗ[ℝ] F) :
    o.Preserves (o.map e) e.toLinearMap :=
  (exists_map o e).choose_spec

theorem preserves_map_symm (o : Axis E) (e : E ≃ₗ[ℝ] F) :
    (o.map e).Preserves o e.symm.toLinearMap :=
  (o.preserves_map e).symm (by ext; simp)

theorem map_eq (e : E ≃ₗ[ℝ] F) : o.map e = p ↔ o.Preserves p e.toLinearMap :=
  ⟨by rintro rfl; exact o.preserves_map _, (o.preserves_map _).eq_target⟩

end Axis

namespace Axis

variable {o o' : Axis E} {p : Axis F} {q : Axis G}
variable {a b : Blade E} {vs ws : List E}
variable {us : List F} {c : Blade F}

/-- Product basis indexed by `Fin (m+n)`. -/
def prodBasis (e : Basis (Fin m) ℝ E) (e' : Basis (Fin n) ℝ F) :
    Basis (Fin (m+n)) ℝ (E × F) :=
  (e.prod e').reindex finSumFinEquiv

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable (e : Basis (Fin m) ℝ E) (e' : Basis (Fin n) ℝ F)

theorem prodBasis_castAdd (i : Fin m) :
    prodBasis e e' (i.castAdd n) = (e i,0) := by
  simp [prodBasis, Basis.prod_apply]

theorem prodBasis_natAdd (i : Fin n) :
    prodBasis e e' (i.natAdd m) = (0,e' i) := by
  simp [prodBasis, Basis.prod_apply]

theorem ofFn_prodBasis :
    List.ofFn (prodBasis e e') = (List.ofFn e).map (·,0) ++ (List.ofFn e').map (0,·) := by
  rw [List.ofFn_add,List.map_ofFn,List.map_ofFn]
  exact congrArg₂ (· ++ ·)
    (congrArg List.ofFn (funext fun i => prodBasis_castAdd e e' i))
    (congrArg List.ofFn (funext fun i => prodBasis_natAdd e e' i))
end

theorem exists_prod (o : Axis E) (p : Axis F) :
    ∃ d : Axis (E × F), ∀ vs us, o.Frame vs → p.Frame us →
      d.Frame (vs.map (·,0) ++ us.map (0,·)) := by
  obtain ⟨e,h⟩ := o.basis
  obtain ⟨e',k⟩ := p.basis
  obtain ⟨a,ha⟩ := o.exists_pos
  obtain ⟨c,hc⟩ := p.exists_pos
  have hpos : (ofBasis (prodBasis e e')).Pos
      (Blade.pull (LinearMap.fst ℝ E F) a * Blade.pull (LinearMap.snd ℝ E F) c) := by
    rw [pos_ofBasis, ofFn_prodBasis, Blade.eval_prod]
    exact mul_pos (ha.eval h) (hc.eval k)
  refine ⟨_,fun vs us hv hu => (hpos.frame_iff ?_).mpr ?_⟩
  · simp [hv.length,hu.length,finrank_prod]
  · rw [Blade.eval_prod]
    exact mul_pos (ha.eval hv) (hc.eval hu)

/-- Product orientation in order. -/
def prod (o : Axis E) (p : Axis F) : Axis (E × F) := (exists_prod o p).choose

theorem Frame.prod (h : o.Frame vs) (k : p.Frame us) :
    (o.prod p).Frame (vs.map (·,0) ++ us.map (0,·)) :=
  (exists_prod o p).choose_spec _ _ h k

theorem prod_ofBasis (e : Basis (Fin m) ℝ E) (e' : Basis (Fin n) ℝ F) :
    (ofBasis e).prod (ofBasis e') = ofBasis (prodBasis e e') := by
  apply Frame.eq_ofBasis
  rw [ofFn_prodBasis]
  exact (frame_ofBasis _).prod (frame_ofBasis _)

theorem Pos.prod (ha : o.Pos a) (hc : p.Pos c) : (o.prod p).Pos
    (Blade.pull (LinearMap.fst ℝ E F) a * Blade.pull (LinearMap.snd ℝ E F) c) := by
  obtain ⟨_,h⟩ := o.exists_frame
  obtain ⟨_,k⟩ := p.exists_frame
  rw [(h.prod k).pos_iff, Blade.eval_prod]
  exact mul_pos (ha.eval h) (hc.eval k)

theorem Nonneg.prod (ha : o.Nonneg a) (hc : p.Nonneg c) : (o.prod p).Nonneg
    (Blade.pull (LinearMap.fst ℝ E F) a * Blade.pull (LinearMap.snd ℝ E F) c) := by
  obtain ⟨_,h⟩ := o.exists_frame
  obtain ⟨_,k⟩ := p.exists_frame
  rw [(h.prod k).nonneg_iff, Blade.eval_prod]
  exact mul_nonneg (ha.eval h) (hc.eval k)

variable {r : Axis K} {f : E →ₗ[ℝ] G} {g : F →ₗ[ℝ] K} {s t : ℝ}

theorem Signed.prod (hf : o.Signed q f s) (hg : p.Signed r g t) :
    (o.prod p).Signed (q.prod r) (f.prodMap g) (s*t) := by
  obtain ⟨_,ha⟩ := q.exists_pos
  obtain ⟨_,hc⟩ := r.exists_pos
  apply ((ha.prod hc).signed_iff (by rw [finrank_prod, finrank_prod,hf.dim_eq,hg.dim_eq])
    (by rw [abs_mul,hf.abs,hg.abs,mul_one])).mpr
  rw [map_mul, Blade.pull_pull, Blade.pull_pull]
  have h := (hf.pos ha).prod (hg.pos hc)
  rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, Blade.pull_pull, Blade.pull_pull,
    smul_mul_assoc,mul_smul_comm,smul_smul] at h
  exact h

theorem Preserves.prod (hf : o.Preserves q f) (hg : p.Preserves r g) :
    (o.prod p).Preserves (q.prod r) (f.prodMap g) := by
  simpa using Signed.prod hf hg

theorem Signed.square {f : E →ₗ[ℝ] E} (hf : o.Signed o f s) :
    o.Preserves o (f ∘ₗ f) := by
  simpa only [hf.sq] using hf.trans hf

theorem preserves_square (o : Axis E) (f : E ≃ₗ[ℝ] E) :
    o.Preserves o (f.toLinearMap ∘ₗ f.toLinearMap) := by
  obtain ⟨s,h⟩ := exists_signed o o (f := f.toLinearMap) f.bijective
  exact h.square

/-- Block lower-triangular map. -/
theorem Signed.lower (hf : o.Signed q f s) (hg : p.Signed r g t)
    (L : (E × F) →ₗ[ℝ] (G × K))
    (h₁ : ∀ x, (L (x,0)).1 = f x)
    (h₂ : ∀ y, L (0,y) = (0,g y)) :
    (o.prod p).Signed (q.prod r) L (s*t) := by
  let g' := LinearEquiv.ofBijective g hg.bijective
  let B := g'.symm.toLinearMap ∘ₗ (LinearMap.snd ℝ G K) ∘ₗ L ∘ₗ LinearMap.inl ℝ E F
  let e := LinearEquiv.skewProd (LinearEquiv.refl ℝ E) (LinearEquiv.refl ℝ F)
      ((2:ℝ)⁻¹ • B)
  have he : ∀ x y, e (e (x,y)) = (x,y + B x) := by
    intro x y
    simp [e, add_assoc, ← add_smul]
    norm_num
  have eL : f.prodMap g ∘ₗ (e.toLinearMap ∘ₗ e.toLinearMap) = L := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change (f.prodMap g) (e (e _)) = _
    rw [he]
    have h : L (x,y) = L (x,0) + L (0,y) := by simp [← map_add]
    have hB : g (B x) = (L (x,0)).2 := g'.apply_symm_apply _
    ext <;> simp [h, h₂, hB, h₁, add_comm]
  simpa only [eL, one_mul] using Signed.trans ((o.prod p).preserves_square e) (hf.prod hg)

theorem Preserves.lower (hf : o.Preserves q f) (hg : p.Preserves r g)
    (L : (E × F) →ₗ[ℝ] (G × K))
    (h₁ : ∀ x, (L (x,0)).1 = f x)
    (h₂ : ∀ y, L (0,y) = (0,g y)) :
    (o.prod p).Preserves (q.prod r) L := by
  simpa using Signed.lower hf hg L h₁ h₂

theorem exists_pos_top (o : Axis E) : ∃ a, o.Pos a ∧ Blade.Deg (finrank ℝ E) a := by
  obtain ⟨a,ha⟩ := o.exists_pos
  exact ⟨_,ha.congr (Blade.deg_part _ a).eq.symm,Blade.deg_part _ a⟩

theorem signed_swap (o : Axis E) (p : Axis F) :
    (o.prod p).Signed (p.prod o) (LinearEquiv.prodComm ℝ E F).toLinearMap
      ((-1) ^ (finrank ℝ E * finrank ℝ F)) := by
  obtain ⟨a,ha,da⟩ := o.exists_pos_top
  obtain ⟨c,hc,dc⟩ := p.exists_pos_top
  apply ((hc.prod ha).signed_iff (by rw [finrank_prod, finrank_prod,add_comm])
    (by simp [abs_pow])).mpr
  rw [map_mul, Blade.pull_pull, Blade.pull_pull]
  change (o.prod p).Pos (_ • (Blade.pull (LinearMap.snd ℝ E F) c *
    Blade.pull (LinearMap.fst ℝ E F) a))
  have h := ha.prod hc
  rw [Blade.mul_comm_of_deg (Blade.deg_pull _ da) (Blade.deg_pull _ dc),
    ← Int.natCast_mul, zpow_natCast] at h
  have e : ((-1 : ℂ) ^ (finrank ℝ E * finrank ℝ F)) =
      (((-1 : ℝ) ^ (finrank ℝ E * finrank ℝ F)) : ℝ) := by push_cast; rfl
  rw [e] at h
  exact h

theorem Signed.upper (hf : o.Signed q f s) (hg : p.Signed r g t)
    (L : (E × F) →ₗ[ℝ] (G × K))
    (h₁ : ∀ x, L (x,0) = (f x,0))
    (h₂ : ∀ y, (L (0,y)).2 = g y) :
    (o.prod p).Signed (q.prod r) L (s*t) := by
  have h := hg.lower hf ((LinearEquiv.prodComm ℝ G K).toLinearMap ∘ₗ
    L ∘ₗ (LinearEquiv.prodComm ℝ F E).toLinearMap)
    (fun y => h₂ y) (fun x => by simp [h₁])
  have hs := ((o.signed_swap p).trans h).trans (r.signed_swap q)
  rw [← hf.dim_eq, ← hg.dim_eq, mul_comm (finrank ℝ F),
    mul_right_comm, (o.signed_swap p).sq, one_mul, mul_comm t] at hs
  exact hs

theorem Preserves.upper (hf : o.Preserves q f) (hg : p.Preserves r g)
    (L : (E × F) →ₗ[ℝ] (G × K))
    (h₁ : ∀ x, L (x,0) = (f x,0))
    (h₂ : ∀ y, (L (0,y)).2 = g y) :
    (o.prod p).Preserves (q.prod r) L := by
  simpa using Signed.upper hf hg L h₁ h₂

theorem preserves_assoc (o : Axis E) (p : Axis F) (q : Axis G) :
    ((o.prod p).prod q).Preserves (o.prod (p.prod q))
      (LinearEquiv.prodAssoc ℝ E F G).toLinearMap := by
  obtain ⟨_,h⟩ := o.exists_frame
  obtain ⟨_,k⟩ := p.exists_frame
  obtain ⟨_,l⟩ := q.exists_frame
  rw [((h.prod k).prod l).preserves_iff]
  simpa [Function.comp_def] using! h.prod (k.prod l)

theorem preserves_fst (o : Axis E) (p : Axis F) (hd : finrank ℝ F = 0) :
    (o.prod p).Preserves o (LinearMap.fst ℝ E F) := by
  obtain ⟨_,h⟩ := o.exists_frame
  rw [(h.prod (p.frame_nil hd)).preserves_iff]
  simpa [Function.comp_def]

theorem preserves_snd (o : Axis E) (p : Axis F) (hd : finrank ℝ E = 0) :
    (o.prod p).Preserves p (LinearMap.snd ℝ E F) := by
  obtain ⟨_,h⟩ := p.exists_frame
  rw [((o.frame_nil hd).prod h).preserves_iff]
  simpa [Function.comp_def]

end Axis
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
