module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Lines
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Basic

/-! Refine a cut stably, so the full line lattice on the new
quotient admits a permutation basis. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

variable {G H K : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]

variable {L : Subgroup G} [L.Normal]

/-- Conditions on a batch of cutters: finite, individually invariant
under internal conjugation, and their simultaneous kernel stable under
ambient conjugation. -/
structure Dry (f : L →ₜ* H) (s : Set (f.ker →ₜ* Circle)) : Prop where
  fin : s.Finite
  inv : ∀ c ∈ s, ∀ (g : L) (x y : f.ker), y.val = g * x.val * g⁻¹ → c y = c x
  stable : ∀ (g : G) (x : L), x ∈ cut f s → MulAut.conjNormal g x ∈ cut f s

theorem dry_extend [IsTopologicalGroup G] [CompactSpace G] [CompactSpace L] [T2Space H]
    (f : L →ₜ* H)
    (stable : ∀ (g : G) (x : L), x ∈ f.ker → MulAut.conjNormal g x ∈ f.ker)
    (s : Set (f.ker →ₜ* Circle)) (fs : s.Finite)
    (inv : ∀ c ∈ s, ∀ (g : L) (x y : f.ker), y.val = g * x.val * g⁻¹ → c y = c x) :
    ∃ t, s ⊆ t ∧ Dry f t := by
  let act (g : G) : f.ker →ₜ* f.ker := {
    toFun x := ⟨MulAut.conjNormal g x.val, stable _ _ x.property⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' x y := Subtype.ext (map_mul _ _ _)
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_induced_rng.mpr
      change Continuous (fun x : f.ker => g * (x.val : G) * g⁻¹)
      fun_prop }
  let t := ⋃ c ∈ s, Set.range (fun g => c.comp (act g))
  have : CompactSpace f.ker := isCompact_iff_compactSpace.mp
    ((isClosed_eq f.continuous continuous_const).isCompact)
  have mem (c) (hc : c ∈ s) (g) : c.comp (act g) ∈ t := Set.mem_iUnion₂.mpr ⟨c,hc,g,rfl⟩
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro c hc
    convert mem c hc 1 using 1
    ext x : 1
    change c x = c (act 1 x)
    exact congrArg c (Subtype.ext (by simp [act]; rfl))
  · refine fs.biUnion fun c hc => finite_range_lines _ ?_
    apply c.continuous.comp
    apply Continuous.subtype_mk
    apply continuous_induced_rng.mpr
    change Continuous (fun p : G × f.ker => p.1 * (p.2.val : G) * p.1⁻¹)
    fun_prop
  · intro c hc g x y e
    obtain ⟨d,hd,k,rfl⟩ := Set.mem_iUnion₂.mp hc
    refine inv d hd (MulAut.conjNormal k g) (act k x) (act k y) ?_
    change MulAut.conjNormal k y.val = _
    rw [e, map_mul, map_mul, map_inv]
    rfl
  · intro g x hx
    let y : f.ker := ⟨x, cut_le f t hx⟩
    apply (mem_cut f t (act g y)).mpr
    intro c hc
    obtain ⟨d,hd,k,rfl⟩ := Set.mem_iUnion₂.mp hc
    have z := (mem_cut f t y).mp hx _ (mem d hd (k*g))
    have e : act k (act g y) = act (k*g) y := Subtype.ext (by simp [act]; rfl)
    change d (act k (act g y)) = _
    rw [e]; exact z

variable {D : Type} [Fintype D]

def notes (b : D → K →ₜ* Circle) : (D → ℤ) →ₗ[ℤ] Lines K := AddMonoidHom.toIntLinearMap <|
  AddMonoidHom.mk' (fun v => Additive.ofMul (∏ d, b d ^ v d)) fun v w => by
    simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; rfl

lemma notes_eval (b : D → K →ₜ* Circle) (v) (x) :
    (notes b v).toMul x = ∏ d, b d x ^ v d := by
  let e : (K →ₜ* Circle) →* Circle := ⟨⟨fun c => c x,rfl⟩, fun _ _ => rfl⟩
  change e (∏ d, b d ^ v d) = _
  rw [map_prod]
  simp_rw [map_zpow]
  rfl

lemma notes_mem (b : D → K →ₜ* Circle) (d : D) : Additive.ofMul (b d) ∈ (notes b).range := by
  classical
  refine ⟨fun i => if i = d then 1 else 0, ?_⟩
  apply Additive.toMul.injective
  change (∏ i, b i ^ (if i = d then 1 else 0 : ℤ)) = _
  simp

structure Scale (q : L →ₜ* K) (b : D → L →ₜ* Circle) : Prop where
  injective : Function.Injective (notes b)
  old : (linePull q).range ≤ (notes b).range
  perm : ∀ g : G, ∃ σ : D ≃ D, ∀ i x, b (σ i) (MulAut.conjNormal g x) = b i x

variable (f : L →ₜ* H) (s : Set (f.ker →ₜ* Circle)) (b : D → L →ₜ* Circle)

/-- Add restrictions of the newly chosen scale. -/
def more : Set (f.ker →ₜ* Circle) :=
  s ∪ Set.range (fun i => (b i).comp ⟨f.ker.subtype, continuous_subtype_val⟩)

omit [L.Normal] [Fintype D] in
lemma cut_more (x : L) :
    x ∈ cut f (more f s b) ↔ x ∈ cut f s ∧ ∀ i, b i x = 1 := by
  constructor
  · intro hx
    let y : f.ker := ⟨x, cut_le _ _ hx⟩
    rw [show x = y.val from rfl, mem_cut] at hx
    exact ⟨(mem_cut _ _ y).mpr (fun c hc => hx c (Or.inl hc)), fun i =>
      hx ((b i).comp ⟨f.ker.subtype, continuous_subtype_val⟩) (Or.inr ⟨i,rfl⟩)⟩
  · rintro ⟨hx,t⟩
    let y : f.ker := ⟨x, cut_le _ _ hx⟩
    apply (mem_cut _ _ y).mpr
    rintro c (hc|⟨i,rfl⟩)
    · exact (mem_cut _ _ y).mp hx _ hc
    · exact t i

variable {f s b} {q : L →ₜ* K}

lemma Dry.more_dry (hs : Dry f s) (hb : Scale q b) : Dry f (more f s b) where
  fin := hs.fin.union (Set.finite_range _)
  inv := by
    rintro c (hc|⟨i,rfl⟩) g x y e
    · exact hs.inv c hc g x y e
    · change b i y.val = b i x.val
      rw [e, map_mul, map_mul, map_inv, mul_comm (b i g), mul_inv_cancel_right]
  stable g x hx := by
    rw [cut_more] at hx ⊢
    obtain ⟨σ,e⟩ := hb.perm g
    refine ⟨hs.stable g x hx.1, fun i => ?_⟩
    obtain ⟨i,rfl⟩ := σ.surjective i
    rw [e, hx.2]

variable {J : Type} [Group J] [TopologicalSpace J]

lemma Scale.more_eq [CompactSpace L] [T2Space K] [T2Space J] [IsTopologicalGroup J]
    (hb : Scale q b) (hq : Function.Surjective q) (eq : q.ker = cut f s)
    (r : L →ₜ* J) (hr : Function.Surjective r) (er : r.ker = cut f (more f s b)) :
    (notes b).range = (linePull r).range := by
  have le : (notes b).range ≤ (linePull r).range := by
    rintro _ ⟨v,rfl⟩
    rw [range_linePull r hr]
    rw [er]
    intro x hx
    change (notes b v).toMul x = 1
    rw [notes_eval]
    rw [cut_more] at hx
    simp [hx.2]
  obtain ⟨p,pe⟩ := descend r hr q (by
    rw [eq,er]
    exact fun x hx => ((cut_more _ _ _ x).mp hx).1)
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨_,pe x⟩
  have : CompactSpace J := hr.compactSpace r.continuous
  apply le.antisymm
  rintro _ ⟨c,rfl⟩
  apply full_lines p hp ((notes b).range.comap (linePull r)) _ _ c
  · rintro _ ⟨d,rfl⟩
    apply hb.old
    refine ⟨d, Additive.toMul.injective (ContinuousMonoidHom.ext fun x => ?_)⟩
    exact congrArg d.toMul (pe x).symm
  · intro y h t
    obtain ⟨x,rfl⟩ := hr y
    change x ∈ r.ker
    rw [er, cut_more, ← eq]
    refine ⟨(pe x).symm.trans h, fun i => ?_⟩
    obtain ⟨c,e⟩ := le (notes_mem b i)
    have hc : linePull r c ∈ (notes b).range := e ▸ notes_mem b i
    change (Additive.ofMul (b i)).toMul x = 1
    rw [← e]; exact t c hc

def Plays (r : L →ₜ* J) : Prop :=
  ∃ D : Type, ∃ _ : Fintype D, ∃ e : Lines J ≃ₗ[ℤ] (D → ℤ),
    ∀ g : G, ∃ σ : D ≃ D, ∀ c d : Lines J,
      (∀ x, d.toMul (r (MulAut.conjNormal g x)) = c.toMul (r x)) →
      ∀ i, e d (σ i) = e c i

lemma Scale.plays (hb : Scale q b)
    (r : L →ₜ* J) (hr : Function.Surjective r)
    (eq : (notes b).range = (linePull r).range) : Plays r := by
  let u := LinearEquiv.ofInjective _ hb.injective
  let v := (LinearEquiv.ofInjective _ (injective_linePull r hr)).trans
    (LinearEquiv.ofEq _ _ eq.symm)
  let e := v.trans u.symm
  have fac (c) : notes b (e c) = linePull r c :=
    congrArg Subtype.val (u.apply_symm_apply (v c))
  refine ⟨D, inferInstance, e, fun g => ?_⟩
  obtain ⟨σ,hσ⟩ := hb.perm g
  refine ⟨σ, fun c d h => ?_⟩
  apply congrFun
  apply hb.injective
  rw [fac]
  apply Additive.toMul.injective
  ext x : 1
  rw [notes_eval]
  change _ = c.toMul (r x)
  rw [← h]
  change _ = (linePull r d).toMul (MulAut.conjNormal g x)
  rw [← fac, notes_eval, ← Equiv.prod_comp σ (fun i => b i (MulAut.conjNormal g x) ^ e d i)]
  simp_rw [hσ]

lemma exists_scale (q : L →ₜ* K) [Module.Finite ℤ (Lines K)] (h : FilteredLine L) :
    ∃ D : Type, ∃ _ : Fintype D, ∃ b : D → L →ₜ* Circle, Scale q b := by
  obtain ⟨s,e⟩ := Submodule.fg_range (linePull q)
  obtain ⟨D,fd,b,span,ind,perm⟩ := h _ (s.finite_toSet.image Additive.toMul)
  refine ⟨D,fd,b, ?_, ?_, fun g => ?_⟩
  · rw [injective_iff_map_eq_zero]
    exact fun v eq => ind _ (congrArg Additive.toMul eq)
  · rw [← e, Submodule.span_le]
    intro c hc
    obtain ⟨v,eq⟩ := span _ ⟨c,hc,rfl⟩
    exact ⟨v,Additive.toMul.injective eq.symm⟩
  · obtain ⟨σ,hσ⟩ := perm g
    exact ⟨σ,fun i x => hσ i x _ rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
