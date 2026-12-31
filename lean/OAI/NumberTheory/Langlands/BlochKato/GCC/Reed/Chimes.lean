module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Labels

/-! Read fundamental labels from reflection characters. -/

open scoped RealInnerProductSpace
open Function

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

open LieTheory.Langlands Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {S : SubTor G} {T : SubTor H}
  [IsCompactLie G] [IsCompactLie H] [RootGeometry.{0}]

open scoped Classical

private theorem readLabel (hS : S.IsMax) (P : S.Chamber) (m : S.X) (a b : P.simple)
    (law : ∀ g (t u : S.S), u.val = g * t.val * g⁻¹ → S.Represents g (S.refl b.val) →
      S.char m.val u = S.char m.val t * (if b = a then (S.char b.val t)⁻¹ else 1)) :
    label hS P m b = if b = a then 1 else 0 := by
  have hb := root_of_simple P b
  have hx := S.root_mem_X hb
  let w : S.W := ⟨_, hS.refl_mem_W hb⟩
  obtain ⟨g,hg⟩ := S.exists_represents w
  have hw := S.w_mem_X w m.prop
  have e (t) : S.char (w.val m.val) t = S.char m.val t *
      (if b = a then (S.char b.val t)⁻¹ else 1) := by
    rw [← law g t _ (S.coe_onS _ hg t) hg,
      ← S.char_onS w hw]
    rw [show w.val (w.val m.val) = m.val from Submodule.reflection_reflection _ _]
  apply_fun ((↑) : ℤ → ℝ)
  case inj => exact Int.cast_injective
  rw [cast_label]
  apply smul_left_injective ℝ ((S.mem_roots.mp hb).1)
  beta_reduce
  split
  next eq =>
    have z : S.refl b.val m.val = m.val - b.val := by
      refine S.char_inj hw (S.X.sub_mem m.prop hx) (ContinuousMonoidHom.ext fun t => ?_)
      rw [e, ite_eq_left eq, sub_eq_add_neg, S.char_add m.prop (S.X.neg_mem hx), S.char_neg hx]
    rw [S.refl_apply] at z
    rw [Int.cast_one, one_smul]
    exact sub_right_injective z
  next ne =>
    have z : S.refl b.val m.val = m.val :=
      S.char_inj hw m.prop (ContinuousMonoidHom.ext fun t => by rw [e, ite_eq_right ne, mul_one])
    rw [S.refl_apply, sub_eq_self] at z
    rw [z, Int.cast_zero, zero_smul]

variable {L : Type} [Group L] [TopologicalSpace L]

section
variable (φ : L →ₜ* H) (T)

def kernelToPre : φ.ker →ₜ* T.S.comap φ.toMonoidHom :=
  φ.ker.subtypeₜ.codRestrict _ fun x => by
    change φ x.val ∈ T.S
    rw [show φ x.val = 1 from x.property]
    exact T.S.one_mem

end

/-- Reflection characters on the pullback to L. -/
structure Chimes (φ : L →ₜ* H) (Q : T.Chamber) where
  tune : Q.simple → ((T.S.comap φ.toMonoidHom) →ₜ* Circle)
  inv (a) (g : L) (x y : T.S.comap φ.toMonoidHom) :
    y.val = g * x.val * g⁻¹ → φ x.val = 1 → tune a y = tune a x
  refl (a b : Q.simple) (g : L) (x y : T.S.comap φ.toMonoidHom) :
    y.val = g * x.val * g⁻¹ → T.Represents (φ g) (T.refl b.val) →
    (tune a y : ℂ) = tune a x *
      (if b = a then (T.char b.val ⟨φ x.val, x.property⟩)⁻¹ else 1)

namespace Chimes
variable {φ : L →ₜ* H} {Q : T.Chamber} (C : Chimes φ Q)

/-- Finite invariant cutter seed. -/
def seed : Set (φ.ker →ₜ* Circle) := Set.range fun a => (C.tune a).comp (kernelToPre T φ)

omit [IsCompactLie H] [RootGeometry.{0}] in
theorem fin : C.seed.Finite := Set.finite_range _

omit [IsCompactLie H] [RootGeometry.{0}] in
theorem invariant :
    ∀ c ∈ C.seed, ∀ (g : L) (x y : φ.ker), y.val = g * x.val * g⁻¹ → c y = c x := by
  rintro _ ⟨a,rfl⟩ g x y e
  exact C.inv a g _ _ e x.property

private theorem clear_of [CompactSpace L] (B : Bridge S T) (P : S.Chamber) (h : B.Based P Q)
    (r : L →ₜ* G) (hr : Surjective r) (e : ∀ z, B.f (r z) = φ z)
    (ker : r.ker ≤ cut φ C.seed) : Clear B.hS P := by
  let V := T.S.comap φ.toMonoidHom
  have : CompactSpace V := isCompact_iff_compactSpace.mp
    ((T.isClosed.preimage φ.continuous).isCompact)
  have mem (z) : r z ∈ S.S ↔ z ∈ V := by rw [← B.mem, e]; rfl
  let j : V →ₜ* S.S := (r.comp V.subtypeₜ).codRestrict _ fun x => (mem _).mpr x.prop
  have hj : Surjective j := by
    rintro ⟨t,ht⟩
    obtain ⟨z,rfl⟩ := hr t
    exact ⟨⟨z,(mem _).mp ht⟩,rfl⟩
  intro a
  obtain ⟨a₀,ha₀,ea⟩ := h.simple_surj a.prop
  let A : Q.simple := ⟨a₀,ha₀⟩
  have kill : j.ker ≤ (C.tune A).ker := by
    intro x hx
    have z := ker (congrArg Subtype.val (show j x = 1 from hx) : r x.val = 1)
    exact (mem_cut _ _ ⟨x.val,cut_le _ _ z⟩).mp z _ ⟨A,rfl⟩
  obtain ⟨d,ed⟩ := descend j hj _ kill
  refine ⟨sound S d, fun b => readLabel _ _ _ _ _ ?_⟩
  obtain ⟨b₀,hb₀,eb⟩ := h.simple_surj b.prop
  have rb := root_of_simple Q ⟨b₀,hb₀⟩
  intro g t u eu hg
  obtain ⟨z,rfl⟩ := hr g
  obtain ⟨x,rfl⟩ := hj t
  have ey : r (z*x.val*z⁻¹) = u.val := by rw [map_mul, map_mul, map_inv, eu]; rfl
  let y : V := ⟨_,(mem _).mp (ey.symm ▸ u.property)⟩
  have ez : T.Represents (φ z) (T.refl b₀) := by
    rw [← e]
    apply (B.reflection rb).2
    change S.Represents _ (S.refl (B.pull b₀))
    rw [eb]; exact hg
  have iff : (⟨b₀,hb₀⟩ : Q.simple) = A ↔ b = a := by
    symm; rw [Subtype.ext_iff, ← ea, ← eb, B.pull_inj.eq_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [char_sound, char_sound, ← (Subtype.ext ey : j y = u), ed, ed,
    C.refl A ⟨b₀,hb₀⟩ z x y rfl ez]
  have char : S.char b.val (j x) = T.char b₀ ⟨φ x.val,x.prop⟩ := by
    have hx : b₀ ∈ T.X := T.root_mem_X rb
    rw [← eb, B.char_pull hx,
      show B.tor (j x) = ⟨φ x.val,x.prop⟩ from Subtype.ext (e _)]
  simp only [iff,char]

/-- Any stable further line cut containing the chime seed has all labels. -/
theorem clear_cut [CompactSpace L] [ConnectedSpace G] [ConnectedSpace H]
    (hT : T.IsMax) (hS : S.IsMax) (P : S.Chamber) (hp : Surjective φ)
    {s : Set (φ.ker →ₜ* Circle)} (sub : C.seed ⊆ s)
    (inv : ∀ c ∈ s, ∀ (g : L) (x y : φ.ker), y.val = g * x.val * g⁻¹ → c y = c x)
    (r : L →ₜ* G) (hr : Surjective r) (eq : r.ker = cut φ s) :
    Clear hS P := by
  obtain ⟨p,e⟩ := descend r hr φ (eq ▸ cut_le _ _)
  have surj : Surjective p := by
    intro y; obtain ⟨x,rfl⟩ := hp y; exact ⟨_,e x⟩
  have cen : p.ker ≤ Subgroup.center G := by
    intro y hy
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨x,rfl⟩ := hr y
    obtain ⟨g,rfl⟩ := hr g
    exact cut_central φ s inv r eq.ge x ((e _).symm.trans hy) g
  obtain ⟨B,g,h,eb⟩ := Bridge.exists_based hS hT P Q p surj cen
  apply C.clear_of B P h ((spin g⁻¹).comp r) ((spin_surj _).comp hr)
  · intro x
    rw [eb]
    change p (spin g (spin g⁻¹ (r x))) = _
    simp [spin_val, ← mul_assoc, e]
  · intro x hx
    have z : x ∈ r.ker := (MulAut.conj g⁻¹).injective
      ((show MulAut.conj g⁻¹ (r x) = 1 from hx).trans (map_one _).symm)
    rw [eq] at z
    let y : φ.ker := ⟨x,cut_le _ _ z⟩
    exact (mem_cut _ _ y).mpr fun c hc => (mem_cut _ _ y).mp z c (sub hc)

end Chimes
end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
