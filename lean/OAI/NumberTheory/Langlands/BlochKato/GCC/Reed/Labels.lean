module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Lines
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Band

/-! Labels on a character lattice and permutation-basis coordinates. -/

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

variable (S)

theorem has_sound (c : S.S →ₜ* Circle) :
    ∃ m : S.X, ∀ x, S.char m.val x = c x := by
  obtain ⟨m,e⟩ := S.bijective_char.surjective
    ⟨⟨⟨fun x => c x, by simp⟩, by simp⟩, continuous_subtype_val.comp c.continuous⟩
  exact ⟨m, fun x => DFunLike.congr_fun e x⟩

/-- Circle character gives a weight. -/
def sound (c : S.S →ₜ* Circle) := (has_sound S c).choose

theorem char_sound (c : S.S →ₜ* Circle) (x) : S.char (sound S c).val x = c x :=
  (has_sound S c).choose_spec _

/-- Restrict a line to S. -/
def low : Lines G →ₗ[ℤ] S.X := AddMonoidHom.toIntLinearMap <|
  AddMonoidHom.mk' (fun c => sound S (c.toMul.comp S.S.subtypeₜ)) fun c d => by
    apply S.bijective_char.injective
    ext x : 1
    beta_reduce
    rw [char_sound, Submodule.coe_add, S.char_add (sound _ _).prop (sound _ _).prop,
      char_sound, char_sound]
    rfl

theorem char_low (c : Lines G) (x) : S.char (low S c).val x = c.toMul x.val :=
  char_sound S _ x

omit [IsCompactLie G] [RootGeometry.{0}] in
theorem line_conj (c : Lines G) (g x : G) : c.toMul (g*x*g⁻¹) = c.toMul x := by
  rw [map_mul, map_inv, map_mul, mul_comm (c.toMul g), mul_inv_cancel_right]

variable {S}

theorem low_inj [ConnectedSpace G] (hS : S.IsMax) : Injective (low S) := by
  intro c d e
  apply Additive.toMul.injective
  ext x : 1
  obtain ⟨y,hy⟩ := hS.exists_isConj x
  obtain ⟨g,rfl⟩ := isConj_iff.mp hy.symm
  rw [line_conj, line_conj]
  apply Subtype.ext
  rw [← char_low S c y, ← char_low S d y, e]

theorem finite_lines [ConnectedSpace G] : Module.Finite ℤ (Lines G) := by
  obtain ⟨S,hS⟩ := SubTor.exists_isMax G
  exact Module.Finite.of_injective _ (low_inj hS)

theorem low_w (w : S.W) (c : Lines G) : w.val (low S c).val = (low S c).val := by
  apply S.char_inj (S.w_mem_X w (low S c).prop) (low S c).prop
  obtain ⟨g,hg⟩ := S.exists_represents w
  ext t : 1
  obtain ⟨u,rfl⟩ : ∃ u, S.onS w u = t :=
    ⟨S.onS w⁻¹ t, by rw [← S.onS_mul, mul_inv_cancel, S.onS_one]⟩
  rw [S.char_onS _ (low S c).prop, char_low, char_low, S.coe_onS _ hg, line_conj]

section
variable (hS : S.IsMax) (P : S.Chamber)

omit [RootGeometry.{0}] [IsCompactLie G] in
lemma root_of_simple (a : P.simple) : a.val ∈ S.roots :=
  P.pos_subset (P.simple_subset a.prop)

def simpleRoot (a : P.simple) : S.X := ⟨a.val, S.root_mem_X (root_of_simple P a)⟩

include hS in
theorem exists_label (m : S.X) :
    ∃ n : P.simple → ℤ, ∀ a, ⟪S.coroot a.val, m.val⟫ = n a :=
  Classical.skolem.mp (fun a => hS.integral_pairing m.prop (root_of_simple P a))

def label : S.X →ₗ[ℤ] (P.simple → ℤ) := AddMonoidHom.toIntLinearMap <|
  AddMonoidHom.mk' (fun m => (exists_label hS P m).choose) fun m n => by
    ext a
    rw [Pi.add_apply]
    apply_fun ((↑) : ℤ → ℝ)
    · rw [Int.cast_add, ← (exists_label hS P (m+n)).choose_spec,
        ← (exists_label hS P m).choose_spec, ← (exists_label hS P n).choose_spec]
      exact inner_add_right _ _ _
    · exact Int.cast_injective

theorem cast_label (m) (a) :
    (label hS P m a : ℝ) = ⟪S.coroot a.val, m.val⟫ :=
  ((exists_label hS P m).choose_spec a).symm

theorem dominant_label (m : S.X) :
    P.Dominant m.val ↔ ∀ a, 0 ≤ label hS P m a := by
  simp_rw [P.dominant_iff hS, ← Int.cast_nonneg_iff (R := ℝ), cast_label]
  exact ⟨fun h a => h a.val a.prop, fun h a ha => h ⟨a,ha⟩⟩

theorem label_of_fixed (m : S.X) (hm : ∀ w : S.W, w.val m.val = m.val) :
    label hS P m = 0 := by
  ext a
  have ha := root_of_simple P a
  have e : S.refl a.val m.val = m.val := hm ⟨_, hS.refl_mem_W ha⟩
  rw [S.refl_apply, sub_eq_self, ← cast_label hS P m a] at e
  exact Int.cast_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (S.mem_roots.mp ha).1)

theorem label_low (c) : label hS P (low S c) = 0 :=
  label_of_fixed hS P _ (fun w => low_w w c)

/-- Every zero-label weight comes from a line. (Proved via HW.) -/
def ExactLines : Prop := ∀ m : S.X, label hS P m = 0 → m ∈ (low S).range

/-- Every simple-label unit vector is attained. (Goal of target enlargement.) -/
def Clear : Prop := ∀ a : P.simple, ∃ m : S.X, ∀ b, label hS P m b = if b = a then 1 else 0

end

variable (S)

local instance : Fintype S.W := Fintype.ofFinite _

def orbit : S.X →ₗ[ℤ] S.X := AddMonoidHom.toIntLinearMap <|
  AddMonoidHom.mk' (fun m =>
    ⟨∑ w : S.W, w.val m.val, S.X.sum_mem fun w _ => S.w_mem_X w m.prop⟩) (by
      intros
      apply Subtype.ext
      simp [Finset.sum_add_distrib])

lemma orbit_val (m : S.X) : (orbit S m).val = ∑ w : S.W, w.val m.val := rfl

lemma orbit_low (c) : orbit S (low S c) = Nat.card S.W • low S c := by
  apply Subtype.ext
  rw [orbit_val, Nat.card_eq_fintype_card]
  simp_rw [low_w]
  simp

variable {S}

lemma orbit_label (hS : S.IsMax) (P : S.Chamber) (m) :
    label hS P (orbit S m) = 0 := by
  apply label_of_fixed
  intro w
  rw [orbit_val, map_sum]
  exact Equiv.sum_comp (Equiv.mulLeft w) (fun v : S.W => v.val m.val)

section

variable [ConnectedSpace G] {hS : S.IsMax} {P : S.Chamber}

lemma ExactLines.has_hum (E : ExactLines hS P) :
    ∃ f : S.X →ₗ[ℤ] Lines G, ∀ m, low S (f m) = orbit S m :=
  ⟨(LinearEquiv.ofInjective _ (low_inj hS)).symm.toLinearMap.comp
    ((orbit S).codRestrict _ fun m => E _ (orbit_label hS P m)),
    fun _ => LinearEquiv.ofInjective_symm_apply _ (h := low_inj hS) _⟩

def ExactLines.hum (E : ExactLines hS P) : S.X →ₗ[ℤ] Lines G := E.has_hum.choose

lemma ExactLines.low_hum (E : ExactLines hS P) (m) :
    low S (E.hum m) = orbit S m := E.has_hum.choose_spec _

lemma ExactLines.hum_low (E : ExactLines hS P) (c) :
    E.hum (low S c) = Nat.card S.W • c := low_inj hS (by
  rw [E.low_hum, orbit_low, map_nsmul])

end

namespace Bridge
variable (B : Bridge S T)

def pullX (m : T.X) : S.X := ⟨_, B.mem_X m.prop⟩

lemma pullX_low (c) : B.pullX (low T c) = low S (linePull B.f c) := by
  apply S.bijective_char.injective
  ext t : 1
  change S.char (B.pull _) _ = _
  beta_reduce
  rw [B.char_pull (low T c).prop, char_low, char_low]; rfl

lemma pullX_orbit (B : Bridge S S) (m) : B.pullX (orbit S m) = orbit S (B.pullX m) := by
  obtain ⟨e,he⟩ := B.weyl_self
  apply Subtype.ext
  change B.pull (orbit S m).val = _
  rw [orbit_val, orbit_val, ← Equiv.sum_comp e (fun w => w.val m.val), map_sum]
  simp_rw [he]
  rfl

lemma pullX_hum [ConnectedSpace G] (B : Bridge S S) {hS P}
    (E : ExactLines hS P) (m) :
    E.hum (B.pullX m) = linePull B.f (E.hum m) :=
  low_inj hS (by rw [E.low_hum, ← B.pullX_low, E.low_hum, B.pullX_orbit])

end Bridge

variable [ConnectedSpace G]

structure Score (hS : S.IsMax) (P : S.Chamber) (D : Type) where
  exactLines : ExactLines hS P
  clear : Clear hS P
  key : Lines G ≃ₗ[ℤ] (D → ℤ)

namespace Score
variable {hS : S.IsMax} {P : S.Chamber} {D : Type} (X : Score hS P D)

def band : Band (↥S.X) P.simple D where
  label := label hS P
  tone := X.key.toLinearMap.comp X.exactLines.hum
  line := (low S).comp X.key.symm.toLinearMap
  n := Nat.card S.W
  nz := Int.natCast_ne_zero.mpr Nat.card_pos.ne'
  lift a := by
    obtain ⟨m,hm⟩ := X.clear a
    refine ⟨m,fun b => ?_⟩
    rw [hm]
    split <;> simp [*]
  label_zero m := by
    constructor
    · intro h
      obtain ⟨c,rfl⟩ := X.exactLines _ h
      refine ⟨X.key c, ?_⟩
      exact congrArg (low S) (X.key.symm_apply_apply _)
    · rintro ⟨v,rfl⟩
      exact label_low hS P _
  tone_line v d := by
    change X.key (X.exactLines.hum (low S (X.key.symm v))) d = _
    rw [X.exactLines.hum_low, map_nsmul, X.key.apply_symm_apply, Pi.smul_apply, nsmul_eq_mul]

def coords : S.X ≃ₗ[ℤ] (P.simple ⊕ D → ℤ) := X.band.coords

lemma coords_label (m : S.X) (a) : X.coords m (.inl a) = label hS P m a :=
  X.band.coords_inl m a

lemma equivariant (B : Bridge S S) (h : B.Based P P)
    (τ : Equiv.Perm D) (ht : ∀ c d, X.key (linePull B.f c) (τ d) = X.key c d) :
    ∃ σ : Equiv.Perm P.simple,
      (∀ a, B.pullX (simpleRoot P a) = simpleRoot P (σ a)) ∧
      ∀ m i, X.coords (B.pullX m) (Equiv.sumCongr σ τ i) = X.coords m i := by
  let σ : Equiv.Perm P.simple := Equiv.ofBijective
    (fun a => ⟨_, h.pull_simple a.prop⟩)
    (Finite.injective_iff_bijective.mp (fun a b e =>
      Subtype.ext (B.pull_inj (congrArg Subtype.val e))))
  refine ⟨σ, fun a => rfl, X.band.equivariant σ τ B.pullX ?_ ?_⟩
  · intro m a
    change label hS P _ _ = label hS P _ _
    apply_fun ((↑) : ℤ → ℝ)
    · rw [cast_label, cast_label]
      exact (B.reflection (root_of_simple P a)).1 _
    · exact Int.cast_injective
  · intro m d
    change X.key (X.exactLines.hum _) _ = _
    rw [B.pullX_hum, ht]
    rfl

end Score
end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
