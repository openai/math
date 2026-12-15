module

public import OAI.NumberTheory.Beal.Asymptotic

public section
noncomputable section

set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Beal

variable {ι κ : Type*} (u : Ultrafilter ι) (v : Ultrafilter κ)

/-- Tensor product ultrafilter (first is outer, second inner). -/
@[expose]
def tensor : Ultrafilter (ι × κ) :=
  u.bind fun i => v.map (Prod.mk i)

theorem eventually_tensor {p : ι × κ → Prop} :
    (∀ᶠ ik in tensor u v, p ik) ↔ ∀ᶠ i in u, ∀ᶠ k in v, p (i,k) := Iff.rfl

namespace Asymptotic

private theorem iterMono {f g : ι × κ → ℝ}
    (h : ∀ᶠ i in u, mk v (fun k => f (i,k)) ≤ mk v (fun k => g (i,k))) :
    mk (tensor u v) f ≤ mk (tensor u v) g :=
  mk_le.mpr fun ε hε => (eventually_tensor ..).mpr (h.mono fun _ hi => mk_le.mp hi ε hε)

private theorem iterEq {f g : ι × κ → ℝ}
    (h : ∀ i, mk v (fun k => f (i,k)) = mk v (fun k => g (i,k))) :
    mk (tensor u v) f = mk (tensor u v) g :=
  le_antisymm (iterMono _ _ (.of_forall fun i => (h i).le))
    (iterMono _ _ (.of_forall fun i => (h i).ge))

/-- Flatten an iteration of asymptotic prices. -/
def pack : (ι → Asymptotic v) →ₗ[ℝ] Asymptotic (tensor u v) where
  toFun x := mk (tensor u v) fun ik => (x ik.1).rep ik.2
  map_add' x y := by
    rw [← map_add]
    apply iterEq
    intro i
    simp [mk_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    apply iterEq
    intro i
    simp [mk_const_mul]

theorem pack_mk (f : ι → κ → ℝ) :
    pack u v (fun i => mk v (f i)) = mk (tensor u v) (fun ik => f ik.1 ik.2) :=
  iterEq _ _ (fun i => mk_rep (mk v (f i)))

theorem pack_surjective : Function.Surjective (pack u v) := by
  rintro z
  obtain ⟨f, rfl⟩ := mk_surjective _ z
  exact ⟨_, pack_mk u v (fun i k => f (i,k))⟩

@[simp]
theorem pack_const_const (a : ℝ) :
    pack u v (fun _ => const v a) = const _ a := by
  simp_rw [← mk_const, pack_mk]

variable {u v} {x y : ι → Asymptotic v}

theorem pack_mono (h : x ≤ᶠ[u] y) : pack u v x ≤ pack u v y :=
  iterMono _ _ (by simp; exact h)

theorem pack_congr (h : x =ᶠ[u] y) : pack u v x = pack u v y :=
  le_antisymm (pack_mono h.le) (pack_mono h.ge)

theorem monotone_pack : Monotone (pack u v) := fun _ _ h => pack_mono (.of_forall h)

theorem pack_add (x y : ι → Asymptotic v) :
    pack u v (fun i => x i + y i) = pack u v x + pack u v y := map_add (pack u v) x y

theorem pack_sub (x y : ι → Asymptotic v) :
    pack u v (fun i => x i - y i) = pack u v x - pack u v y := map_sub (pack u v) x y

theorem pack_sum {J : Type*} (s : Finset J) (f : J → ι → Asymptotic v) :
    pack u v (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, pack u v (f j) := by
  rw [← map_sum]; simp [← Finset.sum_apply]

theorem pack_lt_eventually (h : pack u v x < pack u v y) : ∀ᶠ i in u, x i < y i :=
  (Ultrafilter.eventually_or.mp (.of_forall fun i => lt_or_ge (x i) (y i))).resolve_right
    (fun hh => h.not_ge (pack_mono hh))

theorem pack_le :
    pack u v x ≤ pack u v y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, x i ≤ y i + const v ε := by
  constructor
  · intro h ε hε
    have hh : pack u v x < pack u v (y + fun _ => const v ε) := by
      rw [map_add, pack_const_const]
      exact h.trans_lt (lt_add_of_pos_right _ (const_pos.mpr hε))
    exact (pack_lt_eventually hh).mono fun _ hi => hi.le
  · intro h
    apply le_of_forall_le_add_const
    intro ε hε
    rw [← pack_const_const, ← map_add]
    exact pack_mono (h ε hε)

theorem pack_max (x y : ι → Asymptotic v) :
    pack u v (fun i => max (x i) (y i)) = max (pack u v x) (pack u v y) := by
  have : x ≤ᶠ[u] y ∨ y ≤ᶠ[u] x :=
    Ultrafilter.eventually_or.mp (.of_forall fun _ => le_total _ _)
  rcases this with h|h
  · rw [max_eq_right (pack_mono h)]
    exact pack_congr (h.mono fun _ => max_eq_right)
  · rw [max_eq_left (pack_mono h)]
    exact pack_congr (h.mono fun _ => max_eq_left)

theorem pack_abs (x : ι → Asymptotic v) :
    pack u v (fun i => |x i|) = |pack u v x| := by
  simpa only [abs_eq_max_neg, Pi.neg_apply, map_neg] using pack_max (u := u) x (-x)

theorem pack_eq :
    pack u v x = pack u v y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, |x i - y i| ≤ const v ε := by
  simp_rw [abs_sub_le_iff, sub_le_iff_le_add', eventually_and, forall_and]
  rw [← pack_le, ← pack_le, le_antisymm_iff]

variable (u v)

theorem pack_const_le {f g : ι → ℝ} :
    pack u v (fun i => const v (f i)) ≤ pack u v (fun i => const v (g i)) ↔
    mk u f ≤ mk u g := by
  simp_rw [pack_le, mk_le, ← map_add, const_le]

private def outerFn (z : Asymptotic u) : Asymptotic (tensor u v) :=
  pack u v (fun i => const v (z.rep i))

private theorem outerFn_mk (f : ι → ℝ) :
    outerFn u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := by
  have : outerFn u v (mk u f) = pack u v (fun i => const v (f i)) := by
    rw [outerFn, le_antisymm_iff, pack_const_le, pack_const_le, mk_rep]
    exact ⟨le_rfl, le_rfl⟩
  simp_rw [this, ← mk_const, pack_mk]

/-- Embed the prices indexed by the outer variable alone. -/
def outer : Asymptotic u →ₗ[ℝ] Asymptotic (tensor u v) where
  toFun := outerFn u v
  map_add' z t := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    obtain ⟨g,rfl⟩ := mk_surjective _ t
    rw [← map_add, outerFn_mk, outerFn_mk, outerFn_mk, ← map_add]
    rfl
  map_smul' c z := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    rw [← map_smul, outerFn_mk, outerFn_mk, ← map_smul]
    rfl

theorem outer_mk (f : ι → ℝ) :
    outer u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := outerFn_mk ..

theorem pack_const (f : ι → ℝ) :
    pack u v (fun i => const v (f i)) = outer u v (mk u f) := by
  simp_rw [← mk_const, pack_mk, outer_mk]

@[simp]
theorem outer_const (a : ℝ) :
    outer u v (const u a) = const _ a := by simp_rw [← mk_const, outer_mk]

variable {u v} {z t : Asymptotic u}

@[simp]
theorem outer_le : outer u v z ≤ outer u v t ↔ z ≤ t := by
  change outerFn .. ≤ outerFn .. ↔ _
  rw [outerFn, outerFn, pack_const_le, mk_rep, mk_rep]

@[simp]
theorem outer_inj : outer u v z = outer u v t ↔ z = t := by
  rw [le_antisymm_iff, outer_le, outer_le, ← le_antisymm_iff]

theorem strictMono_outer : StrictMono (outer u v) :=
  fun _ _ h => lt_of_not_ge (fun hh => h.not_ge (outer_le.mp hh))

theorem outer_abs (z : Asymptotic u) : outer u v |z| = |outer u v z| := by
  rw [abs_eq_max_neg, strictMono_outer.monotone.map_max, map_neg, ← abs_eq_max_neg]

end Asymptotic
end OAI.NumberTheory.Beal
