module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFogCap

/-!
# Varying linear operator argument with two scales

Transport of fog/arc regularity through a linear solve whose
operator may vary, based on Newton interpolation. It is the *variation*
part of the operator which needs a forward estimate. This allows for
asymmetric estimates (avoiding a requirement that forward map and
inverse be **both** bounded in our scales).

We allow measuring by arbitrary collections of linear tests. In
addition to scalar tests, for convenience we also allow orbital
ones (testing for fog in Schwartz space).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom]

/-- Collection of linear gauges with the associated predicates of
boundedness and regularity. The predicates are explicit fields so
they can have convenient definitional forms. -/
structure Screen (X : Type) [AddCommGroup X] [Module K X] where
  scalar : (X →ₗ[K] K) → K → Prop
  orbital : (X →ₗ[K] Orbital) → K → Prop
  /-- All linear measurements within their respective bounds. -/
  valid : Budget → X → Prop
  /-- Regularity of each measurement, on this same scale. -/
  mist : Budget → ℕ → (K → X) → Prop
  valid_iff b x : valid b x ↔
    (∀ L M, scalar L M → L x ≲ₖ[b] M) ∧
    (∀ L M, orbital L M → SchwartzCap b M (L x))
  mist_iff b n f : mist b n f ↔
    (∀ L M, scalar L M → Fog b n M (fun t => L (f t))) ∧
    (∀ L M, orbital L M → FogCap b n M (fun t => L (f t)))

variable {X Z : Type} [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]

namespace Screen

def scale (L : X →ₗ[K] K) (M : K) : Screen X where
  scalar l m := l = L ∧ m = M
  orbital _ _ := False
  valid b x := L x ≲ₖ[b] M
  mist b n f := Fog b n M (fun t => L (f t))
  valid_iff := by simp
  mist_iff := by simp

def wave (L : X →ₗ[K] Orbital) (M : K) : Screen X where
  scalar _ _ := False
  orbital l m := l = L ∧ m = M
  valid b x := SchwartzCap b M (L x)
  mist b n f := FogCap b n M (fun t => L (f t))
  valid_iff := by simp
  mist_iff := by simp

def and (u v : Screen X) : Screen X where
  scalar l m := u.scalar l m ∨ v.scalar l m
  orbital l m := u.orbital l m ∨ v.orbital l m
  valid b x := u.valid b x ∧ v.valid b x
  mist b n f := u.mist b n f ∧ v.mist b n f
  valid_iff := by simp [valid_iff,or_imp,forall_and,and_assoc,and_left_comm]
  mist_iff := by simp [mist_iff,or_imp,forall_and,and_assoc,and_left_comm]

omit [Zoom] in
private theorem collect {I : Sort*} {L M : Type} (p : I → L → M → Prop) (q : L → M → Prop) :
    (∀ i l m, p i l m → q l m) ↔ ∀ l m, (∃ i, p i l m) → q l m :=
  ⟨fun h l m ⟨i,e⟩ => h i l m e, fun h i l m e => h l m ⟨i,e⟩⟩

def all {I : Sort*} (v : I → Screen X) : Screen X where
  scalar l m := ∃ i, (v i).scalar l m
  orbital l m := ∃ i, (v i).orbital l m
  valid b x := ∀ i, (v i).valid b x
  mist b n f := ∀ i, (v i).mist b n f
  valid_iff b x := by simp only [valid_iff,forall_and]; exact and_congr (collect ..) (collect ..)
  mist_iff b n f := by simp only [mist_iff,forall_and]; exact and_congr (collect ..) (collect ..)

def cart [Prices Z] [Arcs Z] [Cart Z] [ArcTheory] [GenericAPI.SizeTheory]
    (L : X →ₗ[K] Z) (M : K) : Screen X :=
  let v := all fun i => scale
    ((LinearMap.proj i).comp (Cart.coord.toLinearMap.comp L)) M
  { v with
    valid := fun b x => Cart.size (L x) ≲ₖ[b] M
    mist := fun b n f => Fog b n M (fun t => L (f t))
    valid_iff := fun b x => fog_size_iff.trans (v.valid_iff b x)
    mist_iff := fun b n f => fog_coord_iff.trans (v.mist_iff b n f) }

variable {b : Budget} {n : ℕ} {g : K → X}

theorem at_node [GenericAPI.SizeTheory] (u : Screen X)
    (h : u.mist b n g) {t} (ht : t ∈ delta) : u.valid b (g t) :=
  let p := (u.mist_iff ..).mp h
  (u.valid_iff ..).mpr ⟨fun L M e => by
    have d := (p.1 L M e).bound ht
    rw [Cart.size_k] at d; exact (KBound.of_abs_le (by simp)).trans d,
    fun L M e => (p.2 L M e).cap ht⟩

variable [Wispy b] [GenericAPI.SizeTheory] [ArcTheory] [FogTrapTheory]

theorem sub (u : Screen X) (h : u.mist b n g) {f} (k : u.mist b n f) :
    u.mist b n (fun t => g t - f t) := by
  rw [mist_iff] at h k ⊢
  simp only [map_sub]
  exact ⟨fun L M e => (h.1 L M e).sub (k.1 L M e),
    fun L M e => (h.2 L M e).sub (k.2 L M e)⟩

theorem err (u : Screen X) (h : u.mist b n g)
    {l} (hl : Nodes l) {c} (hc : c = thin ∨ c = b ∧ l.length ≤ n)
    {t} (ht : t ∈ delta) :
    u.valid c (newtonErr g l t) := by
  rw [mist_iff] at h
  rw [valid_iff]
  constructor
  · intro L M e
    rw [←newtonErr_map]
    suffices Cart.size (newtonErr (fun t => L (g t)) l t) ≲ₖ[c] M by
      rw [Cart.size_k] at this
      exact (KBound.of_abs_le (by simp)).trans this
    rcases hc with rfl|⟨rfl,k⟩
    · exact (h.1 L M e).err_thin hl ht
    · exact (h.1 L M e).err hl k ht
  · intro L M e
    rw [←newtonErr_map]
    exact FogTrapTheory.err_iff.mp (h.2 L M e) l hl c hc t ht

omit [GenericAPI.SizeTheory] [ArcTheory] in
theorem of_nodes (u : Screen X)
    (k : ∀ t ∈ delta, u.valid b (g t))
    (step : ∀ l, Nodes l → u.mist b n (newton g l) →
      ∀ c, (c = thin ∨ c = b ∧ l.length ≤ n) → ∀ t ∈ delta, t ∉ l →
        u.valid c (newtonErr g l t)) :
    u.mist b n g := by
  have h t ht := (u.valid_iff ..).mp (k t ht)
  let I := {r : (_ →ₗ[K] _) × K // u.orbital r.1 r.2}
  let J := {r : (_ →ₗ[K] _) × K // u.scalar r.1 r.2}
  let w (i : I) t := i.val.1 (g t)
  let y (j : J) t := j.val.1 (g t)
  refine (u.mist_iff ..).mpr ?_
  have h0 := h 0 zero_mem_delta
  obtain ⟨p,q⟩ := FogTrapTheory.of_nodes (f := w) (g := y) (n := n)
    (M := fun i => i.val.2) (N := fun j => j.val.2) (b := b)
    (fun i t ht => ((h t ht).2 _ _ i.property).band)
    (fun i => h0.2 _ _ i.property) (fun j => h0.1 _ _ j.property)
    (by
      intro l hl _ hw hy c hc t ht nt
      have m : u.mist b n (newton g l) := by
        rw [mist_iff]
        constructor
        · intro L M e
          rw [←funext (newton_map L g l)]
          exact hy ⟨(L,M),e⟩
        · intro L M e
          rw [←funext (newton_map L g l)]
          exact hw ⟨(L,M),e⟩
      have v := (u.valid_iff ..).mp (step l hl m c hc t ht nt)
      constructor
      · intro i
        unfold w
        rw [newtonErr_map]
        exact v.2 _ _ i.property
      · intro j
        unfold y
        rw [newtonErr_map]
        exact v.1 _ _ j.property)
  exact ⟨fun L M e => q ⟨(L,M),e⟩, fun L M e => p ⟨(L,M),e⟩⟩

/-- Regularity preservation under inversion. Suppose pointwise
there is an a priori bound from the second gauge to the first, and
the operator *minus a fixed linear operator* maps regular tests
back with bounds. Then solutions are regular as well.

In the thin budget this is useful even just for arcs. One can build
the fee in either gauge; this result lets the varying part be
cheaper to estimate than the full forward map. -/
theorem solve (S : Submodule K X)
    (u : Screen X) (v : Screen Z)
    (A : K → X →ₗ[K] Z) (L : X →ₗ[K] Z)
    {x : K → X} {y : K → Z}
    (mem : ∀ t ∈ delta, x t ∈ S)
    (eq : ∀ t ∈ delta, A t (x t) = y t)
    (reg : v.mist b n y)
    (bound : ∀ c, (c = thin ∨ c = b) → ∀ t ∈ delta, ∀ z ∈ S,
      v.valid c (A t z) → u.valid c z)
    (vary : ∀ w, (∀ t, w t ∈ S) → u.mist b n w →
      v.mist b n (fun t => A t (w t) - L (w t))) :
    u.mist b n x := by
  refine u.of_nodes (fun t ht => bound b (.inr rfl) t ht _ (mem t ht) (by
    rw [eq t ht]; exact v.at_node reg ht)) ?_
  intro l hl hw c hc t ht _
  have q : ∀ r, Nodes r → ∀ τ, newton x r τ ∈ S := by
    intro r
    induction r with
    | nil => intro _ _; rw [newton]; exact S.zero_mem
    | cons a r ih =>
      intro h τ
      rw [newton]
      exact S.add_mem (ih h.tail _) (S.smul_mem _ (S.smul_mem _
        (S.sub_mem (mem _ h.head) (ih h.tail _))))
  refine bound c (hc.imp_right And.left) t ht _
    (S.smul_mem _ (S.sub_mem (mem t ht) (q l hl t))) ?_
  let f τ := y τ - (A τ (newton x l τ) - L (newton x l τ))
  have e : A t (newtonErr x l t) = newtonErr f l t := by
    have a : newton f l = newton (fun τ => L (x τ)) l :=
      newton_congr fun τ h => by
        dsimp only [f]
        rw [newton_at _ h,eq _ (hl.mem h),sub_sub_cancel]
    rw [newtonErr,newtonErr,map_smul,map_sub,a,newton_map]
    dsimp only [f]
    rw [eq t ht,←sub_add,add_sub_cancel_right]
  rw [e]
  exact v.err (v.sub reg (vary _ (q l hl) hw)) hl hc ht

omit [Wispy b] in
/-- Thin-budget specialization. -/
theorem solve_thin (S : Submodule K X)
    (u : Screen X) (v : Screen Z)
    (A : K → X →ₗ[K] Z) (L : X →ₗ[K] Z)
    {x : K → X} {y : K → Z}
    (mem : ∀ t ∈ delta, x t ∈ S)
    (eq : ∀ t ∈ delta, A t (x t) = y t)
    (reg : v.mist thin n y)
    (bound : ∀ t ∈ delta, ∀ z ∈ S, v.valid thin (A t z) → u.valid thin z)
    (vary : ∀ w, (∀ t, w t ∈ S) → u.mist thin n w →
      v.mist thin n (fun t => A t (w t) - L (w t))) :
    u.mist thin n x :=
  solve S u v A L mem eq reg (fun _ h => (or_self_iff.mp h).symm ▸ bound) vary

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
