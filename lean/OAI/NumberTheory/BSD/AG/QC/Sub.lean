module
public import OAI.NumberTheory.BSD.AG.QC.Basic
public import Mathlib.Order.Filter.Finite

/-! # Kernels and cokernels -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Sh
open Filter Topology

variable {X Y Z : Space}

/-- A subsheaf. A family of stalk submodules suffices, with the sole
condition that containment of a section is an open condition. -/
@[ext] structure Part (M : Sh X) where
  stalk (x : Point X) : Submodule (Germ x) (M.stalk x)
  spread {x} {s : M.Raw} :
    M.RegAt x s → s x ∈ stalk x → ∀ᶠ y in 𝓝 x, s y ∈ stalk y

namespace Part
variable {M : Sh X}

@[implicit_reducible] def obj (S : Part M) : Sh X where
  stalk x := S.stalk x
  RegAt x s := M.RegAt x (fun y => s y)
  congr h e := h.congr (e.mono fun _ hy => congrArg Subtype.val hy)
  spread h := h.spread
  zero := M.zero
  add hs ht := hs.add ht
  smul hs ha := hs.smul ha
  repr := by
    classical
    intro x a
    obtain ⟨s, hs, e⟩ := M.repr a.val
    have hm : s x ∈ S.stalk x := e ▸ a.property
    refine ⟨(fun y => if h : s y ∈ S.stalk y then ⟨s y, h⟩ else 0), ?_, ?_⟩
    · apply hs.congr
      filter_upwards [S.spread hs hm] with y hy
      simp [hy]
    · beta_reduce
      rw [dite_eq_left hm]
      exact Subtype.ext e
  determines hs ht h := (hs.determines ht (congrArg Subtype.val h)).mono fun _ => Subtype.ext

def incl (S : Part M) : Arrow S.obj M where
  app _ a := a.val
  map_add _ _ _ := rfl
  map_smul x r a := by rw [Hom.germ_id]; rfl
  reg hs := hs

theorem incl_injective (S : Part M) : S.incl.Injective :=
  fun _ _ _ => Subtype.ext

theorem incl_range (S : Part M) (x : Point X) (a : M.stalk x) :
    (∃ b, S.incl.app x b = a) ↔ a ∈ S.stalk x :=
  ⟨by rintro ⟨b, rfl⟩; exact b.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

@[implicit_reducible] def quot (S : Part M) : Sh X where
  stalk x := M.stalk x ⧸ S.stalk x
  RegAt x s := ∃ t, M.RegAt x t ∧ ∀ᶠ y in 𝓝 x, (S.stalk y).mkQ (t y) = s y
  congr := by
    rintro x s t ⟨u, hu, e⟩ h'
    refine ⟨u, hu, ?_⟩
    filter_upwards [e, h'] with _ h1 h2
    exact h1.trans h2
  spread := by
    rintro x s ⟨u, hu, e⟩
    filter_upwards [hu.spread, eventually_eventually_nhds.mpr e] with _ h1 h2
    exact ⟨u, h1, h2⟩
  zero := ⟨_, M.zero, Eventually.of_forall fun _ => map_zero _⟩
  add := by
    rintro x s t ⟨u, hu, e⟩ ⟨v, hv, e'⟩
    refine ⟨_, hu.add hv, ?_⟩
    filter_upwards [e, e'] with _ h k
    rw [Pi.add_apply, map_add, h, k]
    rfl
  smul := by
    rintro x s a ⟨u, hu, e⟩ ha
    refine ⟨_, hu.smul ha, ?_⟩
    filter_upwards [e] with _ h
    rw [map_smul, h]
  repr := by
    intro x a
    obtain ⟨b, rfl⟩ := (S.stalk x).mkQ_surjective a
    obtain ⟨u, hu, rfl⟩ := M.repr b
    exact ⟨fun y => (S.stalk y).mkQ (u y), ⟨u, hu, Eventually.of_forall fun _ => rfl⟩, rfl⟩
  determines := by
    rintro x s t ⟨u, hu, e⟩ ⟨v, hv, e'⟩ h
    have h' : (u - v) x ∈ S.stalk x :=
      (Submodule.Quotient.eq (S.stalk x)).mp (show
        (S.stalk x).mkQ (u x) = (S.stalk x).mkQ (v x)
        from e.self_of_nhds.trans (h.trans e'.self_of_nhds.symm))
    filter_upwards [e, e', S.spread (hu.sub hv) h'] with _ h k hp
    rw [← h, ← k]
    exact (Submodule.Quotient.eq _).mpr hp

def proj (S : Part M) : Arrow M S.quot where
  app x := (S.stalk x).mkQ
  map_add _ _ _ := map_add _ _ _
  map_smul x r a := by
    rw [Hom.germ_id]
    exact (S.stalk x).mkQ.map_smul (show Germ x from r) a
  reg hs := ⟨_, hs, Eventually.of_forall fun _ => rfl⟩

theorem proj_surjective (S : Part M) : S.proj.Surjective :=
  fun x => (S.stalk x).mkQ_surjective

theorem proj_zero (S : Part M) (x) (a) :
    S.proj.app x a = 0 ↔ a ∈ S.stalk x := Submodule.Quotient.mk_eq_zero _

theorem ses (S : Part M) : SES S.incl S.proj :=
  ⟨S.incl_injective, fun x a => (S.proj_zero x a).trans (S.incl_range x a).symm,
    S.proj_surjective⟩

/-! ### Some order operations -/

instance : PartialOrder (Part M) :=
  PartialOrder.lift stalk fun _ _ => by intro h; exact Part.ext h

instance : OrderTop (Part M) where
  top := ⟨fun _ => ⊤, fun _ _ => Eventually.of_forall fun _ => Submodule.mem_top⟩
  le_top _ _ := le_top

instance : OrderBot (Part M) where
  bot :=
    { stalk := fun _ => ⊥
      spread := fun hs h => hs.determines M.zero (Submodule.mem_bot _ |>.mp h) }
  bot_le _ _ := bot_le

instance : SemilatticeInf (Part M) where
  inf S T :=
    { stalk := fun x => S.stalk x ⊓ T.stalk x
      spread := fun hs h => (S.spread hs h.1).and (T.spread hs h.2) }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k x := le_inf (h x) (k x)

instance : Lattice (Part M) where
  sup S T :=
    { stalk := fun x => S.stalk x ⊔ T.stalk x
      spread := by
        intro x s hs h
        obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp h
        obtain ⟨u, hu, rfl⟩ := M.repr a
        obtain ⟨v, hv, rfl⟩ := M.repr b
        filter_upwards [(hu.add hv).determines hs e, S.spread hu ha, T.spread hv hb]
          with y e' hu' hv'
        exact Submodule.mem_sup.mpr ⟨_, hu', _, hv', e'⟩ }
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k x := sup_le (h x) (k x)

@[simp] theorem top_stalk (x) : (⊤ : Part M).stalk x = ⊤ := rfl
@[simp] theorem bot_stalk (x) : (⊥ : Part M).stalk x = ⊥ := rfl
@[simp] theorem inf_stalk (S T : Part M) (x) :
    (S ⊓ T).stalk x = S.stalk x ⊓ T.stalk x := rfl
@[simp] theorem sup_stalk (S T : Part M) (x) :
    (S ⊔ T).stalk x = S.stalk x ⊔ T.stalk x := rfl

end Part

variable {M N : Sh X}

namespace Map

@[implicit_reducible] def ker (u : Arrow M N) : Part M where
  stalk x := LinearMap.ker (u.lin x)
  spread hs h := (u.reg hs).determines N.zero h

theorem mem_ker (u : Arrow M N) (x) (a) :
    a ∈ u.ker.stalk x ↔ u.app x a = 0 := Iff.rfl

theorem ker_exact (u : Arrow M N) : u.ker.incl.Exact u :=
  fun x a => (u.ker.incl_range x a).symm

@[implicit_reducible] def image (u : Arrow M N) : Part N where
  stalk x := LinearMap.range (u.lin x)
  spread := by
    rintro x s hs ⟨a, h⟩
    obtain ⟨t, ht, rfl⟩ := M.repr a
    filter_upwards [(u.reg ht).determines hs h] with _ hy
    exact ⟨_, hy⟩

theorem mem_image (u : Arrow M N) (x) (b) :
    b ∈ u.image.stalk x ↔ ∃ a, u.app x a = b := Iff.rfl

theorem image_exact (u : Arrow M N) : u.Exact u.image.proj :=
  fun x b => u.image.proj_zero x b

def factor (u : Arrow M N) : Arrow M u.image.obj where
  app x a := ⟨u.app x a, a, rfl⟩
  map_add x a b := Subtype.ext (u.map_add x a b)
  map_smul x r a := Subtype.ext (u.map_smul x r a)
  reg hs := u.reg hs

theorem factor_comp (u : Arrow M N) : u.image.incl.comp u.factor = u := rfl

theorem factor_ker (u : Arrow M N) : u.factor.ker = u.ker := by
  apply Part.ext
  funext x
  exact Submodule.ext (fun a => ⟨fun h =>
    congrArg Subtype.val ((u.factor.mem_ker _ _).mp h), fun h => Subtype.ext h⟩)

theorem ses_factor (u : Arrow M N) : SES u.ker.incl u.factor := by
  refine ⟨u.ker.incl_injective, ?_, ?_⟩
  · rw [← u.factor_ker]
    exact u.factor.ker_exact
  · intro x b
    obtain ⟨a, h⟩ := b.property
    exact ⟨a, Subtype.ext h⟩

/-! ### Consequences of exactness -/

variable {P : Sh X} {u : Arrow M N} {v : Arrow N P}

theorem exact_iff_image_eq_ker : u.Exact v ↔ u.image = v.ker := by
  constructor
  · intro h
    apply Part.ext
    funext x
    exact Submodule.ext fun b => (h x b).symm
  · intro h x b
    exact (v.mem_ker x b).symm.trans (by rw [← h]; exact Iff.rfl)

theorem Exact.comp_zero (h : u.Exact v) : v.comp u = 0 :=
  ext fun x => (h x).apply_apply_eq_zero

theorem Exact.local_lift (h : u.Exact v)
    {s : N.Raw} {x : Point X} (hs : N.RegAt x s) (h0 : v.app x (s x) = 0) :
    ∃ t, M.RegAt x t ∧ ∀ᶠ y in 𝓝 x, u.app y (t y) = s y := by
  obtain ⟨a, ha⟩ := (h x _).mp h0
  obtain ⟨t, ht, rfl⟩ := M.repr a
  exact ⟨t, ht, (u.reg ht).determines hs ha⟩

theorem Exact.Γ (h : u.Exact v) (hinj : u.Injective) :
    Function.Exact (fun s => u.Γ s) (fun s => v.Γ s) := by
  intro s
  constructor
  · intro h0
    have h' (x) : ∃ a, u.app x a = s.val x :=
      (h x _).mp (congrArg (fun t : P.Γ => t.val x) h0)
    choose t ht using h'
    have e : u.act t = s.val := funext ht
    exact ⟨⟨t, fun x => (hinj.reg_iff x t).mp (by rw [e]; exact s.property x)⟩, Subtype.ext e⟩
  · rintro ⟨t, rfl⟩
    exact Sh.Γ.ext fun x => (h x).apply_apply_eq_zero _

end Map

/-! ### Finite products

The standard operations make `Sh X` behave as an abelian category,
but we need only concrete modules and sequences.
-/

@[implicit_reducible] def pi {ι : Type} [Finite ι] (F : ι → Sh X) : Sh X where
  stalk x := ∀ i, (F i).stalk x
  RegAt x s := ∀ i, (F i).RegAt x (fun y => s y i)
  congr hs h i := (hs i).congr (h.mono fun _ e => congrFun e i)
  spread hs := eventually_all.mpr fun i => (hs i).spread
  zero i := (F i).zero
  add hs ht i := (hs i).add (ht i)
  smul hs ha i := (hs i).smul ha
  repr := by
    intro x a
    choose s hs h using fun i => (F i).repr (a i)
    exact ⟨fun y i => s i y, hs, funext h⟩
  determines hs ht h := (eventually_all.mpr fun i => (hs i).determines
    (ht i) (congrFun h i)).mono fun _ => funext

section pi
variable {ι : Type} [Finite ι]

def piProj (F : ι → Sh X) (i : ι) : Arrow (pi F) (F i) where
  app _ a := a i
  map_add _ _ _ := rfl
  map_smul _ _ _ := by rw [Hom.germ_id]; rfl
  reg hs := hs i

def piTuple {f : Hom Y X} {F : ι → Sh Y}
    (φ : ∀ i, Map f M (F i)) : Map f M (pi F) where
  app y a i := (φ i).app y a
  map_add _ _ _ := funext fun i => (φ i).map_add _ _ _
  map_smul _ _ _ := funext fun i => (φ i).map_smul _ _ _
  reg hs i := (φ i).reg hs

def piMap {f : Hom Y X} {F : ι → Sh X} {G : ι → Sh Y}
    (φ : ∀ i, Map f (F i) (G i)) : Map f (pi F) (pi G) :=
  piTuple fun i => (φ i).comp (piProj F i)

def piΓ (F : ι → Sh X) : (pi F).Γ ≃ₗ[O X] (∀ i, (F i).Γ) where
  toFun s i := (piProj F i).Γ s
  invFun t := ⟨fun x i => (t i).val x, fun x i => (t i).property x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem piProj_app (F : ι → Sh X) (i) (x) (a) :
    (piProj F i).app x a = a i := rfl
@[simp] theorem piTuple_app {f : Hom Y X} {F : ι → Sh Y}
    (φ : ∀ i, Map f M (F i)) (y) (a) (i) :
    (piTuple φ).app y a i = (φ i).app y a := rfl
@[simp] theorem piMap_app {f : Hom Y X} {F : ι → Sh X} {G : ι → Sh Y}
    (φ : ∀ i, Map f (F i) (G i)) (y) (a) (i) :
    (piMap φ).app y a i = (φ i).app y (a i) := rfl
@[simp] theorem piΓ_apply (F : ι → Sh X) (s) (i) :
    piΓ F s i = (piProj F i).Γ s := rfl

def piIncl (F : ι → Sh X) (i) : Arrow (F i) (pi F) := by
  classical
  exact piTuple <| Pi.single i (Sh.id _)

@[simp] theorem piProj_comp_piIncl (F : ι → Sh X) (i) :
    (piProj F i).comp (piIncl F i) = Sh.id (F i) := by
  classical
  change Pi.single (M := fun j => Arrow (F i) (F j)) i (Sh.id _) i = _
  rw [Pi.single_eq_same]

theorem piProj_comp_piIncl_ne (F : ι → Sh X) {i j} (h : i ≠ j) :
    (piProj F i).comp (piIncl F j) = 0 := by
  classical
  change Pi.single (M := fun k => Arrow (F j) (F k)) j (Sh.id _) i = _
  rw [Pi.single_eq_of_ne h]
end pi

/-! ### Elementary linearity -/

theorem RegAt.sum {ι : Type*} (S : Finset ι) {s : ι → M.Raw} {x}
    (h : ∀ i ∈ S, M.RegAt x (s i)) :
    M.RegAt x (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

@[simp] theorem Γ.sum_val {ι : Type*} (S : Finset ι) (s : ι → M.Γ) :
    (∑ i ∈ S, s i).val = ∑ i ∈ S, (s i).val := by
  classical
  induction S using Finset.induction_on <;> simp [*]

namespace Map

variable {P : Sh Y} {Q : Sh Z} {f : Hom Y X} {g : Hom Z Y}

theorem sum_app {ι : Type*} (S : Finset ι) (φ : ι → Map f M P) (y) (a) :
    (∑ i ∈ S, φ i).app y a = ∑ i ∈ S, (φ i).app y a := by
  classical
  induction S using Finset.induction_on <;> simp [*]

@[simp] theorem zero_comp (φ : Map f M P) :
    (0 : Map g P Q).comp φ = 0 := rfl

@[simp] theorem comp_zero (ψ : Map g P Q) :
    ψ.comp (0 : Map f M P) = 0 := ext fun _ _ => ψ.map_zero _

theorem add_comp (ψ χ : Map g P Q) (φ : Map f M P) :
    (ψ + χ).comp φ = ψ.comp φ + χ.comp φ := rfl

theorem comp_add (ψ : Map g P Q) (φ χ : Map f M P) :
    ψ.comp (φ + χ) = ψ.comp φ + ψ.comp χ :=
  ext fun _ _ => ψ.map_add _ _ _

theorem comp_sum {ι : Type*} (S : Finset ι) (ψ : Map g P Q) (φ : ι → Map f M P) :
    ψ.comp (∑ i ∈ S, φ i) = ∑ i ∈ S, ψ.comp (φ i) := by
  classical
  induction S using Finset.induction_on <;> simp [comp_add, *]

theorem sum_comp {ι : Type*} (S : Finset ι) (ψ : ι → Map g P Q) (φ : Map f M P) :
    (∑ i ∈ S, ψ i).comp φ = ∑ i ∈ S, (ψ i).comp φ := by
  classical
  induction S using Finset.induction_on <;> simp [add_comp, *]

end Map

theorem pi_sum_id {ι : Type} [Fintype ι] (F : ι → Sh X) :
    ∑ i, (piIncl F i).comp (piProj F i) = Sh.id (pi F) := by
  have h (i : ι) :
      (piProj F i).comp (∑ j, (piIncl F j).comp (piProj F j)) = piProj F i := by
    rw [Map.comp_sum, Finset.sum_eq_single i]
    · rw [← Map.comp_assoc, piProj_comp_piIncl, Map.id_comp]
    · intro j _ h
      rw [← Map.comp_assoc, piProj_comp_piIncl_ne F h.symm, Map.zero_comp]
    · simp
  apply Map.ext
  intro x a
  funext i
  exact congrArg (fun k : Arrow (pi F) (F i) => k.app x a) (h i)
end OAI.NumberTheory.BSD.AG.Sh
