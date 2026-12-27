module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHBasic

/-!
# Filtered maps and strictness

Basic formal properties of maps of Hodge structures. The main strictness
theorem for mixed Hodge structures comes later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

section Into

variable {u u' : V → X}

theorem into_id (H : Hodge V) : H.Into H id :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

theorem into_zero (H : Hodge V) (K : Hodge X) : H.Into K (fun _ ↦ 0) := by
  constructor <;> intros <;> exact Submodule.zero_mem _

theorem Into.congr (h : H.Into K u) (e : ∀ x, u x = u' x) : H.Into K u' :=
  funext e ▸ h

@[elab_without_expected_type]
theorem Into.comp {v} (k : K.Into L v) (h : H.Into K u) :
    H.Into L (fun x ↦ v (u x)) where
  w i _ hx := k.w i (h.w i hx)
  f i _ hx := k.f i (h.f i hx)
  g i _ hx := k.g i (h.g i hx)

theorem Into.swap (h : H.Into K u) : H.swap.Into K.swap u :=
  ⟨h.w, h.g, h.f⟩

theorem Into.add (h : H.Into K u) (h' : H.Into K u') :
    H.Into K (fun x ↦ u x + u' x) where
  w i _ hx := (K.W i).add_mem (h.w i hx) (h'.w i hx)
  f i _ hx := (K.F i).add_mem (h.f i hx) (h'.f i hx)
  g i _ hx := (K.G i).add_mem (h.g i hx) (h'.g i hx)

theorem Into.smul (h : H.Into K u) (c : ℂ) : H.Into K (fun x ↦ c • u x) where
  w i _ hx := (K.W i).smul_mem _ (h.w i hx)
  f i _ hx := (K.F i).smul_mem _ (h.f i hx)
  g i _ hx := (K.G i).smul_mem _ (h.g i hx)

theorem Into.neg (h : H.Into K u) : H.Into K (fun x ↦ -u x) := by
  simpa using h.smul (-1)

theorem Into.sub (h : H.Into K u) (h' : H.Into K u') :
    H.Into K (fun x ↦ u x - u' x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Into.wf (h : H.Into K u) (i j : ℤ) {x} (hx : x ∈ H.W i ⊓ H.F j) :
    u x ∈ K.W i ⊓ K.F j :=
  ⟨h.w i hx.1, h.f j hx.2⟩

theorem Into.wg (h : H.Into K u) (i j : ℤ) {x} (hx : x ∈ H.W i ⊓ H.G j) :
    u x ∈ K.W i ⊓ K.G j :=
  h.swap.wf i j hx

theorem ext_of_into {G : Hodge V} (h : H.Into G id) (k : G.Into H id) : H = G := by
  apply Hodge.ext
  · exact funext fun i ↦ le_antisymm (h.w i) (k.w i)
  · exact funext fun i ↦ le_antisymm (h.f i) (k.f i)
  · exact funext fun i ↦ le_antisymm (h.g i) (k.g i)

end Into

section Filtered

variable {u u' : V →ₗ[ℂ] X}

theorem filtered_id (H : Hodge V) : H.Filtered H LinearMap.id := H.into_id

theorem filtered_zero (H : Hodge V) (K : Hodge X) : H.Filtered K 0 := H.into_zero K

theorem Into.filtered (h : H.Into K u) : H.Filtered K u := h

theorem Filtered.into (h : H.Filtered K u) : H.Into K u := h

theorem Filtered.comp {v} (k : K.Filtered L v) (h : H.Filtered K u) :
    H.Filtered L (v.comp u) := Into.comp k h
theorem Filtered.swap (h : H.Filtered K u) : H.swap.Filtered K.swap u := Into.swap h

theorem Filtered.add (h : H.Filtered K u) (h' : H.Filtered K u') :
    H.Filtered K (u + u') := Into.add h h'

theorem Filtered.smul (h : H.Filtered K u) (c : ℂ) :
    H.Filtered K (c • u) := Into.smul h c

theorem Filtered.neg (h : H.Filtered K u) : H.Filtered K (-u) := Into.neg h

theorem Filtered.sub (h : H.Filtered K u) (h' : H.Filtered K u') :
    H.Filtered K (u - u') := Into.sub h h'

def morphisms (H : Hodge V) (K : Hodge X) : Submodule ℂ (V →ₗ[ℂ] X) where
  carrier := {u | H.Filtered K u}
  add_mem' := Filtered.add
  zero_mem' := filtered_zero _ _
  smul_mem' := fun c _ h ↦ Filtered.smul h c

end Filtered

section Cup

variable {u u' : V → X → Y}

theorem Cup.congr (h : H.Cup K L u) (e : ∀ x y, u x y = u' x y) :
    H.Cup K L u' := (funext fun x ↦ funext (e x)) ▸ h

theorem Cup.swap (h : H.Cup K L u) : H.swap.Cup K.swap L.swap u :=
  ⟨h.w, h.g, h.f⟩
theorem Cup.flip (h : H.Cup K L u) : K.Cup H L (fun y x ↦ u x y) where
  w i j _ hy _ hx := add_comm j i ▸ h.w j i _ hx _ hy
  f i j _ hy _ hx := add_comm j i ▸ h.f j i _ hx _ hy
  g i j _ hy _ hx := add_comm j i ▸ h.g j i _ hx _ hy

@[elab_without_expected_type]
theorem Cup.pre_left (h : H.Cup K L u) {v} (hv : M.Into H v) :
    M.Cup K L (fun x y ↦ u (v x) y) where
  w i j _ hx := h.w i j _ (hv.w i hx)
  f i j _ hx := h.f i j _ (hv.f i hx)
  g i j _ hx := h.g i j _ (hv.g i hx)

@[elab_without_expected_type]
theorem Cup.pre_right (h : H.Cup K L u) {v} (hv : M.Into K v) :
    H.Cup M L (fun x y ↦ u x (v y)) :=
  (h.flip.pre_left hv).flip

@[elab_without_expected_type]
theorem Cup.post (h : H.Cup K L u) {v} (hv : L.Into M v) :
    H.Cup K M (fun x y ↦ v (u x y)) where
  w i j _ hx _ hy := hv.w _ (h.w i j _ hx _ hy)
  f i j _ hx _ hy := hv.f _ (h.f i j _ hx _ hy)
  g i j _ hx _ hy := hv.g _ (h.g i j _ hx _ hy)

end Cup

section Product

variable {u : V →ₗ[ℂ] X →ₗ[ℂ] Y}

theorem Product.cup (h : H.Product K L u) : H.Cup K L (fun x y ↦ u x y) := h

theorem Product.swap (h : H.Product K L u) :
    H.swap.Product K.swap L.swap u := h.cup.swap

theorem Product.flip (h : H.Product K L u) : K.Product H L u.flip := h.cup.flip

theorem Product.compr₂ (h : H.Product K L u) {v} (hv : L.Filtered M v) :
    H.Product K M (u.compr₂ v) := h.post hv

theorem Product.compl₁₂ {T : Type} [AddCommGroup T] [Module ℂ T] {N : Hodge T}
    (h : H.Product K L u) {v w} (hv : M.Filtered H v) (hw : N.Filtered K w) :
    M.Product N L (u.compl₁₂ v w) := (h.pre_left hv).pre_right hw

end Product

/-! ## Strictness -/

variable {u : V → X} {v : X → Y} {σ : ℂ →+* ℂ} {s : Submodule ℂ V} {t : Submodule ℂ X}

theorem Lifts.of_injective (h : Lifts u s t) (hu : Injective u) {x} (hx : u x ∈ t) : x ∈ s := by
  obtain ⟨y,hy,e⟩ := h x hx
  exact hu e ▸ hy

theorem Lifts.of_surjective (h : Lifts u s t) (hu : Surjective u) {x} (hx : x ∈ t) :
    ∃ y ∈ s, u y = x := by
  obtain ⟨_,rfl⟩ := hu x
  exact h _ hx

theorem Lifts.map_eq [RingHomSurjective σ] {u : V →ₛₗ[σ] X} (h : Lifts u s t)
    (hst : ∀ ⦃x⦄, x ∈ s → u x ∈ t) : s.map u = LinearMap.range u ⊓ t := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,rfl⟩,hst hy⟩
  · rintro ⟨⟨y,rfl⟩,hy⟩
    exact h y hy

theorem Strict.swap (h : H.Strict K u) : H.swap.Strict K.swap u :=
  ⟨h.toInto.swap, h.lifts_w, h.lifts_g, h.lifts_f⟩

theorem Strong.swap (h : H.Strong K u) : H.swap.Strong K.swap u :=
  ⟨h.toStrict.swap, h.lifts_wg, h.lifts_wf⟩

theorem Reflects.swap (h : H.Reflects K u) : H.swap.Reflects K.swap u :=
  ⟨h.w, h.g, h.f⟩

theorem Reflects.into (h : H.Reflects K u) : H.Into K u where
  w i x := (h.w i x).mpr
  f i x := (h.f i x).mpr
  g i x := (h.g i x).mpr

theorem Reflects.strict (h : H.Reflects K u) : H.Strict K u where
  toInto := h.into
  lifts_w i x hx := ⟨x,(h.w i x).mp hx,rfl⟩
  lifts_f i x hx := ⟨x,(h.f i x).mp hx,rfl⟩
  lifts_g i x hx := ⟨x,(h.g i x).mp hx,rfl⟩

theorem Reflects.strong (h : H.Reflects K u) : H.Strong K u where
  toStrict := h.strict
  lifts_wf i j x hx := ⟨x,⟨(h.w i x).mp hx.1,(h.f j x).mp hx.2⟩,rfl⟩
  lifts_wg i j x hx := ⟨x,⟨(h.w i x).mp hx.1,(h.g j x).mp hx.2⟩,rfl⟩

@[elab_without_expected_type]
theorem Reflects.comp (k : K.Reflects L v) (h : H.Reflects K u) :
    H.Reflects L (fun x ↦ v (u x)) where
  w i x := (k.w i _).trans (h.w i x)
  f i x := (k.f i _).trans (h.f i x)
  g i x := (k.g i _).trans (h.g i x)

theorem Reflects.symm {v : X → V} (h : H.Reflects K u) (hv : RightInverse v u) :
    K.Reflects H v where
  w i x := by rw [← h.w, hv]
  f i x := by rw [← h.f, hv]
  g i x := by rw [← h.g, hv]

theorem Strict.reflects (h : H.Strict K u) (hu : Injective u) : H.Reflects K u where
  w i _ := ⟨(h.lifts_w i).of_injective hu, fun hx ↦ h.w i hx⟩
  f i _ := ⟨(h.lifts_f i).of_injective hu, fun hx ↦ h.f i hx⟩
  g i _ := ⟨(h.lifts_g i).of_injective hu, fun hx ↦ h.g i hx⟩

/-! ### Descent -/

theorem Reflects.cancel (k : K.Reflects L v) (h : H.Into L (fun x ↦ v (u x))) :
    H.Into K u where
  w i _ hx := (k.w i _).mp (h.w i hx)
  f i _ hx := (k.f i _).mp (h.f i hx)
  g i _ hx := (k.g i _).mp (h.g i hx)
theorem Reflects.cancel_cup {p : V → Z → X} (k : K.Reflects L v)
    (h : H.Cup M L (fun x y ↦ v (p x y))) : H.Cup M K p where
  w i j _ hx _ hy := (k.w _ _).mp (h.w i j _ hx _ hy)
  f i j _ hx _ hy := (k.f _ _).mp (h.f i j _ hx _ hy)
  g i j _ hx _ hy := (k.g _ _).mp (h.g i j _ hx _ hy)

theorem Strict.cancel (h : H.Strict K u) (hu : Surjective u)
    (k : H.Into L (fun x ↦ v (u x))) : K.Into L v where
  w i _ hx := by
    obtain ⟨_,hy,rfl⟩ := (h.lifts_w i).of_surjective hu hx
    exact k.w i hy
  f i _ hx := by
    obtain ⟨_,hy,rfl⟩ := (h.lifts_f i).of_surjective hu hx
    exact k.f i hy
  g i _ hx := by
    obtain ⟨_,hy,rfl⟩ := (h.lifts_g i).of_surjective hu hx
    exact k.g i hy

theorem Strict.cancel_cup_left (h : H.Strict K u) (hu : Surjective u)
    {p : X → Z → Y} (k : H.Cup M L (fun x y ↦ p (u x) y)) : K.Cup M L p where
  w i j _ hx := by
    obtain ⟨_,hy,rfl⟩ := (h.lifts_w i).of_surjective hu hx
    exact k.w i j _ hy
  f i j _ hx := by
    obtain ⟨_,hy,rfl⟩ := (h.lifts_f i).of_surjective hu hx
    exact k.f i j _ hy
  g i j _ hx := by
    obtain ⟨_,hy,rfl⟩ := (h.lifts_g i).of_surjective hu hx
    exact k.g i j _ hy

theorem Strict.cancel_cup_right (h : H.Strict K u) (hu : Surjective u)
    {p : Z → X → Y} (k : M.Cup H L (fun x y ↦ p x (u y))) : M.Cup K L p :=
  (h.cancel_cup_left hu (p := fun y x ↦ p x y) k.flip).flip

/-! ## Images and preimages -/

theorem strict_map (H : Hodge V) [RingHomSurjective σ] (f : V →ₛₗ[σ] X) :
    H.Strict (H.map f) f where
  w _ _ hx := ⟨_,hx,rfl⟩
  f _ _ hx := ⟨_,hx,rfl⟩
  g _ _ hx := ⟨_,hx,rfl⟩
  lifts_w _ _ hx := hx
  lifts_f _ _ hx := hx
  lifts_g _ _ hx := hx

theorem reflects_comap (K : Hodge X) (f : V →ₛₗ[σ] X) :
    (K.comap f).Reflects K f where
  w _ _ := Iff.rfl
  f _ _ := Iff.rfl
  g _ _ := Iff.rfl

theorem filtered_map (H : Hodge V) (f : V →ₗ[ℂ] X) :
    H.Filtered (H.map f) f := (H.strict_map f).toInto

theorem filtered_comap (K : Hodge X) (f : V →ₗ[ℂ] X) :
    (K.comap f).Filtered K f := (K.reflects_comap f).into

theorem reflects_sub (H : Hodge V) (s : Submodule ℂ V) :
    (H.sub s).Reflects H s.subtype := H.reflects_comap _

theorem strict_quot (H : Hodge V) (s : Submodule ℂ V) :
    H.Strict (H.quot s) s.mkQ := H.strict_map _

theorem filtered_sub (H : Hodge V) (s : Submodule ℂ V) :
    (H.sub s).Filtered H s.subtype := (H.reflects_sub s).into

theorem filtered_quot (H : Hodge V) (s : Submodule ℂ V) :
    H.Filtered (H.quot s) s.mkQ := (H.strict_quot s).toInto

theorem Reflects.comap_eq {f : V →ₛₗ[σ] X} (h : H.Reflects K f) : K.comap f = H := by
  apply Hodge.ext
  · exact funext fun i ↦ Submodule.ext (h.w i)
  · exact funext fun i ↦ Submodule.ext (h.f i)
  · exact funext fun i ↦ Submodule.ext (h.g i)

theorem Strict.map_eq [RingHomSurjective σ] {f : V →ₛₗ[σ] X} (h : H.Strict K f)
    (hf : Surjective f) : H.map f = K :=
  ext_of_into ((H.strict_map f).cancel hf h.toInto) (h.cancel hf (H.strict_map f).toInto)

theorem into_from_map_iff [RingHomSurjective σ] {f : V →ₛₗ[σ] X} :
    (H.map f).Into L v ↔ H.Into L (fun x ↦ v (f x)) := by
  refine ⟨fun h ↦ h.comp (H.strict_map f).toInto, fun h ↦ ?_⟩
  constructor
  · rintro i _ ⟨_,hx,rfl⟩
    exact h.w i hx
  · rintro i _ ⟨_,hx,rfl⟩
    exact h.f i hx
  · rintro i _ ⟨_,hx,rfl⟩
    exact h.g i hx

theorem into_comap_iff {g : X →ₛₗ[σ] Y} :
    H.Into (L.comap g) u ↔ H.Into L (fun x ↦ g (u x)) :=
  ⟨fun h ↦ (L.reflects_comap g).into.comp h, fun h ↦ (L.reflects_comap g).cancel h⟩

@[simp]
theorem swap_swap (H : Hodge V) : H.swap.swap = H := rfl

@[simp] theorem swap_W (H : Hodge V) : H.swap.W = H.W := rfl
@[simp] theorem swap_F (H : Hodge V) : H.swap.F = H.G := rfl
@[simp] theorem swap_G (H : Hodge V) : H.swap.G = H.F := rfl

theorem Regular.swap (h : H.Regular) : H.swap.Regular :=
  ⟨h.w_mono, h.g_anti, h.f_anti⟩

theorem Bounded.swap (h : H.Bounded) : H.swap.Bounded :=
  ⟨h.toRegular.swap, h.w_bot, h.w_top, h.g_bot, h.g_top, h.f_bot, h.f_top⟩

theorem Opp.swap (h : H.Opp) : H.swap.Opp := by
  intro n p
  rw [sup_comm (_ ⊓ _)]
  simpa using h n (n+1-p)

theorem Sep.swap (h : H.Sep) : H.swap.Sep := by
  intro n p
  rw [inf_comm (_ ⊔ _)]
  simpa using h n (n+1-p)

theorem Half.swap (h : H.Half) : H.swap.Half :=
  ⟨h.toBounded.swap, h.opp.swap⟩

theorem Good.swap (h : H.Good) : H.swap.Good :=
  ⟨h.toHalf.swap, h.sep.swap⟩

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
