module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Reduce

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}

variable {f g : List V → ℚ} {k : ℕ}

lemma image_symm_eq (h : image e B = C) : image e.symm C = B := by rw [← h, image_symm_image]

lemma map_trans (w : List V) (e d : V ≃ₗ[F] V) : w.map (e.trans d) = (w.map e).map d :=
  by rw [List.map_map]; rfl

@[simp]
lemma map_symm_map (w : List V) (e : V ≃ₗ[F] V) : (w.map e).map e.symm = w := by
  rw [← map_trans, LinearEquiv.self_trans_symm]
  exact List.map_id _

@[simp]
lemma map_map_symm (w : List V) (e : V ≃ₗ[F] V) : (w.map e.symm).map e = w := map_symm_map w e.symm

lemma span_map (he : Fix e A) (w : List V) : span A (w.map e) = image e (span A w) := by
  rw [image_span, he.image]

lemma Dense.pull (he : Fix e A) (he' : image e B = C) (h : Dense A C (w.map e)) : Dense A B w := by
  constructor
  · rw [← image_le_image (e:=e), he', ← span_map he]
    exact h.full
  · intro u t
    rw [← image_le_image (e:=e), he', ← span_map he]
    exact h.faces (t.map _)

lemma Invariant.compare (h : Invariant A C f) {d : V ≃ₗ[F] V}
    (he : Fix e A) (he' : image e B = C)
    (hd : Fix d A) (hd' : image d B = C) (hw : Valid A B w) :
    f (w.map e) = f (w.map d) := by
  have t := h (hd.symm.trans he) (by rw [image_trans, image_symm_eq hd', he']) ((valid_map hd hd').mpr hw)
  rwa [map_trans, map_symm_map] at t

def pull (e : V ≃ₗ[F] V) : (List V → ℚ) →ₗ[ℚ] (List V → ℚ) where
  toFun f w := f (w.map e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Reduced.pull (h : Reduced A C f) (he : Fix e A) (he' : image e B = C) :
    Reduced A B (RankSlope.pull e f) := by
  refine ⟨?_, h.alt.map e, ?_⟩
  · intro d hd hd' w hw
    change f _ = f _
    rw [← map_trans]
    exact h.inv.compare (hd.trans he) (by rw [image_trans, hd', he']) he he' hw
  · intro w hw n
    exact Dense.pull he he' (h.support ((valid_map he he').mpr hw) n)

namespace Primitive

def red (A B : Submodule F V) : Submodule ℚ (List V → ℚ) where
  carrier := { f | Reduced A B f }
  zero_mem' := ⟨fun _ _ _ _ _ ↦ rfl, Altern.zero, fun _ _ n ↦ (n rfl).elim⟩
  add_mem' := by
    rintro f g (hf : Reduced A B f) (hg : Reduced A B g)
    refine ⟨hf.inv.add hg.inv, hf.alt.add hg.alt, ?_⟩
    intro w hw n
    by_cases e : f w = 0
    · apply hg.support hw
      rwa [Pi.add_apply, e, zero_add] at n
    exact hf.support hw e
  smul_mem' := by
    rintro c f (hf : Reduced A B f)
    refine ⟨fun _ he he' _ hw ↦ congrArg (c * ·) (hf.inv he he' hw), hf.alt.mul c, ?_⟩
    intro w hw n
    exact hf.support hw (fun e ↦ n (by rw [Pi.smul_apply, e, smul_zero]))

lemma inv_exists {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℚ X] [Module ℚ Y]
    (L : X →ₗ[ℚ] Y) : ∃ G : Y →ₗ[ℚ] X, ∀ x, L (G (L x)) = L x := by
  obtain ⟨g,h⟩ := L.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨G,e⟩ := g.exists_extend
  refine ⟨G, fun x ↦ ?_⟩
  rw [← e] at h
  exact congrArg Subtype.val (LinearMap.congr_fun h (L.rangeRestrict x))

structure Splits (A B : Submodule F V) (k : ℕ) (S : (List V → ℚ) →ₗ[ℚ] (List V → ℚ)) : Prop where
  red : ∀ f, Reduced A B (S f)
  congr : ∀ ⦃f g⦄, At A B k f g → S f = S g
  split : ∀ ⦃f⦄, Reduced A B f → At A B k (δ (S (δ f))) (δ f)

lemma exists_split (A B : Submodule F V) (k : ℕ) : ∃ S, Splits A B k S := by
  let X := {w : List V // Valid A B w ∧ w.length = k} → ℚ
  let r : (List V → ℚ) →ₗ[ℚ] X := ⟨⟨fun f w ↦ f w.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L : red A B →ₗ[ℚ] X :=
    { toFun := fun f ↦ r (δ f)
      map_add' := fun f g ↦ funext fun _ ↦ δ_add f.val g.val _
      map_smul' := fun c f ↦ funext fun _ ↦ δ_mul f.val c _ }
  obtain ⟨G,hG⟩ := inv_exists L
  refine ⟨(red A B).subtype ∘ₗ G ∘ₗ r, fun f ↦ (G (r f)).property, ?_, ?_⟩
  · intro f g h
    have e : r f = r g := funext fun w ↦ h w.property.1 w.property.2
    simp only [LinearMap.comp_apply, e]
  · intro f hf w hw l
    exact congrFun (hG ⟨f,hf⟩) ⟨w,hw,l⟩

variable {S : (List V → ℚ) →ₗ[ℚ] (List V → ℚ)}

lemma transport (h : Splits A C k S) (he : Fix e A) (he' : image e B = C) :
    Splits A B k (pull e ∘ₗ S ∘ₗ pull e.symm) := by
  have rev := image_symm_eq he'
  constructor
  · exact fun f ↦ (h.red _).pull he he'
  · intro f g eq
    simp only [LinearMap.comp_apply]
    exact congrArg _ (h.congr fun _ hw l ↦
      eq ((valid_map he.symm rev).mpr hw) (by simp [l]))
  · intro f hf w hw l
    have t := h.split (hf.pull he.symm rev) ((valid_map he he').mpr hw) (by simp [l])
    have c : pull e.symm (δ f) = δ (pull e.symm f) := funext (δ_map f _)
    rw [← c] at t
    change δ _ _ = δ f _ at t
    rw [map_symm_map, δ_map] at t
    exact t

def reaches (A B C : Submodule F V) : Prop := ∃ e, Fix e A ∧ image e B = C

def base (A B : Submodule F V) : Submodule F V := epsilon (reaches A B)

lemma base_reach (A B : Submodule F V) : reaches A B (base A B) :=
  epsilon_spec ⟨_, _, Fix.refl A, image_refl B⟩

lemma reaches_of (he : Fix e A) (he' : image e B = C) (h : reaches A C D) : reaches A B D := by
  obtain ⟨d,hd,hd'⟩ := h
  exact ⟨_, he.trans hd, by rw [image_trans, he', hd']⟩

lemma base_eq (he : Fix e A) (he' : image e B = C) : base A B = base A C := by
  have eq : reaches A B = reaches A C := funext fun _ ↦ propext
    ⟨reaches_of he.symm (image_symm_eq he'), reaches_of he he'⟩
  simp only [base, eq]

def toBase (A B : Submodule F V) : V ≃ₗ[F] V := (base_reach A B).choose

lemma toBase_ok (A B : Submodule F V) :
    Fix (toBase A B) A ∧ image (toBase A B) B = base A B := (base_reach A B).choose_spec

def seed (A B : Submodule F V) (k : ℕ) := (exists_split A B k).choose

lemma seed_ok (A B : Submodule F V) (k : ℕ) : Splits A B k (seed A B k) :=
  (exists_split A B k).choose_spec

end Primitive

open Primitive

/-- Linear choice of primitive, attempting to solve in degree k among reduced cochains.
Made natural across intervals (for invariant inputs) by a choice per orbit of B. -/
def liftCob (A B : Submodule F V) (k : ℕ) : (List V → ℚ) →ₗ[ℚ] (List V → ℚ) :=
  pull (toBase A B) ∘ₗ seed A (base A B) k ∘ₗ pull (toBase A B).symm

lemma lift_ok (A B : Submodule F V) (k : ℕ) : Splits A B k (liftCob A B k) :=
  transport (seed_ok ..) (toBase_ok A B).1 (toBase_ok A B).2

lemma lift_zero (h : At A B k f 0) : liftCob A B k f = 0 :=
  ((lift_ok ..).congr h).trans (map_zero _)

lemma lift_natural (k : ℕ) (he : Fix e A) (he' : image e B = C) (hf : Invariant A B f)
    (eq : ∀ ⦃u⦄, Valid A B u → g (u.map e) = f u) (hw : Valid A B w) :
    liftCob A C k g (w.map e) = liftCob A B k f w := by
  obtain ⟨hb,hb'⟩ := toBase_ok A B
  obtain ⟨hc,hc'⟩ := toBase_ok A C
  rw [← base_eq he he'] at hc'
  have s := seed_ok A (base A B) k
  have hx := he.trans hc
  have hx' : image (e.trans (toBase A C)) B = base A B := by rw [image_trans, he', hc']
  have same : At A (base A B) k (pull (toBase A C).symm g) (pull (toBase A B).symm f) := by
    intro u hu _
    have t := hf.compare hx.symm (image_symm_eq hx') hb.symm (image_symm_eq hb') hu
    rw [← eq ((valid_map hx.symm (image_symm_eq hx')).mpr hu)] at t
    rw [show (e.trans (toBase A C)).symm = (toBase A C).symm.trans e.symm from rfl,
        map_trans, map_map_symm] at t
    exact t
  change seed _ _ _ (pull _ g) ((w.map e).map _) =
    seed _ _ _ (pull _ f) (w.map _)
  rw [← base_eq he he', s.congr same, ← map_trans]
  exact (s.red _).inv.compare hx hx' hb hb' hw

/-- The residual obstruction seen at a given word. -/
def residual (A B : Submodule F V) (w : List V) : (List V → ℚ) →ₗ[ℚ] ℚ where
  toFun f := f w - δ (liftCob A B w.length f) w
  map_add' f g := by
    rw [Pi.add_apply, map_add]
    rw [show δ (_ + _) w = _ from δ_add _ _ _]
    abel
  map_smul' c f := by
    rw [Pi.smul_apply, map_smul, δ_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]

lemma residual_eq : residual A B w f = 0 ↔ δ (liftCob A B w.length f) w = f w :=
  sub_eq_zero.trans eq_comm

lemma residual_congr (hw : Valid A B w) (h : At A B w.length f g) :
    residual A B w f = residual A B w g :=
  congrArg₂ (· - ·) (h hw rfl) (congrArg (δ · w) ((lift_ok ..).congr h))

lemma residual_zero (hw : Valid A B w) (h : At A B w.length f 0) :
    residual A B w f = 0 := (residual_congr hw h).trans (map_zero _)

lemma residual_δ (hw : Valid A B w) (h : Reduced A B f) :
    residual A B w (δ f) = 0 := residual_eq.mpr ((lift_ok ..).split h hw rfl)

lemma Vanishes.residual_zero [FiniteDimensional F V] (hAB : A ≤ B)
    (h : Vanishes A B w.length) (hw : Valid A B w) (hf : Reduced A B f)
    (hc : ClosedAt A B w.length f) : residual A B w f = 0 := by
  obtain ⟨g,hg,e⟩ := h.reduced hAB hf hc
  rw [← residual_congr hw e, residual_δ hw hg]

lemma δ_functional {X Y : Type*} (R : (X → ℚ) →ₗ[ℚ] ℚ) (a : List Y → X → ℚ) (u : List Y) :
    δ (fun v ↦ R (a v)) u = R (fun x ↦ δ (fun v ↦ a v x) u) := by
  induction u generalizing a with
  | nil =>
    simp only [δ_nil]
    exact (map_zero R).symm
  | cons y u ih =>
    simp only [δ_cons]
    rw [ih, ← map_sub]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
