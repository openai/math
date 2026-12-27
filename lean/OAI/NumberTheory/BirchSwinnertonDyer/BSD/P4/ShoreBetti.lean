module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm

/-! # Betti realization of calm arrows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


open P2 Wide

namespace Tide.Port

variable {V : Type} [Nontrivial V] {C : Type*} [Category* C] [Preadditive C]
variable {X : Tide V C} {o : V} (P : X.Port o)

lemma beta_strict (q) : (P.beta q).StrictIso :=
  ⟨P.fits q,P.regular q⟩

instance (q) : IsIso (P.beta q) := (P.beta_strict q).isIso

end Tide.Port

namespace Calm

variable {R : Realization} {X Y Z : Calm R}

def transported (f : X ⟶ Y) (q : ℝ) : X.port.B ⟶ Y.port.B :=
  inv (X.port.beta q) ≫ (f.app q).localMap _ ≫ Y.port.beta q

def Hom.betti (f : X ⟶ Y) : X.port.B ⟶ Y.port.B :=
  transported f 0


private lemma transported_eq (f : X ⟶ Y) {q r} (h : q ≤ r) :
    transported f q = transported f r := by
  rw [transported, transported, IsIso.inv_comp_eq]
  conv_rhs => rw [← X.port.comm h, Category.assoc, IsIso.hom_inv_id_assoc,
    ← Category.assoc, ← Wide.Hom.localMap_comp, Tide.Hom.comm,
    Wide.Hom.localMap_comp, Category.assoc, Tide.Port.comm]

@[reassoc] lemma beta_betti (f : X ⟶ Y) (q) :
    X.port.beta q ≫ f.betti = (f.app q).localMap _ ≫ Y.port.beta q := by
  rw [Hom.betti, transported_eq f (le_max_left 0 q),
    ← transported_eq f (le_max_right 0 q), transported, IsIso.hom_inv_id_assoc]

@[simp] lemma id_betti (X : Calm R) : Hom.betti (𝟙 X) = 𝟙 _ := by
  rw [← cancel_epi (X.port.beta 0), beta_betti]; simp [Hom.app]

@[simp] lemma comp_betti (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).betti = f.betti ≫ g.betti := by
  rw [← cancel_epi (X.port.beta 0), beta_betti, beta_betti_assoc, beta_betti,
    ← Category.assoc, ← Wide.Hom.localMap_comp]; rfl

@[simp] lemma add_betti (f g : X ⟶ Y) :
    (f+g).betti = f.betti + g.betti := by
  rw [← cancel_epi (X.port.beta 0), beta_betti, Preadditive.comp_add, beta_betti, beta_betti,
    ← Preadditive.add_comp, ← Wide.Hom.localMap_add]; rfl

lemma ext_betti {f g : X ⟶ Y} (e : f.betti = g.betti) : f = g := by
  refine ext <| Tide.hom_ext (fun q => Wide.Hom.ext_local _ _ (.infinite ()) ?_)
  change (f.app q).localMap _ = (g.app q).localMap _
  rw [← cancel_mono (Y.port.beta q), ← beta_betti, ← beta_betti, e]

@[instance_reducible] def betti (R : Realization) :
    Calm R ⥤ Band (Log.Raw R.A) where
  obj X := X.port.B
  map f := f.betti
  map_id := id_betti
  map_comp := comp_betti

instance (R : Realization) : (betti R).Additive where
  map_add := add_betti _ _

instance (R : Realization) : (betti R).Faithful where
  map_injective := ext_betti

lemma ext_app {f g : X ⟶ Y} (q) (e : f.app q = g.app q) : f = g := by
  apply ext_betti
  rw [← cancel_epi (X.port.beta q), beta_betti, beta_betti, e]

lemma betti_allows (f : X ⟶ Y) (q) (k l : ℝ) :
    f.betti.Allows k l ↔ ((f.app q).localMap (.infinite ())).Allows k l := by
  constructor
  · intro h
    have a := (((X.port.fits q).refl k).comp h).comp ((Y.port.beta_strict q).inv_fits.refl l)
    rwa [beta_betti,Category.assoc,IsIso.hom_inv_id,Category.comp_id] at a
  · intro h
    have a := ((X.port.beta_strict q).inv_fits.refl k).comp (h.comp ((Y.port.fits q).refl l))
    rwa [← beta_betti, IsIso.inv_hom_id_assoc] at a


lemma Fits.betti {f : X ⟶ Y} {a} (h : Fits f a) :
    f.betti.Fits (Toll.shift (a (.infinite ()))) :=
  fun _ => (betti_allows f 0 ..).mpr (h 0 _ _)

@[reassoc]
theorem betaBand_betti (f : X ⟶ Y) (q) {k l k' l' : ℝ}
    (hk : f.betti.Allows k k') (hl : f.betti.Allows l l') :
    X.port.betaBand q k l ≫ f.betti.app hk hl =
      ((f.app q).localMap _).app ((betti_allows f q ..).mp hk)
        ((betti_allows f q ..).mp hl) ≫ Y.port.betaBand q k' l' := by
  rw [Tide.Port.betaBand,Tide.Port.betaBand,Band.Hom.app_app,Band.Hom.app_app]
  exact Band.Hom.congr_app (beta_betti _ _) ..

/-- Betti tameness: transport at log cutoff chosen to keep
inverse comparison in the short regime. -/
theorem betti_tame {I : Type} {u : I → ℝ} {X Y : I → Calm R}
    {f : ∀ i, X i ⟶ Y i}
    (hx : Tame u X) (hy : Tame u Y) (hf : Steady u (fun i => (f i).tide)) :
    Band.MapTame R.W.tameA u (fun i => (f i).betti) := by
  intro J w r e
  refine ⟨?_⟩
  intro k l k' l' mk ml mk' ml' hk hl

  let q := fun i => ell (l i - k i)
  have mq : Poly w q := (ml.sub mk).ell
  have len : Poly w (fun i => max (l i - k i) 0 / Real.exp (q i)) := by
    refine (Poly.const w 1).of_le' fun i => ?_
    rw [abs_of_nonneg (by positivity), div_le_one (Real.exp_pos _), exp_ell]
    exact max_le (by linarith [le_abs_self (l i - k i)]) (by positivity)
  have h₁ := (hx r e).inv mq mk ml len
  have h₂ := ((hf w r e mq).here.localMap
    (v := fun _ => .infinite ()) (.const ..)).app mk ml mk' ml'
    (fun i => (betti_allows _ _ _ _).mp (hk i))
    (fun i => (betti_allows _ _ _ _).mp (hl i))
  have h₃ := ((hy r e).beta mq).app mk' ml' mk' ml'
    (fun i => ((Y (r i)).port.fits (q i)).refl _)
    (fun i => ((Y (r i)).port.fits (q i)).refl _)
  exact (h₁.comp (h₂.comp h₃)).congr fun i =>
    ((IsIso.eq_inv_comp _).mpr (betaBand_betti (f (r i)) (q i) (hk i) (hl i))).symm

theorem Hom.betti_tame (f : X ⟶ Y) :
    Band.MapTame R.W.tameA (0 : Unit → ℝ) (fun _ => f.betti) :=
  Calm.betti_tame (f := fun _ => f) X.tame Y.tame f.steady

theorem Good.betti {I : Type} {u : I → ℝ} {X Y : I → Calm R}
    {f : ∀ i, X i ⟶ Y i} {a} (h : Good u f a) :
    Band.MapTame R.W.tameA u (fun i => (f i).betti) :=
  betti_tame h.source h.target h.steady


@[instance_reducible] def eval (R : Realization) (q : ℝ) :
    Calm R ⥤ Wide (Place ℚ) (Log.Raw R.A) where
  obj X := X.X q
  map f := f.app q
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : Realization) (q : ℝ) : (eval R q).Additive where
  map_add := rfl

instance (R : Realization) (q : ℝ) : (eval R q).Faithful where
  map_injective := ext_app q

@[simp] lemma zero_betti : (0 : X ⟶ Y).betti = 0 :=
  (betti R).map_zero X Y

@[simp] lemma neg_betti (f : X ⟶ Y) : (-f).betti = -f.betti :=
  (betti R).map_neg

@[simp] lemma sub_betti (f g : X ⟶ Y) : (f-g).betti = f.betti - g.betti :=
  (betti R).map_sub


lemma sum_betti {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i : X ⟶ Y).betti = ∑ i ∈ s, (f i).betti :=
  (betti R).map_sum f s

lemma id_app (X : Calm R) (q) : Hom.app (𝟙 X) q = 𝟙 _ := rfl

lemma comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (q) :
    (f ≫ g).app q = f.app q ≫ g.app q := rfl

lemma zero_app (q) : (0 : X ⟶ Y).app q = 0 := rfl

lemma add_app (f g : X ⟶ Y) (q) :
    (f + g).app q = f.app q + g.app q := rfl

lemma neg_app (f : X ⟶ Y) (q) : (-f).app q = -f.app q := rfl

lemma sub_app (f g : X ⟶ Y) (q) : (f - g).app q = f.app q - g.app q :=
  (eval R q).map_sub

lemma sum_app {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) (q) :
    (∑ i ∈ s, f i : X ⟶ Y).app q = ∑ i ∈ s, (f i).app q :=
  (eval R q).map_sum f s

end Calm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
