module

public import OAI.NumberTheory.BSD.C08.Induce.Seed
import OAI.NumberTheory.BSD.C07.Profile.Rename
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Cat.Grid.Complete

/-!
# Inducing codes: PP and functoriality

* Functoriality of induced cuts for morphisms of the family or of
  the code.
* PP operations (and spectators on right) on bags, via meet
  preservation and clear preservation.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Induce.Ready
open AC
open scoped Gates

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {x : RDiag A pr} {G : PhaseGroup}
  {M : Masks x G} {R : Rot V G}

variable [Gates] [A.Ambient] [R.Rich]
  {C : A.Bundle} {X Y : C.Cut}
  {B : Box} {K : SlotKey G} {P Q : Profile G}
  (d : Ready M R)
include d

-- Uniform hypotheses.
set_option linter.unusedSectionVars false

variable {D : A.Bundle} {Z : D.Cut}

/-! ### Functoriality -/

section

variable {y : RDiag A pr} {N : Masks y G}

theorem extend_arrow (hx : R.Code C X) (e : Ready N R) (hz : R.Code D Z)
    (f : x.rten C ⟶ᴰ y.rten D)
    (ht : ∀ w, (f.tape w).fiber.map (M.tapeLift R w C X) ≤ N.tapeLift R w D Z)
    (v : RV) :
    (f.app v).fiber.map (M.liftRF R C X v) ≤ N.liftRF R D Z v := by
  rcases v with ⟨_ | B, w⟩
  · exact ht w
  change (f.slot B w).fiber.map (M.hat ..) ≤ N.hat ..
  rw [M.hat_def, N.hat_def]
  refine (d.growing hx B).natural_map_le (e.growing hz B) (f.slot B)
    (fun p _ _ h => f.natural (.rad _ ⟨p, h⟩)) (fun b => ?_) w
  have sq : f.slot B b ∘ᵦ (x.rten C).eval B b = (y.rten D).eval B b ∘ᵦ f.tape b :=
    f.natural (.eval B b)
  rw [Masks.played, ← Obj.Hom.comp_map, ← Bundle.Hom.comp_fiber, sq,
    Bundle.Hom.comp_fiber, Obj.Hom.comp_map]
  exact Obj.Hom.map_mono _ (ht b)

public theorem morphism (e : Ready N R)
    {f : x ⟶ᴰ y} (hf : M.Respects N f) (hx : R.Code C X) (v : RV) :
    ((f.rten C.id).app v).fiber.map (M.liftRF R C X v) ≤ N.liftRF R C X v := by
  refine d.extend_arrow hx e hx _ (fun w => ?_) v
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · exact (Obj.Hom.gc _ _ _).mpr (d.tinyTape hr.symm w _ _).le
  rcases y.rho_nonneg.eq_or_lt with hs | hs
  · exact (e.tinyTape hs.symm w _ _).le
  rw [M.tapeLift_def, N.tapeLift_def]
  exact (d.masks.kernel hr).map_Γ_le_tape (e.masks.kernel hs) (f.tape w).fiber
    ⟨1, zero_lt_one, fun P _ _ => hf.map_tapeKer_le w P⟩ hx.core

end

theorem arrow (hx : R.Code C X) (hz : R.Code D Z)
    (f : C ⟶ᵦ D) (h : f.fiber.map X ≤ Z) (v : RV) :
    ((x.obj v).id ⊗ₕᵦ f).fiber.map (M.liftRF R C X v) ≤ M.liftRF R D Z v := by
  refine d.extend_arrow hx d hz (x.id.rten f) (fun w => ?_) v
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · exact (d.tinyTape hr.symm w _ _).le
  rw [M.tapeLift_def, M.tapeLift_def, Obj.Hom.gc]
  have g := d.masks.kernel hr
  exact (g.Γ_mono w hx.core (hz.core.comap f hx.neutral) ((Obj.Hom.gc _ _ _).mp h)).trans_eq
    (g.Γ_comap w f hx.neutral hz.core)

public theorem mono (hx : R.Code C X) (hy : R.Code C Y) (h : X ≤ Y) (v : RV) :
    M.liftRF R C X v ≤ M.liftRF R C Y v := by
  simpa using d.arrow hx hy C.id (by simpa using h) v

theorem mono_hat (hx : R.Code C X) (hy : R.Code C Y) (h : X ≤ Y) (B : Box) (w : ℝ) :
    M.hat R B w C X ≤ M.hat R B w C Y :=
  d.mono hx hy h (.slot B w)

/-! ### Join preservation -/

theorem sup_hat (hx : R.Code C X) (hy : R.Code C Y) (B : Box) (w : ℝ) :
    M.hat R B w C (X ⊔ Y) = M.hat R B w C X ⊔ M.hat R B w C Y := by
  have r : ∀ z, len (R.tr C X z ⊓ R.tr C Y z) = len (X ⊓ Y) := fun z => by
    rw [← hx.core.tr_inf hy.core, (hx.core.inf hy.core).len_tr]
  have h := Masks.Mesh.rank_le d.masks.toBase (d.mesh B)
    ((d.meshLeak hx B w).inf (d.meshLeak hy B w)) r ⊤
  rw [Obj.rect_left, Obj.Cut.top_tens_top, inf_top_eq] at h
  change _ ≤ (x.slot B w).rank * _ at h
  symm
  apply eq_of_len (sup_le (d.mono_hat hx (hx.sup hy) le_sup_left B w)
    (d.mono_hat hy (hx.sup hy) le_sup_right B w))
  refine le_of_add_le_add_left (a := len (M.hat R B w C X ⊓ M.hat R B w C Y)) ?_
  rw [len_val (M.hat R B w C X) (M.hat R B w C Y), d.length hx, d.length hy,
    d.length (hx.sup hy), ← mul_add, ← len_val, mul_add]
  exact add_le_add_left h _

omit d in
theorem cylinder {L T : A.Bundle} (f : L ⟶ᵦ T) (hf : Function.Surjective f.fiber)
    (Y : C.Cut) :
    (f ⊗ₕᵦ C.id).fiber.map (⊤ ⊗ₛ Y) = ⊤ ⊗ₛ Y := by
  rw [Bundle.Hom.tens_fiber, Bundle.id_fiber, Obj.Hom.map_tens, Obj.Hom.id_map,
    Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hf]

theorem clear_hat (hy : C.Clear Y) (B : Box) (w : ℝ) :
    M.hat R B w C Y = ⊤ ⊗ₛ Y := by
  obtain ⟨p⟩ := V.exists_prime
  rw [M.hat_def]
  have g := d.growing (R.code_clear hy) B
  refine tendsto_nhds_unique_of_eventuallyEq (g.tendsto_earlier p w) tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop w, eventually_ge_atTop B.m] with b hb high
  have t : M.tapeLift R b C Y = ⊤ ⊗ₛ Y := by
    rcases x.rho_nonneg.eq_or_lt with hr | hr
    · exact d.tinyTape hr.symm b _ _
    rw [M.tapeLift_def]
    exact (d.masks.kernel hr).Γ_clear b hy
  have e : M.played R B C Y b = ((x.rten C).srad B p hb).fiber.map (⊤ ⊗ₛ Y) := by
    rw [Masks.played, t]
    exact (cylinder _ (d.full.eval_fiber_surjective high) Y).trans
      (cylinder _ (d.full.sharp B p hb).bijective.2 Y).symm
  rw [BDiag.earlier_of_le _ _ _ hb, e]
  exact Obj.Hom.comap_map_of_injective (g.bij p hb).1 _

/-! ### Right spectator -/

def watch (D : A.Bundle) {L : A.Bundle} (X : (L ⊗ᵦ C).Cut) : (L ⊗ᵦ C ⊗ᵦ D).Cut :=
  (Obj.assoc _ _ _).hom.map (X ⊗ₛ ⊤)

omit d in
theorem watch_nat (D : A.Bundle) {L T : A.Bundle} (f : L ⟶ᵦ T) (X : (L ⊗ᵦ C).Cut) :
    (f ⊗ₕᵦ (C ⊗ᵦ D).id).fiber.map (watch D X) = watch D ((f ⊗ₕᵦ C.id).fiber.map X) := by
  rw [watch, watch, ← Obj.Hom.comp_map, Bundle.Hom.tens_fiber, Bundle.id_fiber,
    show (C ⊗ᵦ D).fiber.id = _ from (Obj.id_tens_id C.fiber D.fiber).symm,
    ← Obj.assoc_nat, Obj.Hom.comp_map, Obj.Hom.map_tens, Obj.Hom.id_map, Bundle.Hom.tens_fiber,
    Bundle.id_fiber]

theorem watch_hat (hx : R.Code C X) (h : D.Neutral) (B : Box) (w : ℝ) :
    M.hat R B w (C ⊗ᵦ D) (X ⊗ₛ ⊤) = watch D (M.hat R B w C X) := by
  rw [M.hat_def, M.hat_def]
  symm
  refine (d.growing hx B).natural (d.growing (hx.tens (R.code_top h)) B)
    (fun _ => watch D) (fun p _ _ e => watch_nat D (x.srad B p e)) (fun b => ?_) w ?_
  · have t : M.tapeLift R b (C ⊗ᵦ D) (X ⊗ₛ ⊤) = watch D (M.tapeLift R b C X) := by
      rcases x.rho_nonneg.eq_or_lt with hr | hr
      · exact d.tinyTape hr.symm b _ _
      rw [M.tapeLift_def, M.tapeLift_def]
      exact (d.masks.kernel hr).Γ_cyl b hx.core h
    rw [Masks.played, Masks.played, t]
    exact (watch_nat D (x.eval B b) _).symm
  · exact (Obj.Hom.continuous_map _).comp (Obj.Cut.continuous_tens continuous_id continuous_const)

/-! ### Bag operations -/

variable (k : M.BagGood B K)
include k

public theorem bag_spectator (hx : R.Code C X) (h : D.Neutral) (w : ℝ) :
    M.liftBag R B K w (C ⊗ᵦ D) (X ⊗ₛ ⊤) =
      (Obj.assoc _ _ _).hom.map (M.liftBag R B K w C X ⊗ₛ ⊤) := by
  rw [← M.map_hat, ← M.map_hat, d.watch_hat hx h]
  exact watch_nat ..

public theorem bag_sup (hx : R.Code C X) (hy : R.Code C Y) (w : ℝ) :
    M.liftBag R B K w C (X ⊔ Y) = M.liftBag R B K w C X ⊔ M.liftBag R B K w C Y := by
  rw [← M.map_hat, ← M.map_hat, ← M.map_hat, d.sup_hat hx hy, Obj.Hom.map_sup]

public theorem bag_clear (hy : C.Clear Y) (w : ℝ) :
    M.liftBag R B K w C Y = ⊤ ⊗ₛ Y := by
  rw [← M.map_hat, d.clear_hat hy]
  exact cylinder _ (M.bagProj_fiber_surjective B K w) _

public theorem bag_mono (hx : R.Code C X) (hy : R.Code C Y) (h : X ≤ Y) (w : ℝ) :
    M.liftBag R B K w C X ≤ M.liftBag R B K w C Y := by
  rw [← M.map_hat, ← M.map_hat]
  exact Obj.Hom.map_mono _ (d.mono_hat hx hy h B w)

public theorem bag_rank (w : ℝ) :
    (M.bag B K w).rank = x.rho * (K.profile B).mass :=
  ((d.masks.bagLaw k).rank_law w).trans (d.masks.rho_mul_mass _)

public theorem bag_mass (w v : ℝ) :
    (M.bag B K v).mass = (M.bag B K w).mass + (v - w) * (x.rho * (K.profile B).comass) := by
  rw [(d.masks.bagLaw k).mass_law w v, d.masks.rho_mul_comass]

public theorem bag_ker (C : A.Bundle) (w : ℝ) :
    (M.bagProj B K w ⊗ₕᵦ C.id).fiber.ker = M.slotKer B w (K.profile B) ⊗ₛ ⊤ := by
  rw [Bundle.Hom.tens_fiber, Bundle.id_fiber,
    Obj.Hom.ker_tens_id_of_flat _ C.fiber.flat, (d.masks.bagLaw k).ker_bagProj]

public theorem bag_length (hy : R.Code C Y) (w : ℝ) :
    len (M.liftBag R B K w C Y) = (M.bag B K w).rank * len Y := by
  rw [← M.map_hat, Obj.Hom.len_map, d.bag_ker k, gap_eq, d.balanced hy w k.le, d.length hy,
    ← sub_mul, d.colen w k.le, d.bag_rank k]

public theorem bag_inf (hx : R.Code C X) (hy : R.Code C Y) (w : ℝ) :
    M.liftBag R B K w C (X ⊓ Y) = M.liftBag R B K w C X ⊓ M.liftBag R B K w C Y := by
  apply eq_of_len_eq (le_inf (d.bag_mono k (hx.inf hy) hx inf_le_left w)
    (d.bag_mono k (hx.inf hy) hy inf_le_right w))
  apply add_right_cancel (b := len (M.liftBag R B K w C X ⊔ M.liftBag R B K w C Y))
  rw [len_val, ← d.bag_sup k hx hy, d.bag_length k hx, d.bag_length k hy,
    d.bag_length k (hx.sup hy), d.bag_length k (hx.inf hy), ← mul_add, len_val, mul_add]

theorem bag_gap (hx : R.Code C X) (hy : R.Code C Y) (w : ℝ) :
    gap (M.liftBag R B K w C X) (M.liftBag R B K w C Y) = (M.bag B K w).rank * gap X Y := by
  rw [gap_eq, gap_eq, ← d.bag_inf k hx hy, d.bag_length k hx, d.bag_length k (hx.inf hy), mul_sub]

public theorem bag_distance (hx : R.Code C X) (hy : R.Code C Y) (w : ℝ) :
    dist (M.liftBag R B K w C X) (M.liftBag R B K w C Y) = (M.bag B K w).rank * dist X Y := by
  rw [dist_eq_d1, d1_eq, dist_eq_d1, d1_eq, d.bag_gap k hx hy, d.bag_gap k hy hx, mul_add]

public theorem bag_rad (hy : R.Code C Y) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (M.brad B K p h ⊗ₕᵦ C.id).fiber.map (M.liftBag R B K a C Y) = M.liftBag R B K b C Y := by
  rw [← M.map_hat, ← M.map_hat, ← Obj.Hom.comp_map, ← Bundle.Hom.comp_fiber,
    ← Bundle.Hom.tens_comp, ← (d.masks.bagLaw k).bagProj_rad, Bundle.Hom.tens_comp,
    Bundle.Hom.comp_fiber, Obj.Hom.comp_map]
  rw [← d.rad hy B p h]; rfl

theorem bag_arrow (hx : R.Code C X) (hz : R.Code D Z) (f : C ⟶ᵦ D)
    (h : f.fiber.map X ≤ Z) (w : ℝ) :
    ((M.bag B K w).id ⊗ₕᵦ f).fiber.map (M.liftBag R B K w C X) ≤ M.liftBag R B K w D Z := by
  have e : (M.bagProj B K w ⊗ₕᵦ D.id) ∘ᵦ ((x.slot B w).id ⊗ₕᵦ f) =
      ((M.bag B K w).id ⊗ₕᵦ f) ∘ᵦ (M.bagProj B K w ⊗ₕᵦ C.id) := by
    simp only [← Bundle.Hom.tens_comp, Bundle.Hom.comp_id, Bundle.Hom.id_comp]
  rw [← M.map_hat, ← M.map_hat, ← Obj.Hom.comp_map, ← Bundle.Hom.comp_fiber, ← e,
    Bundle.Hom.comp_fiber, Obj.Hom.comp_map]
  exact Obj.Hom.map_mono _ (d.arrow hx hz f h (.slot B w))

theorem bag_comap_le (hz : R.Code D Z) (f : C ⟶ᵦ D) (h : C.Neutral) (w : ℝ) :
    M.liftBag R B K w C (f.fiber.comap Z) ≤
      ((M.bag B K w).id ⊗ₕᵦ f).fiber.comap (M.liftBag R B K w D Z) :=
  (Obj.Hom.gc _ _ _).mp (d.bag_arrow k (hz.comap f h) hz f ((Obj.Hom.gc _ _ _).mpr le_rfl) w)

theorem bag_kernel (f : C ⟶ᵦ D) (hc : C.Neutral) (hd : D.Neutral) (w : ℝ) :
    M.liftBag R B K w C (f.fiber.comap ⊥) = ((M.bag B K w).id ⊗ₕᵦ f).fiber.ker := by
  have hb : D.Clear ⊥ := ⟨hd, D.deg_bot⟩
  have hz := R.code_clear hb
  have e := d.bag_comap_le k hz f hc w
  rw [d.bag_clear k hb, Obj.Cut.tens_bot] at e
  refine eq_of_len_eq ?_ ?_
  · exact e
  rw [d.bag_length k (hz.comap f hc), Bundle.Hom.tens_fiber, Bundle.id_fiber,
    Obj.Hom.ker_id_tens_of_flat _ (Obj.flat _), Obj.Cut.len_tens, Obj.Hom.comap_bot]
  rfl

public theorem bag_map (hx : R.Code C X) (f : C ⟶ᵦ D) (h : D.Neutral) (w : ℝ) :
    M.liftBag R B K w D (f.fiber.map X) =
      ((M.bag B K w).id ⊗ₕᵦ f).fiber.map (M.liftBag R B K w C X) := by
  symm
  apply eq_of_len_eq (d.bag_arrow k hx (hx.map f h) f le_rfl w)
  rw [d.bag_length k (hx.map f h), Obj.Hom.len_map, Obj.Hom.len_map,
    ← d.bag_kernel k f hx.neutral h, d.bag_gap k hx ((R.code_bot h).comap f hx.neutral),
    Obj.Hom.comap_bot]

theorem bag_top (h : C.Neutral) (w : ℝ) :
    M.liftBag R B K w C ⊤ = ⊤ := by
  have ht : C.Clear ⊤ := ⟨h, by simp [h.1]⟩
  rw [d.bag_clear k ht, Obj.Cut.top_tens_top]

public theorem bag_comap (hz : R.Code D Z) (f : C ⟶ᵦ D) (h : C.Neutral) (w : ℝ) :
    M.liftBag R B K w C (f.fiber.comap Z) =
      ((M.bag B K w).id ⊗ₕᵦ f).fiber.comap (M.liftBag R B K w D Z) := by
  have ht := R.code_top h
  have e : gap (M.liftBag R B K w C ⊤) (M.liftBag R B K w C (f.fiber.comap Z)) =
      gap (M.liftBag R B K w C ⊤)
        (((M.bag B K w).id ⊗ₕᵦ f).fiber.comap (M.liftBag R B K w D Z)) := by
    rw [← Obj.Hom.gap_map, ← d.bag_map k ht f hz.neutral,
      d.bag_gap k ht (hz.comap f h), d.bag_gap k (ht.map f hz.neutral) hz, Obj.Hom.gap_map]
  rw [d.bag_top k h, gap_eq, gap_eq, top_inf_eq, top_inf_eq] at e
  exact eq_of_len_eq (d.bag_comap_le k hz f h w) (sub_right_injective e)

public theorem bag_prod (hx : R.Code C X) (hz : R.Code D Z) (w : ℝ) :
    M.liftBag R B K w (C ×ᵦ D) (X.prod Z) =
      (Obj.tensProd _ _ _).hom.comap
        ((M.liftBag R B K w C X).prod (M.liftBag R B K w D Z)) := by
  have n := hx.neutral.prod hz.neutral
  rw [show X.prod Z = (C.fst D).fiber.comap X ⊓ (C.snd D).fiber.comap Z from rfl,
    d.bag_inf k (hx.comap _ n) (hz.comap _ n),
    d.bag_comap k hx _ n, d.bag_comap k hz _ n,
    Obj.Cut.prod, Obj.Hom.comap_inf, ← Obj.Hom.comp_comap, ← Obj.Hom.comp_comap]
  rfl

end OAI.NumberTheory.BSD.Induce.Ready
