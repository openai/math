module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Fly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PushQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.UnitSlant

/-!
# Ordered unit symbols mod coboundaries

At a finite probe of the kite construction. Let pairs of units vary;
the resulting objects are biadditive in products of units.

These symbols are the input to the inclusion-exclusion formula for the
isogeny calculation.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Roller

open Common Plate Patch Esis Esis.Garden Sing
open CategoryTheory Filter
open scoped Common.Analytic
open Nat (Primes)

variable {A : Type} [CommRing A]

open Scint
open Flies (project project_gal)

section Additivity
variable {k : Type} [Field k] {B : Vista k} {X : QP k}
variable {I J : Type} [Fintype I] [Fintype J]

/-- An additive relation recognized on sufficiently fine canopies.

Compared with adding an additive-group API to the arithmetic classes,
this is convenient particularly with varying twists. -/
structure Adds (c : I → Scint B X A) (d : Scint B X A) : Prop where
  deg (i) : d.deg = (c i).deg
  tw (i) : d.tw = (c i).tw
  reps : ∀ᶠ P : Canopy B X in atTop, ∃ a : I → P.net A,
    (∀ i, (c i).Mark P (a i)) ∧ d.Mark P (∑ i, a i)

namespace Adds

variable {c : I → Scint B X A} {d : Scint B X A}

lemma sends (h : Adds c d) {e : I → GalAbs k → X.B B.emb A}
    (he : ∀ i, (c i).Sends (e i)) : d.Sends (∑ i, e i) := by
  obtain ⟨P, a, m, q⟩ := h.reps.exists
  obtain ⟨P', ⟨u⟩, he'⟩ := (P.eventually_to.and
    (eventually_all.mpr fun i => (he i).align (m i))).exists
  choose b hb using fun i => he' i u
  refine ⟨P', _, ∑ i, b i, q.refine u, DG.deg_sum (fun i _ =>
    h.deg i ▸ (hb i).deg), ?_, fun g => ?_⟩
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (hb i).db)
  · rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply]
    exact Canopy.Reads.sum _ fun i => h.tw i ▸ (hb i).reads g

lemma pair {c' : J → Scint B X A} {d'} (h : Adds c d) (h' : Adds c' d') :
    Adds (fun i : I × J => c i.1 * c' i.2) (d * d') := by
  refine ⟨fun i => congrArg₂ (· + ·) (h.deg i.1) (h'.deg i.2),
    fun i => congrArg₂ (· * ·) (h.tw i.1) (h'.tw i.2), ?_⟩
  filter_upwards [h.reps, h'.reps] with P ⟨a, m, q⟩ ⟨a', m', q'⟩
  refine ⟨_, fun i => (m i.1).mul (m' i.2), ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa using q.mul q'

lemma mul (h : Adds c d) (r : Scint B X A) : Adds (fun i => c i * r) (d*r) := by
  refine ⟨fun i => congrArg₂ (· + ·) (h.deg i) rfl, fun i => congrArg₂ (· * ·) (h.tw i) rfl, ?_⟩
  filter_upwards [h.reps, r.actually] with P ⟨a, m, q⟩ ⟨b, k⟩
  exact ⟨_, fun i => (m i).mul k, by simpa using q.mul k⟩

lemma coeff {T : Type} [CommRing T] (h : Adds c d) (f : A →+* T) :
    Adds (fun i => (c i).coeff f) (d.coeff f) := by
  refine ⟨h.deg, fun i => congrArg (f.toMonoidHom.comp) (h.tw i), ?_⟩
  filter_upwards [h.reps] with P ⟨a, m, q⟩
  exact ⟨_, fun i => (m i).coeff f, by simpa using q.coeff f⟩

variable [CharZero k]

/-- Multiplicative relation gives an additive relation. Indeed we can
multiply even the choices of roots, to get matching Net representatives. -/
lemma product (n : ℕ) [NeZero n]
    {u : I → (X ⟶ QP.gm k)} {v : X ⟶ QP.gm k}
    (hv : ∀ x, (∏ i, gmVal B.emb (B.map (u i) x)) = gmVal B.emb (B.map v x)) :
    Adds (fun i => kum B n (u i)) (kum B n v) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  filter_upwards [eventually_all.mpr fun i => Bud.eventually_nonempty B n (u i)] with P h
  let s := fun i => (h i).some
  refine ⟨_, fun i => (s i).mark, ?_⟩
  have ht (x) : gmVal B.emb (B.map v x)
      = ∏ i, gmVal B.emb (B.map (u i) x) ^ (1:ℤ) := by simpa using (hv x).symm
  simpa using Bud.mark_product (w := fun _ => 1) ht s

end Adds

end Additivity

variable {E : EC ℚ}
variable {p : Primes} {s t : Stair p} {j : ℕ}

section
variable [Algebra ℤ_[p] A]

section
variable (E p)

abbrev Spool (χ : Γ →* A) :=
  (Γ → E.cofShape → A) ⧸ (postLin (E.gear p χ)).range

abbrev slip (χ : Γ →* A) : (Γ → E.cofShape → A) →ₗ[A] Spool E p χ := Submodule.mkQ _

lemma slip_eq (χ : Γ →* A) (u v) :
    slip E p χ u = slip E p χ v ↔ Coin (E.gear p χ) u v := by
  rw [slip, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  constructor
  · rintro ⟨x, e⟩
    exact ⟨x, (sub_eq_iff_eq_add'.mp e.symm)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (add_sub_cancel_left ..).symm⟩

end

def fetched (E : EC ℚ) (A : Type) [CommRing A] :
    E.qp.B Vista.qq.emb A →ₗ[A] E.cofShape → A where
  toFun := E.fetch Vista.qq.emb A
  map_add' := map_add _
  map_smul' _ _ := E.fetch_smul ..

def wheelMap (φ : Pose s E) (j : ℕ) :
    (vine (s.D j) 0).B Vista.qq.emb A →ₗ[A] E.cofShape → A where
  toFun := project φ j A
  map_add' := map_add _
  map_smul' r x :=
    (congrArg (E.fetch Vista.qq.emb A) ((φ.feedsLow j Vista.qq.emb).pour_smul r x)).trans
      (E.fetch_smul Vista.qq.emb r _)

def spoolMap (φ : Pose s E) (χ : Γ →* A) (j : ℕ) :
    (Γ → (vine (s.D j) 0).B Vista.qq.emb A) →ₗ[A] Spool E p χ :=
  (slip E p χ).comp (LinearMap.pi fun σ => (wheelMap φ j).comp (LinearMap.proj σ))

lemma spoolMap_apply (φ : Pose s E) (χ : Γ →* A) (j : ℕ) (e) :
    spoolMap φ χ j e = slip E p χ (fun σ => project φ j A (e σ)) := rfl

end

/-- Coefficient setup at a level: `χ` factors through determinant
labels, and coefficients receive projection from the p-power precision.
-/
structure Rim (s : Stair p) (j : ℕ) (χ : Γ →* A) where
  ρ : ZMod (p.val^j) →+* A
  ν : (ZMod (s.D j))ˣ →* A
  through (σ) : χ σ = ν (cycMod ℚ _ σ)

namespace Rim

variable {χ : Γ →* A} (r : Rim s j χ)

def inflate (d : s.D j ∣ t.D j) : Rim t j χ :=
  ⟨r.ρ, r.ν.comp (ZMod.unitsMap d), through_raise d r.ν r.through⟩

/-- Weight on the components: inverse determinant times
the finite-level character. -/
def wt : (ZMod (s.D j))ˣ →* A :=
  r.ρ.toMonoidHom.comp (s.pitch le_rfl (-1)) * r.ν

def cup (u v : vine (s.D j) 0 ⟶ QP.gm ℚ) : Scint Vista.qq (vine (s.D j) 0) A :=
  (kum _ _ u * kum _ _ v).coeff r.ρ * s.halo Vista.qq r.wt

lemma wt_inflate (d : s.D j ∣ t.D j) :
    (r.inflate d).wt = r.wt.comp (ZMod.unitsMap d) := by
  ext x
  simp only [wt, inflate, MonoidHom.comp_apply, MonoidHom.mul_apply,
    Stair.pitch_apply]
  rw [← MonoidHom.comp_apply (ZMod.unitsMap (s.pitch_dvd le_rfl)), ZMod.unitsMap_comp]

variable [Finite A]

lemma wt_cyc (σ) :
    r.wt (cycMod ℚ _ σ) = ((cycl A σ)⁻¹).val * χ σ := by
  rw [wt, MonoidHom.mul_apply, MonoidHom.comp_apply, Stair.pitch_cyc, zpow_neg_one,
    ← map_inv, ← map_inv, cycl_of_zmod r.ρ (σ⁻¹), r.through σ]
  rfl

lemma tw (u v σ) :
    (r.cup u v).tw σ = (cycl A σ).val * χ σ := by
  rw [cup, tw_mul, tw_coeff, tw_mul, tw_kum, tw_kum, Stair.tw_halo]
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul, r.wt_cyc]
  rw [cycTw_apply]
  change r.ρ _ * r.ρ _ * _ = _
  rw [← cycl_of_zmod r.ρ, mul_assoc, ← mul_assoc _ _ (χ σ), Units.mul_inv, one_mul]

/-- Multiplication factor on pulling to a (higher) level. -/
lemma cup_eq (r' : Rim t j χ) (α : vine (t.D j) 0 ⟶ vine (s.D j) 0) (k : A)
    (wt : ∀ x, r'.wt (phase here x) = k * r.wt (phase here (α.hom.app here x))) (u v) :
    r'.cup (α ≫ u) (α ≫ v) = k • (r.cup u v).pull α := by
  rw [cup, cup, pull_mul, ← coeff_pull, pull_mul, pull_kum, pull_kum,
    Subsingleton.elim r'.ρ r.ρ, ← mul_smul_comm]
  congr 1
  exact (t.ink_halo ..).eq (((s.ink_halo ..).pull α |>.smul k).congr fun x => (wt x).symm)
    (MonoidHom.ext fun σ => (r'.wt_cyc σ).trans (r.wt_cyc σ).symm)

lemma sends (u v) : ∃ e, (r.cup u v).Sends e :=
  sends_vine _ (by simp [cup])

variable [Algebra ℤ_[p] A] (φ : Pose s E)

def symbol (u v) := spoolMap φ χ j (r.sends u v).choose

lemma symbol_of {u v} {e} (he : (r.cup u v).Sends e) :
    r.symbol φ u v = spoolMap φ χ j e := by
  obtain ⟨x, -, h⟩ := (r.sends u v).choose_spec.unique_mod he
  rw [symbol, spoolMap_apply, spoolMap_apply, slip_eq]
  refine ⟨project φ j A x, funext fun σ => ?_⟩
  rw [Pi.add_apply, post, ← sub_eq_iff_eq_add', ← map_sub,
    h, r.tw, map_sub, project_gal]

/-- Biadditivity, in grid form. -/
lemma grid {I J : Type} [Fintype I] [Fintype J]
    (u : I → (vine (s.D j) 0 ⟶ QP.gm ℚ)) (v : J → (vine (s.D j) 0 ⟶ QP.gm ℚ))
    (u₀ v₀ : vine (s.D j) 0 ⟶ QP.gm ℚ)
    (hu : ∀ x, (∏ i, gmVal here ((u i).hom.app here x)) =
      gmVal here (u₀.hom.app here x))
    (hv : ∀ x, (∏ i, gmVal here ((v i).hom.app here x)) =
      gmVal here (v₀.hom.app here x)) :
    ∑ i, ∑ j, r.symbol φ (u i) (v j) = r.symbol φ u₀ v₀ := by
  have had : Adds (fun i : I × J => r.cup (u i.1) (v i.2)) (r.cup u₀ v₀) :=
    ((Adds.product _ hu).pair (Adds.product _ hv) |>.coeff r.ρ).mul _
  have he := had.sends fun i => (r.sends ..).choose_spec
  rw [symbol_of r φ he, map_sum, Fintype.sum_prod_type]
  rfl

/-- Invariance under change preserving labels through the relevant
quotient and preserving the map to E. -/
lemma invariant (α : vine (s.D j) 0 ⟶ vine (s.D j) 0) [IsIso α]
    (wt : ∀ x, r.wt (phase here x) = r.wt (phase here (α.hom.app here x)))
    (h : α ≫ φ.low j = φ.low j) (u v) :
    r.symbol φ (α ≫ u) (α ≫ v) = r.symbol φ u v := by
  obtain ⟨e, he⟩ := r.sends u v
  have hb := he.tr (.of_isIso (asIso α).symm.hom)
  rw [tr_of_iso] at hb
  have c := r.cup_eq r α 1 (fun x => by rw [one_mul]; exact wt x) u v
  rw [one_smul] at c
  change ((r.cup u v).pull α).Sends _ at hb
  rw [← c] at hb
  rw [symbol_of r φ hb, symbol_of r φ he, spoolMap_apply, spoolMap_apply]
  congr 1
  funext σ
  refine congrArg (E.fetch ..) ((φ.feedsLow ..).pour_bTransfer_et
    (φ.feedsLow ..) (QP.Hom.IsEtCover.of_isIso _) ?_ _)
  rw [Iso.symm_hom, Iso.inv_comp_eq]
  exact h.symm

/-- Poured Hecke relation ⇒ relation of symbols. Here each
`k i` accounts for changed component label. -/
lemma hecke {I : Type} [Fintype I] (r' : Rim t j χ) (φ' : Pose t E)
    (α : I → (vine (t.D j) 0 ⟶ vine (s.D j) 0)) (w : I → ℤ) (k : I → A) (c : A)
    (wt : ∀ i x, r'.wt (phase here x) =
      k i * r.wt (phase here ((α i).hom.app here x)))
    (h : ∀ x, ∑ i, w i • k i • (φ'.feedsLow j Vista.qq.emb).pour A ((α i).B Vista.qq.emb A x)
      = c • (φ.feedsLow j Vista.qq.emb).pour A x)
    (u v) :
    ∑ i, w i • r'.symbol φ' (α i ≫ u) (α i ≫ v) = c • r.symbol φ u v := by
  obtain ⟨e, he⟩ := r.sends u v
  have hb i : (r'.cup (α i ≫ u) (α i ≫ v)).Sends
      (k i • fun σ => (α i).B Vista.qq.emb A (e σ)) := by
    rw [r.cup_eq r' _ _ (wt i)]
    exact (he.pull (α i)).smul _
  simp_rw [fun i => r'.symbol_of φ' (hb i), r.symbol_of φ he, map_smul, spoolMap_apply]
  simp_rw [← map_smul, ← map_zsmul, ← map_sum]
  congr 1
  funext σ
  simpa only [map_sum, map_zsmul, map_smul, Finset.sum_apply, Pi.smul_apply]
    using! congrArg (fetched E A) (h (e σ))

/-- In particular all the deck-orbit symbols agree. -/
lemma orbit (d : s.D j ∣ t.D j) (φ' : Pose t E)
    (down : Garden.down d 0 ≫ φ.low j = φ'.low j)
    {g : Label (t.D j)} (hg : redLabel d g = 1)
    (u v) :
    (r.inflate d).symbol φ' (deck g 0 ≫ u) (deck g 0 ≫ v) =
      (r.inflate d).symbol φ' u v := by
  apply invariant
  · intro x
    rw [phase_deck, r.wt_inflate, MonoidHom.comp_apply, MonoidHom.comp_apply,
      map_mul, ← redLabel_det, hg, map_one, one_mul]
  · rw [← down, ← Category.assoc, deck_down, hg, deck_one, Category.comp_id]

end Rim

/-! ### Connection to the cyclotomic class -/

variable {g : Tail s} (k : Kite g)

def gem₁ (j : ℕ) : vine (s.D j) 0 ⟶ QP.gm ℚ := unit g.l.c (k.P j)
def gem₂ (_k : Kite g) (j : ℕ) : vine (s.D j) 0 ⟶ QP.gm ℚ := unit g.r.c (s.Q j)

lemma spray {χ : Γ →* A} (r : Rim s j χ) :
    k.spray Vista.qq (le_refl j) r.ρ r.ν =
      r.cup (gem₁ k j) (gem₂ k j) := by
  rw [Kite.spray, Kite.current, coeff_mul, mul_assoc, Stair.coeff_halo,
    ← Stair.halo_mul]
  change (r.cup (gem₁ k j) (gem₂ k j)).tr (down_cover (dvd_refl _) 0) = _
  exact (tr_eq (down_self ..) _ _ (.id _)).trans (tr_id _)

variable {k} {R : Type} [CommRing R] [Algebra ℤ_[p] R]
variable [TopologicalSpace R] {χ : Γ →* R} {φ : Pose s E} {z : Γ → E.cofShape → R}

lemma of_flies (h : Flies φ k χ z) (a : Probe ℤ_[p] R)
    (r : Rim s j (pushC a.f.toRingHom χ)) :
    slip E p (pushC a.f.toRingHom χ) (rinse a.f z) =
      r.symbol φ (gem₁ k j) (gem₂ k j) := by
  obtain ⟨e, he⟩ := r.sends (gem₁ k j) (gem₂ k j)
  rw [r.symbol_of φ he, spoolMap_apply, slip_eq, ← E.pushM_gear]
  exact h.spray _ a.lc (le_refl j) r.ρ r.ν r.through e ((spray k r).symm ▸ he)

lemma coin {φ' : Pose t E} {g' : Tail t} {k' : Kite g'} {z'}
    [IsTopologicalRing R] [T2Space R] [CompactSpace R] [IsLinearTopology R R]
    (h : Flies φ k χ z) (h' : Flies φ' k' χ z') (b c : R)
    (w : ∀ a : Probe ℤ_[p] R,
       ∃ j, ∃ r : Rim s j (pushC a.f.toRingHom χ),
       ∃ r' : Rim t j (pushC a.f.toRingHom χ),
       a.f b • r'.symbol φ' (gem₁ k' j) (gem₂ k' j) =
       a.f c • r.symbol φ (gem₁ k j) (gem₂ k j)) :
    Coin (E.gear p χ) (b • z') (c • z) := by
  apply coin_of_probe (B := ℤ_[p])
  intro a _
  obtain ⟨j, r, r', q⟩ := w a
  change Coin _ (rinse a.f.toRingHom _) (rinse a.f.toRingHom _)
  rw [E.pushM_gear, rinse_smul, rinse_smul, ← slip_eq, map_smul, map_smul]
  rw [← of_flies h' a r', ← of_flies h a r] at q
  exact q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Roller
