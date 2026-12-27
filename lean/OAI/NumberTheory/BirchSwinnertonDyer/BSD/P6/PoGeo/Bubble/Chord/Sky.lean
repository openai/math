module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Chime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky.SkyMotion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky.SkyTangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Spill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal

/-!
# Rational and arithmetic compact specialization for a Sky
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open scoped TensorProduct
open BSD.Plate BSD.Common.TruncPath BSD.Ad.Door
open Sing Matrix
open scoped BSD.Common.Analytic

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
    {t : Tip L.U} {a : Arc t.base L.one} (S : Sky F t a)
    {b : BaseLeaf (2*n) L.K} {h : F.Splits b} {R : ℝ}
    (f : h.Flask R)
    (K : Type) [Field K] [CharZero K]

attribute [local instance_reducible] Strip.emb AlgHom.comp RingHomClass.toRingHom
  MonoidHomClass.toMonoidHom MulHomClass.toMulHom Log.line

namespace Chord

def model : Model L F.Y (U b.g) where
  X := h.green
  punct := h.greenMinus.symm
  center := h.greenCenter
  T := f.tube
  T_center := f.center
  sectionAt z := f.u z
  T_section := f.fiber

/-- Spilling from sky coordinates, over any coefficient field of characteristic 0. -/
def j : (S.ι → K) →ₗ[K] Betti ((U b.g).pt L.σ) K :=
  ((model f).spill_linear t F.threaded K K).map ∘ₗ
    (S.basis K (.refl _)).eval

lemma j_apply (v) :
    j S f K v =
      (model f).spill t F.threaded K ((S.basis K (.refl _)).eval v) := rfl

lemma deg (v) :
    (Betti ((U b.g).pt L.σ) K).Deg (↑(2*n : ℕ)) (j S f K v) :=
  ((model f).spill t F.threaded K).deg₀ (S.eval_deg ..)

open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient in
lemma inv (v) :
    j S f K (VHS.extendMat K (S.seed.M t.turn) *ᵥ v) = j S f K v := by
  rw [j_apply, j_apply, S.eval_M, smul_def, trans_refl]
  erw [← (model f).spill_turn, S.eval_motion K (Loop.arc t.turn⁻¹) (Loop.arc t.turn) v]
  simp

lemma restrict {τ : ℂ} (ht : t.floor < τ.im)
    {z : L.U} {p : Arc t.base z} (hp : t.mark τ = ⟨z, p⟩) (v) :
    bRes (f.tube.domain z) K (j S f K v) =
      bPull (f.u z).continuous K ((S.basis K p).eval v) := by
  have e := (model f).spill_restrict t F.threaded ht hp ((S.basis K (.refl _)).eval v)
  erw [S.eval_motion K (.refl _) p v, Path.Homotopic.Quotient.refl_trans] at e
  exact e

def chime : Chime S f where
  j := j S f ℂ
  deg := deg S f ℂ
  inv := inv S f ℂ
  restrict := restrict S f ℂ

lemma coeff {K' : Type} [Field K'] [CharZero K'] (c : K →+ K') (v) :
    bCoeff _ c (j S f K v) = j S f K' (c ∘ v) := by
  rw [j_apply, ← Model.spill_coeff, S.eval_coeff, j_apply]

abbrev space (b : BaseLeaf (2*n) L.K) :=
  (Betti ((U b.g).pt L.σ) ℚ).slice (2*n : ℕ)

abbrev mid (b : BaseLeaf (2*n) L.K) : Rzn (space b) :=
  ((U b.g).realizeN (foot L) (2*n : ℕ)).twist n

/-- Specialization on rational cohomology in the middle degree. -/
def sp : (S.ι → ℚ) →ₗ[ℚ] space b where
  toFun v := ⟨j S f ℚ v, deg ..⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private lemma tmul_ind {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module ℚ V]
    {P : K ⊗[ℚ] V → Prop} (x)
    (tmul : ∀ a v, P (a ⊗ₜ[ℚ] v)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  x.inductionOn tmul add

lemma inflate_bc (x) :
    (inflateN _ K _ ((sp S f).baseChange K x)).val = j S f K (BC.col ℚ K _ x) := by
  induction x using tmul_ind with
  | add x y hx hy => simp only [map_add, ← hx, ← hy]; rfl
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, inflateN_tmul]
    change a • bCoeff _ _ (j S f ℚ v) = _
    rw [coeff, ← map_smul]
    exact congrArg _ (funext fun i => (BC.col_tmul a v i).symm)

lemma inflate_spill (v) :
    (inflateN _ ℂ _ (spill (sp S f) v)).val = (chime S f).j v := by
  obtain ⟨x, rfl⟩ := (BC.col ℚ ℂ _).surjective v
  rw [spill_col]
  exact inflate_bc S f ℂ x

lemma j_gal (g : L.G) (v) :
    j S f ℚ_[2] (VHS.extendMat ℚ_[2] (S.seed.gal g) *ᵥ v) =
      cycl₂ g.val ^ n • (U b.g).gact (foot L) ℚ_[2] g.val (j S f ℚ_[2] v) := by
  rw [j_apply, S.eval_gal, j_apply, (model f).spill_gact t F.woven]
  exact (model f).spill_linear t F.threaded _ _ _ _

lemma inflate_mid (b : BaseLeaf (2*n) L.K) (g x) :
    (inflateN _ ℚ_[2] _ ((mid b).ρ g x)).val =
      cycl₂ g ^ n • (U b.g).gact (foot L) ℚ_[2] g (inflateN _ ℚ_[2] _ x).val := by
  rw (transparency := .instances) [mid, Rzn.twist_ρ, LinearMap.smul_apply, zpow_natCast,
    map_smul, (U b.g).inflateN_realizeN_ρ]
  rfl

lemma hom : S.seed.leaf.Hom (mid b).leaf (sp S f) where
  mono x := Subtype.ext (inv S f ℚ x)
  gal := by
    have hG : ∀ᶠ g : GalAbs ℚ in 𝓝 1, g ∈ L.G :=
      (krullTopology_mem_nhds_one_iff ℚ Qbar L.G).mpr ⟨L.K, inferInstance, Set.Subset.rfl⟩
    filter_upwards [hG] with g hg x
    change _ = (mid b).ρ g _
    apply inflateN_injective _ ℚ_[2]
    apply Subtype.ext
    rw [inflate_mid, inflate_bc, inflate_bc]
    exact (congrArg _ (S.seed.leaf_gal ⟨g, hg⟩ x)).trans (j_gal S f ⟨g, hg⟩ _)

abbrev target (b : BaseLeaf (2*n) L.K) : Rzn (space b) :=
  U.center (b.bc L.K.val.toRingHom).g

lemma bc (b : BaseLeaf (2*n) L.K) :
    (mid b).Hom (target b) LinearMap.id := by
  rw [← seat_id]
  exact ((U b.g).hom_bc_seatN (foot L) (.id _) _).twist _

/-- Compact specialization, given the Hodge bound. -/
lemma if_upper (bound : ∀ p v, v ∈ S.seed.limit p → spill (sp S f) v ∈ (mid b).F p) :
    ∃ j : Spill S.seed (target b),
      ∀ {τ : ℂ}, t.floor < τ.im →
      ∀ {z : L.U} {p : Arc t.base z}, t.mark τ = ⟨z, p⟩ →
      ∀ v,
        bRes (f.tube.domain z) ℂ
          (Sing.inflateN ((U b.g).pt L.σ) ℂ _ (spill j.sp v)).val =
        bPull (f.u z).continuous ℂ ((S.basis ℂ p).eval v) := by
  refine ⟨⟨sp S f, (hom S f).comp (bc b).leaf, ?_⟩, ?_⟩
  · intro p v hv
    simpa using (bc b).mh.f p (bound p v hv)
  · intro τ hτ z p hp v
    rw [inflate_spill]
    exact (chime S f).restrict hτ hp v

end Chord

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
