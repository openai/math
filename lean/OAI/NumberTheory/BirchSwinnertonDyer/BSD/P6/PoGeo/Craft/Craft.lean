module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Variation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Badge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Opposed.Opposed

/-!
# Seed-making criterion
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Ad.Door VHS Filter _root_.Topology Topology Matrix



namespace Craft

variable {L : Latch} {t : Tip L.U} {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem invariant_down
    (B : Matrix ι ι ℚ) (M : Matrix ι ι ℤ)
    (h : ∀ v w,
      (extendMat ℚ_[2] M *ᵥ v) ⬝ᵥ extendMat ℚ_[2] B *ᵥ extendMat ℚ_[2] M *ᵥ w =
        v ⬝ᵥ extendMat ℚ_[2] B *ᵥ w) (v w) :
    (extendMat ℚ M *ᵥ v) ⬝ᵥ B *ᵥ extendMat ℚ M *ᵥ w = v ⬝ᵥ B *ᵥ w := by
  let f := algebraMap ℚ ℚ_[2]
  have he (A : Matrix ι ι ℚ) x : f ∘ (A *ᵥ x) = extendMat ℚ_[2] A *ᵥ (f ∘ x) :=
    funext (f.map_mulVec _ _)
  have hm : extendMat ℚ_[2] (extendMat ℚ M) = extendMat ℚ_[2] M := by
    ext
    simp [extendMat]
  apply f.injective
  rw [f.map_dotProduct,f.map_dotProduct,he,he,he,he,hm,h]

private theorem unit_down
    (B : Matrix ι ι ℚ) (h : IsUnit (extendMat ℂ B)) : IsUnit B := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro he
  apply ((isUnit_iff_isUnit_det _).mp h).ne_zero
  rw [← (algebraMap ℚ ℂ).map_det,he,map_zero]

private theorem equivariant
    (F : Univ t.base → Fil ι)
    (M : Loop t.base →* Matrix ι ι ℤ)
    (h : ∀ g x p v, extendMat ℂ (M g) *ᵥ v ∈ F (g • x) p ↔ v ∈ F x p)
    (g x) : F (g • x) = pushFil (extendMat ℂ (M g)) (F x) := by
  funext p
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · let y := extendMat ℂ (M g⁻¹) *ᵥ v
    have : extendMat ℂ (M g) *ᵥ y = v := by
      rw [show y = _ from rfl,mulVec_mulVec,←map_mul,←map_mul]
      simp
    exact ⟨y,(h _ _ _ _).mp (this.symm ▸ hv),this⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (h _ _ _ _).mpr hv

private theorem spin_eq (R : Matrix ι ι ℤ_[2]) (M : Matrix ι ι ℤ)
    (h : ∀ v, extendMat ℚ_[2] R *ᵥ v = extendMat ℚ_[2] M *ᵥ v) :
    R = M.map (algebraMap ℤ ℤ_[2]) := by
  ext i j : 2
  let f := algebraMap ℤ_[2] ℚ_[2]
  have : Function.Injective f := Subtype.val_injective
  apply this
  simpa [f,extendMat] using congrFun (h (Pi.single j 1)) i

theorem seed
    (a : Arc t.base L.one)
    (B : Matrix ι ι ℚ) (F : Univ t.base → Fil ι)
    (M : Loop t.base →* Matrix ι ι ℤ)
    (R : Track (L.probe t) →* Matrix ι ι ℤ_[2])
    (hR : Continuous R)
    (hspin : ∀ g v,
      extendMat ℚ_[2] (R (L.spin t g)) *ᵥ v = extendMat ℚ_[2] (M g) *ᵥ v)
    (hinv : ∀ g v w,
      (extendMat ℚ_[2] (R g) *ᵥ v) ⬝ᵥ extendMat ℚ_[2] B *ᵥ extendMat ℚ_[2] (R g) *ᵥ w =
        v ⬝ᵥ extendMat ℚ_[2] B *ᵥ w)
    (heqv : ∀ g x p v, extendMat ℂ (M g) *ᵥ v ∈ F (g • x) p ↔ v ∈ F x p)
    (hvar : Varies (fun x ↦ (x.proj : ℂ)) (extendMat ℂ B) F) :
    ∃ S : Seed L t a ι, S.B = B ∧ S.F = F ∧ S.M = M ∧
      S.gal = R.comp (L.tangent t) ∧ S.auxGal = R.comp (L.atAux t a) ∧
      LeafForm S.leaf S.B := by
  obtain ⟨w,hopp,hreg⟩ := hvar.criterion
  have hinvM (g : Loop t.base) := invariant_down B (M g)
    (fun v w ↦ by rw [←hspin,←hspin,hinv])
  let S : Seed L t a ι := {
    w
    B
    F
    M
    opposed := hopp
    invariant g := Pins.invariant _ _ (hinvM g)
    equivariant := equivariant F M heqv
    regular := hreg
    gal := R.comp (L.tangent t)
    auxGal := R.comp (L.atAux t a)
    arith := lantern_iff.mpr ⟨R,hR,fun g ↦ spin_eq _ _ (hspin g),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  }
  refine ⟨S,rfl,rfl,rfl,rfl,rfl,?_, hinvM t.turn, ?_⟩
  · exact unit_down B (hopp ⟨_,a⟩).polar.isUnit
  · have : {g : GalAbs ℚ | g ∈ L.G} ∈ 𝓝 1 :=
      L.K.fixingSubgroup_isOpen.mem_nhds L.G.one_mem
    filter_upwards [this]
    intro g hg x y
    let h : L.G := ⟨g,hg⟩
    rw [show g = h.val from rfl,S.leaf_gal,S.leaf_gal]
    exact hinv _ _ _

variable {a : Arc t.base L.one}

/-- Every Ortho column gives a normalized pure vector. -/
theorem column (S : Seed L t a ι) (x : Univ t.base) {g}
    (hg : Ortho S.w S.BC (S.F x) g) (i : ι) :
    g.col i ∈ S.F x (S.w i) ∧ star (g.col i) ∈ S.F x (-S.w i) ∧
      star (g.col i) ⬝ᵥ S.BC *ᵥ g.col i = (-1) ^ S.w i := by
  have h := (S.opposed x).pure_iff.mp (hg.col_mem_pure i)
  refine ⟨h.1,h.2,?_⟩
  rw [hg.pair_dot,coords_col hg.isUnit]
  simp [signature]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Craft
