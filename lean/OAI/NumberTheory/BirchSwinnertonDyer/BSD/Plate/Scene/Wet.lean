module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Dry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Brim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
import Mathlib.Algebra.Field.ZMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Construction by adjunction
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
open Sing _root_.Topology Topology Filter

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {R : Type} [CommRing R]

namespace Feeds
variable (h : A.Feeds B t e f)
include h

/-- Adjoint law with `R` test coefficients. -/
private structure Law (h : A.Feeds B t e f) (R : Type) [CommRing R] [Module R M]
    (a : Betti X M) (b : Betti E M) : Prop where
  deg : (Betti E M).Deg 1 b
  pd [OpenLC E] (y : CompactBetti E R) :
    B.orientation.pdOver R M y b =
      A.orientation.pdOver R M (sip h.continuous h.tends R ((kι _ R).H y)) a

private lemma exists_law (R : Type) [CommRing R] [Module R M] (a : Betti X M) :
    ∃ b, Law h R a b := by
  have := B.openLC
  let v : CompactBetti E R →ₗ[R] CompactBetti X R := {
    toFun := fun y => sip h.continuous h.tends R ((kι _ R).H y)
    map_add' := by intro _ _; rw [map_add, map_add]
    map_smul' := by
      intro r y
      rw [(kι_linear _ R R).H r y, sip_smul]
  }
  let u := ((A.orientation.pdOver R M).flip a).comp v
  have hu (y) : u ((CompactBetti E R).part 1 y) = u y := by
    suffices v ((CompactBetti E R).part 1 y) = v y from
      congrArg ((A.orientation.pdOver R M).flip a) this
    dsimp [v]
    rw [← DG.Hom.part_apply₀, sip_part]
  obtain ⟨b,hb,w⟩ := B.orientation.pdOver_one_lift h.dim_tgt u hu
  exact ⟨b,hb,fun y => w y⟩

omit h in
private lemma pd_coeff_int (R : Type) [CommRing R] [Module R M]
    (A : Scene X) (x : CompactBetti X ℤ) (a : Betti X M) :
    A.orientation.pdOver ℤ M x a =
      A.orientation.pdOver R M ((kCoeff _ (Int.castAddHom R)).H x) a := by
  have t := A.orientation.pdWith_coeff
    (AddMonoidHom.smul : ℤ →+ M →+ M) (AddMonoidHom.smul : R →+ M →+ M) (Int.castAddHom R)
    (AddMonoidHom.id _) (AddMonoidHom.id _) (fun x m => (Int.cast_smul_eq_zsmul R x m).symm)
    x a
  rw [bCoeff_id] at t
  exact t

private lemma law_int [Module R M] {a : Betti X M} {b : Betti E M}
    (w : Law h R a b) : Law h ℤ a b := by
  refine ⟨w.deg, ?_⟩
  intro _ y
  rw [pd_coeff_int R, w.pd, kι_kCoeff_H, sip_bCoeff, ← pd_coeff_int]

private lemma law_unique [Module R M] {a : Betti X M} {b b' : Betti E M}
    (w : Law h R a b) (w' : Law h R a b') : b = b' := by
  have := B.openLC
  exact B.orientation.pdOver_one_ext (R := R) h.dim_tgt w.deg w'.deg
    (fun y _ => by rw [w.pd,w'.pd])

private opaque store (h : A.Feeds B t e f) (M : Type) [AddCommGroup M] :
    { u : Betti X M →+ Betti E M // ∀ a, Law h ℤ a (u a) } := by
  choose u hu using (exists_law h ℤ (M := M))
  refine ⟨⟨⟨u, ?_⟩, ?_⟩, hu⟩
  · refine law_unique h (hu 0) ⟨DG.deg_zero .., ?_⟩
    intro _ _
    simp only [map_zero]
  · intro a b
    refine law_unique h (hu (a+b)) ⟨(hu a).deg.add (hu b).deg, ?_⟩
    intro _ _
    rw [map_add,map_add,(hu a).pd,(hu b).pd]

public noncomputable def wet (h : A.Feeds B t e f) (M : Type) [AddCommGroup M] :
    Betti X M →+ Betti E M :=
  (store h M).1

private lemma wet_law (R : Type) [CommRing R] [Module R M] (a : Betti X M) :
    Law h R a (h.wet M a) := by
  obtain ⟨b,w⟩ := exists_law h R a
  have : h.wet M a = b :=
    law_unique h ((store h M).2 a) (law_int h w)
  exact this.symm ▸ w

public theorem wet_pd [Module R M] [OpenLC E] (y : CompactBetti E R) (a : Betti X M) :
    B.orientation.pdOver R M y (h.wet M a) =
      A.orientation.pdOver R M (sip h.continuous h.tends R ((kι _ R).H y)) a :=
  (wet_law h R a).pd y

public theorem wet_deg (a : Betti X M) :
    (Betti E M).Deg 1 (h.wet M a) :=
  (wet_law h ℤ a).deg

public theorem wet_part (a : Betti X M) :
    h.wet M ((Betti X M).part (2*t+1) a) = h.wet M a := by
  have := B.openLC
  refine B.orientation.pdOver_one_ext (R := ℤ) h.dim_tgt (wet_deg ..) (wet_deg ..) ?_
  intro y _
  rw [wet_pd, wet_pd,
    ← A.orientation.pdOver_parts h.dim_src (i := 1) (j := 2*t+1) (by omega),
    (deg_sip ..).eq]

public theorem wet_bCoeff (u : M →+ N) (a : Betti X M) :
    h.wet N (bCoeff X u a) = bCoeff E u (h.wet M a) := by
  have := B.openLC
  refine B.orientation.pdOver_one_ext (R := ℤ) h.dim_tgt (wet_deg ..)
    ((bCoeff E u).deg₀ (wet_deg ..)) ?_
  intro y _
  rw [← B.orientation.pdOver_int_coeff, wet_pd, wet_pd,
      A.orientation.pdOver_int_coeff]

end Feeds

/-! ### Vanishing -/

variable (dim : ∀ x, A.cdim x = t)
    (hx : ∀ x : X, ¬ IsCompact (connectedComponent x))

include dim hx

public theorem wet_top_field {K : Type} [Field K] {n : ℤ} (hn : 2*(t:ℤ) ≤ n) :
    (Betti X K).Vanishes n := by
  let i := 2*(t:ℤ)-n
  have d := dim_of_cdim_const dim
  have v : (CompactBetti X K).Vanishes i := by
    rcases (show i ≤ 0 by omega).eq_or_lt with e | e
    · have := A.locallyPathConnectedSpace
      rw [e]
      exact compact_vanishes_zero hx
    · exact (KCo_GE _ _).H e
  intro a ha
  apply (A.orientation.duality d K).injective
  rw [map_zero]
  ext y
  change A.orientation.pdOver K K y a = 0
  rw [← ha.eq, ← A.orientation.pdOver_parts d (i := i) (j := n) (by omega),
    v (DG.deg_part ..), map_zero]
  rfl

public theorem wet_top_finite [Finite M] {n : ℤ} (hn : 2*(t:ℤ) ≤ n) :
    (Betti X M).Vanishes n :=
  vanishes_finite fun _ _ => wet_top_field dim hx hn


omit hx dim in
private lemma k_lift {F : Filter X} (q : M →+ N) (hq : Function.Surjective q)
    {x} (hx : (KCo F N).H.Deg 0 x) :
    ∃ y, (kCoeff F q).H y = x := by
  obtain ⟨a,c,d,rfl⟩ := hx.exists_cl
  let i := kι F N
  let u (x) := atPt x (i a)
  have eq : co₀ u = i a := (co₀_atPt _).trans (i.deg₀ d).eq
  have uc := i.cycle c
  rw [← eq, cycle_co₀] at uc
  choose g hg using hq
  let v (x) := g (u x) - g 0
  have h : co₀ v ∈ KSub F M := by
    apply mem_KSub.mpr
    have hu : co₀ u ∈ KSub F N := eq.symm ▸ a.prop
    filter_upwards [mem_KSub.mp hu] with x hx
    rw [zeroNear_co₀] at hx ⊢
    filter_upwards [hx] with y hy
    simp [v, hy]
  let b : KCo F M := ⟨co₀ v,h⟩
  have cy : (KCo F M).Cycle b := Subtype.ext ((cycle_co₀ v).mpr
    (fun x y e => by simp [v, uc x y e])).eq
  refine ⟨(KCo F M).cl b cy, ?_⟩
  rw [DG.Hom.H_cl]
  have ab : kCoeff F q b = a := by
    apply Subtype.ext
    show coeff X q (co₀ v) = i a
    rw [coeff_co₀, show q ∘ v = u by ext; simp [v, hg]]
    exact eq
  simp only [ab]

omit hx in
/-- In the top degree, mod-prime ordinary cohomology injects
upon embedding the coefficients into a larger group. -/
public theorem bCoeff_top_inj {K : Type} [Field K]
    (hs : Function.Surjective (Int.castAddHom K)) {q : K →+ M} (hq : Function.Injective q)
    {a} (ha : (Betti X K).Deg (2*t) a) (e : bCoeff X q a = 0) :
    a = 0 := by
  have d := dim_of_cdim_const dim
  apply (A.orientation.duality d K).injective
  rw [map_zero]
  ext y
  change A.orientation.pdOver K K y a = 0
  obtain ⟨z,hz⟩ := k_lift _ hs ((CompactBetti X K).deg_part 0 y)
  rw [← ha.eq, ← A.orientation.pdOver_parts d (i := 0) (by omega),
    ← hz, ← Feeds.pd_coeff_int]
  apply hq
  rw [map_zero, A.orientation.pdOver_int_coeff, e, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
