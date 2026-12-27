module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Convey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sloop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Arithmetic ticket

For the given mark extension, make its relative connecting class in
the ambient (homogeneous) arithmetic complex. Left-leg comparison
gives exactly the strict cocycle of this mark.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Common Strict Plumb

variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "I" => 𝟭 (PMod p)
local notation "G" => gal S ℤ_[p] (Ref.canon ℚ)
local notation "A" => ambient S ℤ_[p] (Ref.canon ℚ)
local notation "ρ" => ambientRes S ℤ_[p] (Ref.canon ℚ)

lemma bit_kill {X Y : PMod p} (x : X) (f : X ⟶ Y) (h : f x = 0) :
    bit x ≫ f = 0 := by
  apply bit_ext
  rw [bit_comp, bit_one, h]
  rfl

lemma bit_rep (K : CochainComplex (PMod p) ℤ) (z : K.X 1)
    (hz : K.d 1 (1+1) z = 0) :
    IsRep K I 1 (bit z) (bit (K.cls 1 z hz)) := by
  have e : bit (K.cls 1 z hz) = K.clsHom 1 (bit z) (bit_kill _ _ hz) := by
    apply bit_ext
    rw [bit_one, clsHom_apply]
    exact cls_congr _ _ (bit_one _).symm
  exact (congrArg (IsRep K I 1 (bit z)) e).mpr (isRep_clsHom K I 1 _ _)

section
variable {M N V : CRep ℤ_[p] (GalS ℚ S)} {i : M ⟶ N} {q : N ⟶ V} (h : CRep.StrictSES i q)
include h
local notation "o" => SPlace.arch S

lemma gal_ses : ArrowSES ((G).map i).rail ((G).map q).rail :=
  ⟨h.cochains, (h.loc (Ref.canon ℚ) o).cochains⟩

lemma ambient_ses : ArrowSES ((A).map i).rail ((A).map q).rail :=
  ⟨h.homogeneous,
    (h.loc (Ref.canon ℚ) o).ambient _ ((Ref.canon ℚ).loc_injective o)⟩

omit h in
lemma rail_res :
    ((A).map i).rail ≫ ((ρ).app N).rail =
      ((ρ).app M).rail ≫ ((G).map i).rail := by
  apply Arrow.hom_ext
  · exact congrArg Plumb.Hom.G ((ρ).naturality i)
  · exact congrArg Plumb.Hom.B ((ρ).naturality i)

/-- For a prescribed relative class given in ordinary cochains, lift
its representation to the homogeneous model with a given Betti lift
mapping to the ordinary one. -/
lemma left_ticket
    (w : ((A).obj V).G.X 0) (b : sprig p ⟶ ((A).obj N).B.X 0)
    (a : sprig p ⟶ ((G).obj M).D.homology 1)
    (hw : Printed I ((A).map q).rail (bit w) b)
    (x : sprig p ⟶ ((G).obj N).G.X 0)
    (hx : Writes I ((G).map i).rail x (b ≫ ((ρ).app N).B.f 0) a) :
    ∃ c, c ≫ homologyMap ((ρ).app M).D 1 = a ∧
      ∃ y, Writes I ((A).map i).rail y b c := by
  have s := ambient_ses h
  obtain ⟨c, hc, _⟩ := existsUnique_ticket s hw
  refine ⟨c, ?_, ?_⟩
  · have m := hc.map _ _ _ rail_res.symm rail_res.symm
    have : Mono (((G).obj V).rail.hom.f 0) :=
      (ModuleCat.mono_iff_injective _).mpr V.toLeft_bijective.injective
    exact m.eq_of_writes (gal_ses h) hx
  · obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp (s.left.f 0).epi w
    exact ⟨_, hc.writes s hw (bit_comp y _)⟩

end

section
open mappingFiber
variable {M N : CRep ℤ_[p] (GalS ℚ S)} (i : M ⟶ N)

private lemma inscription_of_image (Y : Arrow (CochainComplex (PMod p) ℤ))
    (x : sprig p ⟶ Y.left.X 0) (b : sprig p ⟶ Y.right.X 0) (h : x ≫ Y.hom.f 0 = b) :
    inscription I Y x b = x ≫ Y.left.d 0 1 ≫ inl Y.hom 1 := by
  subst b
  simp only [inscription_eq, Functor.id_map, sub_self, zero_comp, add_zero, assoc]

lemma gal_writes (z : M.Pr) (t : N) (hz : ∀ σ, i (z.val σ) = N.ρ σ t - t) :
    Writes I ((G).map i).rail (bit (N.to0 t)) (bit (N.leftArch.to0 t)) (bit (M.prEquiv z)) := by
  have arch : bit (N.leftArch.to0 t) = bit (N.to0 t) ≫ ((G).obj N).rail.hom.f 0 := by
    rw [bit_comp]
    rfl
  refine ⟨_, bit_rep M.plusComplex (M.prPair z) (M.prPair_cycle z), ?_⟩
  refine Eq.trans ?_ (inscription_of_image ((G).obj N).rail _ _ arch.symm).symm
  simp only [Functor.id_map, ← assoc, bit_comp]
  apply congrArg bit
  let v := ((G).map i).rail
  change (mf v).f 1 (inl (((G).obj M).rail.hom) 1 (M.to1 (M.toZ z))) =
    inl (((G).obj N).rail.hom) 1 (N.cochains.d 0 1 (N.to0 t))
  rw [← ModuleCat.comp_apply, mf, inl_map_f, ModuleCat.comp_apply, N.d_to0]
  congr 1
  exact ContinuousMap.ext fun g => hz (g 0)

end

local notation "U" => Primary.unit.obj
open scoped _root_.Matrix

lemma unit_rho (σ : GalAbs ℚ) (v : (U).rep p) :
    ((U).rep p).ρ σ v = v :=
  Matrix.one_mulVec v

lemma unit_small : (U).Small S p := by
  intro q _ σ _
  exact LinearMap.ext fun v => unit_rho σ v

abbrev unitS (p : Nat.Primes) (S : Finset Nat.Primes) : CRep ℤ_[p] (GalS ℚ S) :=
  (U).repS unit_small

lemma unitS_rho (σ : GalS ℚ S) (v : unitS p S) :
    (unitS p S).ρ σ v = v := by
  obtain ⟨σ, rfl⟩ := GalRam.proj_surjective _ _ σ
  exact unit_rho σ v

def pure : (unitS p S).Amb (ContinuousMonoidHom.id _) 0 :=
  ⟨⟨fun _ _ => 1, continuous_const⟩, fun _ _ => (unitS_rho ..).symm⟩

lemma pure_cycle :
    (unitS p S).homogeneous.d 0 1 pure = 0 := by
  erw [CRep.ambient_d]
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change Simplex.δ pure.1 x = 0
  simp [Simplex.δ, Fin.sum_univ_two, pure]

variable {Y : Primary} (m : Marking Y)
variable (y : Y.obj.Small S p) (e : m.E.obj.Small S p)
local notation "M" => Y.obj.repS y
local notation "N" => m.E.obj.repS e
local notation "j" => m.ι.hom.repS y e
local notation "q" => m.π.hom.repS e unit_small

lemma strictSES : CRep.StrictSES j q :=
  let h := (m.ι.hom.isEquivariant.matRep p).strictSES (m.π.hom.isEquivariant.matRep p)
    (m.splitting.map (Int.castRingHom R))
  ⟨h.injective, h.exact, h.inducing, h.split⟩

lemma proj_star : (q) (m.star p) = (fun _ => 1) := by
  have ps := (m.splitting.map (Int.castRingHom R)).ps
  funext k
  cases k
  exact (congrArg (· () ()) ps).trans (Matrix.one_apply_eq ..)

abbrev pitch : sprig p ⟶ ((A).obj N).B.X 0 := bit (m.aural p)

lemma printed : Printed I ((A).map q).rail (bit pure) (pitch m e) where
  closed := bit_kill _ _ pure_cycle
  target := bit_kill _ _ (m.aural_cycle p)
  lifted := by
    rw [pitch, bit_comp, bit_comp]
    exact congrArg bit (Subtype.ext (ContinuousMap.ext fun _ => (proj_star m e).symm))

lemma res_pitch : pitch m e ≫ ((ρ).app N).B.f 0 = bit ((N).leftArch.to0 (m.star p)) := by
  rw [pitch, bit_comp]
  exact congrArg bit rfl

variable (f : Y.obj.Flow) (hp : p ∈ S)

/-- Mark representation on the left leg of the zigzag. -/
lemma aria :
    ∃ c, c ≫ homologyMap ((ρ).app M).D 1 =
          bit ((Y.obj.sloop y).kd 1 (m.xi f hp y)) ∧
      ∃ x, Writes I ((A).map j).rail x (pitch m e) c := by
  apply left_ticket (strictSES m y e) _ _ _ (printed m e) (bit ((N).to0 (m.star p)))
  rw [res_pitch, Marking.xi_kd]
  exact gal_writes j (m.floatS f hp y).val (m.star p) (m.prow_spec f hp y e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
