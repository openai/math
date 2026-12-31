module

public import OAI.NumberTheory.Langlands.Duality.Fseq
public import OAI.NumberTheory.Langlands.StOps

/-!
# The semistable fundamental complex
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality.Fseq

open Representation Function

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] (i : G →* Gp p)

def inclS : (BSt.rep i).IntertwiningMap (BdR.rep i) :=
  .mk (IsScalarTower.toAlgHom ..).toLinearMap
    (fun g => LinearMap.ext fun x => (BdR.smul_st (i g) x).symm)

theorem inclS_one : inclS i 1 = 1 := map_one (algebraMap (BSt p) (BdR p))

def φS : (BSt.rep i).IntertwiningMap (BSt.rep i) :=
  .mk (BSt.phi p).toLinearMap
    (fun g => LinearMap.ext fun x => (BSt.smul_phi (i g) x).symm)

def F0 : (BSt.rep i).IntertwiningMap (BSt.rep i) := φS i - .id _

def F1 : (BSt.rep i).IntertwiningMap (BSt.rep i) := (p : ℚ_[p]) • φS i - .id _

def mon : (BSt.rep i).IntertwiningMap (BSt.rep i) :=
  .mk (BSt.N p) (fun g => LinearMap.ext fun x => (BSt.smul_N (i g) x).symm)

def Stop : (BSt.rep i).IntertwiningMap (T i) := (q i).comp (inclS i)

abbrev big := ((BSt.rep i).prod (BSt.rep i)).prod (T i)

def sMap : (BSt.rep i).IntertwiningMap (big i) :=
  ((F0 i).prod (mon i)).prod (Stop i)

def tailMap : (big i).IntertwiningMap (BSt.rep i) :=
  ((mon i).comp (.fst _ _ _) - (F1 i).comp (.snd _ _ _)).comp (.fst _ _ _)

theorem tail_zero (x) : tailMap i x = 0 ↔ mon i x.1.1 = F1 i x.1.2 := sub_eq_zero

theorem mon_F (x) : mon i (F0 i x) = F1 i (mon i x) := by
  change BSt.N p (BSt.phi p x - x) =
    (p : ℚ_[p]) • BSt.phi p (BSt.N p x) - BSt.N p x
  rw [map_sub, BSt.N_phi, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

def up : (BCris.rep i).IntertwiningMap (BSt.rep i) :=
  .mk (IsScalarTower.toAlgHom ..).toLinearMap
    (fun g => LinearMap.ext fun x => (BSt.smul_cris (i g) x).symm)

theorem up_inj : Injective (up i) := BSt.cris_injective p

theorem up_exact : Exact (up i) (mon i) := fun _ => BSt.N_eq_zero

theorem mon_up (x) : mon i (up i x) = 0 := (up_exact i _).mpr ⟨_, rfl⟩

theorem phi_up (x) : φS i (up i x) = up i (φC i x) := BSt.phi_cris x

theorem F0_up (x) : F0 i (up i x) = up i (F i x) := by
  change φS i (up i x) - up i x = up i (φC i x - x)
  rw [phi_up, map_sub]

theorem Stop_up (x) : Stop i (up i x) = Ctop i x :=
  congrArg (q i) (IsScalarTower.algebraMap_apply (BCris p) (BSt p) (BdR p) x).symm

theorem st_exact : Exact (sMap i) (tailMap i) := by
  rintro ⟨⟨x, y⟩, z⟩
  constructor
  · intro hh
    have h : mon i x = F1 i y := (tail_zero i _).mp hh
    obtain ⟨a, ha⟩ := (show Surjective (mon i) from BSt.N_surjective p) y
    obtain ⟨b, hb⟩ := (up_exact i (x - F0 i a)).mp (by rw [map_sub, mon_F, h, ha, sub_self])
    obtain ⟨c, hc⟩ := f_surj i (b, z - Stop i a)
    have h1 : F i c = b := congrArg Prod.fst hc
    have h2 : Ctop i c = z - Stop i a := congrArg Prod.snd hc
    refine ⟨up i c + a, Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · change F0 i _ = x
      rw [map_add, F0_up, h1, hb, sub_add_cancel]
    · change mon i _ = y
      rw [map_add, mon_up, zero_add, ha]
    · change Stop i _ = z
      rw [map_add, Stop_up, h2, sub_add_cancel]
  · rintro ⟨a, ha⟩
    rw [← ha, tail_zero]
    exact mon_F i _

theorem up_one : up i 1 = 1 := map_one (algebraMap (BCris p) (BSt p))

theorem s_res [TopologicalSpace G] (ci : Continuous i) : Resolution 1 (sMap i) := by
  refine resolution_mk i ci _ (inclS i) (inclS_one i) (fun g => smul_one (i g)) ?_ ?_
  · refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact sub_eq_zero.mpr (map_one (BSt.phi p))
    · exact (up_exact i _).mpr ⟨_, up_one i⟩
    · exact (congrArg (q i) (inclS_one i)).trans (q_one i)
  · intro x h
    have hF : F0 i x = 0 := congrArg Prod.fst (congrArg Prod.fst h)
    have hN : mon i x = 0 := congrArg Prod.snd (congrArg Prod.fst h)
    have hT : Stop i x = 0 := congrArg Prod.snd h
    obtain ⟨y, rfl⟩ := (up_exact i x).mp hN
    rw [F0_up] at hF
    rw [Stop_up] at hT
    obtain ⟨r, hr⟩ := f_kernel i y (up_inj i (by rw [map_zero, hF])) hT
    exact ⟨r, by rw [← hr, map_smul, up_one]⟩

end OAI.NumberTheory.Langlands.Duality.Fseq
