module

public import OAI.NumberTheory.Langlands.Duality.Resolution
public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.ArithmeticGeometry.Langlands.Be

/-!
# Fundamental sequences with Be and Bcris
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality.Fseq

open ArithmeticGeometry.Langlands

open Representation Function

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] (i : G →* Gp p)

omit [PeriodRingFacts] in
theorem fil_zero (x : BdR p) :
    x ∈ BdR.fil p 0 ↔ ∃ y : BdRPlus p, algebraMap _ _ y = x := by
  rw [BdR.fil, LinearMap.mem_range]
  refine exists_congr fun y => ?_
  change BdR.t p ^ (0 : ℤ) * algebraMap _ _ y = _ ↔ _
  rw [zpow_zero, one_mul]

abbrev T : Representation ℚ_[p] G (BdR p ⧸ BdR.fil p 0) :=
  (BdR.rep i).quotient _ (by
    intro g x hx
    obtain ⟨y, rfl⟩ := (fil_zero _).mp hx
    exact (fil_zero _).mpr ⟨_, (BdR.smul_plus (i g) y).symm⟩)

def q : (BdR.rep i).IntertwiningMap (T i) :=
  ⟨(BdR.fil p 0).mkQ, fun _ => rfl⟩

theorem q_surj : Surjective (q i) := Submodule.mkQ_surjective _

theorem q_zero (x) : q i x = 0 ↔ x ∈ BdR.fil p 0 :=
  Submodule.Quotient.mk_eq_zero _

theorem q_one : q i 1 = 0 :=
  (q_zero i _).mpr ((fil_zero _).mpr ⟨1, map_one _⟩)

section

variable [TopologicalSpace G]
variable {A B : Type} [AddCommGroup A] [Module ℚ_[p] A] [AddCommGroup B] [Module ℚ_[p] B]
variable {σ : Representation ℚ_[p] G A} {τ : Representation ℚ_[p] G B}

theorem resolution_mk (ci : Continuous i) {a : A} (e : σ.IntertwiningMap τ)
    (u : σ.IntertwiningMap (BdR.rep i)) (hu : u a = 1)
    (ha : ∀ g, σ g a = a) (ha' : e a = 0)
    (h : ∀ x, e x = 0 → ∃ r : ℚ_[p], r • a = x) :
    Resolution a e where
  fixed := ha
  exact x := ⟨h x, by rintro ⟨r, rfl⟩; change e (r • a) = _; rw [map_smul, ha', smul_zero]⟩
  orbit := by
    obtain ⟨l, hl, ho⟩ := BdR.orbit p
    refine ⟨l.comp u.toLinearMap, (congrArg l hu).trans hl, fun y => ?_⟩
    refine ((ho 1 (u y)).comp ci).congr (fun g => ?_)
    change l (1 * BdR.rep i g (u y)) = l (u (σ g y))
    rw [one_mul, u.isIntertwining]

end

def inclC : (BCris.rep i).IntertwiningMap (BdR.rep i) :=
  .mk (IsScalarTower.toAlgHom ..).toLinearMap
    (fun g => LinearMap.ext fun x => (BdR.smul_cris (i g) x).symm)

theorem inclC_one : inclC i 1 = 1 := map_one (algebraMap (BCris p) (BdR p))

def φC : (BCris.rep i).IntertwiningMap (BCris.rep i) :=
  .mk (BCris.phi p).toLinearMap
    (fun g => LinearMap.ext fun x => (BCris.smul_phi (i g) x).symm)

def inclE : (Be.rep i).IntertwiningMap (BCris.rep i) :=
  .mk (beSub p).val.toLinearMap (fun _ => rfl)

def Ctop : (BCris.rep i).IntertwiningMap (T i) := (q i).comp (inclC i)

def eMap : (Be.rep i).IntertwiningMap (T i) := (Ctop i).comp (inclE i)

def F : (BCris.rep i).IntertwiningMap (BCris.rep i) := φC i - .id _

def fMap : (BCris.rep i).IntertwiningMap ((BCris.rep i).prod (T i)) :=
  (F i).prod (Ctop i)

theorem F_zero (x : BCris p) : F i x = 0 ↔ BCris.phi p x = x := sub_eq_zero

omit [PeriodRingFacts] in
theorem inclE_inj : Injective (inclE i) := Subtype.val_injective

theorem inclE_exact : Exact (inclE i) (F i) := fun x => by
  rw [F_zero]
  exact ⟨fun h => ⟨⟨x, (mem_beSub (fun g y => (BCris.smul_phi g y).symm) x).mpr h⟩, rfl⟩,
    by rintro ⟨z, rfl⟩; exact Be.phi_val z⟩

theorem Ctop_one : Ctop i 1 = 0 :=
  (congrArg (q i) (inclC_one i)).trans (q_one i)

theorem e_surj : Surjective (eMap i) := by
  intro y
  obtain ⟨x, rfl⟩ := q_surj i y
  obtain ⟨z, hz, h⟩ := BdR.fundamental x
  obtain ⟨z, rfl⟩ := (inclE_exact i z).mp ((F_zero i z).mpr hz)
  refine ⟨z, ?_⟩
  symm
  change _ = q i (inclC i (inclE i z))
  rw [← sub_eq_zero, ← map_sub, q_zero, fil_zero]
  exact h

theorem f_surj : Surjective (fMap i) := by
  rintro ⟨x, y⟩
  obtain ⟨z, hz⟩ := BCris.phi_sub x
  obtain ⟨w, hw⟩ := e_surj i (y - Ctop i z)
  refine ⟨inclE i w + z, Prod.ext ?_ ?_⟩
  · change F i _ = x
    rw [map_add, (inclE_exact i _).mpr ⟨_, rfl⟩, zero_add]
    exact hz
  · change Ctop i _ = y
    rw [map_add]
    exact (congrArg (· + _) hw).trans (sub_add_cancel ..)

theorem f_kernel (x : BCris p) (hx : F i x = 0) (h : Ctop i x = 0) :
    ∃ r : ℚ_[p], r • (1 : BCris p) = x := by
  have h' := (fil_zero _).mp ((q_zero i _).mp h)
  obtain ⟨r, hr⟩ := BCris.constants x ((F_zero i x).mp hx) h'
  exact ⟨r, by rw [← Algebra.algebraMap_eq_smul_one]; exact hr⟩

variable [TopologicalSpace G]

theorem e_res (ci : Continuous i) : Resolution 1 (eMap i) := by
  refine resolution_mk i ci _ ((inclC i).comp (inclE i)) (inclC_one i)
    (fun g => smul_one (i g)) (Ctop_one i) ?_
  intro x hx
  obtain ⟨r, hr⟩ := f_kernel i (inclE i x) ((inclE_exact i _).mpr ⟨_, rfl⟩) hx
  exact ⟨r, inclE_inj i (by rw [map_smul];exact hr)⟩

theorem f_res (ci : Continuous i) : Resolution 1 (fMap i) :=
  resolution_mk i ci _ (inclC i) (inclC_one i)
    (fun g => smul_one (i g))
    (Prod.ext ((F_zero i _).mpr (map_one _)) (Ctop_one i))
    (fun x h => f_kernel i x (congrArg Prod.fst h) (congrArg Prod.snd h))

end OAI.NumberTheory.Langlands.Duality.Fseq
