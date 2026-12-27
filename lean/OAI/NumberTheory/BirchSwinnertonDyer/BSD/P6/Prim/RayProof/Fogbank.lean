module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# A high-level reciprocity identity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof

open Common
open Nat (Primes)

open NumberField Filter Topology
variable [Palette] {d D n : ℕ} [NeZero D]

private lemma finite (D : ℕ) [NeZero D] :
    {w : FPlace gField | w.p.val ∣ D}.Finite := by
  suffices h : ∀ᶠ w : FPlace gField in cofinite, ¬ w.p.val ∣ D by
    simpa [eventually_cofinite] using h
  filter_upwards [FPlace.eventually_norm_eq_one
    (Nat.cast_ne_zero.mpr (NeZero.ne D) : (D:gField) ≠ 0)] with w hw
  rw [map_natCast] at hw
  exact (cast_lt w).not.mp (not_lt.mpr hw.ge)

@[no_expose] def shore (D : ℕ) [NeZero D] := (finite D).toFinset

theorem mem_shore {w : FPlace gField} : w ∈ shore D ↔ w.p.val ∣ D :=
  Set.Finite.mem_toFinset _

structure Cloud (d D n : ℕ) : Prop where
  dv : d ∣ D
  good (q : Primes) : ¬ q.val ∣ D → Sound q
  pos : 0 < n
  tight (w : FPlace gField) : w.p.val ∣ D → Tight d w ‖(↑(D^n):w.Completion)‖

variable [NeZero d]

theorem cloud (hd : d ∣ D) (good : ∀ q : Primes, ¬ q.val ∣ D → Sound q) :
    ∃ n, Cloud d D n := by
  have h (w : FPlace gField) (hw : w.p.val ∣ D) :
      ∀ᶠ n in atTop, Tight d w ‖(↑(D^n):w.Completion)‖ := by
    simp only [Nat.cast_pow,norm_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      ((cast_lt w).mpr hw)).eventually (tight w)
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((eventually_all_finite (finite D)).mpr h)).exists
  exact ⟨n,hd,good,hn,h⟩

variable {χ : GLabel d →* μ} (A : Lift χ)

private lemma principal {a : Gauss ℤ} (ha : gVal a ≠ 0) :
    ∏ᶠ w : FPlace gField, beam A w (land w a) = 1 := by
  have h := A.prod (Units.mk0 _ ha)
  rw [Place.finprod_split _ (A.support _),finprod_eq_one_of_forall_eq_one
    (fun v : IPlace gField => arch A v _),mul_one] at h
  refine Eq.trans (finprod_congr fun w => ?_) h
  rw [← beam_val A w]; rfl

variable (C : Cloud d D n)

omit [NeZero d] in
private lemma frob {w : FPlace gField} (hu : w.inertia ≤ (χ.comp (key d)).ker)
    {x : w.Completion} (hm : ‖x‖ ^ w.localDegree = (w.q : ℝ)⁻¹) :
    beam A w x = χ (key d w.arithFrob) := by
  have hx : x ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_pow (NeZero.ne _)] at hm
    exact (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne _))) hm.symm
  refine (beam_val A w (Units.mk0 x hx)).trans ?_
  rw [A.frob w hu _ 1 (by rw [zpow_neg_one];exact hm), zpow_one]
  rfl

include C

private lemma sail {v : FPlace gField} {π : Gauss ℤ} (hs : Sailing v π)
    (hd : ¬ v.p.val ∣ D) {ε : Gauss ℤ} (he : gNorm ε = 1) :
    χ (key d v.arithFrob) * ∏ w ∈ shore D, beam A w (land w (π*ε)) = 1 := by
  classical
  have m : ‖land v (π*ε)‖ ^ v.localDegree = (v.q : ℝ)⁻¹ := by
    rw [map_mul,norm_mul,land_unit he,mul_one,moor hs]
  have ne : gVal (π*ε) ≠ 0 := by
    intro e
    rw [land,RingHom.comp_apply,e,map_zero,norm_zero,zero_pow (NeZero.ne _)] at m
    exact (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne _))) m.symm
  have u (w : FPlace gField) (hw : ¬ w.p.val ∣ D) :
      w.inertia ≤ (χ.comp (key d)).ker := by
    intro g hg
    change χ (key d g) = 1
    rw [key_unram (C.good _ hw) (fun h => hw (h.trans C.dv)) hg,map_one]
  have h := principal A ne
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := insert v (shore D)),
    Finset.prod_insert (mem_shore.not.mpr hd),frob A (u v hd) m] at h
  · exact h
  intro w hw
  by_contra hn
  obtain ⟨g,k⟩ := not_or.mp (Finset.mem_insert.not.mp hn)
  exact hw ((beam_unram A w).mp (u w (mem_shore.not.mp k)) _
    (by rw [map_mul,norm_mul,land_unit he,mul_one,away hs g]))

/-- Let `a` represent a Galois label modulo a sufficiently high power, and
`ε` be any global unit. Product formula on the ray gives an exact value
identity for the level-`d` character, computed just on local units. -/
theorem formula {a φ} (ha : MainAt (D^n) a) (hφ : gCast _ a = (φ : GLabel d).val)
    {ε} (he : gNorm ε = 1) :
    χ φ * ∏ w ∈ shore D, beam A w (land w (a*ε)) = 1 := by
  obtain ⟨v,π,hs,hn,e⟩ := catch_prime ha
  have dp : D ∣ D^n := dvd_pow_self _ C.pos.ne'
  have hd : ¬ v.p.val ∣ D := fun h => hn (h.trans dp)
  have : key d v.arithFrob = φ := Units.ext (by
    rw [key_apply,hs.betaMod (fun h => hd (h.trans C.dv)),← hφ,
      ← gMod_cast (C.dv.trans dp),e,gMod_cast])
  rw [← this]
  refine Eq.trans (congrArg (_ * ·) (Finset.prod_congr rfl ?_)) (sail A C hs hd he)
  intro w hw
  rw [mem_shore] at hw
  refine C.tight w hw A ?_ (land_diff w ?_)
  · rw [map_mul,norm_mul,land_unit he,mul_one,away hs (fun g => hd (g ▸ hw))]
  rw [map_mul,map_mul,e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof
