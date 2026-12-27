module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes.KummerAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# The Frobenius relation, on torsion

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Flute.Chimes

open Modular Modular.Geo Modular.GF Modular.Auto
open Nat (Primes)

open Common

variable {B : AV ℚ}

theorem filled {R : Type} [Field R] [Algebra ℂ R]
    {x : B.pt (via R)} (h : Fills x) :
    ∃ c : ℕ, 0 < c ∧ ∀ m, 0 < m → ∀ y : Tongue B m, key B m x y = 0 → c • y = 0 := by
  obtain ⟨L, _, _, z, hz⟩ := testing B
  obtain ⟨M, _, _, i, hi, n, j, e⟩ := h L z
  obtain ⟨c, hc, r⟩ := killKernel (i := i.toRingHom) hi
  refine ⟨c, hc, fun m hm y hy => hz _ hm _ ?_⟩
  rw [map_nsmul]
  apply r
  change Kum.map i _ = _
  rw [key_map, key_same B hm e, map_sum, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_eq_zero fun _ _ => by rw [← key_map, hy, map_zero]

variable {N M m : ℕ} {q : Primes}

private lemma same_widen {x y : B.pt (via (F.levelField N))}
    (h : Same (widen x) (widen y)) : Same x y := by
  obtain ⟨b, hb⟩ := h
  have inj : Function.Injective (widen (A := B.toGS) (N := N)) :=
    B.map_injective_sep (F.levelField N).val.injective _
  refine ⟨b, inj ?_⟩
  rw [map_add, hb]
  exact congrArg _ (remap_konst (F.levelField N).val b).symm

private lemma widen_slash {g : GQ} (u : F.levelField N →ₐ[ℂ] F.levelField M)
    (hu : ∀ a, (u a).val = F.slash g a.val) (x : B.pt (via (F.levelField N))) :
    widen (remap u.toRingHom x) = remap (F.slash g).toRingHom (widen x) := by
  rw [widen, widen, remap_remap, remap_remap]
  exact congrArg (fun i => remap i x) (RingHom.ext hu)

private lemma widen_app (t : B.Hom B) (x : B.pt (via (F.levelField N))) :
    widen (t.app _ x) = t.app _ (widen x) :=
  (t.naturality ..).symm

def swing (B : AV ℚ) (m : ℕ) (σ : Gq q) : Tongue B m →+ Tongue B m :=
  ntors.map m (remap (atGal q σ).toRingHom)

lemma swing_gong (t : B.Hom B) (σ : Gq q) (y : Tongue B m) :
    swing B m σ (gong B m t y) = gong B m t (swing B m σ y) :=
  Subtype.ext ((AV.dualHom t).naturality ..).symm

namespace Bells
variable {x : B.pt (via (F.levelField N))} {T D : Primes → B.Hom B}
  (h : Bells B x T D)
include h

lemma same_hecke (hq : ¬ q.val ∣ N) (d : N ∣ M) (l : Lift N q M) :
    Same (remap (into d).toRingHom ((T q).app _ x))
      (∑ u, remap (l.U u).toRingHom x + remap l.V.toRingHom ((D q).app _ x)) := by
  apply same_widen
  have we (y : B.pt (via (F.levelField N))) :
      widen (remap (into d).toRingHom y) = widen y := by rw [widen, remap_remap]; rfl
  rw [we, widen_app, map_add, map_sum, widen_slash _ l.Vs, widen_app]
  simp_rw [widen_slash _ (l.Us _)]
  exact h.hecke q hq

variable [NeZero N]
lemma same_turn (σ : Gq q) : Same (remap (turn N q σ) x) x := by
  apply same_widen
  convert h.stable (atGal q σ) using 1
  rw [widen, remap_remap, remap_remap]; rfl

lemma key_turn (hm : 0 < m) (σ : Gq q) (y : Tongue B m) :
    Kum.map (turn N q σ) (key B m x y) =
      key B m x (swing B m σ y) := by
  rw [key_semi B (turn N q σ) (atGal q σ).toRingHom (RingHom.ext (turn_const N q σ)),
      key_same B hm (h.same_turn σ)]
  rfl

lemma inertia_torsion (hq : ¬ q.val ∣ N) :
    ∃ c : ℕ, 0 < c ∧ ∀ m, ¬ q.val ∣ m → ∀ σ ∈ Iq q, ∀ y : Tongue B m,
      c • swing B m σ y = c • y := by
  obtain ⟨a, ha, r⟩ := filled h.fills
  obtain ⟨b, hb, s⟩ := detect_aux hq
  refine ⟨a*b, Nat.mul_pos ha hb, fun m hm σ hσ y => ?_⟩
  rw [← sub_eq_zero, ← smul_sub, mul_smul]
  apply r _ (prime_pos hm)
  rw [map_nsmul]
  apply s m hm _ (key_clean _ _ _)
  rw [Widget.Silent, map_sub, map_sub, ← h.key_turn (prime_pos hm), inertia hm hσ, sub_self]

omit [NeZero N] in
lemma key_relation (hq : ¬ q.val ∣ N) (d : N ∣ M) (l : Lift N q M)
    (hm : 0 < m) (y : Tongue B m) :
    Kum.map (into d) (key B m x (gong B m (T q) y)) =
      ∑ u, Kum.map (l.U u) (key B m x y) + Kum.map l.V (key B m x (gong B m (D q) y)) := by
  rw [key_gong, key_gong, key_map, key_same B hm (h.same_hecke hq d l)]
  simp_rw [map_add, map_sum, key_map, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply]

theorem t_frob (hq : ¬ q.val ∣ N) :
    ∃ c : ℕ, 0 < c ∧ ∀ m, ¬ q.val ∣ m → ∀ y : Tongue B m,
      let φ := swing B m (Fq q)
      c • gong B m (T q) (φ y) =
        c • (φ (φ y) + q.val • gong B m (D q) y) := by
  obtain ⟨a, ha, r⟩ := filled h.fills
  obtain ⟨M, hM, d, ⟨l⟩⟩ := exists_lift N q
  have : NeZero M := ⟨hM⟩
  obtain ⟨b, hb, s⟩ := detect hq d
  refine ⟨a*b, Nat.mul_pos ha hb, fun m hm y => ?_⟩
  dsimp only
  rw [← sub_eq_zero, ← smul_sub, mul_smul]
  apply r _ (prime_pos hm)
  rw [map_nsmul]
  apply s m hm _ (key_clean _ _ _)
  rw [map_sub (key B m x), map_add (key B m x), map_nsmul (key B m x),
    ← h.key_turn (prime_pos hm) _ (swing B m (Fq q) y)]
  apply l.relation hm
  rw [h.key_turn (prime_pos hm), swing_gong]
  exact h.key_relation hq d l (prime_pos hm) _

end Bells
end BSD.P8.Flute.Chimes

namespace BSD.P8.Flute.Chimes

open Modular Modular.Geo Modular.GF Common
open Nat (Primes)

variable {B : AV ℚ} {ℓ q : Primes}

private def touch (n : ℕ) : B.dual.Tp ℓ →+ Tongue B (ℓ.val^n) :=
  (ntors.map _ (B.dual.map qbarComplex.toRingHom (Subsingleton.elim ..))).comp
    (Tate.proj n)

private lemma by_touch {x y : B.dual.Tp ℓ} (c : ℕ) (hc : 0 < c)
    (h : ∀ n, c • touch n x = c • touch n y) :
    x = y := by
  apply smul_right_injective _ (show (c : ℤ_[ℓ]) ≠ 0 by exact_mod_cast hc.ne')
  simp only [Nat.cast_smul_eq_nsmul]
  refine Tate.ext (fun n => ?_)
  specialize h n
  rw [← map_nsmul, ← map_nsmul] at h
  exact B.dual.map_injective_sep qbarComplex.toRingHom.injective _ (congrArg Subtype.val h)

private lemma touch_action (σ : Gq q) (y : B.dual.Tp ℓ) (n : ℕ) :
    touch n (B.dual.ρT ℓ (loc q σ) y) = swing B _ σ (touch n y) := by
  apply Subtype.ext
  change B.dual.map _ _ (B.dual.map (loc q σ).toAlgHom.toRingHom _ _) =
    B.dual.map _ _ (B.dual.map _ _ _)
  rw [B.dual.map_map, B.dual.map_map]
  congr 2
  ext a
  rw [← autRat_atGal]
  exact qbarComplex_autRat ..

private lemma touch_op (u : B.Hom B) (y : B.dual.Tp ℓ) (n : ℕ) :
    touch n ((AV.dualHom u).onTp ℓ y) = gong B _ u (touch n y) :=
  Subtype.ext ((AV.dualHom u).naturality ..).symm

variable {N : ℕ} [NeZero N] {x : B.pt (via (F.levelField N))}
    {T D : Primes → B.Hom B}

private theorem fixed (h : Bells B x T D) (hN : ¬ q.val ∣ N) (hℓ : ℓ ≠ q) :
    (ratPlace q).inertia ≤ (B.dual.ρT ℓ).ker ∧
    let F := B.dual.ρT ℓ (ratPlace q).arithFrob
    (AV.dualHom (T q)).onTp ℓ * F =
      F^2 + q.val • (AV.dualHom (D q)).onTp ℓ := by
  have hm (n : ℕ) : ¬ q.val ∣ ℓ.val^n := by
    intro e
    exact hℓ (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop ℓ.prop).mp
      (q.prop.dvd_of_dvd_pow e)).symm)
  constructor
  · obtain ⟨c, hc, g⟩ := h.inertia_torsion hN
    rintro _ ⟨σ, hσ, rfl⟩
    change B.dual.ρT ℓ (loc q σ) = 1
    refine LinearMap.ext fun y => by_touch c hc fun n => ?_
    rw [touch_action]; exact g _ (hm n) σ hσ _
  · obtain ⟨c, hc, g⟩ := h.t_frob hN
    refine LinearMap.ext fun y => by_touch c hc fun n => ?_
    rw [sq, Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, map_add, map_nsmul, touch_op, touch_op]
    rw [show (ratPlace q).arithFrob = loc q (Fq q) from rfl]
    simp_rw [touch_action]
    exact g _ (hm n) _

private theorem square {L : Type} [Field L] [NumberField L] [Places L]
    (w : FPlace L) (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L) :
    ∃ g : GalAbs ℚ,
      (∀ τ ∈ w.inertia, g * GalAbs.restrict i τ * g⁻¹ ∈ (ratPlace w.p).inertia) ∧
      (g * GalAbs.restrict i w.arithFrob * g⁻¹) *
        ((ratPlace w.p).arithFrob ^ w.inertiaDeg ℚ)⁻¹ ∈ (ratPlace w.p).inertia := by
  let := w.completionAlg w.below_rat
  obtain ⟨g, s⟩ := (w.isCompletionTower w.below_rat).exists_square i IsAlgClosed.lift
  exact ⟨g, fun τ hτ => (s.mem_inertia_iff τ).mpr hτ, s.restrict_arithFrob⟩

namespace Bells

variable [Places ℚ] (w : FPlace ℚ)

/-- Inertia and the Frobenius relation on integral Tate modules. -/
theorem tate_impl (h : Bells B x T D) (hN : ¬ w.p.val ∣ N) (hℓ : ℓ ≠ w.p) :
    w.inertia ≤ (B.dual.ρT ℓ).ker ∧
    let F := B.dual.ρT ℓ w.arithFrob
    (AV.dualHom (T w.p)).onTp ℓ * F =
      F^2 + w.p.val • (AV.dualHom (D w.p)).onTp ℓ := by
  obtain ⟨g, hg, hf⟩ := square w (.id _ _)
  obtain ⟨hi, he⟩ := fixed h hN hℓ
  have id (τ : GalAbs ℚ) : GalAbs.restrict (.id _ _) τ = τ :=
    DFunLike.ext _ _ (GalAbs.restrict_apply (.id _ _) τ)
  erw [id, FPlace.inertiaDeg_self, pow_one] at hf
  let ρ := B.dual.ρT ℓ
  constructor
  · intro τ hτ
    specialize hg τ hτ
    erw [id] at hg
    have n : ρ.ker.Normal := inferInstance
    simpa [← mul_assoc] using n.conj_mem _ (hi hg) g⁻¹
  · let φ := loc w.p (Fq w.p)
    have hs : SemiconjBy (ρ g) (ρ w.arithFrob) (ρ φ) := by
      have e : ρ (g * w.arithFrob * g⁻¹ * φ⁻¹) = 1 := hi hf
      rw [SemiconjBy, ← map_mul, ← map_mul]
      conv_rhs => rw [← one_mul (ρ _), ← e, ← map_mul, ← mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_right]
    have hc (u : B.dual.Hom B.dual) : SemiconjBy (ρ g) (u.onTp ℓ) (u.onTp ℓ) :=
      (GS.onTp_comm ..).symm
    dsimp only
    apply ((Group.isUnit g).map ρ).mul_right_inj.mp
    rw [((hc _).mul_right hs).eq, mul_add, (hs.pow_right _).eq,
      mul_smul_comm, (hc _).eq, ← smul_mul_assoc, ← add_mul]
    exact congrArg (· * ρ g) he

theorem complex_impl [Algebra ℚ_[ℓ] ℂ] (h : Bells B x T D)
    (hN : ¬ w.p.val ∣ N) (hℓ : ℓ ≠ w.p) :
    w.inertia ≤ (B.dual.ρVC ℓ).ker ∧
    let F := B.dual.ρVC ℓ w.arithFrob
    (AV.dualHom (T w.p)).onVpC ℓ * F =
      F^2 + w.p.val • (AV.dualHom (D w.p)).onVpC ℓ := by
  let g := (Module.End.baseChangeHom ℚ_[ℓ] ℂ _).toRingHom.comp
    (Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] (B.dual.Tp ℓ)).toRingHom
  obtain ⟨hi, he⟩ := tate_impl w h hN hℓ
  constructor
  · intro τ hτ
    have h1 : B.dual.ρT ℓ τ = 1 := hi hτ
    change g (B.dual.ρT ℓ τ) = 1
    rw [h1, map_one]
  · have h1 := congrArg g he
    rw [map_mul, map_add, map_pow, map_nsmul] at h1
    exact h1

end Bells
end BSD.P8.Flute.Chimes

end OAI.NumberTheory.BirchSwinnertonDyer
