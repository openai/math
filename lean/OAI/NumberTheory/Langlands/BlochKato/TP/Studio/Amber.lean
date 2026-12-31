module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shade
public import OAI.NumberTheory.Langlands.BlochKato.TP.MigrationStir

/-!
# p-adic scalar operators

On migrated shade by a sequence of integer representatives. We also
use sequences of p-adics; the action only depends on residue classes
at level.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
open Scale DC Filter
open scoped ENNReal

namespace Fabric
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (F : Fabric R D)

private theorem int_apply {G : DC R} (z : ℤ) (x) :
    (z : G.End).f x = z • x := by
  rw [← zsmul_one, Hom.zsmul_f]
  rfl

theorem carries_integer (c : Set D) (z : ℤ) :
    ∃ k : F.Carries F (z : F.A.End) 0, (z : F.Op F c 0) = k.op _ := by
  refine ⟨fun d x hx => ?_, ?_⟩
  · change (z : F.A.End).f x ∈ (F.w (d+0)).space
    rw [add_zero, int_apply]
    exact Submodule.smul_of_tower_mem _ z hx
  · apply Op.ext_diag
    intro d
    rw [← Op.diagRing_apply, map_intCast]
    apply Hom.ext_apply
    intro x
    obtain ⟨x, rfl⟩ := F.rf_surj _ _ x
    erw [int_apply, ← map_zsmul, Op.diag, Carries.op_map, Carries.map_rf]
    apply congrArg _ (Subtype.ext ?_)
    exact (int_apply z _).symm

end Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem Fixed.zcongr (S : Fixed K) {V : Coef} (z t : ℤ)
    (h : ∀ x : V, z • x = t • x) :
    z • (LinearMap.id : Module.End S.E.R (S.M V)) = t • LinearMap.id := by
  let f := AddMonoidHom.id V
  have e (a : ℤ) : S.map (a • f) = a • S.map f :=
    map_zsmul (AddMonoidHom.mk' S.map S.map_add) _ _
  rw [← S.map_id, ← e, ← e]
  exact congrArg S.map (AddMonoidHom.ext h)

namespace Raw
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P b T) (I : Batch)

abbrev zpen (z : ℕ → ℤ) : U.Pen := fun n => z n • LinearMap.id

theorem zbase (z : ℕ → ℤ) (n : ℕ) :
    U.strokeBase (U.zpen z) n = ↑(z n) := by
  rw [← zsmul_one]
  unfold strokeBase zpen
  have e : Lens.map (R := (E n).R) (M := U.M n) (z n • LinearMap.id) =
      z n • Lens.map LinearMap.id :=
    map_zsmul (Lens.mapAdd (M := U.M n) (R := (E n).R)) (z n) LinearMap.id
  rw [Lens.map_id] at e
  exact e

theorem zpool (z : ℕ → ℤ) :
    (U.pool I).Carries (U.pool I) (U.strokePool I (U.zpen z)) 0 :=
  T.fleet_carries _ _ _ draw_zero (.of_forall fun n _ => by
    rw [zbase]
    obtain ⟨k, _⟩ := (U.base n).carries_integer ∅ (z n)
    exact k)

theorem zinks (z : ℕ → ℤ) :
    T.InksOp (U.strand I) (U.strand I) Cart.empty draw_zero
      ((U.zpool I z).op _) (fun n _ => ↑(z n)) :=
  T.inks_carries Cart.empty draw_zero (U.zpool I z)
    (.of_forall fun n _ => by
      rw [zbase]
      exact (U.base n).carries_integer ..)

/-- Integer sequences as operators on pool. -/
def zpoolRing : (ℕ → ℤ) →+* (U.pool I).Op (U.pool I) ∅ 0 where
  toFun z := (U.zpool I z).op _
  map_add' a b := (U.zinks I _).eq <|
    ((U.zinks I a).add (U.zinks I b)).of_ae <|
      .of_forall fun _ _ => (Int.cast_add ..).symm
  map_mul' a b := (U.zinks I _).eq <|
    ((U.zinks I a).comp (U.zinks I b)).pay draw_zero (add_zero _).le <|
      .of_forall fun n _ => ⟨(add_zero _).le, Int.cast_mul (a n) (b n)⟩
  map_zero' := (U.zinks I _).eq <|
    Point.Transfer.InksOp.zero.of_ae <| .of_forall fun _ _ => Int.cast_zero.symm
  map_one' := (U.zinks I _).eq <|
    Point.Transfer.InksOp.id.of_ae <| .of_forall fun _ _ => Int.cast_one.symm

theorem zpoolRing_congr {a b}
    (h : ∀ᶠ n in uf.f, U.zpen a n = U.zpen b n) :
    U.zpoolRing I a = U.zpoolRing I b := by
  have swap {f g} (h : (U.pool I).Carries (U.pool I) f 0)
      (k : (U.pool I).Carries (U.pool I) g 0) (e : f = g) :
      h.op ∅ = k.op ∅ := by subst g; rfl
  exact swap (U.zpool I a) (U.zpool I b)
    (T.dcMap_congr (h.mono fun _ e _ => congrArg Lens.map e))

end Raw

namespace Aura
variable (A : Aura K) (p : ℕ) [Fact p.Prime] (I : Batch)

theorem zpool_congr {a b : ℕ → ℤ}
    (h : ∀ᶠ n in uf.f, (a n : digit p (height p n)) = ↑(b n)) :
    (A.shade p).zpoolRing I a = (A.shade p).zpoolRing I b := by
  refine (A.shade p).zpoolRing_congr I (h.mono fun n e => ?_)
  apply A.fixed.zcongr (V := light p n)
  intro x
  funext i
  change a n • (x i : digit p _) = b n • x i
  rw [zsmul_eq_mul, zsmul_eq_mul, e]

def flick (x : ℕ → ℤ_[p]) (n : ℕ) : ℤ :=
  (ZMod.intCast_surjective (digit.trunc p (height p n) (x n))).choose

theorem flick_eq (x) (n) :
    ↑(flick p x n) = digit.trunc p (height p n) (x n) :=
  (ZMod.intCast_surjective _).choose_spec

def amberArray : (ℕ → ℤ_[p]) →+* (A.reef p I).F.Op (A.reef p I).F ∅ 0 where
  toFun x := (A.shade p).zpoolRing I (flick p x)
  map_zero' := (A.zpool_congr p I (.of_forall fun n => by
    rw [flick_eq, Pi.zero_apply, map_zero, Pi.zero_apply, Int.cast_zero])).trans
    (map_zero ((A.shade p).zpoolRing I))
  map_one' := (A.zpool_congr p I (.of_forall fun n => by
    rw [flick_eq, Pi.one_apply, map_one, Pi.one_apply, Int.cast_one])).trans
    (map_one ((A.shade p).zpoolRing I))
  map_add' _ _ := (A.zpool_congr p I (.of_forall fun n => by
    rw [flick_eq, Pi.add_apply, map_add, Pi.add_apply, Int.cast_add, flick_eq, flick_eq])).trans
    (map_add ((A.shade p).zpoolRing I) _ _)
  map_mul' _ _ := (A.zpool_congr p I (.of_forall fun n => by
    rw [flick_eq, Pi.mul_apply, map_mul, Pi.mul_apply, Int.cast_mul, flick_eq, flick_eq])).trans
    (map_mul ((A.shade p).zpoolRing I) _ _)

/-- p-adic operators on migrated shade. -/
def amber : ℤ_[p] →+* (A.reef p I).F.Op (A.reef p I).F ∅ 0 :=
  (A.amberArray p I).comp (Pi.constRingHom _ _)

theorem amber_trunc (x : ℕ → ℤ_[p])
    (h : ∀ᶠ n in uf.f, (p : ℤ_[p])^height p n ∣ x n) :
    A.amberArray p I x = 0 := by
  refine (A.zpool_congr p I (a := flick p x) ?_).trans (map_zero _)
  filter_upwards [h] with n hn
  rw [flick_eq, (digit.trunc_eq_zero_iff_dvd ..).mpr hn, Pi.zero_apply, Int.cast_zero]

theorem amber_cast (z : ℕ → ℤ) :
    A.amberArray p I (fun n => ↑(z n)) = ((A.shade p).zpool I z).op ∅ :=
  A.zpool_congr p I (a := flick p (fun n => ↑(z n))) (b := z)
    (.of_forall fun n => by rw [flick_eq, map_intCast])

theorem amber_stirs (x : ℤ_[p]) (m : I.Mix) :
    (A.amber p I x).Stirs (A.reef p I).spin (A.reef p I).spin m :=
  ((A.shade p).zinks I (flick p (fun _ => x))).stirs m
    (fun _ => .of_forall fun _ _ _ _ _ _ _ _ _ => HEq.rfl)

theorem amber_inks (x : ℤ_[p]) (z : ℕ → ℤ)
    (h : ∀ n, ↑(z n) = digit.trunc p (height p n) x) :
    A.T.InksOp ((A.shade p).strand I) ((A.shade p).strand I) Cart.empty draw_zero
      (A.amber p I x) (fun n _ => ↑(z n)) := by
  have e : A.amber p I x = (A.shade p).zpoolRing I z :=
    A.zpool_congr p I (a := flick p (fun _ => x)) (.of_forall fun n => by rw [flick_eq, h])
  rw [e]
  exact (A.shade p).zinks I z

end Aura
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
