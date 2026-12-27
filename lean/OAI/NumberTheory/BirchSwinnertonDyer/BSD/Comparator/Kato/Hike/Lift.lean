module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike.Ridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.Shelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CharacteristicZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Corridor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt.AdicLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# Division with character values over larger rings

Move out along a tangent direction in the formal group of a model.
Multiplicative characters move by the corresponding differential.
If moving over an integer ring extension, with a group of automorphisms,
division points also obey exactly the Kummer law seen through these
coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
open Common Hodge _root_.CategoryTheory CategoryTheory
open scoped LocalIntAlgebra

variable {p : Nat.Primes}

open GS

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

-- Cf. [`Evaluates.formal`](../../../Common/GS/Char.lean).
private lemma eva {G : GS S} (χ : TestChar p G) (i : S →+* T)
    {x : G.pt i} {y} (h : χ.Evaluates x y)
    (a : (G.bc i).Lie) (d : (Gm T).Lie)
    (he : χ.Evaluates (a := (algebraMap T (DualNumber T)).comp i) a.val d.val)
    (hx : (G.bc i).IsFormalLog p 2 x a) :
    (Gm T).IsFormalLog p 2 y d := by
  intro k
  refine TestChar.Evaluates.unique_nil (χ := χ)
    ((h.nsmul (p.val^k)).map (algebraMap T (TruncRing p (2 * (2+k)-1) T)) rfl) ?_ ⟨_, nil_trunc ..⟩
  erw [hx k]
  exact he.map _ _

attribute [local instance] FormalBase.complete

variable (G : GS R) [G.IsSmooth] (e : R →+* S) {f : R →+* T} (i : S →+* T)
    [FormalBase p S] [FormalBase p T]

-- Evaluate on a division point y. When σ translates y by the
-- image of t and t evaluates to z, this value changes by z.
private lemma record (h : i.comp e = f) (χ : TestChar p (G.bc e)) (w : G.Lie) (b : T)
    (n : ℕ) (y : G.pt f)
    (hy : p.val^n • y = (G.bc f).formalExp p le_rfl (b • G.lieBaseChange f w)) :
    let d := b • (Gm S).lieBaseChange i (χ.diff (G.lieBaseChange e w))
    ∃ v : Additive Tˣ, p.val^n • v = (Gm T).formalExp p le_rfl d ∧
      ∀ (σ : T →+* T) (_ : σ.comp i = i) (hσ : σ.comp f = f)
          (t : G.pt e) (z : Additive Sˣ),
        χ.Evaluates (a := RingHom.id _) t z →
        G.map σ hσ y = y + G.map i h t →
        σ v.toMul.val = v.toMul.val * i z.toMul.val := by
  subst f
  let x := b • G.lieBaseChange (i.comp e) w
  have htop : TopPrimary p (G := G.bc e) (a := i) y := by
    apply TopPrimary.root n
    rw [hy]
    rintro U _ _ f' rfl hp
    exact topPrimary_exp le_rfl x f' rfl hp
  obtain ⟨v, hv⟩ := χ.exists_eval htop
  refine ⟨v, ?_, fun σ hσ _ t z he ht => ?_⟩
  · symm
    refine ((Gm T).formalExp_eq_iff p le_rfl _ _).mpr
      (eva χ i (hv.nsmul _) x _ ?_ ?_)
    · dsimp only [x]
      rw [← G.lieMap_lieBaseChange (f := e) i rfl, Lie.smul_val, Lie.smul_val]
      exact ((χ.eval_diff _).map _ _).map _ (by
        ext s <;> simp [DualNum.scale])
    · erw [hy]
      exact (G.bc (i.comp e)).isFormalLog_formalExp p le_rfl x
  · have h1 := hv.map σ hσ
    erw [ht] at h1
    exact congrArg (fun z => z.toMul.val) (h1.unique (hv.add (he.map i rfl)))
end

variable {E : EC ℚ} {K : Base p}

def Sturdy (M : Post E K) : Prop :=
  (M.scheme.bc (algebraMap (LocalInt K) K)).FiniteHeight ∧
  (M.scheme.bc (IsLocalRing.residue _)).FiniteHeight

variable {H : Type} [NontriviallyNormedField H] [IsUltrametricDist H] [NormedAlgebra K H]
    {M : Post E K} (s : Sturdy M)

include s in
private lemma lift_surj [M.scheme.IsSmooth] [IsAlgClosed H] {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun y : M.scheme.pts (LocalInt H) => n • y) :=
  FiniteHeight.nsmul_surjective K _ s.1 s.2 hn H _ (algebraMap K H) rfl

variable [CharZero H] [NormedAlgebra (Cp p) H] [IsScalarTower K (Cp p) H]

attribute [local instance] LocalInt.scalarTower_trans

variable [M.scheme.IsSmooth] [M.scheme.Separated] [IsAlgClosed H]

include s in
-- The model torsion point lifts from Cp.
private lemma lift_back {n : ℕ} (y : M.scheme.pts (LocalInt H)) (hy : p.val^n • y = 0) :
    ∃ t : M.scheme.intTate K, M.scheme.mapPts
      (IsScalarTower.toAlgHom (LocalInt K) (CpInt p) (LocalInt H)) (t n) = y := by
  have hn := pow_pos p.property.pos n
  let Y := M.scheme.tors (p.val^n)
  -- As in FiniteHeight.system_nonempty
  have : IsAdicComplete (IsLocalRing.maximalIdeal (LocalInt K)) (LocalInt K) := by
    obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible (LocalInt K)
    rw [hz.maximalIdeal_eq]
    exact LocalInt.isAdicComplete z (LocalInt.mem_maximalIdeal_iff.mp hz.not_isUnit)
  obtain ⟨shelf⟩ := FiniteHeight.shelf_tors K _ s.1 s.2 hn
  have h1 : Nat.card (Y.pts (CpInt p)) = shelf.obj.finOrder :=
    (Nat.card_congr (Equiv.ofBijective _ (shelf.local_bijective _)).symm).trans
      (shelf.obj.cardinal_valuation (Cp p) _)
  have h2 : Nat.card (Y.pts (LocalInt H)) = shelf.obj.finOrder :=
    (Nat.card_congr (Equiv.ofBijective _ (shelf.local_bijective _)).symm).trans
      (shelf.obj.cardinal_valuation H _)
  have : Finite (Y.pts (LocalInt H)) :=
    Nat.finite_of_card_ne_zero (h2 ▸ shelf.obj.finOrder_pos.ne')
  let f := IsScalarTower.toAlgHom (LocalInt K) (CpInt p) (LocalInt H)
  have hb : Function.Bijective (Y.mapPts f) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => Subtype.ext
      (M.scheme.map_injective_sep (LocalInt.isometry_algebraMap _ _).injective f.comp_algebraMap
        (congrArg Subtype.val h)), h1.trans h2.symm⟩
  obtain ⟨u, hu⟩ := hb.surjective ⟨y, hy⟩
  obtain ⟨t, ht⟩ := Tate.proj_surjective (p := p) (lift_surj s p.property.pos) n u
  exact ⟨t, congrArg Subtype.val ((congrArg (Y.mapPts f) ht).trans hu)⟩

variable [FormalBase p (LocalInt H)]

/-- The exponential path over H at parameter b. -/
def stroll (M : Post E K) [M.scheme.IsSmooth] (w : M.scheme.Lie) (b : LocalInt H) :
    M.scheme.pts (LocalInt H) :=
  (M.scheme.bc (algebraMap _ _)).formalExp p le_rfl
    (b • M.scheme.lieBaseChange (algebraMap _ _) w)

omit [M.scheme.Separated] [CharZero H] [NormedAlgebra (Cp p) H] [IsScalarTower K (Cp p) H]
  [IsAlgClosed H] in
private lemma stroll_map (w : M.scheme.Lie) (σ : LocalInt H →ₐ[LocalInt K] LocalInt H) (b) :
    M.scheme.mapPts σ (stroll M w b) = stroll M w (σ b) := by
  rw [stroll, stroll, GS.mapPts, M.scheme.map_formalExp_triangle, LinearMap.map_smulₛₗ,
    M.scheme.lieMap_lieBaseChange]
  rfl

def inclineH (M : Post E K) (e : M.scheme.CharPairing K)
    (w : M.scheme.Lie) (b : LocalInt H) (i : E.cofShape) : (Gm (LocalInt H)).Lie :=
  b • (Gm (CpInt p)).lieBaseChange (algebraMap _ _)
    ((e.test (char M i)).diff (M.scheme.lieExtend (CpInt p) w))

def guide (M : Post E K) (e : M.scheme.CharPairing K)
    (w : M.scheme.Lie) (b : LocalInt H) (i : E.cofShape) : Additive (LocalInt H)ˣ :=
  (Gm (LocalInt H)).formalExp p le_rfl (inclineH M e w b i)

variable (e : M.scheme.CharPairing K) (w : M.scheme.Lie) (b : LocalInt H)
open Filter Topology

include s in
lemma lift_step (n : ℕ) :
    ∃ z : M.scheme.pts (LocalInt H), p.val^n • z = stroll M w b ∧
    ∃ v : E.cofShape → Additive (LocalInt H)ˣ,
      (∀ i, p.val^n • v i = guide M e w b i) ∧
      ∀ σ : LocalInt H →ₐ[LocalInt K] LocalInt H, σ b = b →
        σ.toRingHom.comp (algebraMap (CpInt p) _) = algebraMap _ _ →
        ∃ t : M.scheme.intTate K,
          M.scheme.mapPts σ z - z =
            M.scheme.mapPts (IsScalarTower.toAlgHom (LocalInt K) (CpInt p) (LocalInt H)) (t n) ∧
          ∀ i, σ (v i).toMul.val =
            (v i).toMul.val * algebraMap _ _ ((char M i t n).toMul.val) := by
  obtain ⟨z, hz⟩ := lift_surj s (pow_pos p.property.pos n) (stroll M w b)
  dsimp only at hz
  choose v hv f using fun i => record (p := p) M.scheme _ _
    (IsScalarTower.algebraMap_eq (LocalInt K) (CpInt p) (LocalInt H)).symm
    (e.test (char M i)) w b n z hz
  refine ⟨z, hz, v, hv, fun σ hb hc => ?_⟩
  obtain ⟨t, ht⟩ := lift_back s (n := n) (M.scheme.mapPts σ z - z)
    (by rw [smul_sub, ← map_nsmul, hz, stroll_map, hb, sub_self])
  exact ⟨t, ht.symm, fun i => f i _ hc σ.comp_algebraMap _ _
    (e.paired_tate _ t n) (sub_eq_iff_eq_add'.mp ht.symm)⟩

abbrev coordsH (H : Type) [NontriviallyNormedField H] [CharZero H] [NormedAlgebra (Cp p) H] :=
  ((algebraMap (Cp p) H).comp (beam p).toRingHom).toRatAlgHom

def out (M : Post E K) : M.scheme.pts (LocalInt H) →+ E.pts H :=
  (peak E K H).comp (pass H M)

include s in
/-- Multiplicative coordinates for the path and its divisions. -/
theorem reach :
    ∃ u : E.cofShape → H,
      (∀ i, u i ≠ 0 ∧
        Tendsto (fun j : ℕ => (u i ^ (p.val^j) - 1) / p.val^j)
          atTop (𝓝 (p^2 * (b * algebraMap (Cp p) H (incline M e w i))))) ∧
      ∀ n : ℕ, ∃ y : E.pts H, p.val^n • y = out M (stroll M w b) ∧
      ∃ v : E.cofShape → H, (∀ i, v i ^ (p.val^n) = u i) ∧
        ∀ σ : H →+* H, Isometry σ → σ b = b →
          (∀ c, σ (algebraMap (Cp p) H c) = algebraMap _ _ c) →
          ∃ z, E.mapPts σ.toRatAlgHom y - y =
              E.mapPts (coordsH (p := p) H) (E.tateCofEquiv p z n) ∧
            ∀ i, σ (v i) / v i =
              algebraMap (Cp p) H (algebraMap _ _ (zeta p n)) ^
                (PadicInt.toZModPow n (z i)).val := by
  have hp := norm_small K H
  have ne (x : Additive (LocalInt H)ˣ) : (x.toMul.val : H) ≠ 0 :=
    fun h => x.toMul.ne_zero (Subtype.ext h)
  refine ⟨fun i => (guide M e w b i).toMul.val, fun i => ⟨ne _, ?_⟩, fun n => ?_⟩
  · have lim := ((Gm (LocalInt H)).isFormalLog_formalExp p le_rfl (inclineH M e w b i)).tendsto_Gm
      hp (by decide)
    rw [inclineH, map_smul (Gm.dlog _), Gm.dlog_lieBaseChange] at lim
    exact lim
  obtain ⟨y, hy, v, hv, g⟩ := lift_step s e w b n
  refine ⟨out M y, by rw [← map_nsmul, hy], fun i => (v i).toMul.val,
    fun i => congrArg (fun z => (z.toMul.val : H)) (hv i), fun σ hs hb hc => ?_⟩
  let τ : H →ₐ[K] H := ⟨σ, fun x => by
    rw [IsScalarTower.algebraMap_apply K (Cp p) H]
    exact hc _⟩
  let a : LocalInt H →ₐ[LocalInt K] LocalInt H :=
    ⟨LocalInt.map σ (hs.norm_map_of_map_zero (map_zero σ)), fun x => Subtype.ext (τ.commutes x)⟩
  obtain ⟨t, ht, ht'⟩ := g a (Subtype.ext hb) (RingHom.ext fun x => Subtype.ext (hc x))
  refine ⟨code M t, ?_, fun i => ?_⟩
  · change E.mapPts τ.toRingHom.toRatAlgHom (peak E K H (pass H M y))
      - peak E K H (pass H M y) = _
    let j := IsScalarTower.toAlgHom K (Cp p) H
    rw [peak_map, pass_move M a τ rfl, ← map_sub, ← map_sub, ht, ← pass_move M _ j rfl,
      ← peak_map, peak_pass, GS.mapPts_mapPts]
    rfl
  · rw [div_eq_iff (ne _), mul_comm]
    refine (congrArg Subtype.val (ht' i)).trans ?_
    rw [← map_pow, ← map_pow]
    exact congrArg (fun x => ((v i).toMul.val : H) * algebraMap (Cp p) H x)
      (coe_zetaTate p (code M t i) n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
