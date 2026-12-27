module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.Shines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.SlantSeq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.CordFlare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Precious
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.PourGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Precious.PreciousCord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CabinSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Flight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PourCord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij

/-!
# One extension with two readouts

Given precious classes and the push map from the modular
family to a curve, produce a twin via pull-push of the slant
cone sequence. It gives an extension class and recipes to
get both its Galois cocycle and its imaginary period.

No analytic or K-theoretic calculation is needed at this stage:
the recipes use the abstract `Lit` and `Shines` conditions.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Sing ExtQ
open scoped Common.Analytic TensorProduct

variable {t : ℕ} {X Y : QP ℚ}

private theorem gal_twist_nat {W : Cord meshQ} (hw : W.Honest)
    (n : ℕ) (p : Nat.Primes) (g : GalAbs ℚ) (v) :
    (W.twist n).gal p g v = cycQ p g ^ n • W.gal p g v := by
  rw [((hw.flight p g).twist (n:ℤ)).eq, zpow_natCast]
  rfl

theorem Precious.spark (l : Lantern X) {x y}
    (hx : Precious X (t+1) x) (hy : Precious X (t+1) y) :
    Precious (X ×ᶜ X) (2*(t+1)) (l.spark x y) := by
  rw [two_mul]
  exact .smul _ (.cup (hx.pull (ProdCat.fst _ _)) (hy.pull (ProdCat.snd _ _)))

namespace Lantern

variable (l : Lantern X)

private theorem surjective_inflateC (K : Type) [Field K] [CharZero K] :
    Function.Surjective (l.inflateC K) :=
  (l.slant.cone.inflate_bijective K here).2

private theorem inflateC_gal (n : ℕ) (p : Nat.Primes) (g : GalAbs ℚ) (v) :
    l.inflateC _ ((l.CC n).gal p g v) =
      cycQ p g ^ n • l.gact _ g (l.inflateC _ v) := by
  rw [gal_twist_nat l.slant.cone.cordQ_honest, map_smul]
  exact congrArg (_ • ·) (l.slant.cone.inflate_cordQ_gal p g v)

end Lantern

variable {f : X ⟶ Y} {e : Y.pt here}
  (h : (X.scene here).Feeds (Y.scene here) t e (f.pt here))
  {l : Lantern X}
  {x y : X.B here ℚ}

open Lantern

private theorem pour_bc (K : Type) [Field K] [CharZero K] (v) :
    (inflateN _ K 1 ((h.pourOne ℚ).baseChange K v)).val =
      h.pour K (inflate _ K v) := by
  exact congrArg Subtype.val (h.inflateN_pourOne K v)

theorem reciprocity (hd : l.Dark)
    (hx : Precious X (t+1) x) (hy : Precious X (t+1) y)
    (proj : Y.Proj) (pt : Y.space.pt (.id ℚ)) (hpt : Y.space.map here rfl pt = e) :
    ∃ T : OneTwin Y (t+2),
      l.Casts (2*(t+1) : ℕ) (h.pourOne ℚ) x y T.seq.cls ∧
      (∀ z, l.Shines (2*(t+1) : ℕ) x y z →
        ∀ r w, (∀ v, (inflateN _ ℂ 1 v).val = h.pour ℂ z → BC.row r v = w) →
          T.Glows r w) ∧
      ∀ p z, l.Lit h p x y z →
        ∃ u, T.HasLift p u ∧ ∀ g, (inflateN _ _ 1 (u g)).val = z g := by
  let n : ℤ := (2*(t+1) : ℕ)
  let m : ℤ := (t+2 : ℕ)
  have hm : n = m + t := by dsimp [m, n]; omega
  have hc : (l.CC n).Honest := l.slant.cone.cordQ_honest.twist n
  have ha := (hx.spark l hy).cord
  have hf := h.cordQ_pourOne proj pt hpt hm
  obtain ⟨T, he, rcp⟩ := Twin.exists_twin (hd.slantSeq n) ha hf hc ((Y.cordNQ_honest 1).twist m)
  have ea : LinearMap.toSpanSingleton ℚ ((X ×ᶜ X).cordQ.twist n).space (l.spark x y) 1 =
      l.spark x y := one_smul ℚ _
  refine ⟨T, ⟨hd, ha, hf, he⟩, ?_, ?_⟩
  · intro z hz r w hw
    obtain ⟨u, hF, hq, hz⟩ := hz
    obtain ⟨v, rfl⟩ := (X.inflate_bijective ℂ here).2 z
    have hu : u ∈ (l.CC n).hodge.F 0 := by
      rw [((l.slant.cone.cord_mh placeQ ()).twist n).eq]
      change u ∈ (l.slant.cone.realize (placeQ ())).F (0+n)
      rw [zero_add]
      exact hF
    obtain ⟨u, hu, h1, hb⟩ := rcp.arch hu (by rw [ea]; exact hq) (l.discrepancy ℂ hz)
    exact ⟨u, hu, h1, _, hb, hw _ (pour_bc h ℂ v)⟩
  · intro p z hz
    obtain ⟨u, hq, hg⟩ := hz
    obtain ⟨u, rfl⟩ := l.surjective_inflateC _ u
    have step (g) : ∃ w,
        (l.CC (2*(t+1) : ℕ)).gal p g u - u = (l.inC ℚ).overQ.baseChange _ w ∧
        (inflateN _ _ 1 ((h.pourOne ℚ).baseChange _ w)).val = z g := by
      obtain ⟨x, hx, hz⟩ := hg g
      obtain ⟨w, rfl⟩ := (X.inflate_bijective _ here).2 x
      refine ⟨w, l.discrepancy _ ?_, (pour_bc h _ w).trans hz⟩
      rw [map_sub, inflateC_gal]
      exact hx
    choose w hw hz using step
    exact ⟨_, rcp.gal p (by rw [ea]; exact l.out_spark _ hq) hw, hz⟩

theorem Precious.cord_gal {n : ℕ} (hx : Precious X n x)
    (p : Nat.Primes) (g : GalAbs ℚ) :
    cycQ p g ^ n • X.cordQ.gal p g (emb _ x) = emb _ x := by
  rw [← gal_twist_nat X.cordQ_honest]
  have hm := hx.cord.flight (Cord.flight_const placeQ p g ℚ (joinsQ g))
    ((X.cordQ_honest.twist n).flight p g) (emb _ (1 : ℚ))
  rw [LinearMap.id_apply, baseChange_emb] at hm
  rw [← one_smul ℚ x]
  exact hm.symm

theorem Precious.gal {n : ℕ} (hx : Precious X n x)
    (p : Nat.Primes) (g : GalAbs ℚ) :
    cycQ p g ^ n •
      X.gact (placeQ ()) ℚ_[p] g (bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom x)
      = bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom x := by
  have h := congrArg (inflate (X.pt (arch (placeQ ()))) ℚ_[p]) (hx.cord_gal p g)
  rw [map_smul, X.inflate_cordQ_gal] at h
  let P : X.B here ℚ_[p] → Prop := fun y ↦ cycQ p g ^ n • X.gact (placeQ ()) ℚ_[p] g y = y
  exact Eq.mp (congrArg P (inflate_emb _ ℚ_[p] x)) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
