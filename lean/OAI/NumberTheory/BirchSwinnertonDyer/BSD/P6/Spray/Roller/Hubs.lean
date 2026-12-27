module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Water

/-!
# Levers at tower levels

Eigencondition, sheet degree, and tuned product formulas

From exact distribution, using the same tuning data as for poured identities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Roller

open Common Plate Esis Esis.Garden Lever Polar Edge
open CategoryTheory Filter
open scoped Common.Analytic
open Nat (Primes)

variable {D L ℓ c : ℕ} [Tall D] [Tall L]

omit [Tall D] in
lemma nsmul_ne {P : Tile D} (h : c.Coprime D) (hp : P ≠ 0) : c • P ≠ 0 :=
  fun e => hp (two_scalars h e (tile_order _))

lemma deck_unit {P : Tile D} (hc : c.Coprime 6) (hp : c • P ≠ 0) (g : Label D) :
    deck g 0 ≫ unit c P = unit c (display g P) := by
  have hn : c • display g P ≠ 0 := by rwa [← map_nsmul, ne_eq, map_eq_zero_iff _ (display g).injective]
  refine ext_rootPt here fun M z hz => ?_
  rw [QP.comp_hom, Sch.comp_app, deck_rootPt _ _ _ hz]
  have hgm : Function.Injective gmval := fun _ _ h => Additive.toMul.injective (Units.ext h)
  apply hgm
  rw [unit_rootPt hc hp _ _ hz, unit_rootPt hc hn _ _ hz]
  exact congrArg (fun x => thetaAt c z (mark D x)) (display_mul g M P)

/-! ### The diagonal isogeny -/

private def isoDiag (r s : ℕ) : Tor →+ Tor where
  toFun := squash r s
  map_zero' := by ext i; fin_cases i <;> simp [squash]
  map_add' _ _ := by ext i; fin_cases i <;> simp [squash]

section
variable {r s a b : ℕ} {z z' : ℂ}

private lemma diag_diag (ha : ℓ = a*r) (hb : ℓ = b*s) (x : Tor) :
    isoDiag a b (isoDiag r s x) = ℓ • x := by
  ext i; fin_cases i
  · exact show a • r • x 0 = _ by rw [ha, ← mul_smul]; rfl
  · exact show b • s • x 1 = _ by rw [hb, ← mul_smul]; rfl

private lemma diag_per (hz : 0 < z.im) (hz' : 0 < z'.im)
    (e : r * z' = s * z) (w : ℂ) :
    isoDiag r s (Y.per z w) = Y.per z' (s*w) := by
  let x := pair z w
  have hx : coord z x = w := coord_pair hz _
  have eq : coord z' (squash r s x) = s * coord z x := by
    change ((r • x 0 : ℝ) : ℂ) * z' + ↑(s • x 1 : ℝ) =
      s * ((x 0 : ℂ) * z + (x 1 : ℂ))
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination (x 0 : ℂ) * e
  rw [← hx, ← eq, Y.per_coord hz', Y.per_coord hz]
  ext i
  fin_cases i
  · exact (AddCircle.coe_nsmul ..).symm
  · exact (AddCircle.coe_nsmul ..).symm

private lemma diag_norm [NeZero ℓ]
    (ha : ℓ = a*r) (hb : ℓ = b*s)
    (hc : c.Coprime 6) (hd : c.Coprime ℓ)
    (hz : 0 < z.im) (hz' : 0 < z'.im)
    (zz : r * z' = s * z)
    (M : Label L) (A : Finset (Tile L)) (x : Tor)
    (hx : c • x ≠ 0)
    (hs : ∀ y, (∃ Q ∈ A, spot M Q = y) ↔ squash r s y = x) :
    ∏ Q : A, thetaAt c z (spot M Q) = thetaAt c z' x := by
  let e : A ≃ {y // isoDiag r s y = x} := Equiv.ofBijective
    (fun Q => ⟨spot M Q, (hs _).mp ⟨Q, Q.property, rfl⟩⟩)
    ⟨fun _ _ f => Subtype.ext (spot_injective M (congrArg Subtype.val f)), fun y => by
      obtain ⟨Q, h, f⟩ := (hs _).mpr y.property
      exact ⟨⟨Q, h⟩, Subtype.ext f⟩⟩
  have hf (y : Tor) : Finite {t // isoDiag r s t = y} := by
    have := finite_division ℓ (isoDiag a b y)
    exact Finite.of_injective (β := {t // ℓ • t = isoDiag a b y})
      (fun t => ⟨t, by rw [← diag_diag ha hb, t.property]⟩)
      (fun _ _ eq => Subtype.ext (Subtype.mk.inj eq))
  have ker (y) (hy) (hry : isoDiag r s y = 0) := two_scalars (x := y) hd hy
    (by rw [← diag_diag ha hb y, hry, map_zero])
  have pos : (s : ℂ) ≠ 0 := by
    have hl := NeZero.ne ℓ
    rw [hb, mul_ne_zero_iff] at hl
    exact_mod_cast hl.2
  rw [← thetaAt_norm hc hz hz' (isoDiag r s) hf ker pos (diag_per hz hz' zz) hx,
    ← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
  rfl

private lemma rescale [NeZero ℓ]
    (ha : ℓ = a*r) (hb : ℓ = b*s)
    (hz : 0 < z.im) :
    0 < (a/(b:ℂ)*z).im ∧ r * (a/(b:ℂ)*z) = s * z := by
  have h₁ : 0 < a := Nat.pos_of_ne_zero
    ((mul_ne_zero_iff.mp (ha ▸ NeZero.ne ℓ)).1)
  have h₂ : 0 < b := Nat.pos_of_ne_zero
    ((mul_ne_zero_iff.mp (hb ▸ NeZero.ne ℓ)).1)
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  constructor
  · simp [Complex.mul_im, Complex.div_im, Complex.div_re]
    positivity
  · field_simp
    have e : (a:ℂ)*r = b*s := by exact_mod_cast ha.symm.trans hb
    linear_combination z * e

end

variable [NeZero ℓ] {d : D ∣ L} {e : ℓ ∣ L} {a : ℤ} {E : EC ℚ}
  {φ : PoseD D E} {ψ : PoseD L E} (g : Device d ℓ e 0 φ ψ a)

lemma unit_grid (hc : c.Coprime 6) (hd : c.Coprime L) {P : Tile D} (hp : P ≠ 0)
    (j : g.J) (x) :
    ∏ Q : g.clump j P, gmval ((unit c Q.val).hom.app here x) =
      gmval ((g.hom j ≫ unit c P).hom.app here x) := by
  have hn := nsmul_ne (hd.of_dvd_right d) hp
  obtain ⟨t⟩ := g.tune j x
  obtain ⟨q, hz, he⟩ := t.at_x
  obtain ⟨hz', zz⟩ := rescale t.ar t.bs hz
  rw [QP.comp_hom, Sch.comp_app, ← he, t.map q hz, book_root, book_root,
    unit_rootPt hc hn _ _ hz',
    ← diag_norm t.ar t.bs hc (hd.of_dvd_right e) hz hz' zz t.M (g.clump j P) _
      (nsmul_spot_ne hn _) (t.split P)]
  refine Finset.prod_congr rfl fun Q _ => unit_rootPt hc (nsmul_ne hd ?_) _ _ hz
  exact fun z => hp (by rw [← g.red Q.property, z, map_zero])

lemma phase_grid (m : (ZMod D)ˣ) (hm : m.val = ℓ)
    (j : g.J) (x) :
    ZMod.unitsMap d (phase here x) =
      m ^ g.i j * phase here ((g.hom j).hom.app here x) := by
  obtain ⟨t⟩ := g.tune j x
  obtain ⟨q, hz, he⟩ := t.at_x
  obtain ⟨hz', _⟩ := rescale t.ar t.bs hz
  rw [← he, t.map q hz, book_root, book_root, phase_rootPt _ _ hz, phase_rootPt _ _ hz',
    ← redLabel_det]
  apply Units.ext
  rw [Units.val_mul, Units.val_pow_eq_pow_val, hm]
  exact t.det


open _root_.Matrix Matrix Function

omit [Tall D] [Tall L] [NeZero ℓ] in
lemma sheet_card (h : L = D*ℓ) (d : D ∣ L) (hc : D.Coprime ℓ) :
    sheet d = Nat.card (Label ℓ) := by
  have e : ℓ ∣ L := h ▸ dvd_mul_left _ _
  have hz : Bijective fun x => (ZMod.castHom d (ZMod D) x, ZMod.castHom e (ZMod ℓ) x) := by
    subst L
    have he : (ZMod.castHom d (ZMod D)).prod (ZMod.castHom e (ZMod ℓ)) =
        (ZMod.chineseRemainder hc).toRingHom := Subsingleton.elim _ _
    change Bijective ((ZMod.castHom d (ZMod D)).prod (ZMod.castHom e (ZMod ℓ)))
    rw [he]
    exact (ZMod.chineseRemainder hc).bijective
  let f : Mat (ZMod L) →+* _ :=
    (ZMod.castHom d (ZMod D)).mapMatrix.prod (ZMod.castHom e (ZMod ℓ)).mapMatrix
  have hf : Bijective f := by
    refine ⟨fun x y he => Matrix.ext (fun i j => hz.injective (Prod.ext
      (congrArg (fun x => x.1 i j) he) (congrArg (fun x => x.2 i j) he))), fun y => ?_⟩
    choose x hx using fun i j => hz.surjective (y.1 i j, y.2 i j)
    exact ⟨.of x, Prod.ext (Matrix.ext fun i j => congrArg Prod.fst (hx i j))
      (Matrix.ext fun i j => congrArg Prod.snd (hx i j))⟩
  have ht : Bijective fun x => (redLabel d x, redLabel e x) :=
    ((Units.mapEquiv (RingEquiv.ofBijective f hf).toMulEquiv).trans MulEquiv.prodUnits).bijective
  refine Nat.card_congr (Equiv.ofBijective (fun x : (redLabel d).ker => redLabel e x)
    ⟨fun x y he => Subtype.ext (ht.injective (Prod.ext ?_ he)), fun n => ?_⟩)
  · exact Eq.trans (show redLabel d x = 1 from x.prop) (show redLabel d y = 1 from y.prop).symm
  · obtain ⟨x, hx⟩ := ht.surjective (1, n)
    exact ⟨⟨x, (Prod.mk.inj hx).1⟩, (Prod.mk.inj hx).2⟩

lemma eigen_lift (d : D ∣ L) (down : Garden.down d 0 ≫ φ.f = ψ.f)
    (h : Eigen φ ℓ a) : Eigen ψ ℓ a := by
  have him (M : Label L) (z) (hz : 0 < z.im) : image ψ M z = image φ (redLabel d M) z := by
    rw [image, ← down, QP.comp_hom, Sch.comp_app, down_rootPt _ _ _ hz]
  let f := ZMod.castHom d (ZMod D)
  have hv (M : Label L) : (redLabel d M).val = M.val.map f := rfl
  constructor
  · intro M N u e z hz
    rw [him _ _ hz, him _ _ hz]
    refine h.scalar _ _ (f u) ?_ _ hz
    rw [hv, hv, e]
    exact Matrix.ext fun i j => map_mul f u _
  · intro M z hz A B ha hb
    have hℓ := NeZero.pos ℓ
    have hz₁ (i : ℕ) : 0 < ((z-i)/ℓ).im := by
      simp [Complex.div_im]
      positivity
    have hz₂ : 0 < (ℓ*z).im := by
      simp
      positivity
    simp_rw [him _ _ hz, him _ _ hz₂, him _ _ (hz₁ _), map_mul]
    refine h.law _ _ hz (redLabel d ∘ A) (redLabel d B) (fun k => ?_) ?_
    · rw [Function.comp_apply, hv, ha]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [hv, hb]
      ext i j; fin_cases i <;> fin_cases j <;> simp

variable {p : Primes} {s : Stair p}

/-- Use the tower pose also at each fixed level. -/
def level (φ : Pose s E) (j : ℕ) : PoseD (s.D j) E :=
  ⟨φ.low j, (φ.feedsLow j here).tends⟩

lemma pour_level (φ : Pose s E) (j) (R : Type) [AddCommGroup R] :
    pour (level φ j) 0 R = (φ.feedsLow j here).pour R := by
  rw [pour]
  congr 2
  rw [PoseD.high, foot_zero_id, Category.id_comp]
  rfl

omit [NeZero ℓ] in
lemma coprime_level (hn : (s.D 0).Coprime ℓ) (j) : (s.D j).Coprime ℓ := by
  rw [s.gap (Nat.zero_le j)]
  exact hn.mul_left ((hn.of_dvd_left s.dvd).pow_left _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Roller
