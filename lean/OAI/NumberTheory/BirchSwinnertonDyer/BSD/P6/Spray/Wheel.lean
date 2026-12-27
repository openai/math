module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Fly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Roller.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Roller.Hubs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Gear
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Euler relation of flying classes

In `Flies.wheel`, raising the tower levels from `D_j` to `ℓ D_j` at a
fresh prime `ℓ` gives a relation with Euler factor `1 - a_ℓ v + ℓ v²`.
Here `v` is the character value on arithmetic Frobenius at `ℓ`, divided
by `ℓ`.

Both sides retain a factor ("deck degree"). The character
need only factor through the smaller of the two towers.

-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Plate Patch Esis Esis.Garden Lever Esis.Polar Roller Sing
open CategoryTheory Filter
open scoped Common.Analytic
open Nat (Primes)

variable {p : Primes} {s s' : Stair p} {g : Tail s} {g' : Tail s'} {E : EC ℚ}
variable {φ : Pose s E} {φ' : Pose s' E} {k : Kite g} {k' : Kite g'}
variable {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]
  [IsTopologicalRing R] [CompactSpace R] [T2Space R] [IsLinearTopology R R]

section Grid

variable {ℓ : Primes} {j : ℕ} {d : s.D j ∣ s'.D j} {e : ℓ.val ∣ s'.D j}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Finite A]
  {χ : Γ →* A} (r : Rim s j χ)
  (G : Device d ℓ.val e 0 (level φ j) (level φ' j) (E.ap ℓ))

private lemma hecke (m : (ZMod (s.D j))ˣ) (hm : m.val = ℓ.val) (u v) :
    ∑ i, G.k i • (r.inflate d).symbol φ' (G.hom i ≫ u) (G.hom i ≫ v) =
      ((sheet d : A) * factor ℓ.val (s.D j) (E.ap ℓ) (r.wt m)) • r.symbol φ u v := by
  refine r.hecke φ (r.inflate d) φ' G.hom G.k (fun i => r.wt m ^ G.i i) _ ?_ ?_ u v
  · intro i x
    rw [r.wt_inflate, MonoidHom.comp_apply, phase_grid G m hm, map_mul, map_pow]
  · intro x
    have h := G.wheel (r.wt m) x
    simp_rw [pow_zero, mul_one, pour_level, mul_smul ((_ : ℤ) : A), Int.cast_smul_eq_zsmul] at h
    exact h

include G in
private lemma incidence (m : (ZMod (s.D j))ˣ) (hm : m.val = ℓ.val)
    (down : Garden.down d 0 ≫ φ.low j = φ'.low j)
    (hp : redTile d (k'.P j) = k.P j) (hP : redTile e (k'.P j) = ![1, 0])
    (hc : g.l.c = g'.l.c) (hc' : g.r.c = g'.r.c) :
    (sheet d : A) • (r.inflate d).symbol φ' (gem₁ k' j) (gem₂ k' j) =
      ((sheet d : A) * factor ℓ.val (s.D j) (E.ap ℓ) (r.wt m)) •
        r.symbol φ (gem₁ k j) (gem₂ k j) := by
  let F P Q := (r.inflate d).symbol φ' (unit g'.l.c P) (unit g'.r.c Q)
  have deck (n : (redLabel d).ker) :
      F (display n.val (k'.P j)) (display n.val (s'.Q j)) =
        (r.inflate d).symbol φ' (gem₁ k' j) (gem₂ k' j) := by
    dsimp only [F]
    rw [← deck_unit g'.l.coprime6 (nsmul_ne (g'.l.coprime j) (k'.P_ne_zero j)),
      ← deck_unit g'.r.coprime6 (nsmul_ne (g'.r.coprime j) (s'.Q_ne_zero j)),
      r.orbit φ d φ' down n.property]
    rfl
  have hs := G.incidence _ _ hP (s'.Q_red _) F
  have hq : redTile d (s'.Q j) = s.Q j := s'.Q_red _
  simp_rw [hp, hq, deck, Finset.sum_const, Finset.card_univ] at hs
  rw [← hecke r G m hm]
  conv_lhs => rw [sheet, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul, hs]
  refine Finset.sum_congr rfl fun i _ => congrArg (G.k i • ·) ?_
  rw [gem₁, gem₂, hc, hc']
  have h := (r.inflate d).grid φ'
    (fun P : G.clump i (k.P j) => unit g'.l.c P.val)
    (fun Q : G.clump i (s.Q j) => unit g'.r.c Q.val)
    (G.hom i ≫ unit g'.l.c (k.P j)) (G.hom i ≫ unit g'.r.c (s.Q j))
    (unit_grid G g'.l.coprime6 (g'.l.coprime j) (k.P_ne_zero j) i)
    (unit_grid G g'.r.coprime6 (g'.r.coprime j) (s.Q_ne_zero j) i)
  rw [← h]
  change _ = ∑ P : G.clump i (k.P j), ∑ Q : G.clump i (s.Q j), F P Q
  simp only [← Finset.attach_eq_univ, Finset.sum_attach]
  exact (Finset.sum_attach _ (fun x => ∑ y ∈ G.clump i (s.Q j), F x y)).symm

end Grid

public theorem Flies.wheel {χ : Γ →* R} {z z'} (hz : Flies φ k χ z) (hz' : Flies φ' k' χ z')
    {M : ℕ} [NeZero M] (ht : Turns p M χ) (hm : M ∣ s.D 0)
    (ℓ : Primes) (hl : ¬ ℓ.val ∣ s.D 0) (hg : E.degree ℓ = 2)
    (eig : Eigen φ.toPoseD ℓ.val (E.ap ℓ))
    (h : ∀ j, s'.D j = s.D j * ℓ.val) (d : ∀ j, s.D j ∣ s'.D j) (e : ∀ j, ℓ.val ∣ s'.D j)
    (down : Garden.down (d 0) 0 ≫ φ.f = φ'.f)
    (hp : ∀ j, redTile (d j) (k'.P j) = k.P j)
    (hP : ∀ j, redTile (e j) (k'.P j) = ![1, 0])
    (hc : g.l.c = g'.l.c) (hc' : g.r.c = g'.r.c) :
    Coin (E.gear p χ)
      ((Nat.card (Label ℓ.val) : R) • z')
      ((Nat.card (Label ℓ.val) : R) • E.token p χ ℓ • z) := by
  have hn (j) : (s.D j).Coprime ℓ.val := coprime_level (ℓ.prop.coprime_iff_not_dvd.mpr hl).symm j
  have hlp : ℓ ≠ p := fun eq => hl (eq ▸ s.dvd)
  rw [← mul_smul]
  refine coin hz hz' _ _ ?_
  intro a
  obtain ⟨j, ⟨ρ⟩, ν, hν⟩ := (ht.probe_stair a s hm).exists
  let r : Rim s j (pushC a.f.toRingHom χ) := ⟨ρ, ν, hν⟩
  have n : ¬ ℓ.val ∣ s.D j := ℓ.prop.coprime_iff_not_dvd.mp (hn j).symm
  let σ := (ratPlace ℓ).arithFrob
  let m := cycMod ℚ (s.D j) σ
  have mℓ : m.val = ℓ.val := cycMod_arithFrob (ratPlace ℓ) n
  have wt : r.wt m = Ring.inverse (ℓ.val : a.A) * a.f (χ σ) := by
    have cy : (cycl a.A σ).val = ℓ.val := by
      rw [cycl_of_zmod r.ρ]
      rw [cycMod_cast σ (s.power j), mℓ, map_natCast, map_natCast]
    rw [r.wt_cyc σ, ← cy, Ring.inverse_unit]
    rfl
  have tok : a.f (E.token p χ ℓ) =
      factor ℓ.val (s.D j) (E.ap ℓ) (r.wt m) := by
    refine (E.map_token_ring χ hlp a.f.toRingHom).trans ?_
    rw [factor, _root_.ite_eq_right n, wt]
    simp [EC.eulerPoly, EC.detCoeff, hg, σ]
  have dl : Garden.down (d j) 0 ≫ φ.low j = φ'.low j := by
    rw [Pose.low, Pose.low, ← down, ← Category.assoc, Garden.down_comp,
      ← Category.assoc, Garden.down_comp]
  have eigj : Eigen (level φ j) ℓ.val (E.ap ℓ) :=
    eigen_lift (s.base j) rfl eig
  obtain ⟨G⟩ := gears (φ := level φ j) (ψ := level φ' j) (h j) ℓ.prop (d j) (e j) dl (E.ap ℓ)
    (fun _ => eigj) 0
  refine ⟨j, r, r.inflate (d j), ?_⟩
  rw [map_mul, tok, map_natCast, ← sheet_card (h j) (d j) (hn j)]
  exact incidence r G m mℓ dl (hp j) (hP j) hc hc'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
