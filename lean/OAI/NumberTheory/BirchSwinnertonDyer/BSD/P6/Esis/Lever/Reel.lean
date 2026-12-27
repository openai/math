module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.Slide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Concert

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Trail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Pure

/-!
# The wheel on casts

We compare the sheet family and the incidence family.
On each we slide the pullbacks across the cast.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic

open _root_.Matrix Matrix Lantern

variable {D L ℓ t : ℕ} [Tall D] [Tall L]
  {d : D ∣ L} {e : ℓ ∣ L} {a : ℤ}
  {E : EC ℚ} {φ : PoseD D E} {ψ : PoseD L E}

private lemma deck_glides (T : Label L) :
    Glides (family L t).lantern (family L t).lantern (deck T t) :=
  glides_family fun g ↦ ext_ch here fun M z hz x ↦ by
    rw [QP.comp_hom, QP.comp_hom, Sch.comp_app, Sch.comp_app,
      turn_ch _ _ _ hz, deck_ch _ _ _ hz, deck_ch _ _ _ hz, turn_ch _ _ _ hz]

variable (v : Device d ℓ e t φ ψ a)

private lemma glides (hp : 0 < ℓ) (j : v.J) :
    Glides (family L t).lantern (family D t).lantern (v.hom j) := by
  refine glides_family fun g ↦ qp_ext_here fun x ↦ ?_
  obtain ⟨k⟩ := v.tune j x
  obtain ⟨q,hq,h⟩ := k.at_x
  change (v.hom j).pt here (((family _ _).turn g).pt here x) =
    ((family _ _).turn g).pt here ((v.hom j).pt here x)
  have map (q : Plane t) (hq : 0 < q.1.im) :
      (v.hom j).pt here ((book L t here).ch k.M q) =
        (book D t here).ch k.N (k.a/(k.b:ℂ)*q.1, k.b • q.2.1, k.a • q.2.2) := k.map q hq
  have hy : 0 < (k.a/(k.b:ℂ)*q.1).im := by
    have ha : 0 < k.a := Nat.pos_of_mul_pos_right (b := k.r) (k.ar ▸ hp)
    have hb : 0 < k.b := Nat.pos_of_mul_pos_right (b := k.s) (k.bs ▸ hp)
    simpa using mul_pos (div_pos (show 0 < (k.a:ℝ) by positivity)
      (show 0 < (k.b:ℝ) by positivity)) hq
  rw [← h, Family.turn_ch _ _ _ hq, map (g.page q) hq, map q hq, Family.turn_ch _ _ _ hy]
  simp only [Signed.page_apply, Signed.turn_apply, map_nsmul]

/-- Distribution under marking-deck and lever correspondences at a tile. -/
structure Device.Distributes
    (X : Tile D → (vine D t).B here ℚ) (Y : Tile L → (vine L t).B here ℚ)
    (P : Tile L) : Prop where
  deck_eq (g : (redLabel d).ker) :
    (deck g.val t).B here ℚ (Y P) = Y (display g.val P)
  hom_eq (j : v.J) :
    (v.hom j).B here ℚ (X (redTile d P)) = ∑ A ∈ v.clump j (redTile d P), Y A

variable {v}
  {X : Tile D → (vine D t).B here ℚ} {Y : Tile L → (vine L t).B here ℚ}

private lemma spark_reel
    {P Q : Tile L}
    (hp : redTile e P = ![1,0]) (hq : redTile e Q = ![0,1])
    (dx : v.Distributes X Y P) (dy : v.Distributes X Y Q)
    (m : Lantern (vine L t)) :
    (∑ g : (redLabel d).ker,
      m.spark ((deck g.val t).B here ℚ (Y P)) ((deck g.val t).B here ℚ (Y Q))) =
    (∑ j, (v.k j : ℚ) •
      m.spark ((v.hom j).B here ℚ (X (redTile d P))) ((v.hom j).B here ℚ (X (redTile d Q)))) := by
  simp only [dx.deck_eq, dy.deck_eq, dx.hom_eq, dy.hom_eq, spark_sum_l]
  simp only [spark_sum_r, Int.cast_smul_eq_zsmul]
  exact v.incidence P Q hp hq (fun A B ↦ m.spark (Y A) (Y B))

variable {ι : Type} [Fintype ι]
  {P : ι → Tile L} {Q : Tile L}

lemma reel
    (pr : 0 < ℓ)
    (hψ : down d 0 ≫ φ.f = ψ.f)
    (hp : ∀ i, redTile e (P i) = ![1,0]) (hq : redTile e Q = ![0,1])
    (dx : ∀ i, v.Distributes X Y (P i)) (dy : v.Distributes X Y Q)
    {n r : ℤ} {ξ η : (Cord.unit meshQ).Ext (E.qp.cordOne.twist r)}
    (hξ : (family D t).lantern.Casts n ((φ.feedsHigh t here).pourOne ℚ)
      (∑ i, X (redTile d (P i))) (X (redTile d Q)) ξ)
    (hη : (family L t).lantern.Casts n ((ψ.feedsHigh t here).pourOne ℚ)
      (∑ i, Y (P i)) (Y Q) η) :
    η = factor ℓ D a ((ℓ : ℚ)^t) • ξ := by
  obtain ⟨hd, _, hg, _⟩ := id hη
  have hw x : (∑ j, (v.k j : ℚ) •
      (ψ.feedsHigh t here).pourOne ℚ ((v.hom j).B here ℚ x)) =
      ((sheet d : ℚ) * factor ℓ D a ((ℓ:ℚ)^t)) • (φ.feedsHigh t here).pourOne ℚ x := by
    apply Subtype.ext
    simpa [pour] using v.wheel (1:ℚ) x
  have hc x : (∑ g : (redLabel d).ker, (1:ℚ) •
      (ψ.feedsHigh t here).pourOne ℚ ((deck g.val t).B here ℚ x)) =
      (sheet d : ℚ) • (ψ.feedsHigh t here).pourOne ℚ x := by
    have ih (g : (redLabel d).ker) :
        (ψ.feedsHigh t here).pourOne ℚ ((deck g.val t).B here ℚ x) =
          (ψ.feedsHigh t here).pourOne ℚ x := Subtype.ext (pour_deck hψ g x)
    simp [ih, sheet, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  have hz := hξ.yield hd hg _ _ (glides v pr) hw
  have hh := hη.yield hd hg _ _ (fun _ ↦ deck_glides _) hc
  simp only [one_smul, map_sum, spark_sum_l, Finset.smul_sum] at hh hz
  rw [Finset.sum_comm] at hh hz
  simp only [spark_reel (hp _) hq (dx _) dy] at hh
  rw [mul_smul] at hz
  have hs : (sheet d : ℚ) ≠ 0 := by exact_mod_cast (sheet_pos d).ne'
  exact smul_right_injective _ hs (hh.unique hz)

/-! ## For the single-tile classes -/

open Octave

omit [Tall D] [Tall L] in
private lemma ne_zero {R : Tile L} (h : redTile d R ≠ 0) : R ≠ 0 :=
  fun e ↦ h (by rw [e, map_zero])

private lemma raw_distributes (h : L = D*ℓ)
    (v : Device d ℓ e t φ ψ a)
    {R : Tile L} (hp : redTile d R ≠ 0) :
    v.Distributes (raw t) (raw t) R where
  deck_eq g := raw_deck t (ne_zero hp) _
  hom_eq j := by
    obtain ⟨α,hx,hf⟩ := (droplet t hp).fits
    choose! β hy hg using fun S (hs : S ∈ v.clump j (redTile d R)) ↦
      (droplet t (ne_zero (show redTile d S ≠ 0 by rwa [v.red hs]))).fits
    have e : ∑ S ∈ v.clump j (redTile d R), β S = aPull (v.hom j) α := by
      funext x
      obtain ⟨k⟩ := v.tune j x
      obtain ⟨_,hz,he⟩ := k.at_x
      rw [← he]
      exact split_pull h k.ar k.bs ((v.hom j).hol_pt here).smooth
        k.map (k.split _) hf hg hz
    apply (hx.pull (v.hom j)).left
    rw [← e]
    exact Shape.sum hy

theorem carryProof (h : L = D*ℓ) (pr : ℓ.Prime) (d : D ∣ L) (e : ℓ ∣ L)
    (hψ : down d 0 ≫ φ.f = ψ.f)
    (a : ℤ) (ha : ¬ ℓ ∣ D → Eigen φ ℓ a)
    (ht : 0 < t)
    (P : ι → Tile L) (Q : Tile L)
    (hp : ∀ i, redTile e (P i) = ![1,0]) (hq : redTile e Q = ![0,1])
    (hP : ∀ i, redTile d (P i) ≠ 0) (hQ : redTile d Q ≠ 0) :
    proffer ψ t P Q =
      Lever.factor ℓ D a ((ℓ:ℚ)^t) • proffer φ t (redTile d ∘ P) (redTile d Q) := by
  obtain ⟨v⟩ := gears h pr d e hψ a ha t
  have hx := hue_casts (P := redTile d ∘ P) (t := t) hP hQ φ
  have hy := hue_casts (t := t) (fun i ↦ ne_zero (hP i)) (ne_zero hQ) ψ
  rw [lamp_pos _ ht] at hx hy
  have r := reel pr.pos hψ hp hq
    (fun i ↦ raw_distributes h v (hP i)) (raw_distributes h v hQ) hx hy
  rw [proffer, proffer, r, smul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
