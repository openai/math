module

public import OAI.NumberTheory.BirchSwinnertonDyer.LC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Fubini


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {X Y Z X' Y' Z' : P.RAb} {U : P.C}

/-! ### Log determinant -/

theorem IsHaar.image {C : Gauge Y} {v : Y.Part → EReal} (hv : IsHaar C v)
    (f : X ⟶ Y) [IsIso f] :
    IsHaar (C.induced f (C.isClosed_iso f)) (fun A => v (A.image f)) where
  ball t ht := by simpa using hv.ball t ht
  compare t ht s hs := by
    simp only [Gauge.induced_ball, Part.image_preimage_of_epi]
    rw [← h_image, Part.image_preimage_of_epi]
    exact hv.compare t ht s hs
  gain A D hD := by
    rw [hv.gain _ D hD]
    refine iSup_congr fun U => ?_
    have e (x : X U) :
        gainOff (C.induced f (C.isClosed_iso f)) (fun S => v (S.image f)) x D =
          gainOff C v (f x) D := by
      simp [gainOff, Part.cost_preimage]
    simp only [e]
    apply le_antisymm
    · refine iSup_le fun y => iSup_le fun hy => ?_
      obtain ⟨x,hx,rfl⟩ := (Part.image_apply_of_mono ..).mp hy
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    · exact iSup_le fun x => iSup_le fun hx => le_iSup_of_le (f x)
        (le_iSup_of_le ((Part.image_apply_of_mono ..).mpr ⟨x,hx,rfl⟩) le_rfl)

variable [P.Saturated]

namespace LC

theorem isLogDet (hX : LC X) (f : X ⟶ Y) [IsIso f] : IsLogDet f (logDet f) := by
  have hY := hX.iso (asIso f)
  exact Classical.epsilon_spec (p := IsLogDet f)
    ((hY.isLC.induced f (hY.gauge.isClosed_iso f)).isHaar.unique (hY.isHaar.image f))

theorem vol_image (hX : LC X) (f : X ⟶ Y) [IsIso f] (A : X.Part) :
    vol (A.image f) = vol A + logDet f := hX.isLogDet f A

theorem logDet_eq (hX : LC X) (f : X ⟶ Y) [IsIso f] (d : ℝ) {A : X.Part}
    (hA : FiniteVol A) (h : vol (A.image f) = vol A + d) : logDet f = d := by
  rw [hX.vol_image, hA.eFin.add_eq, EReal.coe_eq_coe_iff] at h
  exact h

theorem finiteVol_image (hX : LC X) (f : X ⟶ Y) [IsIso f] (A : X.Part) :
    FiniteVol (A.image f) ↔ FiniteVol A := by
  change EFin _ ↔ EFin _
  rw [hX.vol_image]
  simp

theorem volR_image (hX : LC X) (f : X ⟶ Y) [IsIso f] {A : X.Part} (hA : FiniteVol A) :
    volR (A.image f) = volR A + logDet f := by
  rw [← EReal.coe_eq_coe_iff, ((hX.finiteVol_image f _).mpr hA).coe_volR, hX.vol_image,
    EReal.coe_add, hA.coe_volR]

theorem logDet_id (hX : LC X) : logDet (𝟙 X) = 0 :=
  hX.logDet_eq _ _ (hX.isLC.finiteVol zero_lt_one) (by simp)

theorem logDet_comp (hX : LC X) (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] [IsIso g] :
    logDet (f ≫ g) = logDet f + logDet g := by
  refine hX.logDet_eq _ _ (hX.isLC.finiteVol zero_lt_one) ?_
  rw [Part.image_comp, (hX.iso (asIso f)).vol_image, hX.vol_image, add_assoc, EReal.coe_add]

theorem logDet_inv (hX : LC X) (f : X ⟶ Y) [IsIso f] :
    logDet (inv f) = - logDet f :=
  eq_neg_of_add_eq_zero_right (by rw [← hX.logDet_comp, IsIso.hom_inv_id, hX.logDet_id])

theorem vol_preimage (hX : LC X) (f : X ⟶ Y) [IsIso f] (S : Y.Part) :
    vol (S.preimage f) + logDet f = vol S := by
  rw [← hX.vol_image, Part.image_preimage_of_epi]

theorem volAt_image (hX : LC X) (f : X ⟶ Y) [IsIso f] (x y : ℝ) (A : X.Part) :
    volAt y (A.image f) = volAt x A + ((logDet f + y - x : ℝ) : EReal) := by
  rw [volAt, volAt, hX.vol_image, add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add,
    add_sub_cancel]

end LC

theorem vol_of_isZero (hz : IsZero X) (A : X.Part) : vol A = 0 := by
  have hX : LC X := .of_isZero hz
  rw [← hX.normalized]
  congr 1
  ext U x
  have : x = 0 := RAb.congr_apply ((IsZero.iff_id_eq_zero X).mp hz) x
  simp [this]

theorem finiteVol_of_isZero (hz : IsZero X) (A : X.Part) : FiniteVol A := by
  change EFin _
  rw [vol_of_isZero hz]
  exact .zero

theorem logDet_of_isZero (hz : IsZero X) (f : X ⟶ Y) [IsIso f] : logDet f = 0 := by
  refine (LC.of_isZero hz).logDet_eq f 0 (finiteVol_of_isZero hz ⊤) ?_
  rw [vol_of_isZero hz, vol_of_isZero (hz.of_iso (asIso f).symm)]
  simp

/-! ### Fubini normalization -/

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem exists_unique_defect (s : LC.SES f g) : ∃! d, IsDefect f g d := by
  exact Impl.exists_unique_defect s

theorem isDefect (s : LC.SES f g) : IsDefect f g (defect f g) :=
  Classical.epsilon_spec (exists_unique_defect s).exists

theorem defect_eq (s : LC.SES f g) {d : ℝ} (h : IsDefect f g d) :
    defect f g = d :=
  (exists_unique_defect s).unique (isDefect s) h

end BSD.P3.Vol

open BSD BSD.Probe BSD.Probe.RAb BSD.P3.Vol

namespace CategoryTheory.ObjectProperty.SES
open _root_.CategoryTheory.ObjectProperty

variable {P : Probe.{u}} [P.Saturated]
variable {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem fiber (s : LC.SES f g) (S : Y.Part) :
    vol S ≤ vol (S.image g) + vol (S.preimage f) + defect f g :=
  (isDefect s).fiber S

theorem sum (s : LC.SES f g) (S : Y.Part) (T : X.Part) :
    vol (S.image g) + vol T + defect f g ≤ vol (S + T.image f) :=
  (isDefect s).sum S T

theorem volume (s : LC.SES f g) (S : Y.Part) (hs : S + (S.preimage f).image f ≤ S) :
    vol S = vol (S.image g) + vol (S.preimage f) + defect f g :=
  le_antisymm (s.fiber _) ((s.sum _ _).trans (vol_mono hs))

theorem vol_group (s : LC.SES f g) {S : Y.Part} (hs : S.IsGroup) :
    vol S = vol (S.image g) + vol (S.preimage f) + defect f g :=
  s.volume _ ((add_le_add le_rfl (Part.image_le_iff_le_preimage.mpr le_rfl)).trans_eq hs.add_self)

theorem vol_top (s : LC.SES f g) :
    vol (⊤ : Y.Part) = vol (⊤ : Z.Part) + vol (⊤ : X.Part) + defect f g := by
  have := s.epi
  rw [s.vol_group Part.IsGroup.top, Part.image_top, Part.preimage_top]

theorem vol_bot (s : LC.SES f g) :
    vol (⊥ : Y.Part) = vol (⊥ : Z.Part) + vol (⊥ : X.Part) + defect f g := by
  have := s.mono
  rw [s.vol_group Part.IsGroup.bot, Part.image_bot]
  have e := Part.preimage_image_of_mono (⊥ : X.Part) f
  rw [Part.image_bot] at e
  rw [e]

omit [P.Saturated] in
private theorem shift_rule (x y z d : ℝ) (S : Z.Part) (T : X.Part) :
    volAt z S + volAt x T + ((d + y - x - z : ℝ) : EReal) =
      vol S + vol T + d + y := by
  rw [volAt, volAt, add_add_add_comm (vol S), add_assoc, add_assoc (vol S + vol T) d,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
  rw [show z + x + (d + y - x - z) = d + y by ring]

theorem fiber_volAt (s : LC.SES f g) (x y z : ℝ) (S : Y.Part) :
    volAt y S ≤ volAt z (S.image g) + volAt x (S.preimage f) +
      ((defect f g + y - x - z : ℝ) : EReal) := by
  rw [shift_rule]
  exact add_le_add (s.fiber _) le_rfl

theorem sum_volAt (s : LC.SES f g) (x y z : ℝ) (S : Y.Part) (T : X.Part) :
    volAt z (S.image g) + volAt x T + ((defect f g + y - x - z : ℝ) : EReal) ≤
      volAt y (S + T.image f) := by
  rw [shift_rule]
  exact add_le_add (s.sum _ _) le_rfl

theorem shift_unique (s : LC.SES f g) (x y z d : ℝ)
    (h : ∀ S : Y.Part, volAt y S ≤ volAt z (S.image g) + volAt x (S.preimage f) + d)
    (k : ∀ (S : Y.Part) (T : X.Part), volAt z (S.image g) + volAt x T + d ≤
      volAt y (S + T.image f)) :
    d = defect f g + y - x - z := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + y - x - z := ⟨d + z + x - y, by ring⟩
  have he : IsDefect f g e := {
    fiber S := (EFin.coe y).le_add.mp (by rw [← shift_rule x y z]; exact h S)
    sum S T := (EFin.coe y).le_add.mp (by rw [← shift_rule x y z]; exact k S T) }
  rw [defect_eq s he]

variable {X' Y' Z' : P.RAb} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

/-- Naturality of the exact-sequence normalization. -/
theorem defect_naturality (s : LC.SES f g) (s' : LC.SES f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') [IsIso a] [IsIso b] [IsIso c]
    (wa : a ≫ f' = f ≫ b) (wb : b ≫ g' = g ≫ c) :
    defect f' g' - defect f g = logDet b - logDet a - logDet c := by
  have ei (S : Y.Part) : (S.image b).image g' = (S.image g).image c := by
    rw [← Part.image_comp, wb, Part.image_comp]
  have ep (S : Y.Part) : (S.image b).preimage f' = (S.preimage f).image a := by
    rw [← Part.image_preimage_of_epi ((S.image b).preimage f') a, ← Part.preimage_comp,
      wa, Part.preimage_comp, Part.preimage_image_of_mono]
  suffices e : defect f' g' = defect f g + logDet b - logDet a - logDet c by
    rw [e]; ring
  apply s.shift_unique
  · intro S
    have := s'.fiber (S.image b)
    rwa [ei, ep, s.mid.vol_image, s.right.vol_image c, s.left.vol_image a] at this
  · intro S T
    have := s'.sum (S.image b) (T.image a)
    rwa [ei, ← Part.image_comp T, wa, Part.image_comp, ← Part.image_add, s.mid.vol_image,
      s.right.vol_image c, s.left.vol_image a] at this

omit [P.Saturated] in
private theorem image_zero (A : X.Part) : A.image (0 : X ⟶ Y) = ⊥ := by
  refine bot_unique (Part.image_le_iff_le_preimage.mpr ?_)
  intro U x _
  rw [Part.preimage_apply, RAb.zero_apply]
  exact Part.zero _

/-- Volume of a product set, with splittings. -/
theorem vol_rect (s : LC.SES f g) (p : Y ⟶ X) (j : Z ⟶ Y)
    (hp : f ≫ p = 𝟙 X) (hj : j ≫ g = 𝟙 Z) (h : j ≫ p = 0)
    (A : X.Part) (C : Z.Part) :
    vol (A.image f + C.image j) = vol C + vol A + defect f g := by
  have ei : (C.image j).image g = C := by rw [← Part.image_comp, hj, Part.image_id]
  apply le_antisymm
  · let S := A.image f + C.image j
    have e : S.image g = C := by
      dsimp only [S]
      rw [Part.image_add, ei, ← Part.image_comp, s.zero, image_zero, Part.bot_add]
    have ep : S.image p = A := by
      dsimp only [S]
      rw [Part.image_add, ← Part.image_comp, hp, Part.image_id, ← Part.image_comp, h,
        image_zero, Part.add_bot]
    refine (s.fiber S).trans ?_
    rw [e]
    refine add_le_add (add_le_add le_rfl (vol_mono ?_)) le_rfl
    calc
      S.preimage f = ((S.preimage f).image f).image p := by rw [← Part.image_comp, hp, Part.image_id]
      _ ≤ S.image p := Part.image_mono p (Part.image_le_iff_le_preimage.mpr le_rfl)
      _ = A := ep
  · rw [add_comm (A.image f)]
    simpa only [ei] using s.sum (C.image j) A

theorem defect_symm {p : Y ⟶ X} {j : Z ⟶ Y}
    (s : LC.SES f g) (t : LC.SES j p)
    (hp : f ≫ p = 𝟙 X) (hj : j ≫ g = 𝟙 Z) :
    defect f g = defect j p := by
  have h := s.vol_rect p j hp hj t.zero (s.left.gauge.ball 1) (s.right.gauge.ball 1)
  rw [add_comm (Part.image _ _), t.vol_rect g f hj hp s.zero, s.left.normalized,
    s.right.normalized] at h
  simpa using h.symm

theorem defect_of_isZero (s : LC.SES f g)
    (hx : IsZero X) (hy : IsZero Y) (hz : IsZero Z) : defect f g = 0 := by
  simpa [vol_of_isZero hx, vol_of_isZero hy, vol_of_isZero hz] using s.vol_top.symm

end CategoryTheory.ObjectProperty.SES

end OAI.NumberTheory.BirchSwinnertonDyer
