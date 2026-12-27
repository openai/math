module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Tape
open H SharedCat

variable {A : Arith}

/-- Scope of the calculation. See `pitched_compact`, `pitched_smooth`. -/
structure Pitched (T : Tape A) (p : Profile) : Prop extends T.AffineSlot p p.energy

lemma pitched_compact [Shifts A] [H.Good A] (T : Tape A) [T.Good] {p : Profile}
    (hp : 0 ≤ p) (hc : p.Compact) (hb : p.BV) : T.Pitched p where
  nonneg := hp
  rational _ := T.rational_kernel hp hc hb
  affine := T.cutDeg_kernel hp hc hb

namespace Rhythm
variable (R : Rhythm A) (w : ℝ) (D : Beat)

abbrev J : A.C := (R.koszul w D).homology

def project : R.V w D ⟶ R.J w D := (R.koszul w D).homologyπ

@[reassoc] lemma unit_project : R.unit w D ≫ R.project w D = 0 :=
  (R.koszul w D).toCycles_comp_homologyπ

lemma jShortExact :
    (ShortComplex.mk _ _ (R.unit_project w D)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (R.koszul w D).homologyIsCokernel
  epi_g := inferInstanceAs (Epi (R.koszul w D).homologyπ)

instance : Epi (R.project w D) := (R.jShortExact w D).epi_g

lemma mass_J : mass (R.J w D) = mass (R.V w D) - mass (R.obj w) :=
  eq_sub_of_add_eq' (mass_shortExact (R.jShortExact w D)).symm

lemma deg_J : deg (R.J w D) = deg (R.V w D) - deg (R.obj w) :=
  eq_sub_of_add_eq' (deg_shortExact (R.jShortExact w D)).symm

lemma shortExact (hw : 0 ≤ w) (h : IsIso (R.unit w D)) :
    (R.koszul w D).ShortExact where
  exact := (ShortComplex.exact_iff_epi_toCycles _).mpr (inferInstanceAs (Epi (R.unit w D)))
  epi_g := R.epi_g w D hw

end Rhythm

lemma shortExact_tape (T : Tape A) [T.Base] {w : ℝ} (hw : 0 ≤ w) (D : Beat) :
    (T.rhythm.koszul w D).ShortExact := by
  apply T.rhythm.shortExact w D hw
  apply isIso_of_mono_of_deg_le
  · rw [T.rhythm.mass_V D hw]
    simp [rhythm, mass_obj, hw, hw.trans (D.le w), hw.trans ((D.le w).trans (D.le _))]
    ring
  · rw [T.rhythm.deg_V D hw]
    simp [rhythm, deg_eq_zero]

namespace Pitched
variable {T : Tape A} [T.Base] {p : Profile} (h : T.Pitched p)
    {w : ℝ} (D : Beat)

include h in
omit [T.Base] in
lemma mu_nonneg : 0 ≤ p.mu := Profile.mu_nonneg h.nonneg

lemma deg_obj (hw : p.mu < w) :
    deg (h.rhythm.obj w) = (w - p.mu) * p.nu + p.energy :=
  (deg_face _).trans (h.affine hw)

lemma deg_at :
    deg (h.rhythm.obj p.mu) = 0 := by
  dsimp [Tuned.rhythm]
  rw [deg_face, (T.kernel_eq_bot_iff p.mu h.nonneg).mpr le_rfl, cutDeg_bot, neg_zero]

lemma isIso_π : IsIso (h.π p.mu) := by
  apply isIso_of_epi_of_deg_le
  · rw [T.mass_obj, posPart_of_nonneg h.mu_nonneg, h.mass le_rfl]
  · rw [deg_eq_zero (T.obj _), h.deg_at]

lemma mass_V (hw : p.mu ≤ w) : mass (h.rhythm.V w D) = p.mu := by
  have hu := hw.trans (D.le w)
  rw [h.rhythm.mass_V D (h.mu_nonneg.trans hw), h.mass hu, h.mass (hu.trans (D.le _))]
  ring

lemma deg_V (hw : p.mu ≤ w) (hu : p.mu < w + D.a) :
    deg (h.rhythm.V w D) = (w-p.mu) * p.nu + p.energy := by
  rw [h.rhythm.deg_V D (h.mu_nonneg.trans hw), h.deg_obj hu,
    h.deg_obj (hu.trans_le (D.le _))]
  ring

lemma torsion : Torsion (h.rhythm.J p.mu D) := by
  rw [← mass_eq_zero, Rhythm.mass_J, h.mass le_rfl, h.mass_V D le_rfl, sub_self]

lemma length (ha : 0 < D.a) : deg (h.rhythm.J p.mu D) = p.energy := by
  rw [Rhythm.deg_J, h.deg_at, h.deg_V D le_rfl (lt_add_of_pos_right _ ha)]
  ring

lemma isIso_unit (hw : p.mu < w) : IsIso (h.rhythm.unit w D) := by
  apply isIso_of_mono_of_deg_le
  · rw [h.mass_V D hw.le, h.mass hw.le]
  · rw [h.deg_obj hw, h.deg_V D hw.le (hw.trans_le (D.le _))]

lemma shortExact (hw : p.mu < w) : (h.rhythm.koszul w D).ShortExact :=
  h.rhythm.shortExact w D (h.mu_nonneg.trans hw.le) (h.isIso_unit D hw)

/-! ### Independence -/

lemma ext {X : A.C} [Bundle X] {f g : h.rhythm.V p.mu D ⟶ X}
    (e : h.rhythm.unit p.mu D ≫ f = h.rhythm.unit p.mu D ≫ g) : f = g := by
  have iso : IsIso (A.η.map (h.rhythm.unit p.mu D)) :=
    isIso_of_mono_of_len_le _ (show mass _ ≤ mass _ by rw [h.mass_V D le_rfl, h.mass le_rfl])
  apply generic_map_injective
  rw [← cancel_epi (A.η.map (h.rhythm.unit p.mu D)), ← Functor.map_comp, ← Functor.map_comp, e]

lemma extend_radix (r : Nat.Primes) (hw : p.mu < w) :
    ∃ f, h.rhythm.unit p.mu D ≫ f = h.rhythm.radix r p.mu w := by
  have := h.isIso_unit D hw
  exact ⟨h.rhythm.shift D r hw.le ≫ inv (h.rhythm.unit w D),
    by rw [Rhythm.unit_shift_assoc, IsIso.hom_inv_id, Category.comp_id]⟩

variable (E : Beat)

private lemma map (hb : 0 < E.a) :
    ∃ (f : h.rhythm.V p.mu D ⟶ h.rhythm.V p.mu E)
      (g : h.rhythm.J p.mu D ⟶ h.rhythm.J p.mu E),
      h.rhythm.unit p.mu D ≫ f = h.rhythm.unit p.mu E ∧
      h.rhythm.project p.mu D ≫ g = f ≫ h.rhythm.project p.mu E := by
  obtain ⟨a, ha⟩ := h.extend_radix D E.r (lt_add_of_pos_right _ hb)
  obtain ⟨b, k⟩ := h.extend_radix D E.t (lt_add_of_pos_right _ hb)
  let f := h.rhythm.lift p.mu E a b (by
    apply h.ext
    rw [← Category.assoc, ← Category.assoc, ha, k]
    exact h.rhythm.radix_comm _ _ (E.le _) (E.le _) (by ring))
  have e : h.rhythm.unit p.mu D ≫ f = h.rhythm.unit p.mu E := by
    rw [← cancel_mono (h.rhythm.fst p.mu E), Category.assoc, Rhythm.unit_fst]
    dsimp [f]; rw [Rhythm.lift_fst, ha]
  let g := (h.rhythm.koszul p.mu D).descHomology (f ≫ h.rhythm.project p.mu E) (by
    change h.rhythm.unit p.mu D ≫ f ≫ h.rhythm.project p.mu E = 0
    rw [← Category.assoc, e, Rhythm.unit_project])
  exact ⟨f, g, e, (h.rhythm.koszul p.mu D).π_descHomology _ _⟩

/-- Canonical identification; the isos in this statement are unique by `ext`
and epimorphicity of `project`. -/
lemma independence (ha : 0 < D.a) (hb : 0 < E.a) :
    ∃ (f : h.rhythm.V p.mu D ≅ h.rhythm.V p.mu E)
      (g : h.rhythm.J p.mu D ≅ h.rhythm.J p.mu E),
      h.rhythm.unit p.mu D ≫ f.hom = h.rhythm.unit p.mu E ∧
      h.rhythm.project p.mu D ≫ g.hom = f.hom ≫ h.rhythm.project p.mu E := by
  obtain ⟨f,g,v,j⟩ := h.map D E hb
  obtain ⟨f',g',v',j'⟩ := h.map E D ha
  have e : f ≫ f' = 𝟙 _ := h.ext D (by rw [← Category.assoc,v,v',Category.comp_id])
  have e' : f' ≫ f = 𝟙 _ := h.ext E (by rw [← Category.assoc,v',v,Category.comp_id])
  refine ⟨⟨f,f',e,e'⟩,⟨g,g',?_,?_⟩,v,j⟩
  · rw [← cancel_epi (h.rhythm.project p.mu D), ← Category.assoc, j, Category.assoc, j',
      ← Category.assoc, e, Category.id_comp, Category.comp_id]
  · rw [← cancel_epi (h.rhythm.project p.mu E), ← Category.assoc, j', Category.assoc, j,
      ← Category.assoc, e', Category.id_comp, Category.comp_id]

/-! ### Comparison with slots -/

def comparison [Shifts A] [H.Good A] {T : Tape A} [T.Good] (h : T.Pitched p)
    (w : ℝ) : h.rhythm.obj w ⟶ T.slot w p := T.toSlot w p

lemma slot [Shifts A] [H.Good A] {T : Tape A} [T.Good] (h : T.Pitched p)
    (D : Beat) (ha : 0 < D.a) :
    ∃ f : T.slot p.mu p ≅ h.rhythm.V p.mu D,
      h.comparison p.mu ≫ f.hom = h.rhythm.unit p.mu D := by
  have hu : p.mu < p.mu + D.a := by linarith
  have : IsIso (h.comparison (p.mu+D.a)) := h.iso_toSlot hu
  let b (r) : T.slot p.mu p ⟶ h.rhythm.obj (p.mu+D.a) :=
    T.slotRadix r p.mu _ p ≫ inv (h.comparison (p.mu+D.a))
  have fac (r) : h.comparison p.mu ≫ b r = h.rhythm.radix r _ _ := by
    dsimp [b]
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact h.echo.toSlot_slotRadix r hu.le
  let f := h.rhythm.lift p.mu D (b D.r) (b D.t) (by
    have : IsIso (A.η.map (h.comparison p.mu)) := h.echo.iso_generic_toSlot le_rfl
    apply generic_map_injective
    rw [← cancel_epi (A.η.map (h.comparison p.mu)), ← Functor.map_comp, ← Functor.map_comp,
      ← Category.assoc, fac, ← Category.assoc, fac,
      h.rhythm.radix_comm _ _ (D.le _) (D.le _) (v' := p.mu + D.a) (by ring)])
  have fst : f ≫ h.rhythm.fst p.mu D = b D.r := h.rhythm.lift_fst ..
  have : Mono f := by
    refine @mono_of_mono _ _ _ _ _ _ (h.rhythm.fst p.mu D) ?_
    rw [fst]
    have := h.echo.mono_slotRadix D.r hu.le
    dsimp [b]; infer_instance
  have : IsIso f := by
    apply isIso_of_mono_of_deg_le
    · rw [h.mass_V D le_rfl, h.echo.mass_slot]
    · rw [h.deg_V D le_rfl hu, h.echo.deg_slot h.mu_nonneg, h.overtone]
      exact le_of_eq (by ring)
  refine ⟨asIso f, ?_⟩
  change _ ≫ f = _
  rw [← cancel_mono (h.rhythm.fst p.mu D), Category.assoc, fst, fac, Rhythm.unit_fst]

end Pitched
end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
