module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.HereComp
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PartCharge
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Global
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.FormsOps
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-!
# Composition instances for Zonal and Coords; criteria for preservation

* For `F.Zonal`, given `F.Here`, it suffices to check zonal projectors'
  images on tapes.
* Thus between Coords systems, preservation of line twists implies
  `F.Zonal`; preservation of literal data gives `F.Coords`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
variable {U W V : Coh}

namespace Map

section
variable [U.Zonal] [W.Zonal] [V.Zonal]
variable (F : W.Map V) {r : RP}

instance : (id W).Zonal where
  pr {_} _ {_} _ := rfl

instance (G : W.Map V) (F : U.Map W) [G.Zonal] [F.Zonal] : (G.comp F).Zonal where
  pr {r} S {_} a := by
    rw [comp_c_arr, comp_c_ob, F.project S a, G.project S ((F.place r).local_iff.mpr a)]

lemma part [F.Zonal] (S : Zone r) {A} (a : (W.place r).Local A) {X} (x : X ≤ A.full) :
    F.c.cut (W.part S A X) = V.part S (F.c.ob A) (F.c.cut X) := by
  unfold Coh.part
  rwₒ [F.c.cut_mapT, F.project S a]

open OAI.NumberTheory.BSD.RADCOM.Sheet in
lemma zonal_of_tape [F.Here] (H : ∀ {r : RP} (S : Zone r) {h : ℝ}, 0 ≤ h →
    F.c.cut (W.project S ((W.place r).tape h)).im = (V.project S ((V.place r).tape h)).im) :
    F.Zonal where
  pr {r} S {A} a := by
    obtain ⟨h,k⟩ := a
    have wa := ((W.place r).killed_tape k.nonneg).isLocal
    have va := ((V.place r).killed_tape k.nonneg).isLocal
    let f := F.c.arr (W.project S ((W.place r).tape h))
    let q := V.project S ((V.place r).tape h)
    have on' := F.c.arr_on (W.project_on S ((W.place r).tape h))
    rw [(F.place r).tape] at on'
    have im : f.im = q.im := by
      unfold f q
      rw [← F.c.cut_imT]
      exact H S k.nonneg
    have idem : f ⊚ f = f := by
      unfold f
      rwₒ [← F.c.arr_compT, W.project_idem wa S]
    have eq : f = q := by
      chase only [on', V.project_on S ((V.place r).tape h), im,
        V.project_natural S va va on', idem, V.project_idem va S]
    unfold f q at eq
    rwₒ [W.project_via_tape S k, V.project_via_tape S ((F.place r).killed_iff.mpr k),
      F.c.arr_mul, F.c.arr_idT, eq]

end

namespace PreservesLit
variable [U.Strict] [W.Strict] [V.Strict] {g : Ground}

lemma id (L : W.Lit g) : (Map.id W).PreservesLit L L :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma comp {G : W.Map V} {F : U.Map W} {L : U.Lit g} {M : W.Lit g} {N : V.Lit g}
    (hg : G.PreservesLit M N) (hf : F.PreservesLit L M) :
    (G.comp F).PreservesLit L N where
  ultra := hf.ultra.trans hg.ultra
  obj x := by rw [comp_c_ob, hf.obj x, hg.obj x]
  map a := by rw [comp_g_arr, hf.map a, hg.map a]
  line d := by rw [comp_c_ob, hf.line d, hg.line d]

end PreservesLit

variable [U.Coords] [W.Coords] [V.Coords] (F : W.Map V)

lemma zonal_of_line [F.Here]
    (H : ∀ d, F.c.ob (W.lit.line d) = V.lit.line d) :
    F.Zonal := by
  apply F.zonal_of_tape
  intro r S h p
  rw [W.lit_agrees.project S p, V.lit_agrees.project S p, F.cut_bandCut,
    (F.place r).line, F.c.ob_one, H]
  · rw [← (W.place r).zero]
    exact (W.place r).mono (neg_nonpos.mpr p)
  · rw [← W.lit.line_zero]
    exact W.lit.monotone (by simp) (by simp) (smul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr p) (Zone.bill_nonneg _))

lemma linear_of_lit (h : F.PreservesLit W.lit V.lit) : F.Linear KB := by
  apply linear_of_g
  apply F.g.linear_iff_unit_strict.mpr
  intro x
  rw [← W.lit_scalar, ← V.lit_scalar]
  exact h.map (Mold.Mat.global_num.mpr ⟨Budget.based_const x, 0, Budget.pays_const x⟩)

lemma coords_of_lit [F.Here] (h : F.PreservesLit W.lit V.lit) : F.Coords where
  toZonal := F.zonal_of_line (fun _ => h.line (by simp))
  toLinear := F.linear_of_lit h
  lit := h

instance : (id W).Coords :=
  (id W).coords_of_lit (.id _)

instance (G : W.Map V) (F : U.Map W) [G.Coords] [F.Coords] : (G.comp F).Coords :=
  (G.comp F).coords_of_lit (G.lit.comp F.lit)

end Map

namespace Strong

instance [W.Zonal] : (id W).Zonal := by
  rw [id_toMap]
  infer_instance

instance [U.Zonal] [W.Zonal] [V.Zonal] (G : W.Strong V) (F : U.Strong W)
    [G.Zonal] [F.Zonal] : (G.comp F).Zonal := by
  rw [comp_toMap]
  infer_instance

instance [W.Coords] : (id W).Coords := by
  rw [id_toMap]
  infer_instance

instance [U.Coords] [W.Coords] [V.Coords] (G : W.Strong V) (F : U.Strong W)
    [G.Coords] [F.Coords] : (G.comp F).Coords := by
  rw [comp_toMap]
  infer_instance

end Strong
end OAI.NumberTheory.BSD.RADCOM.Coh
