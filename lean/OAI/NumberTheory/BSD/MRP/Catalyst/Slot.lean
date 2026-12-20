module

public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.MRP.BitPair
public import OAI.NumberTheory.BSD.C08.Slot.Rank
import OAI.NumberTheory.BSD.MRP.Catalyst.Augment
import OAI.NumberTheory.BSD.MRP.Catalyst.Repair
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Catalysts in tensor slots
-/

public section
namespace OAI.NumberTheory.BSD.MRP.Catalyst
open ShaFiniteness Stage Obj HeckeWeil.AR Filter

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.TensorFlat] [C.Strict]
variable {X Y : C.Obj}

private theorem ratio {x y a b s : ℝ} (hx : 0 < x)
    (h : y = 2 * (x * x) * s) :
    (2 * (a * x) + 2 / 2 * ((b-a) * (b-a))) * s =
      (a / x + ((b - a) / x)^2 / 2) * y := by
  rw [h]
  field_simp

/-- Amplification improves bridged rank by a quadratic correction. -/
theorem rk_augment (s : Slot ((C.unit ×ₒ C.unit) ⊗ₒ X ⊗ₒ X) Y)
    (f t : X ⟶ₒ X) :
    let b := s.comp (.left _ _)
    let r := s.comp (.right _ _)
    let l := r.comp (.left _ _)
    let T := l.end t + b.end (BitPair.copies C.unit).e * r.end (X.braid X).hom
    let F := l.end f
    let a := (f * t * f).rk
    (F * T * F).rk = (a / X.vol + ((f.rk - a) / X.vol)^2 / 2) * Y.vol := by
  intro b r l T F a
  let bit := BitPair.copies C.unit
  let i := (C.unit ×ₒ C.unit).id
  have hb : (C.unit ×ₒ C.unit).vol = 2 := by
    rw [vol_prod, TensorVol.vol_unit, one_add_one_eq_two]
  have hy : Y.vol = 2 * (X.vol * X.vol) * s.aux.vol := by
    have h := s.backed_aux.vol
    rw [TensorVol.vol_tens, TensorVol.vol_tens, hb] at h
    exact h
  rcases X.vol_nonneg.eq_or_lt with hx | hx
  · have hy0 : Y.vol = 0 := by simp only [hy, ← hx, zero_mul, mul_zero]
    rw [hy0, mul_zero]
    exact le_antisymm ((Hom.rk_le_src _).trans_eq hy0) (Hom.rk_nonneg _)
  have hl (g) : l.end g = s.end (i ⊗ₕ g ⊗ₕ X.id) := by
    simp only [l, r, i, Slot.comp_end, Slot.left_end, Slot.right_end]
  have ht : T = s.end (i ⊗ₕ t ⊗ₕ X.id + bit.e ⊗ₕ (X.braid X).hom) := by
    unfold T
    rw [hl]
    unfold b r
    have mul (p q : (((C.unit ×ₒ C.unit) ⊗ₒ X ⊗ₒ X) ⟶ₒ
        (C.unit ×ₒ C.unit) ⊗ₒ X ⊗ₒ X)) : p * q = p ∘ₒ q := rfl
    rw [Slot.comp_end, Slot.left_end, Slot.comp_end, Slot.right_end,
      ← map_mul, mul, ← Hom.tens_comp, Hom.comp_id, Hom.id_comp, ← map_add]
  unfold F
  rw [hl, ht, mul_assoc, ← map_mul, ← map_mul, s.rk_end]
  refine (congrArg (· * s.aux.vol) (augment bit f t f)).trans ?_
  rw [hb]
  exact ratio hx hy

variable [Catalyst C]

omit [C.TensorFlat] in
theorem eventually_proj (U : X.Cut) :
    ∀ᶠ B in catalysts C, ∀ (Y : C.Obj) (s : Slot X Y), s.Backed B →
      ∃ p : Y ⟶ₒ Y, p.IsProj (s.cut U) := by
  filter_upwards [eventually_proj_tens U] with B hu Y s hs
  obtain ⟨p,hp⟩ := hu
  rw [tensRight_cut] at hp
  obtain ⟨e,rfl⟩ := hs
  rw [Slot.of_cut, ← Slot.iso_cut]
  exact ⟨_, (Slot.iso e).isProj hp⟩

theorem eventually_proj_near {U : X.Cut} {p : X ⟶ₒ X} (hp : p.IsProj U) (V : X.Cut) :
    ∀ᶠ B in catalysts C, ∀ (Y : C.Obj) (s : Slot X Y), s.Backed B →
      ∃ q : Y ⟶ₒ Y, q.IsProj (s.cut V) ∧ (q - s.end p).rk ≤ d1 U V := by
  filter_upwards [eventually_vol_one C, eventually_proj V, eventually_proj (U ⊔ V)] with B hb h₁ h₂ Y s hs
  obtain ⟨q,hq⟩ := h₁ Y s hs
  obtain ⟨r,hr⟩ := h₂ Y s hs
  rw [s.cut_sup] at hr
  have := (s.isProj hp).near hq hr
  rwa [hs.d1_cut, hb, mul_one] at this

theorem eventually_repair (f t : X ⟶ₒ X) :
    ∀ᶠ B in catalysts C, ∀ (Y : C.Obj) (s : Slot X Y), s.Backed B →
      ∃ T : Y ⟶ₒ Y, (s.end f * T * s.end f).rk = (s.end f).rk ∧
        (T - s.end t).rk ≤ (f.rk - (f * t * f).rk) * B.vol := by
  filter_upwards [eventually_vol_one C, eventually_repair_bridge f f t] with B hb h Y s hs
  rw [min_self] at h
  obtain ⟨u, hu, hd⟩ := h
  rw [hs.rk_end, hb, mul_one, mul_one]
  obtain ⟨e,rfl⟩ := hs
  rw [Slot.of_end, Slot.of_end, ← Slot.iso_end, ← Slot.iso_end]
  refine ⟨(Slot.iso e).end u, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, Slot.rk_iso_end]
    exact hu
  · rw [← map_sub, Slot.rk_iso_end]
    exact hd
end OAI.NumberTheory.BSD.MRP.Catalyst
