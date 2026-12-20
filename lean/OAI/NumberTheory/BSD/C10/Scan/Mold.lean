module

public import OAI.NumberTheory.BSD.Central.Deck.Core
public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
public import OAI.NumberTheory.BSD.C10.Scan.On
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Molds

Imposing a query over the original arithmetic data at *one*
representative index results in a mold: a code upper-cut and a
degree shift on a clear object. Its pressure `W` tests *clear*
targets, but of course still optimizes over all good cuts under
this upper-cut (no code requirement on the variable). Available
before any relaxation.

`Mold` is also defined without code requirement; say the mold is
`Good` if the imposing cut is code.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.C10

variable {G : PhaseGroup}

/-- Cut and shift. -/
@[ext] structure Mold (D : Deck G) (X : D.A.N.Obj) where
  cut : (D.A.nG.obj X).Cut
  shift : ℝ

namespace Mold

variable {D : Deck G} {X Y : D.A.N.Obj} (M : Mold D X)

/-- Good here means *code*. -/
def Good : Prop :=
  D.Code (D.A.nb X) M.cut

/-- Shifted degree (for good cuts). -/
def d (U : (D.A.nG.obj X).Cut) : ℝ :=
  (D.A.nb X).price U + M.shift * len U

/-- Pressure on the mold cut; clear targets. -/
def W (t : ℝ) (p : Penalty X.Cut) : ℝ :=
  (D.A.nb X).D.pressureOn M.cut (M.shift + t) (p.push D.A.nG.cut)

/-- Absolute moment (given a good upper-cut). -/
def mom : ℝ := 2 * M.W 0 0 - M.d M.cut

/-- Shifted, penalized law on the upper-cut. -/
def law (p : Penalty X.Cut) : Law :=
  (((D.A.nb X).D.penalize (p.push D.A.nG.cut)).lawOn M.cut).shift M.shift

theorem Good.code {M : Mold D X} (h : M.Good) : D.Code (D.A.nb X) M.cut := h

theorem Good.good {M : Mold D X} (h : M.Good) : (D.A.nb X).Good M.cut := h.code.good

@[simp] theorem d_bot : M.d ⊥ = 0 := by
  simp only [d, len_bot, mul_zero, add_zero]
  exact (D.A.nb X).price_bot

theorem le_W {U : (D.A.nG.obj X).Cut} (h : (D.A.nb X).Good U) (hle : U ≤ M.cut)
    (t) (p : Penalty X.Cut) :
    M.d U + t * len U - (p.push D.A.nG.cut).cost U ≤ M.W t p := by
  rw [d, add_assoc, ← add_mul]
  exact (D.A.nb X).D.le_pressureOn h hle _ _

theorem W_le {t p s} (h : ∀ U : (D.A.nG.obj X).Cut, (D.A.nb X).Good U → U ≤ M.cut →
    M.d U + t * len U - (p.push D.A.nG.cut).cost U ≤ s) :
    M.W t p ≤ s := by
  refine (D.A.nb X).D.pressureOn_le fun U hu hle => ?_
  rw [add_mul, ← add_assoc]
  exact h U hu hle

theorem W_zero (t) : M.W t 0 = (D.A.nb X).D.callOn M.cut (-(M.shift + t)) := by
  rw [W, Penalty.zero_push, Degree.pressureOn_zero]

theorem W_nonneg (t p) : 0 ≤ M.W t p := Degree.pressureOn_nonneg ..

theorem ax : PressureAx len M.W := by
  refine (((D.A.nb X).D.shift M.shift).pressureAxOn M.cut).pullback
    D.A.nG.cut (by simp) (by simp) (by simp) (by simp) zero_le_one
    (by intro x; rw [one_mul]; exact (D.A.nG.len_cut x).symm) ?_
  intro t p; rw [one_mul, Degree.pressureOn_shift]; rfl

theorem d_le {U : (D.A.nG.obj X).Cut} (h : (D.A.nb X).Good U)
    (hle : U ≤ M.cut) : M.d U ≤ M.W 0 0 := by
  simpa using M.le_W h hle 0 0

section Moment

variable (h : (D.A.nb X).Good M.cut)
include h

theorem W_le_mom : M.W 0 0 ≤ M.mom := by
  rw [mom]
  cash only [M.d_le h le_rfl]

theorem mom_nonneg : 0 ≤ M.mom :=
  (M.W_nonneg _ _).trans (M.W_le_mom h)

theorem abs_d_le_mom : |M.d M.cut| ≤ M.mom := by
  rw [mom]
  cash only [M.W_nonneg 0 0, M.d_le h le_rfl]

theorem W_le_base_add (t p) : M.W t p ≤ max t 0 * len M.cut + M.mom := by
  refine (M.ax.le_nil _ _).trans (M.W_le fun U hu hle => ?_)
  rw [Penalty.zero_push, Penalty.zero_cost, sub_zero, add_comm]
  exact add_le_add
    (mul_le_mul (le_max_left ..) (len_mono hle) (len_nonneg U) (le_max_right ..))
    ((M.d_le hu hle).trans (M.W_le_mom h))

theorem abs_W_sub_le_mom (t) : |M.W t 0 - max t 0 * len M.cut| ≤ M.mom := by
  have hl := M.le_W h le_rfl t 0
  rw [Penalty.zero_push, Penalty.zero_cost] at hl
  cash only [hl, M.W_le_base_add h t 0, M.abs_d_le_mom h, M.W_nonneg t 0]

end Moment

/-- Empty imposition. -/
def blank (D : Deck G) (X : D.A.N.Obj) : Mold D X := ⟨⊤, 0⟩

instance : Inhabited (Mold D X) := ⟨blank D X⟩

section Blank
variable (D) (X : D.A.N.Obj)

@[simp] theorem blank_cut : (blank D X).cut = ⊤ := rfl
@[simp] theorem blank_shift : (blank D X).shift = 0 := rfl

@[simp] theorem good_blank : (blank D X).Good :=
  D.code_top (D.A.nb_neutral X)

@[simp] theorem d_blank : (blank D X).d = (D.A.nb X).price := by
  funext U
  simp [d]

theorem W_blank (t p) :
    (blank D X).W t p = (D.A.nb X).D.pressure t (p.push D.A.nG.cut) := by
  simp [W]

@[simp] theorem mom_blank : (blank D X).mom = 0 := by
  let h := D.A.nb_neutral X
  rw [mom, W_zero, blank_shift, blank_cut, d_blank, Degree.callOn_top,
    add_zero, neg_zero, AC.Bundle.call_D, h.slopesLE.call_eq, mul_zero, zero_sub, neg_eq_zero]
  exact (D.A.nb X).price_top.trans h.mass_zero

@[simp] theorem W_blank_zero (t) : (blank D X).W t 0 = max t 0 * X.vol := by
  simpa [sub_eq_zero] using! (blank D X).abs_W_sub_le_mom (good_blank D X).good t

end Blank

section Tr

/-- Translate the cut; scale the shift. -/
def tr (z : Z G) : Mold D X :=
  ⟨D.tr (D.A.nb X) M.cut z, z.freq * M.shift⟩

@[simp] theorem tr_cut (z) : (M.tr z).cut = D.tr (D.A.nb X) M.cut z := rfl
@[simp] theorem tr_shift (z) : (M.tr z).shift = z.freq * M.shift := rfl

@[simp] theorem tr_blank (D : Deck G) (X) (z) :
    (blank D X).tr z = blank D X := by
  apply Mold.ext
  · exact D.tr_top (D.A.nb_neutral X) z
  · simp

theorem d_tr {U} (hu : D.Code (D.A.nb X) U) (z) :
    (M.tr z).d (D.tr (D.A.nb X) U z) = z.freq * M.d U := by
  rw [d, d, tr_shift, D.price_tr hu, D.len_tr hu, mul_assoc, ← mul_add]

namespace Good

variable {M} (h : M.Good)
include h

theorem tr (z) : (M.tr z).Good := h.code.tr z

theorem tr_one : M.tr 1 = M := Mold.ext (D.tr_one h.code) (by simp)

theorem tr_tr (z z') : (M.tr z).tr z' = M.tr (z * z') :=
  Mold.ext (D.tr_tr h.code _ _) (by simp [← mul_assoc, mul_comm z'.freq z.freq])

theorem len_tr (z) : len (M.tr z).cut = len M.cut := D.len_tr h.code z

theorem W_tr (z : Z G) (t) (p : Penalty X.Cut) :
    (M.tr z).W (z.freq * t) (p.scale z.freq) = z.freq * M.W t p := by
  have hn := D.A.nb_neutral X
  have hp : ∀ U ∈ p.push D.A.nG.cut, (D.A.nb X).Clear U := by
    intro U hU
    rw [Penalty.mem_push] at hU
    obtain ⟨x, _, rfl⟩ := hU
    exact D.A.clear_nG_cut x
  have H := D.pressureBetween_tr (D.code_bot hn) h.code bot_le _
    (fun U hU => D.code_clear (hp U hU)) z (M.shift + t)
  have eq := (p.push D.A.nG.cut).push_congr
    (f := (D.tr (D.A.nb X) · z)) (g := id) (fun U hU => D.tr_clear (hp U hU) z)
  erw [D.tr_bot hn, eq, Penalty.push_id] at H
  rw [W, tr_shift, ← mul_add, Penalty.scale_push]
  exact H

theorem mom_tr (z) : (M.tr z).mom = z.freq * M.mom := by
  have h0 := h.W_tr z 0 0
  rw [mul_zero, Penalty.zero_scale] at h0
  rw [mom, mom, h0, tr_cut, M.d_tr h.code]
  rw [mul_sub, mul_left_comm 2]

end Good

end Tr

section Via

variable (f : X ⟶ₒ Y)

/-- Direct image of the imposing cut, with unchanged shift. -/
def via : Mold D Y := ⟨(D.A.nG.map f).map M.cut, M.shift⟩

@[simp] theorem via_cut : (M.via f).cut = (D.A.nG.map f).map M.cut := rfl
@[simp] theorem via_shift : (M.via f).shift = M.shift := rfl

@[simp] theorem via_id : M.via X.id = M := by
  apply Mold.ext
  · simp
  · rfl

theorem via_comp {Z : D.A.N.Obj} (g : Y ⟶ₒ Z) :
    M.via (g.comp f) = (M.via f).via g := by
  apply Mold.ext
  · simp [Hom.comp_map]
  · rfl

theorem Good.via {M : Mold D X} (h : M.Good) (f : X ⟶ₒ Y) :
    (M.via f).Good :=
  h.code.map (D.A.nbMap f) (D.A.nb_neutral Y)

theorem Good.tr_via {M : Mold D X} (h : M.Good) (f : X ⟶ₒ Y) (z) :
    (M.via f).tr z = (M.tr z).via f :=
  Mold.ext (D.tr_map (D.A.nbMap f) h.code (D.A.nb_neutral Y) z) rfl

theorem len_via {f : X ⟶ₒ Y} (hf : Function.Injective f) :
    len (M.via f).cut = len M.cut := Hom.len_map_of_injective (f := D.A.nG.map f) hf _

variable {f}

theorem via_blank (hf : Function.Surjective f) :
    (blank D X).via f = blank D Y := by
  apply Mold.ext
  · exact Hom.range_eq_top.mpr hf
  · rfl

theorem d_via (hf : Function.Injective f) (U) :
    (M.via f).d ((D.A.nG.map f).map U) = M.d U := by
  have hl := Hom.len_map_of_injective (f := D.A.nG.map f) hf U
  rw [d, d, via_shift, hl]
  congr 1
  apply (D.A.nbMap f).price_map _ ((D.A.nbMap f).injective_iff.mp hf)
  exact (D.A.nbMap f).isStrict_semistable (D.A.nb_neutral X) (D.A.nb_neutral Y)

theorem W_via (hf : Function.Injective f) (t) (p : Penalty Y.Cut) :
    (M.via f).W t p = M.W t (p.push f.comap) := by
  let g := D.A.nG.map f
  have hg : Function.Injective g := hf
  have he (U : (D.A.nG.obj X).Cut) :
      (M.via f).d (g.map U) + t * len (g.map U) - (p.push D.A.nG.cut).cost (g.map U) =
        M.d U + t * len U - ((p.push f.comap).push D.A.nG.cut).cost U := by
    rw [show (M.via f).d (g.map U) = _ from M.d_via hf U, Hom.len_map_of_injective hg,
      Penalty.push_push, Penalty.push_cost, Penalty.push_cost]
    congr 1
    refine p.sum_congr fun C _ => ?_
    rw [g.gap_map, D.A.nG.cut_comap]
  have hv (U) : (D.A.nb Y).Good (g.map U) ↔ (D.A.nb X).Good U :=
    (D.A.nbMap f).good_map_iff hg
  apply le_antisymm
  · apply W_le
    intro V hV hle
    have hlo : g.comap V ≤ M.cut :=
      (g.comap_mono (show V ≤ g.map M.cut from hle)).trans (Hom.comap_map_of_injective hg _).le
    have eq : g.map (g.comap V) = V := by
      rw [g.map_comap, inf_eq_right]
      exact hle.trans (g.map_le_range M.cut)
    rw [← eq] at hV ⊢
    rw [he]
    exact M.le_W ((hv _).mp hV) hlo _ _
  · apply W_le
    intro U hU hle
    rw [← he]
    exact (M.via f).le_W ((hv _).mpr hU) (g.map_mono hle) _ _

theorem W_via_push (hf : Function.Injective f) (t) (p : Penalty X.Cut) :
    (M.via f).W t (p.push f.map) = M.W t p := by
  rw [M.W_via hf, Penalty.push_push]
  simp only [Hom.comap_map_of_injective hf, Penalty.push_id']

theorem mom_via (hf : Function.Injective f) : (M.via f).mom = M.mom := by
  rw [mom, mom, M.W_via hf, Penalty.zero_push, via_cut, M.d_via hf]

end Via

end Mold
end OAI.NumberTheory.BSD.C10
