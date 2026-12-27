module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.GradeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutOpt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}

namespace Tape

lemma slotMod {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L] (a b : L) :
    size (a ⊔ b) = size a + size b - size (a ⊓ b) := by
  linarith only [size_inf_add_size_sup a b]

variable {F : Level} {p q r : Profile} {w v : ℝ} {P : Pole}
    {X Y : A.C} {s : Cut X}

/-- Regular profile of mass strictly below the width. -/
structure Safe (F : Level) (w : ℝ) (p : Profile) : Prop where
  reg : p.Regular F
  lt : p.mu < w

/-- An interval of safe profiles. -/
structure Inc (F : Level) (w : ℝ) (p q : Profile) : Prop where
  reg : p.Regular F
  hi : Safe F w q
  le : p ≤ q

lemma Safe.pos (h : Safe F w p) : 0 < w :=
  (Profile.mu_nonneg h.reg.nonneg).trans_lt h.lt

lemma Safe.mono (h : Safe F w p) (hw : w ≤ v) : Safe F v p := ⟨h.reg, h.lt.trans_le hw⟩

lemma Safe.inc (h : Safe F w p) : Inc F w 0 p := ⟨.zero, h, h.reg.nonneg⟩

lemma Inc.lo (h : Inc F w p q) : Safe F w p :=
  ⟨h.reg, (Profile.mu_mono h.le).trans_lt h.hi.lt⟩

lemma Inc.mono (h : Inc F w p q) (hw : w ≤ v) : Inc F v p q :=
  ⟨h.reg, h.hi.mono hw, h.le⟩

lemma Inc.trans (h : Inc F w p q) (k : Inc F w q r) : Inc F w p r :=
  ⟨h.reg, k.hi, h.le.trans k.le⟩

/-- One choice of increased width and pin inclusion for sweeping. -/
structure Rise (w : ℝ) where
  v : ℝ
  P : Pole
  drop : P.Drop w v

namespace Rise

lemma drop_zero (w : ℝ) : (0 : Pole).Drop w w := ⟨le_rfl, fun _ => rfl, by simp⟩

instance : Nonempty (Rise w) := ⟨⟨_, _, drop_zero w⟩⟩

instance : Preorder (Rise w) where
  le i j := ∃ P, P.Drop i.v j.v ∧ i.P + P = j.P
  le_refl _ := ⟨_, drop_zero _, add_zero _⟩
  le_trans i j k := by
    rintro ⟨P,h,e⟩ ⟨Q,k,d⟩
    exact ⟨_, h.add k, by rw [← add_assoc, e, d]⟩

instance : IsDirectedOrder (Rise w) := by
  constructor
  intro i j
  have h : j.P.Drop i.v (i.v+j.P.width) := ⟨j.drop.nonneg, j.drop.isPin, rfl⟩
  have k : i.P.Drop j.v (i.v+j.P.width) :=
    ⟨i.drop.nonneg, i.drop.isPin, by rw [i.drop.eq, j.drop.eq]; ring⟩
  exact ⟨⟨_,_,i.drop.add h⟩, ⟨_,h,rfl⟩, ⟨_,k,add_comm _ _⟩⟩

lemma tends (w) : Tendsto Rise.v (atTop (α := Rise w)) atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  let i : Rise w := ⟨_,_,Pole.radix_drop ⟨2,Nat.prime_two⟩ (le_max_left w b)⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  obtain ⟨_,h,_⟩ := hj
  exact le_trans (le_max_right w _) h.le

end Rise

variable (T : Tape A)

/-- The kernel "wall," tensored up to the ambient space. -/
def wall (w : ℝ) (q : Profile) (X : A.C) : Cut (T.obj w ⊗ X) :=
  cylL (T.kernel w q) X

def mover (q : Profile) (s : Cut X) (i : Rise w) : Cut (T.obj w ⊗ X) :=
  pullCut (T.incl w i.v i.P ▷ X) (T.slotSection i.v q s)

lemma sweep_eq (w q) (s : Cut X) :
    T.sweep w q s = ⨆ i : Rise w, T.mover q s i := by
  apply le_antisymm
  · exact iSup_le fun v ↦ iSup_le fun P ↦ iSup_le fun h ↦ iSup_le fun k ↦ iSup_le fun l ↦
      le_iSup (T.mover q s) ⟨_,_,h,k,l⟩
  · refine iSup_le fun i ↦ le_iSup_of_le i.v (le_iSup_of_le i.P ?_)
    exact le_iSup_of_le i.drop.nonneg (le_iSup_of_le i.drop.isPin (le_iSup_of_le i.drop.eq le_rfl))

lemma mover_le_sweep (q) (s : Cut X) (i : Rise w) :
    T.mover q s i ≤ T.sweep w q s := by rw [sweep_eq]; exact le_iSup ..

section
variable [T.Base]

lemma slotSection_le_sweep (w q) (s : Cut X) :
    T.slotSection w q s ≤ T.sweep w q s := by
  have h := T.mover_le_sweep q s ⟨_,_,Rise.drop_zero w⟩
  simpa only [mover, incl_zero, id_whiskerRight, pullCut_id] using h

lemma wall_le_sweep (w q) (s : Cut X) : T.wall w q X ≤ T.sweep w q s :=
  le_trans le_sup_right (T.slotSection_le_sweep w q s)

lemma Γ_le_sweep (w q) (s : Cut X) : T.Γ w s ≤ T.sweep w q s :=
  le_trans le_sup_left (T.slotSection_le_sweep w q s)

@[simp] lemma wall_zero (w) (X : A.C) : T.wall w 0 X = ⊤ := by
  rw [wall, kernel_zero, cylL, tensorCut_top_top]

@[simp] lemma induced_zero (w q) (s : Cut X) : T.induced w 0 q s = T.sweep w q s := by
  rw [induced, kernel_zero, cylL, tensorCut_top_top, inf_top_eq]

lemma wall_anti (g : Inc F w p q) (X : A.C) : T.wall w q X ≤ T.wall w p X :=
  tensorCut_mono (T.kernel_antitone w g.reg.nonneg g.le) le_rfl

lemma wall_le_induced (g : Inc F w p q) (s : Cut X) :
    T.wall w q X ≤ T.induced w p q s :=
  le_inf (T.wall_le_sweep ..) (T.wall_anti g X)

lemma size_kernel_safe (h : Safe F w q) : size (T.kernel w q) = w - q.mu := by
  rw [T.size_kernel w h.reg.nonneg, posPart_eq_self.mpr (sub_nonneg.mpr h.lt.le)]

lemma size_wall (h : Safe F w q) (X : A.C) : size (T.wall w q X) = (w-q.mu) * mass X := by
  rw [wall, cylL, size_tensorCut, T.size_kernel_safe h, size_cut_top]

lemma size_top_tape (hw : 0 ≤ w) (X : A.C) :
    size (⊤ : Cut (T.obj w ⊗ X)) = w * mass X := by
  rw [size_cut_top, mass_tensor, mass_obj, posPart_eq_self.mpr hw]

lemma pull_wall (h : Safe F w q) (k : P.Drop w v) (X : A.C) :
    pullCut (T.incl w v P ▷ X) (T.wall v q X) = T.wall w q X := by
  simp only [wall, cylL, pullCut_whiskerRight,
    T.pull_incl_kernel k.nonneg k.isPin k.eq h.reg.nonneg]

lemma size_pull_of_wall_le (h : Safe F w q) (k : P.Drop w v)
    {z} (hz : T.wall v q X ≤ z) :
    size (pullCut (T.incl w v P ▷ X) z) = size z - (v-w) * mass X := by
  have a := dirDist_pullCut_le (T.incl w v P ▷ X) z (T.wall v q X)
  have b := dirDist_pullCut_le (T.incl w v P ▷ X) ⊤ z
  have h' := h.mono k.le
  rw [dirDist, dirDist, inf_of_le_right hz, inf_of_le_right (pullCut_mono _ hz),
    T.pull_wall h k, T.size_wall h, T.size_wall h'] at a
  rw [pullCut_top, dirDist, dirDist, top_inf_eq, top_inf_eq, T.size_top_tape h.pos.le,
    T.size_top_tape h'.pos.le] at b
  linarith only [a,b]

lemma pull_sup_of_wall_le (h : Safe F w q) (k : P.Drop w v)
    {y z} (hy : T.wall v q X ≤ y) (hz : T.wall v q X ≤ z) :
    pullCut (T.incl w v P ▷ X) (y ⊔ z) =
      pullCut (T.incl w v P ▷ X) y ⊔ pullCut (T.incl w v P ▷ X) z := by
  symm
  apply eq_of_le_of_size_eq
  · exact sup_le (pullCut_mono _ le_sup_left) (pullCut_mono _ le_sup_right)
  rw [slotMod, ← pullCut_inf, T.size_pull_of_wall_le h k hy, T.size_pull_of_wall_le h k hz,
    T.size_pull_of_wall_le h k (le_inf hy hz), T.size_pull_of_wall_le h k (le_sup_of_le_left hy),
    slotMod]
  ring

lemma mover_sup_wall (g : Inc F w p q) (s : Cut X) (i : Rise w) :
    T.mover q s i ⊔ T.wall w p X = T.mover p s i := by
  have e := T.wall_anti (g.mono i.drop.le) X
  unfold mover
  rw [← T.pull_wall g.lo i.drop,
    ← T.pull_sup_of_wall_le g.hi i.drop (show T.wall _ q X ≤ T.slotSection _ q s from le_sup_right) e]
  unfold slotSection
  unfold wall at *
  rw [sup_assoc, sup_of_le_right e]

lemma sweep_sup_wall (g : Inc F w p q) (s : Cut X) :
    T.sweep w q s ⊔ T.wall w p X = T.sweep w p s := by
  simp only [sweep_eq, iSup_sup, T.mover_sup_wall g]

lemma induced_sup_wall (g : Inc F w p r) (k : Inc F w r q) (s : Cut X) :
    T.induced w p q s ⊔ T.wall w r X = T.induced w p r s := by
  change (T.sweep w q s ⊓ T.wall w p X) ⊔ _ = T.sweep w r s ⊓ T.wall w p X
  rw [← T.sweep_sup_wall k, sup_comm, ← sup_inf_assoc_of_le _ (T.wall_anti g X),
    sup_comm]

lemma induced_inf_wall (g : Inc F w p r) (q) (s : Cut X) :
    T.induced w p q s ⊓ T.wall w r X = T.induced w r q s := by
  change (T.sweep w q s ⊓ T.wall w p X) ⊓ _ = T.sweep w q s ⊓ T.wall w r X
  rw [inf_assoc, inf_of_le_right (T.wall_anti g X)]

end

variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X]

lemma Core.tendsto_mover (hs : T.Core F s) (h : Safe F w q) :
    Tendsto (T.mover q s) atTop (𝓝 (T.sweep w q s)) := by
  rw [sweep_eq]
  apply tendsto_atTop_iSup
  intro i j e
  obtain ⟨P,k,d⟩ := e
  rw [mover, mover, ← d, ← T.incl_comp i.drop k, comp_whiskerRight, pullCut_comp]
  apply pullCut_mono
  refine sup_le ?_ ?_
  · rw [← hs.pull_incl_Γ k.nonneg k.isPin k.eq]
    exact pullCut_mono _ le_sup_left
  · change T.wall _ q X ≤ _
    rw [← T.pull_wall (h.mono i.drop.le) k X]
    exact pullCut_mono _ le_sup_right

lemma Core.size_slotSection (hs : T.Core F s) (h : Safe F w q) :
    size (T.slotSection w q s) =
      (w-q.mu)*mass X + (Hcut s w - Hcut s (w-q.mu)) := by
  rw [slotSection, slotMod, hs.size_Γ, hs.size_Γ_inf_kernel _ h.reg.basic,
    ← wall, T.size_wall h]
  ring

lemma Core.size_sweep (hs : T.Core F s) (rs : Rational s) (h : Safe F w q) :
    size (T.sweep w q s) = size (T.wall w q X) + q.mu * size s := by
  refine tendsto_nhds_unique ((continuous_size.tendsto _).comp (hs.tendsto_mover h)) ?_
  rw [T.size_wall h]
  have t : Tendsto (fun b ↦ Hcut s b - b * size s) atTop (𝓝 (cutDeg s)) :=
    (hasRational_bot s).lim_upper rs
  have v : Tendsto (fun i : Rise w ↦ i.v - q.mu) atTop atTop := by
    simp only [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ (Rise.tends w)
  have l := (t.comp (Rise.tends w)).sub (t.comp v)
  rw [sub_self] at l
  convert l.const_add ((w-q.mu)*mass X + q.mu * size s) using 1
  · ext i
    simp only [Function.comp_apply, mover]
    rw [T.size_pull_of_wall_le h i.drop (z := T.slotSection _ q s) le_sup_right,
      hs.size_slotSection (h.mono i.drop.le)]
    ring
  · rw [add_zero]

lemma Core.size_induced (hs : T.Core F s) (rs : Rational s) (g : Inc F w p q) :
    size (T.induced w p q s) = size (T.wall w q X) + (q.mu - p.mu) * size s := by
  have l := size_inf_add_size_sup (T.sweep w q s) (T.wall w p X)
  rw [T.sweep_sup_wall g, hs.size_sweep rs g.hi, hs.size_sweep rs g.lo] at l
  change size (T.sweep w q s ⊓ T.wall w p X) = _
  linarith only [l]

lemma Core.pull_sweep (hs : T.Core F s) (rs : Rational s) (h : Safe F w q) (k : P.Drop w v) :
    pullCut (T.incl w v P ▷ X) (T.sweep v q s) = T.sweep w q s := by
  have h' := h.mono k.le
  apply eq_of_le_of_size_eq
  · refine le_of_tendsto' (((continuous_pullCut _).tendsto _).comp (hs.tendsto_mover h')) ?_
    intro i
    rw [Function.comp_apply, mover, ← pullCut_comp, ← comp_whiskerRight,
      T.incl_comp k i.drop]
    exact T.mover_le_sweep q s ⟨_,_,k.add i.drop⟩
  · rw [T.size_pull_of_wall_le h k (T.wall_le_sweep ..), hs.size_sweep rs h, hs.size_sweep rs h',
      T.size_wall h, T.size_wall h']
    ring

lemma Core.pull_induced (hs : T.Core F s) (rs : Rational s)
    (g : Inc F w p q) (k : P.Drop w v) :
    pullCut (T.incl w v P ▷ X) (T.induced v p q s) = T.induced w p q s := by
  change pullCut _ (T.sweep _ _ _ ⊓ T.wall _ _ _) = T.sweep _ _ _ ⊓ T.wall _ _ _
  rw [pullCut_inf, hs.pull_sweep rs g.hi k, T.pull_wall g.lo k]

omit [Shifts A] [H.Good A] [T.Good] [Neutral X] in
lemma maps_wall (T : Tape A) (w p) (f : X ⟶ Y) :
    T.wall w p X ≤ pullCut (_ ◁ f) (T.wall w p Y) := by
  rw [← pushCut_le_iff, wall, cylL, pushCut_whiskerLeft]
  exact tensorCut_mono le_rfl le_top

lemma Core.maps_induced [Neutral Y] {t : Cut Y} (hs : T.Core F s) (ht : T.Core F t)
    (f : X ⟶ Y) (hf : s ≤ pullCut f t) (w p q) :
    T.induced w p q s ≤ pullCut (_ ◁ f) (T.induced w p q t) := by
  rw [induced, induced, pullCut_inf]
  refine inf_le_inf ?_ (T.maps_wall w p f)
  rw [sweep_eq]
  refine iSup_le fun i ↦ le_trans ?_ (pullCut_mono _ (T.mover_le_sweep q t i))
  rw [mover, mover, ← pullCut_comp, whisker_exchange, pullCut_comp]
  refine pullCut_mono _ (sup_le ?_ ?_)
  · exact (hs.Γ_mono (ht.pull f) hf _).trans <| by
      rw [ht.Γ_pull]
      exact pullCut_mono _ le_sup_left
  · exact (T.maps_wall _ _ f).trans (pullCut_mono _ le_sup_right)

lemma Core.sweep_mono {t : Cut X} (hs : T.Core F s) (ht : T.Core F t) (hst : s ≤ t) (w q) :
    T.sweep w q s ≤ T.sweep w q t := by
  simpa using hs.maps_induced ht (𝟙 _) (by simpa) w 0 q

end Tape
namespace Tape

variable {F : Level} {p q : Profile} {w v : ℝ} {P : Pole}
    {X : A.C} {s : Cut X} (T : Tape A)

def shield (w : ℝ) (q : Profile) (u : Cut X) : Cut (T.obj w ⊗ X) :=
  T.wall w q X ⊔ ⊤ ⊗ₖ u

section
variable [T.Base]

lemma size_shield (h : Safe F w q) (u : Cut X) :
    size (T.shield w q u) = size (T.wall w q X) + q.mu * size u := by
  rw [shield, slotMod, size_tensorCut, size_cut_top, mass_obj, posPart_eq_self.mpr h.pos.le,
    wall, cylL, ← tensorCut_inf_inf, inf_top_eq, top_inf_eq, size_tensorCut (V := u),
    T.size_kernel_safe h]
  ring

lemma pull_shield (h : Safe F w q) (k : P.Drop w v) (u : Cut X) :
    pullCut (T.incl w v P ▷ X) (T.shield v q u) = T.shield w q u := by
  have h' := h.mono k.le
  symm
  apply eq_of_le_of_size_eq
  · refine sup_le ?_ ?_
    · rw [← T.pull_wall h k]
      exact pullCut_mono _ le_sup_left
    · rw [← pushCut_le_iff, pushCut_whiskerRight]
      exact le_sup_of_le_right (tensorCut_mono le_top le_rfl)
  · rw [T.size_pull_of_wall_le h k (z := T.shield _ q u) le_sup_left,
      T.size_shield h, T.size_shield h', T.size_wall h, T.size_wall h']
    ring

end

variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X]

/-- Thin grades are close to cylinders, uniformly in location and prior.
We use directed distance throughout. -/
lemma Core.induced_thin (hs : T.Core F s) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {w p q}, Inc F w p q → ∀ y, (q-p).Within F y δ →
      dirDist (T.induced w p q s) (T.shield w q (T.tr y s)) ≤ (q.mu-p.mu) * ε := by
  obtain ⟨δ,hδ,k⟩ := hs.Γ_leak he
  refine ⟨δ,hδ,fun {w p q} g y hy ↦ ?_⟩
  have t : Tendsto (fun i ↦ T.mover q s i ⊓ T.wall w p X) atTop (𝓝 (T.induced w p q s)) :=
    (hs.tendsto_mover g.hi).inf_nhds tendsto_const_nhds
  refine le_of_tendsto' ((continuous_dirDist.tendsto _).comp (t.prodMk_nhds tendsto_const_nhds)) ?_
  intro i
  change dirDist (T.mover _ _ _ ⊓ _) (T.shield w q (T.tr y s)) ≤ _
  rw [mover, ← T.pull_wall g.lo i.drop, ← pullCut_inf, ← T.pull_shield g.hi i.drop]
  refine (dirDist_pullCut_le ..).trans ?_
  change dirDist ((T.Γ i.v s ⊔ T.wall i.v q X) ⊓ T.wall i.v p X) _ ≤ _
  rw [sup_comm, sup_inf_assoc_of_le _ (T.wall_anti (g.mono i.drop.le) X)]
  have l : T.wall i.v q X ≤ T.shield i.v q (T.tr y s) := le_sup_left
  rw [← sup_of_le_right l]
  refine (dirDist_sup_left_le ..).trans ?_
  have m := k i.v y g.reg.basic g.reg.atLevel (hy.basic (sub_nonneg.mpr g.le))
      (g.hi.reg.atLevel.sub g.reg.atLevel) hy
  rw [Profile.mu_sub, add_sub_cancel] at m
  exact m

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
