module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Graticule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.IsBracket.GraticuleRoot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BandIdeal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.SlotWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cover

import OAI.NumberTheory.Langlands.FirstInk
import OAI.ArithmeticGeometry.Langlands.PairIntersectionFormula
import OAI.ArithmeticGeometry.Langlands.OrderFree

/-! # The same bands for arbitrary rounding choices -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Graticule

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter

variable {o : OrdFrame} {p : Nat.Primes} {F : GField} (g : Graticule o.digitScale p)
  (ι : F →+* Cp p) (m : Axes o) (W : Width o)
  (X : Profile F.G) (v : ℕ → ℕ)

local notation "T" => AinfOrder p F
local notation "G" => o.digitScale.geom p (vec F m W)

/-- The slot ideal with these choices. -/
def slice (H : ℝ) (i : ℕ) (u : ℝ) : Ideal T :=
  boxSlice p ((p.val : T) ^ (v i) * word ι (rollN X p u i.factorial)) (g.depth H i u)

def slotAt (H : ℝ) : OShell p (vec F m W) :=
  readInk m W (g.slice ι X v H)

variable {H Z : ℝ}

private lemma add_level (h : H < Z) :
    ∀ᶠ i in o.U.f, ∀ u ∈ slit p,
      Ideal.span {boxScale p T (roundDepth p i.factorial Z u)} ⊔
      Ideal.span {boxScale p T (g.depth H i u)} =
        Ideal.span {boxScale p T (g.depth H i u)} := by
  filter_upwards [g.depth_le h] with i hi u hu
  exact sup_of_le_right (Ideal.span_singleton_le_span_singleton.mpr (boxScale_dvd _ _ (hi u hu)))

private lemma slot_cap (h : H < Z) :
    ∀ᶠ i in o.U.f, ∀ u ∈ slit p, g.slice ι X v H i u =
      slotIdeal ι X v Z i u ⊔ Ideal.span {boxScale p T (g.depth H i u)} := by
  filter_upwards [g.add_level (F:=F) h] with i hi u hu
  simp only [slice, slotIdeal, boxSlice, boxPair, Ideal.span_insert, sup_assoc, hi u hu]

lemma slice_precise (h : H < Z) (hZ : Precise W (slotIdeal ι X v Z)) :
    Precise W (g.slice ι X v H) := by
  filter_upwards [hZ, g.slot_cap ι X v h] with i hi e u hu
  rw [e u hu]
  exact Submodule.mem_sup_left (hi u hu)

/-- For bands, the slot ideal is literally as claimed with any of the choices. -/
theorem explicit [BoxBranchAPI] (b : Bin F) (H : ℝ) :
    ∀ᶠ i in o.U.f, ∀ u ∈ slit p, ∀ a, IsBracket p (g.depth H i u) a →
      g.slice ι b.profile 0 H i u =
        (⨅ k : ℤ, ⨅ _ : u + k * Real.log (p : ℕ) ∈ Set.Ioc b.x b.y,
          RingHom.ker (AinfOrder.eval p
            (ι.comp (b.g⁻¹).toRingEquiv.toRingHom) (-k))) ^ ⌈i.factorial * b.h⌉₊ ⊔
        Ideal.span {algebraMap (AinfC p) T a} := by
  have h := lt_add_one H
  filter_upwards [g.slot_cap ι b.profile 0 h, g.add_level (F:=F) h] with i e he u hu a ha
  rw [e u hu, b.slotIdeal_explicit, sup_assoc, he u hu]
  congr 1
  have heq := ha.associated.map (algebraMap _ T)
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr heq.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr heq.symm.dvd)

open scoped Topology

theorem precise [BoxBranchAPI] (b : Bin F) (hw : W.Pure p) (h : b.precision p H < W.w) :
    Precise W (g.slice ι b.profile 0 H) := by
  have cont : Continuous (b.precision p) := by unfold Bin.precision; fun_prop
  have ev : ∀ᶠ Z in 𝓝[>] H, b.precision p Z < W.w :=
    cont.continuousWithinAt.eventually (gt_mem_nhds h)
  obtain ⟨Z,hz,h'⟩ := ((show ∀ᶠ Z in 𝓝[>] H, H < Z from self_mem_nhdsWithin).and ev).exists
  exact g.slice_precise ι W _ _ hz (b.precise ι hw h')

private lemma cap (hh : 0 ≤ H) (h : H < Z) :
    ∀ᶠ i in o.U.f, ∀ u ∈ slit p,
      (slotV ι m W X v Z ⊔ g.move H (G).std) i u = g.slotAt ι m W X v H i u := by
  filter_upwards [g.depth_nonneg hh, g.slot_cap ι X v h] with i hi e u hu
  change ink p F _ _ _ ⊔ qshift _ (std p _) = ink p F _ _ _
  rw [← ink_top, ink_qshift _ _ (hi u hu), ← ink_sup, e u hu]
  congr 2
  ext
  rw [Submodule.mem_map,Ideal.mem_span_singleton]
  simp only [Submodule.mem_top,true_and,LinearMap.mulRight_apply]
  constructor <;> rintro ⟨x,hx⟩ <;> exact ⟨x,by rw [mul_comm]; exact hx.symm⟩

theorem slotBoxed (hh : 0 ≤ H) :
    g.Boxed 0 H (g.slotAt ι m W X v H) := by
  filter_upwards [g.cap ι m W X v hh (lt_add_one _), g.move_zero (G).std] with i hi e u hu
  rw [e]
  refine ⟨?_,readInk_le_std m W _ _ _⟩
  rw [← hi u hu]
  exact le_sup_right

variable [API] {X}

theorem slotModel (hw : W.Pure p) (hx : X.Step) (hh : 0 ≤ H) :
    o.digitScale.Model (g.slotAt ι m W X v H) := by
  have := hw.vec F m
  refine g.model_iff.mpr ⟨⟨_,_,hh,g.slotBoxed ι m W X v hh⟩,?_⟩
  filter_upwards [g.depth_nonneg hh,g.step_depth H] with i hi hs
  have step : StepOn (g.slice ι X v H i) (slit p) :=
    (rollN_step p _ hx).map₂ hs (fun r d => boxSlice p ((p.val : T) ^ v i * word ι r) d)
  refine ⟨step.map _,fun u hu => ⟨0,_,ink_between _ _ (hi u hu) (boxPair_right _ _) le_rfl⟩,?_⟩
  intro u _
  have h : (g.slice ι X v H i u).FG := Submodule.fg_span ((Set.finite_singleton _).insert _)
  exact ((Submodule.fg_pi (fun _ => h)).restrictScalars).map _

/-- The same model point. No precision assumptions needed for this equality
(the modulus might or might not be enough for literal ideal membership). -/
theorem slotZero (hw : W.Pure p) (hx : X.Step) (hh : 0 ≤ H) :
    (G).rank (g.slotAt ι m W X v H) (slotV ι m W X v H) = 0 := by
  have := hw.vec F m
  have := vec_digitRate (F:=F) m W
  refine le_antisymm ?_ ((G).rank_nonneg
    (g.slotModel ι m W v hw hx hh).valid (slotV_valid _ _ _ _ hx hh))
  have h := lt_add_one H
  have bs : o.digitScale.Valid (G).std := Scale.valid_std
  have le := (G).rank_sup_le (g.valid bs H) (bs.rounded H)
    (slotV_valid ι m W v hx (hh.trans h.le))
  rw [g.rank_rounded bs, sup_comm (g.move H (G).std), sup_comm (o.digitScale.rounded H (G).std)] at le
  have e := g.cap ι m W X v hh h
  have e' := slotV_cap ι m W X v hh h.le
  apply le_of_eq_of_le _ le
  apply congrArg₂ (· + ·) <;> symm <;> apply ord_gap_congr <;>
    filter_upwards [e,e'] with i hi hi' u hu <;> rw [hi u hu, hi']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Graticule
