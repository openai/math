module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Camp
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Facsimile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Pigment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Letterpress

Ordinary ink from tape sections on horizontal cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp

open CategoryTheory.Langlands

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    (h : Camp W U l s)
    {w : ℝ} (hw : 0 ≤ w) {a b : W.book U}

local notation "Q" => W.quill U

abbrev slab : W.N := (h.lamp.widths hw).inN

include h in
theorem core (a : W.book U) : s.Core (W.sheet U a) (W.printCut U a) :=
  h.lamp.horizon.core _

abbrev typeSet (a : W.book U) : Sb (W.gen ((Q).P a ⊗ₒ h.slab hw)) :=
  (Jet.jetSource l).sections s w (W.sheet U a) (W.printCut U a)

theorem type_pull (f : Mor a b) : h.typeSet hw a ≤
    (W.gen.map ((Q).P.map f ▷ₐ h.slab hw)).pull (h.typeSet hw b) := by
  rw [gen_wr]
  let F := (Q).P.map f
  refine LE.le.trans ?_ (h.sec.sections_pull hw (h.core b) (W.neutral_ofN _)
    (Bundle.integral_map (W.sheet U a) (W.sheet U b) (W.obj.map F))).le
  refine h.sec.sections_mono hw (h.core a) ?_ (Mor.push_le_iff.mp (W.print_nat U f))
  change s.Core _ ((W.gen.map F).pull (W.printCut U b))
  rw [printCut, ← W.frame_cut]
  have e := ((W.deck U).realize.frame_arrow F).pull (W.pageCut U b)
  erw [← e]
  erw [W.frame_cut]
  exact h.lamp.horizon.core _

theorem exists_type (a : W.book U) :
    ∃ V, W.gen.sub V = h.typeSet hw a :=
  h.toBody.exists_glyph (h.sec.clear_sections hw (h.core a))

def basket (a : W.book U) : Sb ((Q).P a ⊗ₒ h.slab hw) :=
  (h.exists_type hw a).choose

theorem basket_type (a : W.book U) :
    W.gen.sub (h.basket hw a) = h.typeSet hw a :=
  (h.exists_type hw a).choose_spec

def letter (f : Mor a b) : Mor (h.basket hw a).obj (h.basket hw b).obj :=
  (h.basket hw b).lift ((h.basket hw a).incl ≫ₐ (Q).P.map f ▷ₐ h.slab hw) (by
    rw [Mor.range_seq, Sb.range_incl, Mor.push_le_iff, ← W.faithful_gen.sub_le_sub,
      W.exact_gen.sub_pull, basket_type, basket_type]
    exact h.type_pull hw f)

theorem imprint (f : Mor a b) :
    h.letter hw f ≫ₐ (h.basket hw b).incl = (h.basket hw a).incl ≫ₐ (Q).P.map f ▷ₐ h.slab hw :=
  Sb.lift_incl ..

def press : (Q).Ink where
  B := h.slab hw
  L := {
    obj a := (h.basket hw a).obj
    map := h.letter hw
    map_aid a := by
      rw [← (h.basket hw a).incl_monic.cancel, imprint, AF.map_aid, tMap_aid, Mor.seq_aid, Mor.aid_seq]
    map_seq {a b c} f g := by
      rw [← (h.basket hw c).incl_monic.cancel, imprint, Mor.seq_assoc, imprint, ← Mor.seq_assoc,
        imprint, AF.map_seq, wr_seq, Mor.seq_assoc]
    map_add {a b} f g := by
      rw [← (h.basket hw b).incl_monic.cancel, imprint, Mor.add_seq, imprint, imprint,
        AF.map_add, add_tMap, Mor.seq_add]
  }
  e a := (h.basket hw a).incl
  mono a := by exact (h.basket hw a).incl_monic
  nat f := h.imprint hw f

theorem press_mix_type (X : W.N) (a : W.book U) :
    h.typeSet hw ((Q).J X ⊗ₒ a) = (tAssoc (W.gen X) (W.gen ((Q).P a)) (W.gen (h.slab hw))).hom.pull
      ((tLeft (W.gen X)).sub (h.typeSet hw a)) := by
  rw [typeSet, print_left]
  exact h.sec.sections_tLeft hw (h.core a) (W.neutral_ofN X)

theorem press_mix : Quill.Mixed (h.press hw) := by
  intro X a
  change ((h.basket hw ((Q).J X ⊗ₒ a)).incl ≫ₐ
    (tAssoc X ((Q).P a) (h.slab hw)).hom).range = (X ◁ₐ (h.basket hw a).incl).range
  apply W.glyph_injective
  erw [glyph_eq, glyph_eq, Mor.range_seq, Sb.range_incl, W.exact_gen.sub_push,
    gen_assoc, basket_type, press_mix_type, (tAssoc ..).hom_epic.push_pull]
  rw [W.exact_gen.sub_range, gen_wl, ← h.basket_type hw]
  exact (TensorExact.tLeft_exact _).sub_range _

theorem press_cost (a : W.book U) :
    len W.N ((h.press hw).L a) =
      t.mult * (W.sheet U a).degree.capacity (W.printCut U a) w :=
  calc
    _ = rk (W.gen.sub (h.basket hw a)) :=
      (W.rk_gen_map (h.basket hw a).incl_monic).symm
    _ = _ := by
      rw [basket_type]
      exact h.sec.rk_sections hw (h.core a)

theorem type_ker {X Y : W.N} (f : Mor X Y) :
    s.Core (W.ofN X) (W.gen.map f).ker ∧
    (Jet.jetSource l).sections s w (W.ofN X) (W.gen.map f).ker =
      (W.gen.map f ▷ₐ W.gen (h.slab hw)).ker := by
  constructor
  · rw [← W.show_ker U]; exact h.lamp.horizon.core _
  · refine (h.sec.sections_clear hw (W.neutral_ofN _) ?_).trans
      ((TensorExact.tRight_exact _).sub_ker _)
    rw [← W.exact_gen.sub_ker]
    exact W.clear_glyph _

theorem type_nick (f : Mor a b) :
    h.typeSet hw (W.nick U f) = h.typeSet hw a ⊓ (W.gen.map ((Q).P.map f ▷ₐ h.slab hw)).ker := by
  rw [typeSet, print_nick, gen_wr]
  refine (h.sec.sections_inf hw (h.core a) (h.type_ker hw _).1).trans ?_
  exact congrArg (_ ⊓ ·) (h.type_ker hw _).2

theorem basket_nick (f : Mor a b) :
    h.basket hw (W.nick U f) = h.basket hw a ⊓ ((Q).P.map f ▷ₐ h.slab hw).ker := by
  apply W.glyph_injective
  rw [glyph_eq, glyph_eq, W.exact_gen.sub_inf, W.exact_gen.sub_ker, basket_type, basket_type,
    type_nick]

theorem press_ker (f : Mor a b) :
    (len W.N).sb ((h.press hw).L.map f).ker = len W.N ((h.press hw).L (W.nick U f)) := by
  change (len W.N).sb (h.letter hw f).ker = (len W.N).sb (h.basket hw _)
  rw [← (h.basket hw b).incl_monic.ker_seq, imprint,
    ← (len W.N).sb_push_monic (h.basket hw a).incl_monic, Mor.ker_seq, Mor.push_pull,
    Sb.range_incl, basket_nick, inf_comm]

open Filter
open scoped Topology

variable {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (vt : Tendsto v atTop atTop)


include vt in
theorem press_growth (a : W.book U) :
    Tendsto (fun n => len W.N ((h.press (hv n)).L a) - t.mult * (v n * (W.deck U).H.rk ((Q).U a)))
      atTop (𝓝 (t.mult * (W.deck U).H.deg ((Q).U a))) := by
  have x := (W.sheet U a).degree.tendsto_capacity_sub (W.printCut U a)
  have e : (W.sheet U a).degree (W.printCut U a) = (W.deck U).H.deg ((Q).U a) :=
    (h.toBody.degree (W.pageCut U a)).trans (W.page_d U a)
  rw [e, EReal.tendsto_coe, W.print_rk] at x
  refine (((x.comp vt).const_mul t.mult)).congr (fun n => ?_)
  rw [Function.comp_apply, mul_sub, press_cost]

include vt in
theorem press_bill : Quill.Bill t.mult (fun n => h.press (hv n)) := by
  intro a b f M _ r hx he
  let g := (Q).U.map f
  have e : ShortExactA g.range.incl r := by
    rw [show g.range = r.ker from hx.range]
    exact ⟨r.ker.incl_monic, r.exact_ker, he⟩
  let D := (W.deck U).H
  have bd : D.deg ((Q).U b) = D.deg g.range.obj + D.deg M := D.deg_exact e
  have ad : D.deg ((Q).U a) = D.deg ((Q).U (W.nick U f)) + D.deg g.range.obj :=
    D.deg_exact g.short_factor
  have br : D.rk ((Q).U b) = D.rk g.range.obj := by
    rw [D.rk_exact e, IsTorsion.rk_eq M, add_zero]
  have ar : D.rk ((Q).U a) = D.rk ((Q).U (W.nick U f)) + D.rk g.range.obj :=
    D.rk_exact g.short_factor
  have lim := ((h.press_growth hv vt b).sub (h.press_growth hv vt a)).add
    (h.press_growth hv vt (W.nick U f))
  rw [bd, ad, show ∀ d x m : ℝ,
    t.mult * (x + m) - t.mult * (d + x) + t.mult * d = t.mult * m by intros; ring] at lim
  refine lim.congr fun n => ?_
  rw [br, ar, ← press_ker, ← (len W.N).ker_add_rk ((h.press (hv n)).L.map f),
    ← (len W.N).sb_add_quot ((h.press (hv n)).L.map f).range]
  unfold Length.rk
  ring

def well (hv : ∀ n, 0 ≤ v n) (vt : Tendsto v atTop atTop) : Quill.Well (Q) t.mult where
  ink n := h.press (hv n)
  mixed _ := h.press_mix _
  bill := h.press_bill hv vt

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp
