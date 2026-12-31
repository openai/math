module

public import OAI.NumberTheory.Langlands.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Radix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichKoszul

/-!
# Radix stability: extension, scaling, based descent, arithmetic limit
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

section
variable {A B : Ac.{0}} [Abel B] {F : AF A B} {X Y : A} {X' Y' : B}
    {f g : Mor X Y} {f' g' : Mor X' Y'}
    {i : IsoA (F X) X'} {j : IsoA (F Y) Y'}
    (hf : F.Carries i j f f') (hg : F.Carries i j g g')

include hf hg
private theorem pair_epi_iff :
    (F.map (bip.desc f g)).Epic ↔ (bip.desc f' g').Epic := by
  let k := (F.bipIso X X).trans (bip.iso i i)
  have e : F.map (bip.desc f g) ≫ₐ j.hom = k.hom ≫ₐ bip.desc f' g' := by
    apply (F.bipIso X X).inv_epic.cancel.mp
    simp [k]
    apply bip.ext_out <;> simp <;>
      rw [← Mor.seq_assoc,← F.map_seq] <;>
      simp [bip.iso,hf.comm,hg.comm]
  constructor
  · intro h; apply Mor.Epic.of_seq (f := k.hom)
    rw [← e]; exact h.seq j.hom_epic
  · intro h
    have n := (k.hom_epic.seq h).seq j.inv_epic
    rw [← e,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid] at n
    exact n

end

namespace Radix
variable {R S : Arith}

private theorem carry (m : TMap R S) (r : R.Radix) (w : S.Place)
    (hw : w.weight = 1)
    {p : ℝ → ℝ → Prop} (h : m.Reshape p r.v w)
    (z : ℝ →+ ℝ) (hz : ∀ a, p (z a) a) : ∃ s : S.Radix, s.v = w := by
  let i := m.tg.unit.symm
  let χ a := i.inv ≫ₐ m.g.map (r.χ (z a)) ≫ₐ i.hom
  have c a : m.g.Carries i i (r.χ (z a)) (χ a) := m.g.carries ..
  refine ⟨⟨w,hw,χ,?_,?_,?_⟩,rfl⟩
  · simp [χ]
  · exact fun a b => (c _).of_eq ((c a).seq (c b)) (by rw [_root_.map_add,r.add])
  · intro a b e
    have g := (h.le (hz a) (hz b)).mpr e
    obtain ⟨y,k⟩ : ∃ y, m.c.Carries (h.lineIso (hz a)) (h.lineIso (hz b))
        (r.step (z a) (z b)) y := ⟨_,m.c.carries ..⟩
    refine ⟨y,?_,(pair_epi_iff (h.carries_step (hz a) (hz b)) k).mp
      (m.exactC.map_epic (r.epic_step g))⟩
    have l := (m.carries_iff (r.v.lineBundle _) (r.v.lineBundle _) (w.lineBundle _)
      (w.lineBundle _) ..).mp k
    rw [h.cmp_line,h.cmp_line] at l
    exact l.of_eq (c _) (by rw [map_step _ g,_root_.map_sub])

theorem along (r : R.Radix) (m : Map R S) : Nonempty S.Radix := by
  obtain ⟨s,-⟩ := carry m.toTMap r _ (show (m.place r.v).weight = _ from r.weight)
    (m.reshape rfl) (.id _) (fun _ => rfl)
  exact ⟨s⟩

theorem acrossScale (r : R.Radix) (c : {x : ℝ // 0 < x}) :
    ∃ s : (R.scale c).Radix, Nonempty (IsoA (C := R.C) (r.l 1) (s.l c)) := by
  have h := (r.v.scales_scale c).reshape
  let z : ℝ →+ ℝ := ⟨⟨fun x => x/c,zero_div _⟩,fun _ _ => add_div ..⟩
  obtain ⟨s,e⟩ := carry (R.scaleMap c) r (r.v.scale c) r.weight h z
    (fun _ => mul_div_cancel₀ _ c.2.ne')
  refine ⟨s,?_⟩
  rw [l,l,e]
  exact ⟨h.lineIso (mul_one _)⟩

end Radix

namespace Place
variable {R : Arith} [NeutralTensor R] (v : R.Place)

theorem based_line (s : ℝ) : Based (v.line s) := by
  apply (Based.bundle_iff (v.lineBundle s)).mpr
  have z : Based (v.line 0) := Based.unit.of_epi v.lineUnit.inv_epic
  have g := (Based.bundle_iff _).mp z
  have iso (s t : ℝ) (e : s ≤ t) :
      Nonempty (IsoA (v.lineBundle s).inRat (v.lineBundle t).inRat) :=
    have i := (v.lineBundle s).rat_map (v.lineBundle t) (v.step s t)
    have a : (v.lineBundle s).Rat (v.lineBundle t) (IsoA.refl (tUnit R.G)).hom :=
      by rw [v.map_step e] at i; exact i
    ⟨a.iso⟩
  rcases le_total 0 s with h|h
  · exact g.of_epi (iso 0 s h).some.hom_epic
  · exact g.of_epi (iso s 0 h).some.inv_epic

abbrev pathBundle (s : ℝ) : R.based.Bundle :=
  (v.lineBundle s).basedLift (v.based_line s)

def enter : R.based.Place where
  path s := (v.pathBundle s).form
  weight := v.weight
  weight_pos := v.weight_pos
  path_mono _ _ h := (Form.le_iff ..).mpr ((Bundle.integral_form ..).mpr
    ⟨v.step _ _,v.map_step h⟩)
  path_zero := le_antisymm
    ((Form.le_iff ..).mpr ((Bundle.integral_form ..).mpr v.integral_lineUnit.1))
    ((Form.le_iff ..).mpr ((Bundle.integral_form ..).mpr v.integral_lineUnit.2))
  path_add a b := by
    erw [Bundle.tensor_form]
    symm
    refine (Form.reframe_eq_iff ..).mpr ⟨(Bundle.integral_form ..).mpr ?_,
      (Bundle.integral_form ..).mpr ?_⟩
    · exact (v.integral_lineMul (a := a) (b := b) rfl).1
    · exact (v.integral_lineMul (a := a) (b := b) rfl).2
  path_deg s := by
    rw [Bundle.deg_form]
    change (v.lineBundle s).deg = _
    rw [← Bundle.deg_form,v.form_lineBundle,v.path_deg]

theorem shape_enter : R.unbase.Reshape Eq v.enter v where
  zero := rfl
  add _ _ _ _ := congrArg₂ _
  le := by intros;subst_vars;rfl
  path a b h := by
    subst b
    change (R.unbase.form (v.pathBundle a).form).reframe (.refl _) = _
    rw [Form.reframe_refl,R.unbase.form_bundle]
    have he : HEq (R.unbase.bundle (v.pathBundle a)).form (v.lineBundle a).form :=
      (v.lineBundle a).unbase_basedLift (v.based_line a) ▸ HEq.rfl
    exact (eq_of_heq he).trans (v.form_lineBundle a)

end Place

namespace Radix

variable {R : Arith} [NeutralTensor R]

def enter (r : R.Radix) : R.based.Radix where
  v := r.v.enter
  weight := r.weight
  χ := r.χ
  zero := r.zero
  add := r.add
  steps {s t} h := by
    have e := r.v.shape_enter
    let β := r.step s t
    let i := e.lineIso (Eq.refl s)
    let j := e.lineIso (Eq.refl t)
    let g := i.hom ≫ₐ β ≫ₐ j.inv
    let f : Mor (r.v.enter.line s) (r.v.enter.line t) := g
    have c : R.unbase.c.Carries (e.lineIso (Eq.refl s)) (e.lineIso (Eq.refl t)) f β := by
      change (i.hom ≫ₐ β ≫ₐ j.inv) ≫ₐ j.hom = i.hom ≫ₐ β
      simp
    refine ⟨f,?_,?_⟩
    · have g := (R.unbase.carries_iff (r.v.enter.lineBundle _) (r.v.enter.lineBundle _)
        (r.v.lineBundle _) (r.v.lineBundle _) ..).mp c
      rw [e.cmp_line,e.cmp_line] at g
      have u := g.comm
      erw [show R.unbase.tg.unit.symm.hom = aid _ from rfl, Mor.seq_aid,Mor.aid_seq] at u
      exact u.trans (r.map_step h)
    · exact (pair_epi_iff (e.carries_step _ _) c).mpr (r.epic_step h)

def exitLine (r : R.Radix) (s : ℝ) :
    IsoA (R.unbase.c (r.enter.l s)) (r.l s) :=
  r.v.shape_enter.lineIso (Eq.refl s)

theorem exit_char (r : R.Radix) (s : ℝ) :
    (R.unbase.bundle (r.enter.v.lineBundle s)).map (r.v.lineBundle s)
      (r.exitLine s).hom = aid _ :=
  r.v.shape_enter.map_lineHomAt (Eq.refl s)

private lemma exit_of_pair {r : R.Radix} {s : ℝ}
    {x : Mor (tUnit R.based.C) (r.enter.l s)}
    {y : Mor (tUnit R.C) (r.l s)}
    (e : R.unbase.g.map (R.based.unit.map (r.enter.v.lineBundle s) x)
       = R.unit.map (r.v.lineBundle s) y) :
    R.unbase.c.map x ≫ₐ (r.exitLine s).hom = y := by
  have h : R.unbase.c.Carries R.unbase.tc.unit.symm
      (r.v.shape_enter.lineIso (Eq.refl s)) x y := by
    erw [R.unbase.carries_iff R.based.unit (r.enter.v.lineBundle _) R.unit (r.v.lineBundle _),
      R.unbase.cmp_unit, r.v.shape_enter.cmp_line]
    exact (Mor.seq_aid _).trans (e.trans (Mor.aid_seq _).symm)
  exact h.comm.trans (Mor.aid_seq _)

theorem exit_a (r : R.Radix) {s : ℝ} (h : 0 ≤ s) :
    R.unbase.c.map (r.enter.a s) ≫ₐ (r.exitLine s).hom = r.a s :=
  exit_of_pair (by rw [map_a _ h,map_a _ h]; rfl)

theorem exit_b (r : R.Radix) {s : ℝ} (h : 0 ≤ s) :
    R.unbase.c.map (r.enter.b s) ≫ₐ (r.exitLine s).hom = r.b s :=
  exit_of_pair (by rw [map_b _ h,map_b _ h]; rfl)

end Radix

namespace Radix
open Filter Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

/-- Based or full line at a limit that tracks width-one data. -/
structure Star (p : Passage U R S) (r : ∀ i, (R i).Radix) where
  s : S.Radix
  line : Bridge p (fun i => (r i).v.lineBundle 1) (s.v.lineBundle 1)
  a : p.unit.mor line (fun i => (r i).a 1) = s.a 1
  b : p.unit.mor line (fun i => (r i).b 1) = s.b 1

variable {p : Passage U R S} {w : S.Place} {r : ∀ i, (R i).Radix}
    (d : PlaceBridge p (fun i => (r i).v) w)

private lemma out (s : ℝ) : (d.line s).GenMor p.unit (fun _ => aid _) (aid _) :=
  (d.unit s).inverse (.of_forall fun _ => ⟨Mor.aid_seq _, Mor.aid_seq _⟩)
    (Mor.aid_seq _) (Mor.aid_seq _)

private lemma single (s : ℝ) (f : ∀ i, Mor (tUnit (R i).C) ((r i).l s)) :
    p.unit.GenMor p.unit
      (fun i => (R i).unit.map ((r i).v.lineBundle _) (f i))
      (S.unit.map (w.lineBundle _) (p.unit.mor (d.line _) f)) := by
  have q := (p.unit.GenMor_mor (d.line _) f).seq (out d s)
  erw [Mor.seq_aid] at q
  exact q.congr (.of_forall fun _ => Mor.seq_aid _)

private lemma both (s t : ℝ) (f : ∀ i, Mor ((r i).l s) ((r i).l t)) :
    p.unit.GenMor p.unit
      (fun i => ((r i).v.lineBundle _).map ((r i).v.lineBundle _) (f i))
      ((w.lineBundle _).map (w.lineBundle _) ((d.line _).mor (d.line _) f)) := by
  have q := (d.unit s).seq (((d.line _).GenMor_mor (d.line _) f).seq (out d t))
  erw [Mor.seq_aid,Mor.aid_seq] at q
  exact q.congr (.of_forall fun _ => (Mor.aid_seq _).trans (Mor.seq_aid _))

include d

private lemma character (x : ℝ) :
    ∃ f, p.unit.GenMor p.unit (fun i => (r i).χ x) f := by
  have pos y (hy : 0 ≤ y) : ∃ f, p.unit.GenMor p.unit (fun i => (r i).χ y) f :=
    ⟨_,(single d y fun i => (r i).b y).congr (.of_forall fun i => (r i).map_b hy)⟩
  rcases le_total 0 x with g|g
  · exact pos x g
  obtain ⟨f,h⟩ := pos (-x) (neg_nonneg.mpr g)
  obtain ⟨e,a,b⟩ := h.isIso (.of_forall fun i => (r i).isIso _)
  exact ⟨e,h.inverse (.of_forall fun i => by rw [← (r i).add,← (r i).add]; simp;rfl) a b⟩

private lemma stepPair {s t : ℝ} (h : s ≤ t) :
    (bip.desc (w.step s t) ((d.line s).mor (d.line t) (fun i => (r i).step s t))).Epic := by
  have e : (d.line s).mor (d.line t) (fun i => (r i).v.step s t) = w.step s t := by
    apply (w.lineBundle s).map_injective (w.lineBundle t)
    rw [w.map_step h]
    exact (both d ..).unique
      (p.unit.GenMor_aid.congr (.of_forall fun i => ((r i).v.map_step h).symm))
  erw [← e, ← (d.line s).mor_desc]
  let u := s+s-t
  have hu : u ≤ s := by unfold u;linarith
  exact ((d.line u).mor_short _ _ (.of_forall fun i =>
    (r i).koszul hu hu (by unfold u;rw [sub_add_cancel]))).epic

private theorem of_pair : Nonempty (Star p r) := by
  choose χ c using character d
  let s : S.Radix := {
    v := w
    weight := tendsto_nhds_unique d.weight
      (tendsto_const_nhds.congr fun i => (r i).weight.symm)
    χ := χ
    zero := (c _).unique (p.unit.GenMor_aid.congr (.of_forall fun i => (r i).zero.symm))
    add x y := (c _).unique (((c x).seq (c y)).congr
      (.of_forall fun i => ((r i).add x y).symm))
    steps {s t} h := ⟨_,(both d ..).unique ((c _).congr
      (.of_forall fun i => ((r i).map_step h).symm)), stepPair d h⟩
  }
  refine ⟨⟨s,d.line 1,?_,?_⟩⟩
  · apply S.unit.map_injective (s.v.lineBundle _)
    rw [s.map_a zero_le_one]
    exact (single d ..).unique (p.unit.GenMor_aid.congr
      (.of_forall fun i => ((r i).map_a zero_le_one).symm))
  · apply S.unit.map_injective (s.v.lineBundle _)
    rw [s.map_b zero_le_one]
    exact (single d ..).unique ((c 1).congr
      (.of_forall fun i => ((r i).map_b zero_le_one).symm))

omit d

theorem star [PlaceBridgeAPI] (p : Passage U R S) (r : ∀ i, (R i).Radix) :
    Nonempty (Star p r) := by
  obtain ⟨w,⟨d⟩⟩ := PlaceBridgeAPI.paired p (fun i => (r i).v)
    zero_lt_one (tendsto_const_nhds.congr fun i => (r i).weight.symm)
  exact of_pair d
