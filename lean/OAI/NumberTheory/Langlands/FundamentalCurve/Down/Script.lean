module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cloth.Scope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Keys
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Recital

/-! Cutting out an Iris from a full cloth script. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
variable {N J : Type} [Fintype N] [Nonempty N] [Fintype J]
    {i : Atlas.Index N}
    {t : Preset D X M i.w}
    {B : Spindle.Clear U R} {j : Mor B (i.w.eval X)}
    {e : Set (Ward M Λ N)} {μ : J ↪ N}

variable {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M i.w)}
    {A : Diagram i.w.channel G} {F : Cloth S A} [F.Still]
    {n : Meter F.Pool (Ward M Λ N)}
    {g : AF G (Clear U R)}
    {o : Lens g (A 0) (i.w.eval X)}
    {ink : Pigment G}
    {oc : On j (a.atIndex i) e}


abbrev amberAF (g : AF G (Clear U R)) := g.seq (amber U R).toAF

/-- Full cloth data, adapted to an index. -/
structure Script (c : Compass (amber U R X))
    (oc : On j (a.atIndex i) e)
    (n : Meter F.Pool (Ward M Λ N))
    (o : Lens g (A 0) (i.w.eval X))
    (ink : Pigment G) : Prop where
  tight : TightAF g
  tints : Tints ink
  sketch : Sketches (gallery ink) A
  sings : Sings i A
  beacon : Beacon (A.post (amberAF g)) (o.seq (amberLens X _)).i.hom (c.amp i.w)
  pos : 0 < len _ B
  cell (E) : (a.atIndex i).cell E = o.cut (n.cell E 0)
  law : n.measure = a.law N
  rate (u x) (q : ℚ) :
    let W := q • wall (x ∘ i.e.symm)
    Rated n.measure (fun E => n.cell E W) (F.val (aim (u ∘ i.e.symm)) W)
      (fun w => q * Ward.read u x w)

open Cloth
namespace Script
variable (h : Script c oc n o ink)
include h


private theorem seam [S.Tame] (W) (hw : W = 0) :
    ∃ l : Lens g ((iv n e).slice W) B,
      (∃ f b, f ≫ₐ b = aid _ ∧
        S.Sound (F.sliceM (iv n e) W) (F.m 0) f ∧
        S.Sound (F.m 0) (F.sliceM (iv n e) W) b ∧ l.send o f = j) ∧
      (∀ E, l.cut ((scope n oc.meas W).cell E) = oc.sub.cell E) ∧
      (amberAF g).map ((iv n e).inc W) ≫ₐ
          (IsoA.ofEq (congrArg (A.post (amberAF g)) hw)).hom ≫ₐ
          (o.seq (amberLens X _)).i.hom =
        (amber U R).map l.i.hom ≫ₐ (amber U R).map j ≫ₐ (amberLens X _).i.hom := by
  subst W
  let f := (iv n e).inc 0
  let m := g.map f ≫ₐ o.i.hom
  have mono : m.Monic :=
    (h.tight.exact.map_monic ((iv n e).inc_monic _)).seq o.i.hom_monic
  have ran : m.range = j.range := by
    rw [oc.range,h.cell, Mor.range_seq,← h.tight.exact.sub_range,
      Invariant.inc_range]
    rfl
  let l : Lens g _ _ := ⟨mono.iso oc.monic ran⟩
  have eq : l.i.hom ≫ₐ j = m := Mor.Monic.iso_hom ..
  have send : l.send o f = j := by
    change l.i.inv ≫ₐ m = j
    rw [← eq,← Mor.seq_assoc,l.i.inv_hom,Mor.aid_seq]
  obtain ⟨b,spl,sound⟩ := gainer n oc.meas 0
  refine ⟨l, ⟨f,b,spl,(F.slice_sub ..).good,sound,send⟩, ?_, ?_⟩
  · intro E
    change _ = j.pull ((a.atIndex i).cell E)
    rw [h.cell,scope_cell,Lens.cut_pull l o h.tight.exact,send]
  · change (amber U R).map (g.map f) ≫ₐ aid _ ≫ₐ
      (amber U R).map o.i.hom ≫ₐ _ = _
    rw [Mor.aid_seq, ← Mor.seq_assoc, ← AF.map_seq,
      ← show l.i.hom ≫ₐ j = g.map f ≫ₐ o.i.hom from eq,AF.map_seq,Mor.seq_assoc]

private theorem sings_slice : Sings i (iv n e).slice := by
  intro x hx W
  let u := Division.sqS W (fun j => x j)
  let k := iv n e
  have mo : (k.slice.map u).Monic := by
    have : (k.inc W ≫ₐ A.map u).Monic := (k.inc_monic W).seq (h.sings x hx W).monic
    rw [← k.map_inc u] at this
    exact this.of_seq
  apply mo.isIso
  apply (len_faithful G).epic_of_rk
  rw [Length.rk_monic _ mo]
  exact ((n.cell e).rk_at _).trans ((n.cell e).rk_at _).symm

open _root_.MeasureTheory

private theorem mass : (n.measure e).toReal = len _ B := by
  have rk0 : rk (⊥ : F.Pool) = 0 := Sb.rk_bot _
  rw [n.measure_apply oc.meas,rk0,sub_zero,← Pool.rk_at _ 0, ← h.tight.cut_rk o,
    ← h.cell,← oc.range]
  have eq : rk j.range = len _ B := (len _).rk_monic oc.monic
  rw [eq,ENNReal.toReal_ofReal h.pos.le]

private theorem amount : n.measure.restrict e =
    ENNReal.ofReal (len _ B) • cond (a.law N) e := by
  rw [← h.law,Vistas.cond,smul_smul,← h.mass]
  have lt := measure_ne_top n.measure e
  have nz : n.measure e ≠ 0 := by
    apply (ENNReal.toReal_pos_iff.mp _).1.ne'
    rw [h.mass]; exact h.pos
  rw [ENNReal.ofReal_toReal lt,ENNReal.mul_inv_cancel nz lt,one_smul]

private theorem charges (μ : J ↪ N) (u) (x : J → ℤ) (q : ℚ) :
    let W := (Spec.theta q x).pull (keys i μ)
    let r := fun w => (q:ℝ) * Ward.read u (Gram.pad μ x) w
    let cost := S.d (aim (u ∘ i.e.symm)) (F.sliceM (iv n e) W)
    (∀ E, MeasurableSet E →
      cost ((scope n oc.meas W).cell E) =
        len _ B * ∫ w in E, r w ∂cond (a.law N) e) ∧
    ∀ t K, cost K - t * rk K ≤
      len _ B * ∫ w, max (r w - t) 0 ∂cond (a.law N) e := by
  rw [theta_pull_keys]
  intro W r cost
  obtain ⟨due,cap⟩ := receipt n oc.meas _ _ _ (h.rate u (Gram.pad μ x) q)
  constructor
  · intro E hE
    apply (due E hE).trans
    rw [← Measure.restrict_restrict hE,h.amount,Measure.restrict_smul,
      integral_smul_measure,ENNReal.toReal_ofReal h.pos.le]
    rfl
  · intro t K
    apply (cap t K).trans_eq
    rw [h.amount,integral_smul_measure,ENNReal.toReal_ofReal h.pos.le]
    rfl

omit h [Division] [TorsionData] [Code.Phases] [Serre.Available] [Fintype N] [Nonempty N] [Fintype J] in
private theorem keys_eq (μ : J ↪ N) [DecidableEq i.w.channel] (j) :
    keys i μ j = Pi.single (markAxis i μ j) 1 := by
  funext l
  simp only [keys,Matrix.of_apply]
  by_cases e : l = markAxis i μ j
  · subst l; simp
  · simp [e]

theorem lucid [S.Tame] [Division.Laws] (cross : Crossings s r.g) (μ : J ↪ N) :
    ∃ z, Lucid r s c oc μ (F.m 0) o ink z := by
  let m := keys i μ
  obtain ⟨base,solo,cell,seam⟩ := h.seam _ (Width.zero_pull m)
  let k := iv n e
  let z : Iris i S g B Λ J :=
    { Y := k.slice.subst m
      table := (F.slice k).subst m
      center := base
      n := fun W => scope n oc.meas (W.pull m) }
  refine ⟨z, { solo := solo
               sketch := (k.paints h.tints F.patch h.sketch).subst m
               signal := ?_
               cell := cell
               good := fun W E => scope_sound n oc.meas (W.pull m) E
               nat := fun E _ _ _ _ f => scope_nat n oc.meas E (Division.pull m f)
               mask := play_keys i μ h.sings_slice
               due := fun u x q {_} hE => (h.charges μ u x q).1 _ hE
               cap := fun u x q => (h.charges μ u x q).2 }⟩
  intro Y hY u honors
  let P := amberAF g
  let A' := A.post P
  let path (W) : Mor (fiber r.g (Y W)) (A'.subst m W) :=
    (u W).hom ≫ₐ P.map (k.inc (W.pull m))
  let endpt := (o.seq (amberLens X _)).i.hom
  have anchor :
      path 0 ≫ₐ (rowBase A' m).hom ≫ₐ endpt =
        r.anchor j (z.base u) := by
    change ((u 0).hom ≫ₐ _) ≫ₐ _ =
      ((u 0).hom ≫ₐ (amber U R).map base.i.hom) ≫ₐ _
    rw [Mor.seq_assoc,Mor.seq_assoc]
    exact congrArg (fun t => (u 0).hom ≫ₐ t) seam
  rw [← anchor]
  refine cross.pluck hY path ?_ ?_ endpt ?_
  · intro W V _ _ f
    have step : (fiber r.g).map (Y.map f) ≫ₐ (u V).hom =
        (u W).hom ≫ₐ P.map (k.slice.map (Division.pull m f)) :=
      (Track.sends_iff ..).mp (honors f)
    change (fiber r.g).map (Y.map f) ≫ₐ (u V).hom ≫ₐ _ =
      ((u W).hom ≫ₐ P.map (k.inc (W.pull m))) ≫ₐ P.map (A.map (Division.pull m f))
    rw [← Mor.seq_assoc,step,Mor.seq_assoc,← AF.map_seq,
      k.map_inc,AF.map_seq,Mor.seq_assoc]
  · intro W
    exact (u W).hom_monic.seq ((amber_exact U R).map_monic
      (h.tight.exact.map_monic (k.inc_monic (W.pull m))))
  · intro j
    rw [show m j = _ from @keys_eq _ _ _ _ (fun _ _ => Classical.propDecidable _) j]
    exact h.beacon (markAxis i μ j)

end Script
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
