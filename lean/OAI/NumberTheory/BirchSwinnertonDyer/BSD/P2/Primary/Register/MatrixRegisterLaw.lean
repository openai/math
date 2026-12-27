module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary.Register

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

section
variable {X Y : Type*}
    [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
    [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

private lemma term_rel (s : Set (X × Y))
    (c : Compares s)
    {ι : Type*} (f : ι → Score X) (g : ι → Score Y) (e : Term ι)
    (h : ∀ i ∈ e.vars, ∀ a, ((f i).level a,(g i).level a) ∈ s) (t) :
    ((e.eval f).level t, (e.eval g).level t) ∈ closure s := by
  have meet {x : ℝ → X} {y : ℝ → Y} (k : ∀ t, (x t,y t) ∈ closure s) :
      (⨅ t, x t, ⨅ t, y t) ∈ closure s := by
    refine isClosed_closure.mem_of_tendsto
      ((tendsto_finset_inf x).prodMk_nhds (tendsto_finset_inf y)) (.of_forall fun b ↦ ?_)
    change (b.inf x, b.inf y) ∈ _
    induction b using Finset.induction_on with
    | empty => simp only [Finset.inf_empty]; exact subset_closure c.top
    | @insert t b ht ih =>
      rw [Finset.inf_insert, Finset.inf_insert]
      exact c.extend.inf (k t) ih
  have cst (a t) :
      ((Score.const a).level t,(Score.const a).level t) ∈ closure s := by
    rw [Score.level_const,Score.level_const]
    split
    · exact subset_closure c.top
    · exact subset_closure c.bot
  induction e generalizing t with
  | atom i => exact subset_closure (h i (by simp) t)
  | const => exact cst _ _
  | shift e c ih =>
    rw [Term.eval, Term.eval, Score.level_shift, Score.level_shift]
    exact ih h _
  | scale e c ih =>
    rw [Term.eval, Term.eval]
    obtain hc|hc := lt_or_ge 0 c
    · rw [Score.level_scale _ hc, Score.level_scale _ hc]
      exact ih h _
    · rw [Score.scale_of_nonpos _ hc, Score.scale_of_nonpos _ hc]
      exact cst 0 _
  | inf _ _ ih jh =>
    rw [Term.eval, Term.eval, Score.level_inf, Score.level_inf]
    exact c.extend.inf (ih (fun m hm ↦ h m (by simp [hm])) t) (jh (fun m hm ↦ h m (by simp [hm])) t)
  | add _ _ ih jh =>
    rw [Term.eval, Term.eval, Score.level_add, Score.level_add]
    refine meet fun a ↦ meet fun b ↦ ?_
    by_cases ht : a+b<t
    · rw [iInf_pos ht, iInf_pos ht]
      exact c.extend.sup (ih (fun m hm ↦ h m (by simp [hm])) a) (jh (fun m hm ↦ h m (by simp [hm])) b)
    · rw [iInf_neg ht, iInf_neg ht]
      exact subset_closure c.top

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι} (r : Register p)

private abbrev literalObj (v) := wire r.F r.coords v

private abbrev literal (v) : Marker p.P → Score (Subobject (r.literalObj v)) :=
  r.canvas.mark p.P p.a (v • Pole.H)

private lemma jet_test {i : ι} [(p.P i).IsArith] {x : (p.P i).Point}
    (hx : (p.P i).GoodPoint x r.F) (t : ℝ) :
    ∃ A : Test r.F r.coords, ∀ v,
      (((r.literal v) (.jet i x)).level t).fmap r.world.inc = A.ker r.world v := by
  let m := Canvas.rows t
  let b := r.canvas.window p.P p.a i (Canvas.Rows.rows _ t)
  let M : Mat r.coords b :=
    fun n ↦ Canvas.matrix p.P p.a i x n 0 (m n)
  obtain ⟨q,hq,_,h⟩ := Canvas.matrix_bound (C := r.canvas) p.a hx t⁺
  have hM : MatBound r.scale r.F q M :=
    h (Canvas.Rows.rows _ t) le_rfl (fun _ ↦ 0)
  obtain ⟨s,d,hd,_,bd,he⟩ := Bound.clear_large hM hq
  let N : Mat r.coords b := fun n ↦ (d n : Qbar) • M n
  have hN : Allowed r.scale r.F s N :=
    ⟨bd, he.mono fun n hn i j ↦ hn (i,j)⟩
  let A : Test r.F r.coords := ⟨b,N,hN.moderate⟩
  refine ⟨A, fun v ↦ ?_⟩
  rw [Test.ker]
  congr 1
  have g : Allowed r.scale r.F ((v+s)-v) A.M := hN.mono (by simp)
  rw [Test.wireK_eq _ g]
  change (r.canvas.jetScore p.P p.a _ i x).level t = _
  rw [Canvas.jetScore_level (valH _) hx]
  apply Canvas.JetTest.jetCut (valH _)
  apply Canvas.jetTest_kernel (valH _) (valH _) g.mb
  refine Eventually.of_forall fun n z ↦ ?_
  change _ ↔ ((d n : Qbar) • M n).mulVec z = 0
  rw [Matrix.smul_mulVec, smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr (hd n).ne')]
  exact Canvas.vanish_matrix ..

private lemma literal_pin {d : Pole} (hk : d.Valid r.F) (hd : 0 < d) (t v : ℝ) :
    ((r.literal v (.pin d)).level t).fmap r.world.inc =
      r.world.pin r.coords v (t⁺ • d) := by
  change ((pinScore _ _ _ _).level _).fmap _ = _
  rw [pinScore_level (valH _) hk hd]
  rfl

/-- Transporting both pin and anchor terms. -/
private lemma slide_pin_anchor {A d : Pole} (h : 0 ≤ A) (hl : A.AtLevel r.F)
    (hd : Pin r.F d) {u} (hu : 0 ≤ u) (e : p.W - u = A.pin.width) :
    (r.world.pin r.coords u d ⊓ r.world.anchor r.coords u A.anchor).push
        (r.world.slide r.coords u p.W A.pin) = r.cut (A+d) := by
  have hp := Pin.pin h hl
  have ha :
      (r.world.anchor r.coords p.W A.anchor).pull (r.world.slide r.coords u p.W A.pin) =
        r.world.anchor r.coords u A.anchor :=
    r.world.pull_anchor hu (sub_nonneg.mp (e.symm ▸ hp.width)) (hp.at_gap _ e) (scalar_inj ..) _
  rw [← ha, push_inf_pull, r.world.push_slide_pin _ hp hd e, cut, World.cut]
  simp [hd.val.1.pin_eq, hd.val.1.anchor_eq]

private theorem capacity_le
    [∀ i, (p.P i).IsArith] {A : Pole} (h : 0 ≤ A) (hl : A.AtLevel r.F)
    {e : Term (Marker p.P)} (he : ∀ m ∈ e.vars, m.AtLevel r.F)
    (u : ℝ) (hu : A.anchor.width ≤ u) (eq : p.W-u = A.pin.width) (t : ℝ) :
    let v := u-A.anchor.width
    let x := (e.eval (r.score A)).level t
    size x = size ((e.eval (r.literal v)).level t) ∧ IsComplemented x := by
  have hp := Pin.pin h hl
  have ha : Mark r.F A.anchor := ⟨Pole.anchor_nonneg h, by simp, hl.anchor⟩
  have hu0 := (Pole.width_nonneg ha.nn).trans hu
  intro v x
  have hv : 0 ≤ v := sub_nonneg.mpr hu
  let f := r.world.slide r.coords u p.W A.pin
  have : Mono f := r.world.mono_slide _ hp eq
  have top : (r.world.anchor r.coords u A.anchor).push f = r.cut A :=
    r.world.slide_anchor _ hu0 h hl eq
  have c := World.compares_pp ha hu top
  suffices rel : (x, (e.eval (r.literal v)).level t) ∈
      closure (r.world.pp A.anchor f (r.cut A)) by
    obtain ⟨z, _, zi, zs⟩ := World.complements_pp ha hu top rel
    exact ⟨c.extend.eq rel, z.1, disjoint_iff.mpr (congrArg Prod.fst zi),
      codisjoint_iff.mpr (congrArg Prod.fst zs)⟩
  refine term_rel _ c _ _ _ ?_ _
  intro m hm t
  have level := he m hm
  cases m with
  | pin d =>
    by_cases hd : d.IsPin ∧ 0 < d
    · have hk : d.Valid r.F := ⟨hd.1, level hd⟩
      have hpin : Pin r.F (t⁺ • d) :=
        ⟨smul_nonneg (posPart_nonneg _) hd.2.le, hk.smul _⟩
      obtain ⟨φ,hφ⟩ := Formula.exists_pin r.world r.coords hpin
      refine World.mem_pp φ ?_ ?_
      · dsimp only
        rw [score, _root_.ite_eq_left hd, r.slice_level h hl hd.2 hk.2, hφ _ hu0]
        exact (r.slide_pin_anchor h hl hpin hu0 eq).symm
      · dsimp only
        rw [hφ _ hv, World.anchor_zero, inf_top_eq]
        exact r.literal_pin hk hd.2 t v
    · rw [score, _root_.ite_eq_right hd, literal, Canvas.mark, pinScore, _root_.ite_eq_right hd,
          Score.zero_eq, Score.zero_eq, Score.level_const, Score.level_const]
      split
      · exact c.top
      · exact c.bot
  | jet i z =>
    obtain ⟨B,hB⟩ := r.jet_test (i := i) (x := z) level t
    refine World.mem_pp (Formula.kernel B) ?_ ?_
    · change (r.jet i z).level t ⊓ r.cut A = _
      have left : (r.jet i z).level t = B.ker r.world p.W := hB _
      rw [left, Formula.read_kernel, inf_comm (B.ker _ u), ← B.slide r.world hp eq,
        push_inf_pull, top, inf_comm]
    · rw [Formula.read_kernel, World.anchor_zero, inf_top_eq]
      exact hB _

variable [∀ i, (p.P i).IsArith] {A : Pole} (h : 0 ≤ A) (hl : A.AtLevel r.F)
  {e : Term (Marker p.P)} (he : ∀ m ∈ e.vars, m.AtLevel r.F)

include h hl he

private lemma formula (t) :
    size ((e.eval (r.score A)).level t) =
      size ((e.eval (r.literal (p.W-A.width))).level t) ∧
    IsComplemented ((e.eval (r.score A)).level t) := by
  obtain hw|hw := le_total A.width p.W
  · have eA : A.width = A.pin.width + A.anchor.width := by
      rw [← Pole.width_add, Pole.pin_add_anchor]
    rw [eA, ← sub_sub]
    exact r.capacity_le h hl he _ (by linarith) (by abel) t
  · have z (x : Set.Iic (r.cut A)) : x = ⊥ :=
      Subtype.ext (bot_unique (x.prop.trans (r.cut_bot h hl hw).le))
    have z' (y : Subobject (r.literalObj (p.W-A.width))) : size y = 0 := by
      refine le_antisymm ((size_le_len _).trans ?_) (size_nonneg _)
      rw [literalObj, len_wire, posPart_of_nonpos (sub_nonpos.mpr hw), mul_zero]
    rw [z ((e.eval (r.score A)).level t), size_bot, z']
    exact ⟨rfl,isComplemented_bot⟩

public theorem Proof.size_eval (t) :
    size ((e.eval (r.score A)).level t) = reference p.u p.P p.a (p.W - A.width) e t := by
  rw [(r.formula h hl he t).1, literal, Canvas.size_eval _ (valH _) he]
  rw [Pole.width_smul, Pole.width_H, mul_one]
  change Canvas.volume p.a / Canvas.volume p.a * _ = _
  rw [div_self p.vol_pos.ne', one_mul]

public theorem Proof.eval_split :
    (e.eval (r.score A)).Split :=
  fun t ↦ (r.formula h hl he t).2

end BSD.P2.Primary.Register

end OAI.NumberTheory.BirchSwinnertonDyer
