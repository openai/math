module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.PrintPlace
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G Sheet

variable {U : Studio} {P : Carpet U} {We : Type} {ν : We → ℝ}

namespace Print

variable {D : Drawing P ν} {W : Coh} (p : Print D W) {A B : U.Obj}

/-! ## Linearity -/

private lemma sca_zero (D : Drawing P ν) (A) : D.sca A 0 = 0 :=
  add_left_cancel (a := D.sca A 0) (by rw [← D.sca_add, add_zero, add_zero])

include p in
lemma hasLinear : Nonempty (W.Linear ℚ) := by
  let s : ℚ →+* (p.R.bun p.R.one).End :=
    { toFun := fun r => ⟨p.lift p.R.one p.R.one (D.sca 1 r), p.lift_on ..⟩
      map_zero' := Ob.Hom.ext (by dsimp only; rw [sca_zero, lift_zero]; rfl)
      map_one' := Ob.Hom.ext (by dsimp only; rw [D.sca_one, lift_id]; rfl)
      map_add' := fun a b => Ob.Hom.ext (by
        dsimp only
        rw [D.sca_add, p.lift_add _ _ D.input.one D.input.one]
        rfl)
      map_mul' := fun a b => Ob.Hom.ext (by
        dsimp only
        rw [D.sca_mul, p.lift_comp _ p.R.one _ D.input.one D.input.one D.input.one]
        rfl) }
  exact ⟨W.linearOfUnit (Eq.mp (congrArg (fun X : W.C.Ob => ℚ →+* X.End) p.R.bun_one) s)⟩

lemma arr_sca [W.G.Linear ℚ] (l : p.R.Link A) (r : ℚ) :
    p.R.arr l l (D.sca A r) = (p.R.ob l).sca r := by
  let s : ℚ →+* (p.R.ob l).End :=
    { toFun := fun a => ⟨_, p.R.arr_on l l (D.sca A a)⟩
      map_zero' := Ob.Hom.ext (by dsimp only; rw [sca_zero, p.R.arr_zero]; rfl)
      map_one' := Ob.Hom.ext (by dsimp only; rw [D.sca_one, p.R.arr_id]; rfl)
      map_add' := fun _ _ => Ob.Hom.ext (by dsimp only; rw [D.sca_add, p.R.arr_add]; rfl)
      map_mul' := fun _ _ => Ob.Hom.ext (by dsimp only; rw [D.sca_mul, p.R.arr_comp l]; rfl) }
  have e : s = (p.R.ob l).center.comp (W.G.scalar ℚ) := Subsingleton.elim _ _
  exact congrArg Ob.Hom.arr (DFunLike.congr_fun e r)

/-! ## Aligning columns -/

private lemma lift_sum (l : p.R.Link A) (m : p.R.Link B) (a : D.N A) (b : D.N B)
    {ι : Type*} (s : Finset ι) (f : ι → U.Hom A B) :
    p.lift l m (∑ i ∈ s, f i) =
      (p.R.bun l).sum (p.R.bun m) s (fun i => p.lift l m (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Ob.sum_empty, lift_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, p.lift_add l m a b, ih, Ob.sum_insert hi (p.lift_on ..)]

variable {I : Slots}

private def colStack (c : Column A I) (a : D.N A) (b : D.N c.C)
    (l : p.R.Link A) (m : p.R.Link c.C) : W.C.Stack I where
  part _ := p.R.bun l
  total := p.R.bun m
  inc i := p.lift l m (c.inc i)
  pr i := p.lift m l (c.pr i)
  inc_on _ := p.lift_on ..
  pr_on _ := p.lift_on ..
  pr_inc i := by rw [← p.lift_comp _ _ _ a b a, c.pr_inc, lift_id]
  pr_inc_ne h := by rw [← p.lift_comp _ _ _ a b a, c.pr_inc_ne _ _ h, lift_zero]
  sum_inc_pr := by
    simp only [Ob.sumAll_eq, ← p.lift_comp m l m b a b, ← p.lift_sum m m b b, c.sum, lift_id]

private lemma link_move [W.Strict] (a : D.N A) (l : p.R.Link A) {Y} {f}
    (h : f :ₒ p.R.bun l ⟶ Y) (hf : f.Iso) :
    ∃ m, p.R.bun m = Y ∧ p.lift l m (U.id A) = f := by
  obtain ⟨m, e⟩ := p.R.lift_iso l (W.η.arr f) (W.η.iso_arrT hf)
    (by rw [← p.R.eta, ← h.src]; wt)
  have g := p.integral_wire l m a a (U.id A)
  have y : p.R.bun m = Y := by
    apply Coh.Isom.tgt_unique _ (W.isom_eta (p.R.bundle l) h hf)
    rw [← e]
    exact ⟨g, p.iso_lift l m a a (U.id_iso A)⟩
  subst Y
  refine ⟨m, rfl, (p.R.bundle m).ext (p.lift_on l m _) h ?_⟩
  rw [p.eta_lift l m a a, e]

private lemma col_move [W.Strict] (c : Column A I) (a : D.N A) (b : D.N c.C)
    (l : p.R.Link A) (t : W.C.Stack I) (h : (fun _ => p.R.bun l) = t.part) :
    ∃ m, p.colStack c a b l m = t := by
  let m := p.R.pick c.C
  let s := p.colStack c a b l m
  obtain ⟨n, hn, mov⟩ := p.link_move b m (s.compare_on t) (s.iso_compare t h)
  refine ⟨n, Stack.ext_inc _ _ h hn (funext fun i => ?_)⟩
  change p.lift l n (c.inc i) = t.inc i
  rw [← U.id_comp (c.inc i), p.lift_comp l m n a b b, mov]
  exact s.compare_inc t h i

variable {S : Stage ν} {Z : S.F}

/-- Aligned links for a panel at a chosen base object. -/
structure Layout (s : Panel S D Z A) (X : W.C.Ob) where
  l : p.R.Link A
  m (I : Slots) : p.R.Link (s.col I).C
  bun : p.R.bun l = X
  bun_cols (I : Slots) : p.R.bun (m I) = X.cols I
  ob_cols (I : Slots) : p.R.ob (m I) = (W.η.ob X).cols I
  inc (I : Slots) (i) :
    p.R.arr l (m I) ((s.col I).inc i) = ((W.η.ob X).colsStack I).inc i
  pr (I : Slots) (i) :
    p.R.arr (m I) l ((s.col I).pr i) = ((W.η.ob X).colsStack I).pr i

lemma layout_exists [W.Strict] (s : Panel S D Z A)
    (l : p.R.Link A) {X} (e : p.R.bun l = X) : ∃ L : p.Layout s X, L.l = l := by
  have col (I : Slots) :=
    p.col_move (s.col I) s.raw.neutral (s.slots I).neutral l (X.colsStack I) (by rw [e]; rfl)
  choose m hm using col
  have send (I : Slots) :
      (p.colStack (s.col I) s.raw.neutral (s.slots I).neutral l (m I)).map W.η =
        (W.η.ob X).colsStack I := by
    rw [hm]
    exact W.η.map_stack (fun _ => X)
  refine ⟨⟨l, m, e, fun I => congrArg Stack.total (hm I), fun I => ?_, ?_, ?_⟩, rfl⟩
  · rw [← p.R.eta]
    exact congrArg Stack.total (send I)
  · intro I i
    rw [← p.eta_lift _ _ s.raw.neutral (s.slots I).neutral]
    exact congrFun (congrArg Stack.inc (send I)) i
  · intro I i
    rw [← p.eta_lift _ _ (s.slots I).neutral s.raw.neutral]
    exact congrFun (congrArg Stack.pr (send I)) i

/-! ## Transfer of panels -/

namespace Layout
variable {p} {s : Panel S D Z A} {X} (L : p.Layout s X)

lemma ob : p.R.ob L.l = W.η.ob X :=
  (p.R.eta _).symm.trans (congrArg W.η.ob L.bun)

def act (g : Z ⟶ᵍ Z) : W.C.Arr := p.lift L.l L.l (s.act g)

lemma eta_act (g) : W.η.arr (L.act g) = p.R.arr L.l L.l (s.act g) :=
  p.eta_lift _ _ s.raw.neutral s.raw.neutral _

private lemma typed (I J : Slots) (f) :
    p.R.arr (L.m I) (L.m J) f :ₒ (W.η.ob X).cols I ⟶ (W.η.ob X).cols J :=
  ⟨(p.R.src ..).trans (L.ob_cols I), (p.R.tgt ..).trans (L.ob_cols J)⟩

private lemma ctrl_arr (I : Slots) (g : I → (Z ⟶ᵍ Z)) (f)
    (h : ∀ i, U.comp f ((s.col I).inc i) = U.comp ((s.col I).inc i) (s.act (g i))) :
    let t := (W.η.ob X).colsStack I
    p.R.arr (L.m I) (L.m I) f = t.diag t (fun i => W.η.arr (L.act (g i))) := by
  dsimp only
  simp only [eta_act]
  apply ((W.η.ob X).colsStack I).inc_ext (L.typed I I f) (Stack.diag_on ..)
  intro i
  rw [Stack.diag_inc, ← L.inc, ← p.R.arr_comp, h, p.R.arr_comp L.l]
  intro j
  exact ⟨(p.R.src ..).trans L.ob, (p.R.tgt ..).trans L.ob⟩

private lemma mix_arr [W.G.Linear ℚ] (I : Slots) [DecidableEq I] (g : I.GLQ) (f)
    (h : ∀ i j, U.comp ((s.col I).pr i) (U.comp f ((s.col I).inc j)) =
      D.sca A (g (Pi.single j 1) i)) :
    p.R.arr (L.m I) (L.m I) f =
      (W.η.ob X).mtrx (LinearMap.toMatrix' g.toLinearMap) := by
  rw [Ob.mtrx, Stack.eq_mat_iff]
  · intro i j
    rw [← L.inc, ← L.pr, ← p.R.arr_comp, ← p.R.arr_comp, h, p.arr_sca, L.ob,
      LinearMap.toMatrix'_apply]
    rfl
  · exact fun _ _ => (W.η.ob X).sca_on _
  · exact L.typed I I f

private lemma perm_arr (I J : Slots) (e : I → J) (f)
    (h : ∀ i, U.comp f ((s.col I).inc i) = (s.col J).inc (e i)) (g)
    (t : g :ₒ (W.η.ob X).cols I ⟶ (W.η.ob X).cols J)
    (k : ∀ i, g ⊚ ((W.η.ob X).colsStack I).inc i =
              ((W.η.ob X).colsStack J).inc (e i)) : p.R.arr (L.m I) (L.m J) f = g := by
  apply ((W.η.ob X).colsStack I).inc_ext (L.typed I J f) t
  intro i
  rw [k, ← L.inc I, ← p.R.arr_comp, h, L.inc]

private lemma item_cut (t : Stamp S D Z A)
    (l : p.R.Link A) (e : p.R.bun l = X) (x) :
    (p.item t l e).cut x = p.showCut l (t.cut x) := rfl

/-- Realized panel. -/
def deck [W.G.Linear ℚ] : Deck S p.shift Z X where
  raw := p.item s.raw L.l L.bun
  slots I := p.item (s.slots I) (L.m I) (L.bun_cols I)
  act := L.act
  act_on _ := ⟨(p.lift_on ..).src.trans L.bun, (p.lift_on ..).tgt.trans L.bun⟩
  act_iso g := p.iso_lift _ _ s.raw.neutral s.raw.neutral
    ⟨s.act g⁻¹ᵍ, by simp [← s.act_seq, s.act_id], by simp [← s.act_seq, s.act_id]⟩
  act_id := by rw [act, s.act_id, p.lift_id, L.bun]
  act_seq g h := by
    rw [act, s.act_seq]
    exact p.lift_comp _ _ _ s.raw.neutral s.raw.neutral s.raw.neutral _ _
  raw_act g _ hx := by rw [item_cut, item_cut, s.raw_act g hx, p.showCut_map L.l, eta_act]
  cut_ctrl I g _ hx := by
    dsimp only
    obtain ⟨f, hf, k⟩ := s.cut_ctrl I g
    rw [item_cut, item_cut, k _ hx, p.showCut_map (L.m I), L.ctrl_arr I g f hf]
  cut_mix I _ g _ hx := by
    obtain ⟨f, hf, k⟩ := s.cut_mix I g
    rw [item_cut, item_cut, k _ hx, p.showCut_map (L.m I), L.mix_arr I g f hf]
  cut_perm I J e _ hx := by
    obtain ⟨f, hf, k⟩ := s.cut_perm I J e
    dsimp only
    intro g t hg
    rw [item_cut, item_cut, k _ hx, p.showCut_map (L.m I), L.perm_arr I J e f hf g t hg]
  raw_stack I _ hx := by
    simp only [item_cut, s.raw_stack I hx, p.showCut_finset_sup, p.showCut_map L.l,
      L.inc, Stack.box_eq]
  cut_stack K I _ hx := by
    obtain ⟨f, hf, cmp⟩ := s.cut_stack K I
    dsimp only
    intro g t hg
    simp only [item_cut, cmp _ hx, p.showCut_finset_sup, Stack.box_eq, Arr.map_finset_sup]
    refine Finset.sup_congr rfl fun k _ => ?_
    rw [p.showCut_map (L.m I), ← Arr.map_comp]
    congr 1
    apply L.perm_arr I (K.prod I) (fun i => (k, i)) (f k) (hf k)
    · exact ⟨by simp, t.tgt⟩
    · intro i
      rw [Arr.comp_assoc]
      exact hg k i

end Layout

lemma deck_exists [W.Strict] [W.G.Linear ℚ] (h : Pattern S D) (Z : S.F) :
    ∃ X, W.r X = 1 ∧ Nonempty (Deck S p.shift Z X) := by
  obtain ⟨A, r, s⟩ := h.panel Z
  obtain ⟨L, -⟩ := p.layout_exists s.some (p.R.pick A) rfl
  exact ⟨_, (p.r _).trans r, ⟨L.deck⟩⟩

end Print
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
