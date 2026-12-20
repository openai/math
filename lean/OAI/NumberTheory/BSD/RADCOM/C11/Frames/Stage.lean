module
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Album
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Select
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Stage E from coherent Gram labels

Construction, commutation, degree and score properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Album

open C12 Frames StageE CategoryTheory Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open scoped Quaternion

variable {I : Type} [Fintype I] {a : ℕ}

set_option synthInstance.maxSize 1024

section

variable (s : Selector a I)

def two (H : HMat (I ⊕ I)) :=
  (s.unary (H.select Sum.inl), s.unary (H.select Sum.inr))

def both (H : HMat (I ⊕ I)) :=
  (two s H, s.rel H)

@[fun_prop] theorem measurable_two : Measurable (two s) :=
  (s.measurable_unary.comp (HMat.continuous_select _).measurable).prodMk
    (s.measurable_unary.comp (HMat.continuous_select _).measurable)

@[fun_prop] theorem measurable_both : Measurable (both s) :=
  (measurable_two s).prodMk s.measurable_rel

end

variable [DecidableEq I] [Nonempty I]
variable {C : Sheet} [C.Tensor] [C.Length] [C.Complete] {W : C.Ob}

section

variable (j : Album W) (s : Selector a I)

abbrev stage : StageE W a I where
  S := s.S
  U := (j.gram I).map s.unary
  R := ((j.gram (I ⊕ I)).map s.rel).push _ (W.wordSplit (.refl (I ⊕ I)))

def Positive : Prop :=
  0 < (j.gram I).law {H | (s.unary H).1 = true}

theorem intertwines_R :
    ((j.gram (I ⊕ I)).map s.rel).Intertwines (j.stage s).R (W.wordSplit (.refl (I ⊕ I))) :=
  Label.push_iso _ (W.wordSplit_on _) (W.wordSplit_iso _)

end

variable {j : Album W}

theorem Thin.ae (h : j.Thin a) {p : HMat I → Prop}
    (mp : MeasurableSet {H | p H}) (hp : ∀ H, Frames.Thin a H → p H) :
    ∀ᵐ H ∂(j.gram I).law, p H :=
  (Label.ae_map_iff _ SVal.continuous_gram.measurable mp).mpr <|
    (h I).mono fun _ hv => hp _ hv

theorem Positive.pos {s : Selector a I} (h : j.Positive s) :
    0 < len (j.stage s).success := by
  have mg := (j.stage s).measurableSet_good
  change 0 < len (((j.gram I).map s.unary).cut _)
  rw [Label.cut_map _ s.measurable_unary mg, Label.len_cut,
    Label.len_proj _ (mg.preimage s.measurable_unary), measureReal_def]
  exact ENNReal.toReal_pos (ne_of_gt h) (measure_ne_top _ _)

section Pair

variable [C.Rectangle] [C.ProductLength] (s : Selector a I)

theorem Coherent.intertwines_two (h : j.Coherent) :
    ((j.gram (I ⊕ I)).map (two s)).Intertwines ((j.stage s).U.tensor (j.stage s).U)
      (W.wordSplit (.refl (I ⊕ I))) := by
  have m := s.measurable_unary
  have he := (h (.refl (I ⊕ I))).map (m.prodMap m)
  rw [Label.map_tensor _ _ m m, Label.map_map _ (m.prodMap m) _] at he
  · exact he
  · fun_prop

theorem Coherent.comm (h : j.Coherent) :
    (j.stage s).R.Commutes ((j.stage s).U.tensor (j.stage s).U) :=
  Label.commutes_of_epi (j.intertwines_R s) (h.intertwines_two s)
    (W.wordSplit_iso _).epi (Label.commutes_map _ _ _)

theorem Coherent.pair_eq (h : j.Coherent) :
    (j.stage s).pair = (j.gram (I ⊕ I)).map (both s) := by
  have he : ((j.gram (I ⊕ I)).map (both s)).Intertwines (j.stage s).joint
      (W.wordSplit (.refl (I ⊕ I))) := by
    apply Label.intertwines_prod
    · rw [joint, Label.fst_pair (h.comm s).symm, Label.fst,
        Label.map_map _ measurable_fst (measurable_both s)]
      exact h.intertwines_two s
    · rw [joint, Label.snd_pair (h.comm s).symm, Label.snd,
        Label.map_map _ measurable_snd (measurable_both s)]
      exact j.intertwines_R s
  exact (he.inv (W.wordSplit_iso _)).push_eq (W.wordSplit_iso _).inv.epi

end Pair


section Bound

variable {X : C.Ob} {D : Deg C.Cut ℝ}
variable {α : Type} [MeasurableSpace α] {L : Label X.End α} {f : α → ℝ} {E : Set α}
omit [C.Tensor]

private theorem deg_le (h : L.Scored D f) (m : MeasurableSet E) {b : ℝ}
    (hb : ∀ᵐ x ∂L.law, x ∈ E → f x ≤ b) :
    D.deg (L.cut E) ≤ len (L.cut E) * b := by
  rw [h.eq m, Label.len_cut, Label.len_proj _ m, ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_ae h.integrable.integrableOn (integrable_const _) ((ae_restrict_iff' m).mpr hb)

variable [C.Ab] [Nonempty α] [Label.Scored.API]

private theorem high_opt_aux (h : L.Scored D f) (hd : D.Law) (m : MeasurableSet E)
    {V} (hv : V ≤ L.cut E) (hr : D.Reg V) (t : ℝ) :
    D.score t V ≤ D.score t (L.cut (E ∩ {x | t < f x})) := by
  have n : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const h.measurable
  have eq : (fun x => (f x - t)⁺) = {x | t < f x}.indicator (fun x => f x - t) := by
    funext x
    by_cases hx : x ∈ {x | t < f x}
    · rw [Set.indicator_of_mem hx]
      exact posPart_eq_self.mpr (sub_nonneg.mpr (show t < f x from hx).le)
    · rw [Set.indicator_of_notMem hx]
      exact posPart_eq_zero.mpr (sub_nonpos.mpr (not_lt.mp hx))
  apply (h.event_bound hd m hr hv t).trans_eq
  rw [eq, setIntegral_indicator n, integral_sub h.integrable.integrableOn (integrable_const t),
    setIntegral_const, smul_eq_mul, Deg.score, h.eq (m.inter n),
    Label.len_cut, Label.len_proj _ (m.inter n), mul_comm]

end Bound

omit [DecidableEq I] [Nonempty I] in
open AG AG.Space C11EC in
private theorem pairLine_eq (x y : I → ℤ) :
    pairLine x y = unaryLine (Sum.elim x y) := by
  suffices e : (left ≫ mark x) + (right ≫ mark y) = mark (Sum.elim x y) by
    rw [pairLine, unaryLine, e]
  simp [left, right, mark, Fintype.sum_sum_type, marks, Word.splitCoord]
  rfl

@[local simp] private theorem real_int (n : ℤ) : ((n : ℝ) : ℍ) = n :=
  map_intCast (algebraMap ℝ ℍ) n

private theorem high_event (j : Album W) (s : Selector a I) (x : I → ℤ) (t : ℝ) :
    let e := j.stage s
    e.U.cut (e.liftEvent (e.high x t)) = (j.gram I).cut
      (s.unary ⁻¹' e.good ∩ {H | t < H.quad (castTimes x (fun _ => 1))}) := by
  intro e
  change ((j.gram I).map s.unary).cut _ = _
  rw [Label.cut_map _ s.measurable_unary (e.measurableSet_liftEvent (e.measurableSet_high x t))]
  congr 1
  ext H
  apply and_congr_right
  intro h
  have hs : castTimes x (fun _ => 1) = QMat.realCol (fun i => x i) := by
    ext i ⟨⟩ : 1
    simp [castTimes_apply]
  have eq : H.quad (castTimes x (fun _ => 1)) =
      ‖(s.unary H).2.val.vec (fun i => x i)‖^2 := by
    rw [hs, QMat.vec_def, ← QMat.sq_quad, s.factor h]
  change t < _ ↔ t < H.quad (castTimes x (fun _ => 1))
  rw [eq]

variable [C.Ab] [C.Rectangle] [C.ProductLength] [C.Linear KB]
variable [Chart.FreeTheory] [Label.Scored.API]

theorem stage_valid
    {β : Beta} {w : Plane β W} {P : WordOps W} {s : Selector a I}
    (hw : w.Valid) (hP : P.Rich w.words)
    (hc : Nat.card I = 4*a)
    (hj : j.Correct w P) (hk : j.Coherent) (ht : j.Thin a)
    (hs : j.Positive s)
    (hR : let e := j.stage s
          e.rel.Intertwines e.R (e.incl * e.incl) ∧ e.rel.IsCocycle) :
    (j.stage s).Valid w.words P where
  unary_adm := ((hj I).adm.map SVal.gram).map _
  pos := hs.pos
  comm := hk.comm s
  pair_adm := by
    rw [hk.pair_eq s]
    exact ((hj _).adm.map SVal.gram).map _
  intertwines := hR.1
  cocycle := hR.2
  high_opt x t := by
    dsimp only
    rw [high_event]
    have h := hj.scored x (fun _ => 1)
    refine ⟨h.reg _,fun V hv hr =>
      high_opt_aux h (eval_law hw hP _ _)
        ((j.stage s).measurableSet_good.preimage s.measurable_unary) ?_ hr t⟩
    rwa [← Label.cut_map _ s.measurable_unary (j.stage s).measurableSet_good]
  pair_bound x y z z' H m b hb := by
    let g := Sum.elim (fun _ : I => z) (fun _ : I => z')
    have hg : pairProbe z z' = probe ∘ g := by funext i; cases i <;> rfl
    have mt := (j.stage s).measurableSet_liftPair m
    dsimp only
    rw [pairLine_eq, hg, hk.pair_eq, Label.cut_map _ (measurable_both s) mt]
    have mb := mt.preimage (measurable_both s)
    let p := castTimes (Sum.elim x y) g
    refine deg_le (hj.scored _ _) mb (ht.ae ?_ ?_)
    · exact mb.imp (measurableSet_le (measurable_quad p) measurable_const)
    · rintro G hG ⟨⟨hl,hr⟩,hp⟩
      refine (s.read hc hG hl hr (x := fun i => x i) (y := fun i => y i)
        (z := z) (w := z') ?_ ?_).le.trans (hb _ hp)
      all_goals intro i; simp [castTimes_apply, g]

end OAI.NumberTheory.BSD.RADCOM.C11.Album
