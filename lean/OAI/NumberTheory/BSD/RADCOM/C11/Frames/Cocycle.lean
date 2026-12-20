module
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Stage
import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UnivLaws
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle

/-!
# Exact triple cocycle from Gram labels
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {C : Sheet} [C.Tensor]
variable {a : ℕ} {W : C.Ob} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

namespace StageE

open C12

variable [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]

/-- Triple criterion. On the ambient triple tensor, suppose
everything is read as the maps of a single label M. -/
private theorem criterion (e : StageE W a I)
    (hc : e.R.Commutes (e.U.tensor e.U))
    {α : Type} [MeasurableSpace α]
    {M : Label (W.word I * W.word I * W.word I).End α}
    {frames : α → ((Bool × e.S.Val) × (Bool × e.S.Val)) × (Bool × e.S.Val)}
    (mf : Measurable frames)
    (hf : M.map frames = (e.U.tensor e.U).tensor e.U)
    {p q r : α → Rot a} (mp : Measurable p) (mq : Measurable q) (mr : Measurable r)
    (hp : M.map p = e.R.tensorRight _)
    (hq : (M.map q).Same (e.R.tensorLeft (W.word I)))
    (hr : M.map r = e.R.insertFactor _)
    (he : ∀ᵐ x ∂M.law, frames x ∈ ((e.good ×ˢ e.good) ×ˢ e.good) → p x * q x = r x) :
    e.rel.Intertwines e.R (e.incl * e.incl) ∧ e.rel.IsCocycle := by
  have hon : e.incl :ₒ e.carrier ⟶ W.word I := Ob.incl_on ..
  have hm : e.incl.Mono := Ob.mono_incl ..
  have him : e.incl.im = e.U.cut e.good := Ob.im_incl (e.U.cut_le_full _)
  have mg := e.measurableSet_good
  have him₂ : (e.incl * e.incl).im = (e.U.tensor e.U).cut (e.good ×ˢ e.good) := by
    rw [Arr.im_mul, him, Label.cut_tensor _ _ mg mg]
  have ih : e.rel.Intertwines e.R (e.incl * e.incl) :=
    Label.Stable.pull (by rw [him₂]; exact hc.stable_cut _) (hon.mul hon) (hm.mul hm)
  refine ⟨ih,?_⟩
  let s := frames ⁻¹' ((e.good ×ˢ e.good) ×ˢ e.good)
  have ms : MeasurableSet s := ((mg.prod mg).prod mg).preimage mf
  have him₃ : (e.incl * e.incl * e.incl).im = M.cut s := by
    rw [Arr.im_mul, him₂, him, ← Label.cut_tensor _ _ (mg.prod mg) mg, ← hf,
      Label.cut_map _ mf ((mg.prod mg).prod mg)]
  have hm₃ := (hm.mul hm).mul hm
  obtain ⟨N,hN⟩ := M.exists_pull ((hon.mul hon).mul hon) hm₃
    (by rw [him₃]; exact M.stable_cut _)
  have np : e.rel.tensorRight e.carrier = N.map p := (ih.tensorRight hon).eq_src hm₃ (hp ▸ hN.map mp)
  have nq : ((e.rel.tensorLeft e.carrier).rehost _) = N.map q := by
    apply Label.Intertwines.eq_src _ hm₃ (hN.map mq)
    rw [mul_assoc e.incl]
    exact (ih.tensorLeft hon).of_same (Label.rehost_same _ (mul_assoc ..).symm) hq
  have nr : e.rel.insertFactor e.carrier = N.map r := (ih.insertFactor hon hon hon).eq_src hm₃ (hr ▸ hN.map mr)
  have eq : N.map (fun x => p x * q x) = N.map r :=
    N.map_congr (mp.mul mq) mr (by
      rw [hN.law_restrict hm₃ ms him₃]; exact (ae_restrict_iff' ms).mpr he)
  unfold Label.IsCocycle Label.Triangle
  rw [np,nq,nr,← eq]
  exact N.isProd_map mp mq (fun _ => rfl)

end StageE

namespace Album

open Frames

private abbrev Tri (I : Type) := (I ⊕ I) ⊕ I

local notation "e12" => Equiv.refl (Tri I)
local notation "e2" => Equiv.refl (I ⊕ I)
local notation "e23" => Equiv.symm (Equiv.sumAssoc I I I)

private def outer (I : Type) : Tri I ≃ Tri I :=
  (Equiv.sumAssoc I I I).trans
    ((Equiv.sumCongr (.refl _) (.sumComm _ _)).trans (Equiv.sumAssoc I I I).symm)

section

variable (W I)

omit [DecidableEq I] [Nonempty I]

private def triple :=
  W.wordSplit e2 * (W.word I).id ⊚ W.wordSplit e12

private theorem triple_on :
    triple W I :ₒ W.word (Tri I) ⟶ W.word I * W.word I * W.word I :=
  ((W.wordSplit_on _).mul (by wt)).comp (W.wordSplit_on _)

private theorem triple_iso : (triple W I).Iso :=
  ((W.wordSplit_iso _).mul (by wt)).comp (W.wordSplit_iso _) (by wt)

private theorem triple_right :
    triple W I = (W.word I).id * W.wordSplit e2 ⊚ W.wordSplit e23 :=
  Ob.splitTen_assoc (fun _ => W) e12 e2 e23 e2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private theorem triple_outer :
    triple W I =
      (W.word I).id * (W.word I).swap (W.word I) ⊚
        (W.wordSplit e2 * (W.word I).id ⊚ W.wordSplit (outer I)) := by
  let e := Equiv.sumComm I I
  have h : W.wordSplit e2 * (W.word I).id ⊚ W.wordSplit (outer I) =
      (W.word I).id * W.wordSplit e ⊚ W.wordSplit e23 :=
    Ob.splitTen_assoc (fun _ => W) (outer I) e2 e23 e
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hs : (W.word I).swap (W.word I) ⊚ W.wordSplit e = W.wordSplit e2 := calc
    _ = W.wordSplit (e.trans e) := Ob.swap_splitTen (fun _ => W) e
    _ = _ := congrArg _ (Equiv.ext fun i => by cases i <;> rfl)
  rwₒ [triple_right, h, ← Arr.comp_assoc, ← Arr.id_mul_comp, hs]

end


section

variable (s : Selector a I)

private def edge (f : I ⊕ I → Tri I) (H : HMat (Tri I)) :=
  s.rel (H.select f)

private def frames (H : HMat (Tri I)) :=
  (two s (H.select Sum.inl), s.unary (H.select Sum.inr))

set_option linter.unusedSectionVars false in
private theorem measurable_edge (f : I ⊕ I → Tri I) :
    Measurable (edge s f) := s.measurable_rel.comp (HMat.continuous_select _).measurable

set_option linter.unusedSectionVars false in
private theorem measurable_frames : Measurable (frames s) := by
  unfold frames
  fun_prop

end

variable [C.Length] [C.Complete] [C.Rectangle] [C.ProductLength]
variable {j : Album W} (s : Selector a I)

private theorem frames_intertwines (h : j.Coherent) :
    ((j.gram _).map (frames s)).Intertwines
      (((j.stage s).U.tensor (j.stage s).U).tensor (j.stage s).U) (triple W I) := by
  refine Label.Intertwines.andThen ?_
    ((h.intertwines_two s).tensor (j.stage s).U.intertwines_id)
  have m := (measurable_two s).prodMap s.measurable_unary
  have k := (h e12).map m
  rw [Label.map_map _ m _, Label.map_tensor _ _ (measurable_two s) s.measurable_unary] at k
  · exact k
  · fun_prop

private theorem first_intertwines (h : j.Coherent) (e : Tri I ≃ Tri I) :
    ((j.gram _).map (edge s (e ∘ Sum.inl))).Intertwines
      ((j.stage s).R.tensorRight (W.word I))
      (W.wordSplit e2 * (W.word I).id ⊚ W.wordSplit e) := by
  refine Label.Intertwines.andThen ?_ ((j.intertwines_R s).tensorRight (show
    (W.word I).id :ₒ W.word I ⟶ _ by wt))
  have u := (h e).fst
  rw [Label.fst_tensor] at u
  have k := u.map s.measurable_rel
  rw [Label.map_tensorRight _ _ s.measurable_rel, Label.fst,
    Label.map_map _ measurable_fst _, Label.map_map _ s.measurable_rel _] at k
  · exact k
  all_goals fun_prop

private theorem last_intertwines (h : j.Coherent) :
    ((j.gram _).map (edge s (e23 ∘ Sum.inr))).Intertwines
      ((j.stage s).R.tensorLeft (W.word I)) (triple W I) := by
  rw [triple_right]
  refine Label.Intertwines.andThen ?_ ((j.intertwines_R s).tensorLeft (show
    (W.word I).id :ₒ W.word I ⟶ _ by wt))
  have u := (h e23).snd
  rw [Label.snd_tensor] at u
  have k := u.map s.measurable_rel
  rw [Label.map_tensorLeft _ _ s.measurable_rel, Label.snd,
    Label.map_map _ measurable_snd _, Label.map_map _ s.measurable_rel _] at k
  · exact k
  all_goals fun_prop

private theorem across_intertwines (h : j.Coherent) :
    ((j.gram _).map (edge s (outer I ∘ Sum.inl))).Intertwines
      ((j.stage s).R.insertFactor (W.word I)) (triple W I) := by
  rw [triple_outer]
  exact (first_intertwines s h _).andThen (Label.into_insert_right ..)


variable [C.Ab] [C.Biexact]

/-- Exact cocycle on successful event. -/
public theorem Coherent.cocycle (h : j.Coherent) (ht : j.Thin a)
    (hc : Nat.card I = 4*a) :
    let e := j.stage s
    e.rel.Intertwines e.R (e.incl * e.incl) ∧ e.rel.IsCocycle := by
  intro e
  have k := (j.gram (Tri I)).push_iso (triple_on W I) (triple_iso W I)
  have he := (triple_iso W I).epi
  have mf := measurable_frames s
  have mp := measurable_edge s (e12 ∘ Sum.inl)
  have mq := measurable_edge s (e23 ∘ Sum.inr)
  have mr := measurable_edge s (outer I ∘ Sum.inl)
  apply StageE.criterion e (h.comm s) mf
    ((k.map mf).eq_tgt he (frames_intertwines s h)) mp mq mr
    ((k.map mp).eq_tgt he (first_intertwines s h e12))
    ((k.map mq).same_tgt he (last_intertwines s h))
    ((k.map mr).eq_tgt he (across_intertwines s h))
  rw [← k.law_eq (triple_iso W I)]
  have mg := e.measurableSet_good
  apply ht.ae ((((mg.prod mg).prod mg).preimage mf).imp (measurableSet_eq_fun (mp.mul mq) mr))
  rintro H hh ⟨⟨hp,hq⟩,hr⟩
  let f : I → Tri I := Sum.inl ∘ Sum.inl
  let g : I → Tri I := Sum.inl ∘ Sum.inr
  have e₁ : (H.select Sum.inl).select Sum.inl = H.select f :=
    HMat.ext_apply (by simp [f])
  have e₂ : (H.select Sum.inl).select Sum.inr = H.select g :=
    HMat.ext_apply (by simp [g])
  rw [show e12 ∘ Sum.inl = Sum.elim f g by ext i; cases i <;> rfl,
    show e23 ∘ Sum.inr = Sum.elim g Sum.inr by ext i; cases i <;> rfl,
    show outer I ∘ Sum.inl = Sum.elim f Sum.inr by ext i; cases i <;> rfl]
  exact s.triangle hc hh (by simp [f,g]) (by rw [← e₁]; exact hp) (by rw [← e₂]; exact hq) hr

end Album
end OAI.NumberTheory.BSD.RADCOM.C11
