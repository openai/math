module
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Pretopology
import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel
import OAI.NumberTheory.BSD.RADCOM.Cat.Graph
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Display
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Simulation

namespace OAI.NumberTheory.BSD.RADCOM.Builder.Preadd.Pretopology

open Sheet

variable {O : Type 1} {Hom : O → O → Type 1}
  [∀ A B, AddCommGroup (Hom A B)] {P : Preadd O Hom}
  (T : P.Pretopology)

section
variable {S : Sheet} (F : T.seed.Display S) (hF : F.Simulation) {A B : O}

theorem cut_image (f : Hom A B) : F.cut (T.image f) = (F.arr f).im := by
  rw [← T.map_top, F.cut_map, F.cut_top, Arr.map_full (F.arr_on f).src]

theorem send_cover (e : Hom A B) (he : T.Cover e) : (F.arr e).Epi := by
  unfold Arr.Epi
  rw [← cut_image, T.image_top he, F.cut_top, (F.arr_on e).tgt]

include hF

theorem realized {U : S.Cut} (hu : U ≤ (F.obj A).full) :
    ∃ (B : O) (f : Hom B A), (F.arr f).im = U := by
  obtain ⟨V, rfl⟩ := hF.cut_surj hu
  obtain ⟨B, f, rfl⟩ := T.represent V
  exact ⟨_, f, (cut_image T F f).symm⟩

theorem im_bot_iff (f : Hom A B) : (F.arr f).im = ⊥ ↔ f = 0 := by
  rw [← cut_image]
  constructor
  · intro h
    apply T.image_bot
    exact le_bot_iff.mp ((hF.cut_le _ _).mp (by rw [h]; exact bot_le))
  · rintro rfl
    rw [T.image_zero, F.cut_bot]

theorem zero_iff (f : Hom A B) :
    F.arr f = (F.obj A).zero (F.obj B) ↔ f = 0 :=
  (Arr.eq_zero_iff_im (F.arr_on f)).trans (im_bot_iff T F hF f)

theorem faithful : Function.Injective (@F.arr A B) := by
  intro f g h
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, ← zero_iff T F hF, F.arr_add, h, ← F.arr_add]
  exact (zero_iff T F hF _).mpr (add_neg_cancel _)

theorem send_mono {f : Hom A B} (hf : P.LeftCancel f) : (F.arr f).Mono := by
  have k := (F.arr f).ker_le_full
  rw [(F.arr_on f).src] at k
  obtain ⟨_, g, hg⟩ := realized T F hF k
  rw [Arr.Mono, ← hg, im_bot_iff T F hF]
  apply hf
  rw [← im_bot_iff T F hF, F.arr_comp, Arr.im_comp, hg, Arr.map_ker]

theorem span_cover (f : S.Arr) (hf : f :ₒ F.obj A ⟶ F.obj B) :
    ∃ (D : O) (e : Hom D A) (g : Hom D B), T.Cover e ∧ f ⊚ F.arr e = F.arr g := by
  have hk := hf.graph_le_full
  rw [← hF.obj_plus] at hk
  obtain ⟨C, r, hr⟩ := realized T F hF hk
  let a := P.comp (P.fst A B) r
  let b := P.comp (P.snd A B) r
  have comm : f ⊚ F.arr a = F.arr b := by
    refine Arr.ext
      ((F.arr_on a).src.trans (F.arr_on b).src.symm)
      (hf.tgt.trans (F.arr_on b).tgt.symm) ?_
    intro x
    have h := (F.arr r).apply_mem_im x
    rw [hr, hf.mem_graph] at h
    simp only [a, b, F.arr_comp, hF.arr_fst, hF.arr_snd, Arr.comp_apply]
    exact h.2
  have lea : T.image (P.id A) ≤ T.image a := by
    apply (hF.cut_le _ _).mp
    rw [T.image_id, F.cut_top, cut_image, F.arr_comp, hF.arr_fst,
      Arr.im_comp, hr]
    intro x hx
    rw [Arr.mem_map]
    exact ⟨_, hf.mem_graph_apply x, by rw [Ob.fst_zip, Ob.id_apply hx]⟩
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp lea
  rw [P.id_comp] at eq
  exact ⟨_, e, P.comp b h, he, by
    rw [eq, F.arr_comp, ← Arr.comp_assoc, comm, F.arr_comp b]⟩

theorem full (f : S.Arr) (hf : f :ₒ F.obj A ⟶ F.obj B) :
    ∃ k : Hom A B, F.arr k = f := by
  obtain ⟨D, e, g, he, fe⟩ := span_cover T F hF f hf
  have kills : ∀ ⦃C⦄ (w : Hom C D), P.comp e w = 0 → P.comp g w = 0 := by
    intro C w ew
    rw [← zero_iff T F hF] at ew ⊢
    rw [F.arr_comp, ← fe, Arr.comp_assoc, ← F.arr_comp, ew, Arr.comp_zero, hf.tgt]
  obtain ⟨k, ke⟩ := T.descend e g he kills
  refine ⟨k, (send_cover T F e he).cancel
      ((F.arr_on e).tgt.trans (F.arr_on k).src.symm)
      ((F.arr_on e).tgt.trans hf.src.symm) ?_⟩
  rw [← F.arr_comp, ke, fe]

theorem of_simulation : Nonempty S.Reg ∧ Nonempty (T.Rep S) := by
  constructor
  · have H (X : S.Ob) (U : S.Cut) (hu : U ≤ X.full) :
        ∃ i : S.Arr, i.tgt = X ∧ i.Mono ∧ i.im = U := by
      obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
      obtain ⟨_, f, eq⟩ := realized T F hF hu
      obtain ⟨_, e, m, he, hm, rfl⟩ := T.factor f
      refine ⟨F.arr m, (F.arr_on m).tgt, send_mono T F hF hm, ?_⟩
      rw [← eq, ← cut_image, ← cut_image, T.image_comp_cover m e he]
    exact ⟨{
      incl X U h := (H X U h).choose
      incl_tgt X U h := (H X U h).choose_spec.1
      incl_mono X U h := (H X U h).choose_spec.2.1
      incl_im X U h := (H X U h).choose_spec.2.2
    }⟩
  · exact ⟨{
      obj := F.obj
      arr := F.arr
      obj_bij := hF.obj_bij
      arr_on := F.arr_on
      faithful := fun h => faithful T F hF h
      full := full T F hF
      arr_id := F.arr_id
      arr_comp := F.arr_comp
      arr_add := F.arr_add
      obj_plus := hF.obj_plus
      arr_inl := hF.arr_inl
      arr_inr := hF.arr_inr
      arr_fst := hF.arr_fst
      arr_snd := hF.arr_snd
      epi := send_cover T F
    }⟩

end

public theorem exists_rep : ∃ S : Sheet, Nonempty S.Reg ∧ Nonempty (T.Rep S) := by
  obtain ⟨Z,e⟩ := T.has_zero
  obtain ⟨S,F,h,_,_⟩ := T.seed_weakPB.exists_simulation Z
    (by rw [← T.image_id, e, T.image_zero])
  exact ⟨_, of_simulation T F h⟩

end OAI.NumberTheory.BSD.RADCOM.Builder.Preadd.Pretopology
