module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Induction

/-!
# Label-stable cuts and intertwining arrows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical


namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

variable (L : Label X.End α)

lemma stable_bot : L.Stable ⊥ := ⟨bot_le, fun _ ↦ (Arr.map_bot _).le⟩

lemma stable_full : L.Stable X.full := ⟨le_rfl, fun s ↦ by
  simpa only [tgt_proj] using (L.proj s).map_le_full X.full⟩

lemma stable_cut (s) : L.Stable (L.cut s) :=
  ⟨L.cut_le_full _, fun _ ↦ L.proj_map_cut_le ..⟩

lemma intertwines_id : L.Intertwines L X.id := by
  refine ⟨by wt, fun s ↦ ?_⟩
  simp

lemma intertwines_proj (s) : L.Intertwines L (L.proj s) :=
  ⟨L.on_proj _, L.proj_comm s⟩

variable {L} {M : Label Y.End α} {N : Label Z.End α}
  {f g : C.Arr} {U V : C.Cut}

lemma Stable.inf (h : L.Stable U) (h' : L.Stable V) : L.Stable (U ⊓ V) :=
  ⟨inf_le_left.trans h.le_full, fun s ↦ le_inf
    ((Arr.map_mono _ inf_le_left).trans (h.map_le s))
    ((Arr.map_mono _ inf_le_right).trans (h'.map_le s))⟩

lemma Stable.sup (h : L.Stable U) (h' : L.Stable V) : L.Stable (U ⊔ V) :=
  ⟨sup_le h.le_full h'.le_full,
   fun s ↦ by rw [Arr.map_sup]; exact sup_le_sup (h.map_le s) (h'.map_le s)⟩

lemma Stable.map_proj (h : L.Stable U) (s) : (L.proj s).map U = U ⊓ L.cut s :=
  (L.isProj s).map_eq_inf (h.map_le s)

lemma Stable.apply_mem (h : L.Stable U) (s) {x} (hx : x ∈ U) : L.proj s x ∈ U :=
  h.map_le s ((L.proj s).mem_map_of_mem hx)

lemma Stable.split (h : L.Stable U) {s} (hs : MeasurableSet s) :
    U ⊓ L.cut s ⊔ U ⊓ L.cut sᶜ = U := by
  rw [← L.ker_proj hs]
  exact ((L.isProj s).stable_iff h.le_full).mp (h.map_le s)

lemma sup_inf_cut (h : L.Stable U) (k : L.Stable V) (s) :
    (U ⊔ V) ⊓ L.cut s = U ⊓ L.cut s ⊔ V ⊓ L.cut s := by
  rw [← h.map_proj, ← k.map_proj, ← (h.sup k).map_proj, Arr.map_sup]

lemma mkStable (hle : U ≤ X.full)
    (h : ∀ s, MeasurableSet s → (L.proj s).map U ≤ U) : L.Stable U :=
  ⟨hle, fun s ↦ by
    by_cases hs : MeasurableSet s
    · exact h s hs
    rw [L.proj_nonmeas hs]; simp⟩

lemma stable_iff_split (hle : U ≤ X.full) :
    L.Stable U ↔ ∀ s, MeasurableSet s → U ⊓ L.cut s ⊔ U ⊓ L.cut sᶜ = U :=
  ⟨fun h _ hs ↦ h.split hs,
   fun h ↦ mkStable hle fun s hs ↦ ((L.isProj s).stable_iff hle).mpr
    (by rw [L.ker_proj hs]; exact h s hs)⟩

lemma mkIntertwines (hf : f :ₒ X ⟶ Y)
    (h : ∀ s, MeasurableSet s → f ⊚ L.proj s = M.proj s ⊚ f) : L.Intertwines M f :=
  ⟨hf, fun s ↦ by
    by_cases hs : MeasurableSet s
    · exact h s hs
    rw [L.proj_nonmeas hs, M.proj_nonmeas hs]; simp [hf.src,hf.tgt]⟩

namespace Intertwines

variable (h : L.Intertwines M f)
include h

lemma comm_apply (s) (x) : f (L.proj s x) = M.proj s (f x) :=
  Arr.congr_apply (h.comm s) x

lemma map_stable (hU : L.Stable U) : M.Stable (f.map U) := by
  refine ⟨(f.map_le_full _).trans (by rw [h.on.tgt]), fun s ↦ ?_⟩
  rw [← Arr.map_comp, ← h.comm s, Arr.map_comp]
  exact f.map_mono (hU.map_le s)

lemma comap_stable (hU : M.Stable U) : L.Stable (f.comap U) := by
  refine ⟨(f.comap_le_full _).trans (by rw [h.on.src]), fun s ↦ ?_⟩
  refine Arr.map_le_iff.mpr fun x hx ↦ Arr.mem_comap.mpr ⟨?_, ?_⟩
  · rw [h.on.src]
    exact (L.on_proj s).apply_mem _
  rw [h.comm_apply]
  exact hU.apply_mem s (Arr.mem_comap.mp hx).2

lemma stable_ker : L.Stable f.ker := h.comap_stable M.stable_bot
lemma stable_im : M.Stable f.im := by
  simpa [← h.on.src] using h.map_stable L.stable_full

lemma map_inf_cut (hU : L.Stable U) (s) :
    f.map (U ⊓ L.cut s) = f.map U ⊓ M.cut s := by
  rw [← hU.map_proj, ← (h.map_stable hU).map_proj, ← Arr.map_comp, ← Arr.map_comp, h.comm]

lemma map_cut (s) : f.map (L.cut s) = f.im ⊓ M.cut s := by
  rw [Arr.im, h.on.src]
  rw [← h.map_inf_cut L.stable_full]
  rw [inf_of_le_right (L.cut_le_full s)]

lemma map_cut_le (s) : f.map (L.cut s) ≤ M.cut s :=
  (h.map_cut s).le.trans inf_le_right

lemma andThen (k : M.Intertwines N g) : L.Intertwines N (g ⊚ f) :=
  ⟨k.on.comp h.on, fun s ↦ by
    rw [Arr.comp_assoc, h.comm, ← Arr.comp_assoc, k.comm, Arr.comp_assoc]⟩

omit h in
lemma comp (k : M.Intertwines N g) (h : L.Intertwines M f) :
    L.Intertwines N (g ⊚ f) := h.andThen k

end Intertwines

lemma of_map_cut_le (hf : f :ₒ X ⟶ Y)
    (h : ∀ s, MeasurableSet s → f.map (L.cut s) ≤ M.cut s) :
    L.Intertwines M f := by
  refine mkIntertwines hf fun s hs ↦ ((L.isProj s).intertwine_iff (M.isProj s) hf).mpr
    ⟨h s hs, ?_⟩
  rw [L.ker_proj hs, M.ker_proj hs]
  exact h _ hs.compl

section Commutes
variable {K : Label X.End β}

lemma commutes_iff_stable :
    L.Commutes K ↔ ∀ t, L.Stable (K.cut t) := by
  constructor
  · intro h t
    refine ⟨K.cut_le_full _, fun s ↦ ?_⟩
    have h' : K.Intertwines K (L.proj s) :=
      ⟨L.on_proj _, h.proj_comm s⟩
    exact h'.map_cut_le t
  · intro h
    refine (commutes_iff _ _).mpr fun s t ↦ ?_
    have h' : K.Intertwines K (L.proj s) :=
      of_map_cut_le (L.on_proj _) fun t _ ↦ (h t).map_le s
    exact h'.comm t

lemma Commutes.stable_cut (h : L.Commutes K) (t) : L.Stable (K.cut t) :=
  commutes_iff_stable.mp h t

lemma Commutes.intertwines_proj (h : L.Commutes K) (t) : L.Intertwines L (K.proj t) :=
  ⟨K.on_proj _, h.symm.proj_comm t⟩

end Commutes

lemma Stable.map (h : L.Stable U) (k : α → β) : (L.map k).Stable U :=
  ⟨h.le_full, fun s ↦ by
    obtain ⟨t,e⟩ := L.event_map_mem k s
    rw [proj, ← e]
    exact h.map_le t⟩

lemma Intertwines.map (h : L.Intertwines M f) {k : α → β} (hk : Measurable k) :
    (L.map k).Intertwines (M.map k) f :=
  mkIntertwines h.on fun s hs ↦ by rw [proj_map _ hk hs, proj_map _ hk hs, h.comm]

section
omit [C.Length] [C.Ranked]
lemma comm_arr_sub {a a' : X.End} {b b' : Y.End}
    (h : f ⊚ a.arr = b.arr ⊚ f) (h' : f ⊚ a'.arr = b'.arr ⊚ f) :
    f ⊚ (a - a').arr = (b - b').arr ⊚ f := by
  change f ⊚ (a.arr + (-a').arr) = (b.arr + (-b').arr) ⊚ f
  rw [Arr.comp_add _ (a.par (-a')), Arr.add_comp (b.par (-b')), h,
    Ob.Hom.arr_neg, Ob.Hom.arr_neg, Arr.comp_neg, h', Arr.neg_comp]

lemma comm_arr_mul {a a' : X.End} {b b' : Y.End}
    (h : f ⊚ a.arr = b.arr ⊚ f) (h' : f ⊚ a'.arr = b'.arr ⊚ f) :
    f ⊚ (a * a').arr = (b * b').arr ⊚ f := by
  rw [Ob.Hom.arr_mul, Ob.Hom.arr_mul, ← Arr.comp_assoc, h, Arr.comp_assoc, h', Arr.comp_assoc]

lemma comm_arr_one (hf : f :ₒ X ⟶ Y) :
    f ⊚ (1 : X.End).arr = (1 : Y.End).arr ⊚ f := by
  simp [← hf.src, ← hf.tgt]

end
open MeasurableSpace

lemma stable_of_generateFrom {G : Set (Set α)} (hG : generateFrom G = ‹_›)
    (hle : U ≤ X.full) (h : ∀ s ∈ G, (L.proj s).map U ≤ U) : L.Stable U := by
  refine ⟨hle, L.event_induction hG (fun a ↦ a.arr.map U ≤ U)
    (isClosed_le (by fun_prop) continuous_const) (by simp) ?_ ?_ h⟩
  · intro a ha
    apply Arr.map_le_iff.mpr
    intro x hx
    change (X.id - a.arr) x ∈ U
    rw [Arr.sub_apply (by simp), Ob.id_apply (hle hx)]
    exact U.sub_mem hx (ha (a.arr.mem_map_of_mem hx))
  · intro a b ha hb
    rw [Ob.Hom.arr_mul, Arr.map_comp]
    exact (a.arr.map_mono hb).trans ha

lemma intertwines_of_generateFrom {G : Set (Set α)} (hG : generateFrom G = ‹_›)
    (hf : f :ₒ X ⟶ Y) (h : ∀ s ∈ G, f ⊚ L.proj s = M.proj s ⊚ f) : L.Intertwines M f :=
  ⟨hf, L.event_induction₂ M hG (fun a b ↦ f ⊚ a.arr = b.arr ⊚ f)
    (isClosed_eq (by fun_prop) (by fun_prop))
    (by simp [hf.src,hf.tgt]) (fun _ _ ↦ comm_arr_sub (comm_arr_one hf))
    (fun _ _ _ _ ↦ comm_arr_mul) h⟩

section Prod
variable {J : Label X.End (α × β)} {K : Label Y.End (α × β)}

lemma Stable.fst (h : J.Stable U) : J.fst.Stable U := h.map _
lemma Intertwines.fst (h : J.Intertwines K f) : J.fst.Intertwines K.fst f :=
  h.map measurable_fst

lemma Stable.snd (h : J.Stable U) : J.snd.Stable U := h.map _
lemma Intertwines.snd (h : J.Intertwines K f) : J.snd.Intertwines K.snd f :=
  h.map measurable_snd


lemma stable_prod (h : J.fst.Stable U) (k : J.snd.Stable U) : J.Stable U := by
  apply stable_of_generateFrom gen_prod h.le_full
  rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · rw [← J.proj_fst hs]; exact h.map_le s
  · rw [← J.proj_snd hs]; exact k.map_le s

lemma intertwines_prod (h : J.fst.Intertwines K.fst f)
    (k : J.snd.Intertwines K.snd f) : J.Intertwines K f := by
  apply intertwines_of_generateFrom gen_prod h.on
  rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · rw [← J.proj_fst hs, ← K.proj_fst hs]; exact h.comm s
  · rw [← J.proj_snd hs, ← K.proj_snd hs]; exact k.comm s

end Prod

section Pi
variable {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
  {J : Label X.End (∀ i, A i)} {K : Label Y.End (∀ i, A i)}

lemma Stable.coord (h : J.Stable U) (i) : (J.coord i).Stable U := h.map _
lemma Intertwines.coord (h : J.Intertwines K f) (i) :
    (J.coord i).Intertwines (K.coord i) f := h.map (measurable_pi_apply i)

lemma proj_coord (J : Label X.End (∀ i, A i)) {i} {s : Set (A i)} (hs : MeasurableSet s) :
    (J.coord i).proj s = J.proj ((fun x ↦ x i) ⁻¹' s) :=
  J.proj_map (measurable_pi_apply _) hs

lemma stable_pi (hle : U ≤ X.full) (h : ∀ i, (J.coord i).Stable U) : J.Stable U := by
  apply stable_of_generateFrom gen_pi hle
  intro t ht
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp ht
  rw [← J.proj_coord hs]
  exact (h i).map_le _

lemma intertwines_pi (hf : f :ₒ X ⟶ Y)
    (h : ∀ i, (J.coord i).Intertwines (K.coord i) f) : J.Intertwines K f := by
  apply intertwines_of_generateFrom gen_pi hf
  intro t ht
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp ht
  rw [← J.proj_coord hs, ← K.proj_coord hs]
  exact (h i).comm _

end Pi

namespace Intertwines

lemma cancel_mono (k : M.Intertwines N g) (m : g.Mono) (hf : f :ₒ X ⟶ Y)
    (h : L.Intertwines N (g ⊚ f)) : L.Intertwines M f := by
  have hg := k.on
  refine ⟨hf, fun s ↦ m.cancel (by wt) (by wt) ?_⟩
  rw [← Arr.comp_assoc, h.comm, ← Arr.comp_assoc g, k.comm, Arr.comp_assoc]

lemma cancel_epi (h : L.Intertwines M f) (e : f.Epi) (hg : g :ₒ Y ⟶ Z)
    (k : L.Intertwines N (g ⊚ f)) : M.Intertwines N g := by
  have hf := h.on
  refine ⟨hg, fun s ↦ e.cancel (by wt) (by wt) ?_⟩
  rw [Arr.comp_assoc, ← h.comm, ← Arr.comp_assoc, k.comm, Arr.comp_assoc]

lemma inv (h : L.Intertwines M f) (hf : f.Iso) : M.Intertwines L f.inv := by
  have hon := h.on
  apply h.cancel_mono hf.mono (by wt)
  rw [hf.comp_inv, hon.tgt]
  exact M.intertwines_id

lemma eq {M : Label X.End α} (h : L.Intertwines M X.id) : L = M :=
  ext_proj' fun s ↦ by simpa using h.comm s

lemma eq_src {L' : Label X.End α} (h : L.Intertwines M f) (m : f.Mono)
    (k : L'.Intertwines M f) : L = L' := by
  apply eq
  apply k.cancel_mono m (by wt)
  have hf := h.on
  simpa [← hf.src] using h

lemma eq_tgt {M' : Label Y.End α} (h : L.Intertwines M f) (e : f.Epi)
    (k : L.Intertwines M' f) : M = M' := by
  apply eq
  apply h.cancel_epi e (by wt)
  have hf := k.on
  simpa [← hf.tgt] using k

lemma comap_cut (h : L.Intertwines M f) (s) :
    f.comap (M.cut s) = L.cut s ⊔ f.ker := by
  have e : f.map (L.cut s) = f.map (f.comap (M.cut s)) := by rw [h.map_cut, Arr.map_comap]
  apply le_antisymm
  · intro x hx
    have : x ∈ f.comap (f.map (L.cut s)) := by
      rw [e]
      exact ⟨hx.1, _, hx, rfl⟩
    rw [Arr.comap_map, sup_comm, h.on.src, inf_of_le_left (L.cut_le_full _)] at this
    exact this
  refine sup_le ((Arr.map_le_iff_le_comap ?_).mp (h.map_cut_le s)) (f.comap_mono bot_le)
  rw [h.on.src]; exact L.cut_le_full _

lemma comap_cut_mono (h : L.Intertwines M f) (m : f.Mono) (s) :
    f.comap (M.cut s) = L.cut s := by
  rw [h.comap_cut, m, sup_bot_eq]

lemma map_cut_epi (h : L.Intertwines M f) (e : f.Epi) (s) :
    f.map (L.cut s) = M.cut s := by
  rw [h.map_cut, e, h.on.tgt, inf_of_le_right (M.cut_le_full _)]

lemma len_inf_cut (h : L.Intertwines M f) (m : f.Mono) (s) :
    len (f.im ⊓ M.cut s) = len (L.cut s) := by
  rw [← h.map_cut]
  apply m.len_map
  rw [h.on.src]
  exact L.cut_le_full _

lemma law_le (h : L.Intertwines M f) (m : f.Mono) : L.law ≤ M.law := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [L.law_apply hs, M.law_apply hs, L.rr_event, M.rr_event,
    ← L.len_cut, ← M.len_cut, ← h.len_inf_cut m]
  exact ENNReal.ofReal_le_ofReal (len_mono inf_le_right)

lemma law_ge (h : L.Intertwines M f) (e : f.Epi) : M.law ≤ L.law := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [L.law_apply hs, M.law_apply hs, L.rr_event, M.rr_event,
    ← L.len_cut, ← M.len_cut, ← h.map_cut_epi e]
  exact ENNReal.ofReal_le_ofReal (f.len_map_le _)

lemma law_eq (h : L.Intertwines M f) (hi : f.Iso) : L.law = M.law :=
  le_antisymm (h.law_le hi.mono) (h.law_ge hi.epi)

lemma law_add (h : L.Intertwines M f) (k : M.Intertwines N g)
    (mf : f.Mono) (eg : g.Epi) (ex : f.im = g.ker) :
    M.law = L.law + N.law := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.add_apply, M.law_apply hs, L.law_apply hs, N.law_apply hs,
    L.rr_event, M.rr_event, N.rr_event, ← L.len_cut, ← M.len_cut, ← N.len_cut,
    ← ENNReal.ofReal_add (Cut.len_nonneg _) (Cut.len_nonneg _), add_comm,
    ← h.len_inf_cut mf, ex, inf_comm, ← k.map_cut_epi eg, g.len_map_add]
  rw [k.on.src]
  exact M.cut_le_full _

end Intertwines

lemma isClosed_stable (L : Label X.End α) : IsClosed {U | L.Stable U} := by
  have h := (isClosed_le continuous_id (continuous_const (y := X.full))).inter
    (isClosed_iInter (fun s ↦ isClosed_le (L.proj s).continuous_map continuous_id))
  convert h using 1
  ext U
  rw [mem_inter_iff, mem_iInter]
  exact ⟨fun h ↦ ⟨h.le_full,h.map_le⟩, fun h ↦ ⟨h.1,h.2⟩⟩

end Label
end OAI.NumberTheory.BSD.RADCOM
