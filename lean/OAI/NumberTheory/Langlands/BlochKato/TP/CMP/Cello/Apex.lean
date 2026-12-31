module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Brittle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Descending compact predicates and depth kernels
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {E : Point} {α β γ : Type} [AddCommGroup α] [Module E.R α]
  [AddCommGroup β] [Module E.R β] [AddCommGroup γ] [Module E.R γ]

/-- A predicate depending on depth: intersection at full depth. -/
structure ConeEnd (E : Point) {α : Type} [AddCommGroup α] [Module E.R α]
    (P : WithTop ℝ → α → Prop) : Prop where
  stone : E.Stone α
  compact (d) : E.Compact {x | P d x}
  weak {d e} (h : d ≤ e) {x} : P e x → P d x
  last {x} : (∀ d : ℝ, P d x) → P ⊤ x

namespace ConeEnd

variable {P Q : WithTop ℝ → α → Prop}

lemma const (s : E.Stone α) (p : α → Prop) (c : E.Compact {x | p x}) :
    ConeEnd E (fun _ => p) :=
  ⟨s, fun _ => c, fun _ => id, fun h => h 0⟩

lemma fix (h : ConeEnd E P) (d) : ConeEnd E (fun _ => P d) :=
  const h.stone _ (h.compact _)

lemma and (h : ConeEnd E P) (k : ConeEnd E Q) :
    ConeEnd E (fun d x => P d x ∧ Q d x) :=
  ⟨h.stone,fun d => h.stone.inter (h.compact d) (k.compact d),
    fun hp _ hx => ⟨h.weak hp hx.1,k.weak hp hx.2⟩,
    fun hx => ⟨h.last (fun d => (hx d).1),k.last (fun d => (hx d).2)⟩⟩

lemma pull (h : ConeEnd E P) (s : E.Stone β) (f : β →ₗ[E.R] α) :
    ConeEnd E (fun d x => P d (f x)) :=
  ⟨s,fun d => s.preimage h.stone (E.equivar_linearMap f) (h.compact d),
    fun hp => h.weak hp, fun hx => h.last hx⟩

lemma both (h : ConeEnd E P) {Q : WithTop ℝ → β → Prop} (k : ConeEnd E Q) :
    ConeEnd E (fun d (x : α × β) => P d x.1 ∧ Q d x.2) :=
  let s := h.stone.prod k.stone
  (h.pull s (LinearMap.fst ..)).and (k.pull s (LinearMap.snd ..))

lemma cofinal (h : ConeEnd E P) (a : ℝ) {x}
    (hx : ∀ d : ℝ, a ≤ d → P d x) : P ⊤ x :=
  h.last fun d => h.weak (WithTop.coe_le_coe.mpr (le_max_left d a))
    (hx _ (le_max_right ..))

lemma all {ι : Sort*} {P : ι → WithTop ℝ → α → Prop}
    (s : E.Stone α) (h : ∀ i, ConeEnd E (P i)) :
    ConeEnd E (fun d x => ∀ i, P i d x) where
  stone := s
  compact d := by
    rw [Set.ofPred_forall]
    exact s.iInter (fun i => (h i).compact d)
  weak hp _ hx i := (h i).weak hp (hx i)
  last hx i := (h i).last fun d => hx d i

lemma solve {Q : WithTop ℝ → β → Prop} (h : ConeEnd E P)
    (k : ConeEnd E Q) (f : α →ₗ[E.R] β) (y : β) (a : ℝ)
    (fin : ∀ d : ℝ, a ≤ d → ∃ x, P d x ∧ Q d (f x - y)) :
    ∃ x, P ⊤ x ∧ Q ⊤ (f x - y) := by
  let g := f.coprod (-LinearMap.id)
  have eg (x : α × β) : g x = f x.1 - x.2 := by simp [g, sub_eq_add_neg]
  let A (d : ℝ) := {x : α × β | P d x.1 ∧ Q d x.2}
  have anti : Antitone A := fun _ _ hd _ => (h.both k).weak (WithTop.coe_le_coe.mpr hd)
  have im : y ∈ g '' (⋂ d, A d) := by
    rw [(h.both k).stone.image_iInter k.stone (E.equivar_linearMap g)
      anti.directed_ge (fun d => (h.both k).compact _)]
    refine Set.mem_iInter.mpr fun d => ?_
    obtain ⟨x,hx⟩ := fin _ (le_max_right d a)
    exact ⟨(x,f x - y),anti (le_max_left d a) hx, (eg _).trans (sub_sub_cancel ..)⟩
  obtain ⟨x,hx,rfl⟩ := im
  refine ⟨x.1, ?_⟩
  rw [eg, sub_sub_cancel]
  exact (h.both k).last (Set.mem_iInter.mp hx)

end ConeEnd

variable {X : Sys E.R Area} {I J : Finset ℕ} {r i : ℕ} {w v u : Windows}

lemma rp_self (x : ambient X I) : rp X le_rfl x = x := X.res_self x

lemma rp_rp {K : Finset ℕ} (jk : J ⊆ K) (ij : I ⊆ J) (x : ambient X I) :
    rp X jk (rp X ij x) = rp X (ij.trans jk) x := X.res_res ..

variable {hr : r ∈ I}

lemma fan_next (ij : I ⊆ J) {hr' : r ∈ J}
    (h : Thinner I r v w) : fan hr' v ≤ fan hr w :=
  Fan.mk_le ij h

lemma Thinner.fan_le (h : Thinner I r v w) : fan hr v ≤ fan hr w :=
  fan_next le_rfl h

lemma Thinner.refl : Thinner I r v v := fun _ _ => le_rfl

lemma Thinner.trans (h : Thinner I r v w) (k : Thinner I r w u) :
    Thinner I r v u := fun i hi => (h i hi).trans (k i hi)

def Tight (h : ℝ) (I : Finset ℕ) (r : ℕ) (w : Windows) :=
  ∀ i ∈ I.erase r, (w i).Short h

variable {h : ℝ}

lemma Tight.of (hw : Tight h I r w) (le : Thinner I r v w) : Tight h I r v :=
  fun _ hi => (hw _ hi).of_le (le _ hi)

lemma Tight.sub (hw : Tight h I r w) (le : J ⊆ I) : Tight h J r w :=
  fun i hi => hw i (Finset.erase_subset_erase _ le hi)

@[simp] lemma taper_self : taper w v i i = v i := Function.update_self ..
@[simp] lemma taper_ne {j : ℕ} (hne : j ≠ i) : taper w v i j = w j :=
  Function.update_of_ne hne ..

lemma Thinner.taper_le (le : Thinner I r v w) : Thinner I r (taper w v i) w := by
  intro j hj
  by_cases e : j = i
  · subst j; rw [taper_self]; exact le _ hj
  · rw [taper_ne e]

namespace Scope

variable {S : Scope X} {d : WithTop ℝ} {x : ambient X I}

lemma mem_ky :
    x ∈ S.ky hr w d ↔ sample X (fan hr w) x ∈ S.tail (fan hr w) d := Iff.rfl

lemma mem_dark : x ∈ S.dark hr w v d ↔
    ∀ i ∈ I.erase r, x ∈ S.ky hr (taper w v i) d := by simp [dark]

lemma ky_top : S.ky hr w ⊤ = LinearMap.ker (sample X (fan hr w)) := rfl

lemma mem_ky_top : x ∈ S.ky hr w ⊤ ↔ sample X (fan hr w) x = 0 := Iff.rfl

lemma of_top : S.ky hr w ⊤ ≤ S.ky hr w d :=
  Submodule.comap_mono (show ⊥ ≤ _ from bot_le)

namespace Clear

variable (g : S.Clear h)
include g

lemma anti_tail {F : Fan} (hf : F.Short h) : Antitone (S.tail F) := by
  intro d e he
  cases d <;> cases e
  · exact le_rfl
  · simp at he
  · exact bot_le
  · exact g.anti F hf (WithTop.coe_le_coe.mp he)

lemma anti_ky (hw : Tight h I r w) : Antitone (S.ky hr w) :=
  fun _ _ hd => Submodule.comap_mono (g.anti_tail (F:=fan hr w) hw hd)

lemma end_tail {F : Fan} (hf : F.Short h) : ConeEnd E (fun d x => x ∈ S.tail F d) where
  stone := g.stone F hf
  compact := by
    intro d
    cases d
    · exact E.compact_zero
    · exact g.compact F hf _
  weak h _ hx := g.anti_tail hf h hx
  last hx := by
    change _ ∈ (⊥ : Submodule E.R (X.val F.area))
    rw [← g.separated F hf, Submodule.mem_iInf]
    exact hx

lemma end_ky (st : E.Stone (ambient X I)) (hw : Tight h I r w) :
    ConeEnd E (fun d x => x ∈ S.ky hr w d) :=
  (g.end_tail (F:=fan hr w) hw).pull st (sample X (fan hr w))

lemma end_dark (st : E.Stone (ambient X I)) (hw : Tight h I r w) (le : Thinner I r v w) :
    ConeEnd E (fun d x => x ∈ S.dark hr w v d) := by
  simp only [mem_dark]
  exact ConeEnd.all st fun _ => .all st fun _ => g.end_ky st (hw.of le.taper_le)

lemma ky_rp {hr' : r ∈ J} (ij : I ⊆ J)
    (hw : Tight h I r w) (hv : Tight h J r v)
    (le : Thinner I r v w) (hx : x ∈ S.ky hr w d) :
    rp X ij x ∈ S.ky hr' v d := by
  let fg : fan hr' v ≤ fan hr w := fan_next ij le
  rw [mem_ky]
  have e : sample X (fan hr' v) (rp X ij x) =
      X.res (Fan.area_mono fg) (sample X (fan hr w) x) :=
    (X.res_res ..).trans (X.res_res ..).symm
  rw [e]
  cases d with
  | top =>
    rw [mem_ky_top.mp hx,map_zero]; exact Submodule.zero_mem _
  | coe d =>
    exact g.fixed fg rfl hw hv d (mem_ky.mp hx)

lemma thin (hw : Tight h I r w) (le : Thinner I r v w) :
    S.ky hr w d ≤ S.ky hr v d := fun x hx => by
  simpa only [rp_self] using (g.ky_rp (hr':=hr) le_rfl hw (hw.of le) le hx)

lemma ky_dark (hw : Tight h I r w) (le : Thinner I r v w) :
    S.ky hr w d ≤ S.dark hr w v d :=
  fun _ hx => mem_dark.mpr (fun _ _ => g.thin hw le.taper_le hx)

lemma ky_vacant (hw : Tight h I r w) (he : (fan hr w).mask = ∅) :
    x ∈ S.ky hr w d :=
  of_top (mem_ky_top.mpr ((g.vacant (fan hr w) hw he).allEq ..))

lemma ky_zero (hw : Tight h I r w) (hi : i ∈ I.erase r) (he : w i = 0) :
    x ∈ S.ky hr w d := by
  refine g.ky_vacant hw (Set.eq_empty_of_forall_notMem (fun x hx => ?_))
  have : 0 < w i _ := Fan.pos hx hi
  simp [he] at this

end Clear
end Scope

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
