module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Taut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pane

/-!
# Taut actions on caps

It suffices that the target panes are guarded by pin cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {K L : Set D} {a b : ℝ}
  {S T : List (ℝ →+o D)}

/-- All panes guarded by (potentially varying) cuts of e. -/
def CapGuard (F : Fabric R D) (e : ℝ →+o D) (S : List (ℝ →+o D)) (K : Set D) : Prop :=
  ∀ t, 0 ≤ t → ∃ a, 0 ≤ a ∧ F.Covers {e a} (panes S K t)

omit [IsOrderedAddMonoid D] in
theorem capGuard_mem (F : Fabric R D) (he : e ∈ S) (K : Set D) : F.CapGuard e S K :=
  fun t ht ↦ ⟨t, ht, F.covers_subset <| Set.singleton_subset_iff.mpr <|
    mem_panes.mpr (.inr ⟨e, he, rfl⟩)⟩

omit [IsOrderedAddMonoid D] in
theorem capGuard_one (F : Fabric R D) (e : ℝ →+o D) (K : Set D) :
    F.CapGuard e [e] K := F.capGuard_mem (by simp) K

namespace Taut

variable (f : Taut F G e)

private abbrev strand (h : G.CapGuard e S K) (t : ℝ) (ht : 0 ≤ t) :
    Op F G (panes S K t) 0 :=
  (f.op _ (h t ht).choose_spec.1).restrict (h t ht).choose_spec.2

@[no_expose] def extend (h : G.CapGuard e S K) (d : D) : F.cap S K d ⟶d G.cap S K d :=
  G.capLift S K d (fun t ht ↦ ((f.strand h t ht).diag d).comp (F.capEval S K d t ht)) (by
    intro s t hs i x
    simp only [Hom.comp_f, LinearMap.comp_apply]
    rw [← F.capEval_short S K d hs i]
    exact f.naturality _ _ _ _ le_rfl _ _ _)

theorem eval_extend (h : G.CapGuard e S K) (d : D)
    {t} (ht : 0 ≤ t) (ha : 0 ≤ a) (g : G.Covers {e a} (panes S K t))
    (x : F.cap S K d) :
    (G.capEval S K d t ht).f ((f.extend h d).f x) =
      (((f.op a ha).restrict g).diag d).f ((F.capEval S K d t ht).f x) := by
  rw [extend, capEval_lift, Hom.comp_f, LinearMap.comp_apply]
  unfold strand
  rw [← f.short_restrict _ (le_max_right a _), ← f.short_restrict ha (le_max_left a (h t ht).choose)]

theorem extend_natural (h : G.CapGuard e S K) (h' : G.CapGuard e T L) {d d' : D}
    (u : F.CapTo S K d T L d') (v : G.CapTo S K d T L d') :
    v.map.comp (f.extend h d) = (f.extend h' d').comp u.map := by
  ext x t ht
  obtain ⟨s, hs, i⟩ := u.step t ht
  obtain ⟨s', hs', j⟩ := v.step t ht
  let hm := hs.trans (le_max_left _ s')
  let i' := (F.panesTo S K d hs (le_max_left _ s')).trans i
  let j' := (G.panesTo S K d hs' (le_max_right s _)).trans j
  obtain ⟨a, ha, ga⟩ := h _ hm
  obtain ⟨b, hb, gb⟩ := h' t ht
  simp only [Hom.comp_f, LinearMap.comp_apply]
  rw [v.eval_map hm ht j', f.eval_extend _ _ hm ha ga, f.eval_extend _ _ ht hb gb,
    u.eval_map hm ht i']
  exact f.naturality _ _ _ _ u.le _ _ _

theorem id_extend (h : F.CapGuard e S K) (d : D) :
    (id F e).extend h d = DC.id _ := by
  ext x t ht
  obtain ⟨a, ha, ga⟩ := h t ht
  rw [eval_extend _ _ _ ht ha ga]
  simp [id]

theorem comp_extend (g : Taut G H e) (h : G.CapGuard e S K)
    (h' : H.CapGuard e S K) (d : D) :
    (g.comp f).extend h' d = (g.extend h' d).comp (f.extend h d) := by
  ext x t ht
  obtain ⟨a, ha, ga⟩ := h t ht
  obtain ⟨b, hb, gb⟩ := h' t ht
  let hm := ha.trans (le_max_left _ b)
  let g₁ := (G.short_cover e ha (le_max_left _ b)).trans ga
  let g₂ := (H.short_cover e hb (le_max_right a _)).trans gb
  rw [eval_extend _ _ _ ht hm g₂, Hom.comp_f, LinearMap.comp_apply,
    eval_extend _ _ _ ht hm g₂, eval_extend _ _ _ ht hm g₁]
  simp only [comp, Op.restrict_pay]
  rw [Op.restrict_comp _ _ g₂ g₁, Op.diag, Op.pay_map, Op.comp_map _ _ (add_zero _).le (add_zero _).le]
  rfl

abbrev cap (K : Set D) (d : D) := f.extend (G.capGuard_one e K) d

theorem eval_cap (K : Set D) (d : D) (ha : 0 ≤ a) (x : F.cap [e] K d) :
    (G.capEval [e] K d a ha).f ((f.cap K d).f x) =
      ((f.cut K a ha).diag d).f ((F.capEval [e] K d a ha).f x) :=
  f.eval_extend _ _ ha ha _ _

theorem cap_up (K : Set D) {d t : D} (h : d ≤ t) (x : F.cap [e] K d) :
    (G.capUp [e] K h).f ((f.cap K d).f x) =
      (f.cap K t).f ((F.capUp [e] K h).f x) :=
  congrArg (fun i ↦ Hom.f i x)
    (f.extend_natural (G.capGuard_one e K) (G.capGuard_one e K)
      (F.capUpTo _ _ h) (G.capUpTo _ _ h))

theorem cap_res (h : K ⊆ L) (d : D) (x : F.cap [e] K d) :
    (G.capRes [e] h d).f ((f.cap K d).f x) =
      (f.cap L d).f ((F.capRes [e] h d).f x) :=
  congrArg (fun i ↦ Hom.f i x)
    (f.extend_natural (G.capGuard_one e K) (G.capGuard_one e L)
      (F.capResTo _ h d) (G.capResTo _ h d))

@[simp] theorem id_cap (F : Fabric R D) (e : ℝ →+o D) (K : Set D) (d : D) :
    (id F e).cap K d = DC.id _ := id_extend _ _

theorem comp_cap (g : Taut G H e) (K : Set D) (d : D) :
    (g.comp f).cap K d = (g.cap K d).comp (f.cap K d) :=
  comp_extend ..

end Taut

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
