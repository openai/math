module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Prod

/-!
# Disjoint cuts acting in an arbitrary slot

If a pair satisfies CRT (the subobjects at lower twists have the expected
sum and intersection), the same sum formula holds for the denominator of
an arbitrary slot. We use this to split or cancel, without regularity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
open Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {K L : Set D} {a b c d : D}

namespace CRT

omit [IsOrderedAddMonoid D] in
theorem inf_sub_sub (h : F.CRT a b) (d) :
    F.w (d - a) ⊓ F.w (d - b) = F.w (d - a - b) := by
  rw [← h.symm.inf (d-a-b),sub_add_cancel,sub_right_comm d,sub_add_cancel]

theorem den_sup (h : F.CRT a b) (K d) :
    F.den K (d - a) ⊔ F.den K (d - b) = F.den K d := by
  refine le_antisymm (sup_le (F.den_mono K (sub_le_self d h.left))
    (F.den_mono K (sub_le_self d h.right))) (F.den_le ?_)
  intro c hc hn
  rw [← h.sup (d-c), sub_right_comm d c a,sub_right_comm d c b]
  exact sup_le_sup (F.le_den hc hn _) (F.le_den hc hn _)

/-- The denominator for cut b pulls back through a. -/
theorem den_pull (h : F.CRT a b) (K d) :
    F.w (d-a) ⊓ F.den (insert b K) d ≤ F.den (insert b K) (d-a) := by
  have le : F.den (insert b K) d ≤ F.den K (d-a) ⊔ F.w (d-b) := by
    rw [F.den_insert h.right, ← h.den_sup K d]
    exact sup_le le_sup_right (sup_le_sup le_rfl (F.den_le_w _ _))
  rintro x ⟨hx,hx'⟩
  rcases Submodule.mem_sup.mp (le hx') with ⟨y,hy,z,hz,rfl⟩
  have hw := (F.w (d-a)).space.sub_mem hx (F.den_le_w _ _ hy)
  rw [add_sub_cancel_left] at hw
  rw [F.den_insert h.right, ← h.inf_sub_sub,sup_comm]
  exact Submodule.mem_sup.mpr ⟨y,hy,z,⟨hw,hz⟩,rfl⟩

theorem monic_on_cut (h : F.CRT a b) (K) : F.Monic (insert b K) a :=
  (F.monic_iff h.left _).mpr (h.den_pull K)

theorem bij_guard_sub (h : F.CRT a b) (g : F.Guard K b) (d) :
    Bijective (F.up K (sub_le_self d h.left)).f := by
  have le (c) : F.w (c - b) ≤ F.den K c := by simpa using g.le (c - b)
  have eq (c) : F.den (insert b K) c = F.den K c := by
    rw [F.den_insert h.right,sup_eq_right.mpr (le c)]
  have m : F.Monic K a :=
    (F.monic_iff h.left _).mpr fun c => by simpa only [eq] using h.den_pull K c
  refine ⟨m.inj d, fun x => (F.exact_cut K h.left d x).mp ?_⟩
  obtain ⟨x,rfl⟩ := F.rf_surj K d x
  rw [cut_rf,rf_zero,F.den_insert h.left]
  have : F.w d ≤ F.w (d-a) ⊔ F.den K d :=
    (h.sup d).symm.le.trans (sup_le_sup le_rfl (le d))
  exact this x.2

theorem bij_guard (h : F.CRT a b) (g : F.Guard K b) (d) :
    Bijective (F.up K (show d ≤ d+a from le_add_of_nonneg_right h.left)).f := by
  suffices ∀ c (i : c ≤ d+a), c = d+a-a → Bijective (F.up K i).f from
    this d _ (by simp)
  rintro _ _ rfl
  exact h.bij_guard_sub g (d+a)

theorem pair_bij (h : F.CRT a b)
    (short : F.w (d - (a+b)) ≤ F.den K d) :
    Bijective ((F.cut K a d).prod (F.cut K b d)).f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Hom.prod_f] at hx
    have ha : (F.cut K a d).f x = 0 := congrArg Prod.fst hx
    have hb : (F.cut K b d).f x = 0 := congrArg Prod.snd hx
    obtain ⟨y,rfl⟩ := (F.exact_cut K h.left d x).mp ha
    obtain ⟨y,rfl⟩ := F.rf_surj K _ y
    rw [up_rf,cut_rf,rf_zero] at hb
    have hy := h.den_pull K d ⟨y.2,hb⟩
    have le : F.den (insert b K) (d-a) ≤ F.den K d := by
      rw [F.den_insert h.right,sub_sub]
      exact sup_le short (F.den_mono _ (sub_le_self d h.left))
    rw [up_rf,rf_zero]
    exact le hy
  · rintro ⟨x,y⟩
    obtain ⟨w,rfl⟩ := F.cut_surj K b d y
    obtain ⟨z,hz⟩ := (h.symm.bij_guard_sub
      (F.guard_mem (K:=insert a K) (Set.mem_insert ..) h.left) d).2
      (x - (F.cut K a d).f w)
    obtain ⟨z,rfl⟩ := F.cut_surj K a _ z
    have hz' : (F.cut K a d).f ((F.up K (sub_le_self d h.right)).f z) =
        x - (F.cut K a d).f w :=
      (F.res_up (Set.subset_insert ..) _ z).trans hz
    refine ⟨(F.up K (sub_le_self d h.right)).f z + w, ?_⟩
    have hz0 := (F.exact_cut K h.right d _).mpr ⟨z,rfl⟩
    rw [Hom.prod_f,map_add,map_add,hz',hz0,sub_add_cancel,zero_add]

theorem pair_ext (h : F.CRT a b) (short : F.w (d - (a+b)) ≤ F.den K d)
    {x y : F.slot K d} (ha : (F.cut K a d).f x = (F.cut K a d).f y)
    (hb : (F.cut K b d).f x = (F.cut K b d).f y) : x = y := by
  apply (h.pair_bij short).1
  rw [Hom.prod_f,Hom.prod_f,ha,hb]

/-- Projection to the a sector. -/
def project (h : F.CRT a b) (short : F.w (d - (a+b)) ≤ F.den K d) :
    F.slot K d ⟶d F.slot K d :=
  (((F.cut K a d).prod (F.cut K b d)).inv (h.pair_bij short)).comp
    ((F.cut K a d).prod 0)

theorem project_cut (h : F.CRT a b) (short : F.w (d - (a+b)) ≤ F.den K d)
    (x : F.slot K d) :
    (F.cut K a d).f ((h.project short).f x) = (F.cut K a d).f x ∧
      (F.cut K b d).f ((h.project short).f x) = 0 := by
  have : ((F.cut K a d).prod (F.cut K b d)).f ((h.project short).f x) =
      ((F.cut K a d).f x,0) := by
    rw [project,Hom.comp_f,LinearMap.comp_apply,Hom.f_inv_f,Hom.prod_f,Hom.zero_f,
      LinearMap.zero_apply]
  rwa [Hom.prod_f,Prod.mk.injEq] at this
