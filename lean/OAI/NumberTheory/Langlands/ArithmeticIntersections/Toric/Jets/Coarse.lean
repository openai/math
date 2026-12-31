module

import OAI.NumberTheory.Langlands.BiproConcrete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Persistence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo

/-!
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
noncomputable section
open Arith

public lemma pool {R : Arith} [R.Grouping] {ι : Type} {u : R.Place} {v : ι → R.Place}
    (h : u.Groups v) {l t} {X : R.C}
    {x y : Sb (u.reduce l t X)}
    (le : ∀ i, (u.partOut (v i) l t X).push x ≤ (u.partOut (v i) l t X).push y) :
    x ≤ y := by
  have : Finite ι := h.finite
  let := Fintype.ofFinite ι
  intro z hz
  rw [← Mor.aid_apply z, ← h.api.sum_proj (u.isLocal_reduce ..), Mor.sum_apply]
  apply y.sum_mem
  intro i _
  rw [← (h.sector i).out_in_apply]
  specialize le i
  rw [(h.sector i).partOut_push y] at le
  exact le (Mor.mem_push.mpr ⟨z,hz,rfl⟩)


private lemma sites {α : Type} (s : Finset α) (P : α → Site) (F : LField) :
    ∃ K ≥ F, ∀ i ∈ s, (P i).Over K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F,le_rfl,by simp⟩
  | insert i s _ ih =>
    obtain ⟨K,e,g⟩ := ih
    obtain ⟨n,h⟩ := DyadRoot.site_cyclo (P i)
    refine ⟨K ⊔ (DyadRoot.cyclo n).toLField,e.trans le_sup_left,?_⟩
    intro j m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact h.mono le_sup_right
    · exact (g j m).mono le_sup_left

variable {B : Base} [B.Valid] [B.R.GroupingKit] [HaveCanSpec]
  {L : ℝ} (J : Jets B L)
  {F K : LField} (v : FinPlace F) {x y : ℝ} (a : Shape) (I : Box L) (w : ℝ)
  (hp : 5 ≤ v.p.val)
include hp

private abbrev Local (v : FinPlace F) (x y : ℝ) :=
  Sb ((B.place F (.finite v)).reduce x y (J.S a I w).obj)


private def Fiber (e : F ≤ K) (P : (u : FinPlace K) →
    CompleteLatticeHom (J.Local a I w v x y) (J.Local a I w u x y) → Prop) :=
  ∀ u r, u.restrict (LField.incl e) = v → u.p = v.p → 5 ≤ u.p.val →
    (∀ z, r (J.sp v x y z) = J.sp u x y z) → P u r

private lemma pull_le (e : F ≤ K) {s t : J.Local a I w v x y}
    (h : J.Fiber v a I w e fun _ r => r s ≤ r t) : s ≤ t := by
  apply pool (B.groups_fin e v)
  intro i
  let f := (B.place F (.finite v)).partOut (B.place K (.finite i)) x y (J.S a I w).obj
  let r : CompleteLatticeHom (J.Local a I w v x y) (J.Local a I w i.val x y) :=
    { toFun := f.push
      map_sSup' := fun _ => by rw [sSup_image, f.gc.l_sSup]
      map_sInf' := fun _ => by
        rw [sInf_image]
        simp_rw [f, ((B.groups_fin e v).sector i).partOut_push]
        exact (Mor.gc _).u_sInf }
  have eq : i.val.p = v.p := by rw [← i.val.p_restrict (LField.incl e), i.property]
  exact h _ r i.property eq (eq.symm ▸ hp) ((B.groups_fin e v).canSpec.2 i x y (J.S a I w))

private lemma pull_eq (e : F ≤ K) {s t : J.Local a I w v x y}
    (h : J.Fiber v a I w e fun _ r => r s = r t) : s = t :=
  le_antisymm
    (pull_le J v a I w hp e fun u r i p g f => (h u r i p g f).le)
    (pull_le J v a I w hp e fun u r i p g f => (h u r i p g f).ge)

private lemma persistent (xy : x ≤ y) (h : J.Laws) (g : J.Extra) (z : J.Exactness) :
    J.Persistent v x y a I w := by
  have pos : 0 < logPrime v.p := Real.log_pos (by exact_mod_cast v.p.property.one_lt)
  constructor
  · rintro i s d A ok ⟨K,e,H,m⟩ le
    apply pull_eq J v a I w hp e
    intro u r n _ p f
    rw [map_sup, map_finset_sup]
    simp_rw [Function.comp_def,f]
    exact (z.sp_joint u A p xy ok).interpolation i s d H (m u n) le
  · intro s P d A ok
    obtain ⟨K,e,m⟩ := sites s P F
    apply pull_eq J v a I w hp e
    intro u r _ _ p f
    simp_rw [map_finset_inf, Function.comp_def, map_sup, f]
    exact (z.sp_joint u A p xy ok).intersections s P d m
  · intro s P d A ok
    obtain ⟨K,e,m⟩ := sites s P F
    apply pull_eq J v a I w hp e
    intro u r _ _ p f
    rw [map_inf,f,f,f]
    exact (z.sp_joint u A p xy ok).restrict s P d m
  · intro s P d A ok
    obtain ⟨K,e,m⟩ := sites s P F
    apply pull_eq J v a I w hp e
    intro u r _ _ p f
    rw [map_sup,f,f,f]
    exact (z.sp_joint u A p xy ok).quotient s P d m
  · intro i P t k kpos
    obtain ⟨K,e,m⟩ := sites {P} id F
    apply pull_eq J v a I w hp e
    intro u r _ _ p f
    simp_rw [map_iSup,map_inf,f]
    exact z.sp_triangle u a I w i P t p xy (m P (by simp)) kpos
  · rintro i t δ P Q l ⟨b,K,e,m,n,k⟩ le
    apply pull_le J v a I w hp e
    intro u r c eq p f
    rw [f,f]
    have lpos := zero_lt_one.trans_le b
    apply g.triangle_change u a I w i p xy m n lpos
    · rw [k u c,eq]
    · rw [k u c,add_sub_cancel_left]
      exact (mul_le_mul_of_nonneg_left le lpos.le).trans_eq (by ring)
  · rintro i t δ P Q l ⟨b,K,e,m,n,k⟩ le
    apply pull_le J v a I w hp e
    intro u r c eq p f
    rw [f,f]
    apply g.triangle_change u a I w i p xy m n zero_lt_one
    · rw [k u c,eq]
      exact mul_le_mul_of_nonneg_right b pos.le
    rwa [k u c,add_sub_cancel_left,one_mul]
  · rintro i d d' P Q l ⟨b,K,e,m,n,k⟩ le
    apply pull_le J v a I w hp e
    intro u r c eq p f
    rw [f,f]
    have pos' : 0 < Site.contact u P Q := (k u c).symm ▸ mul_pos (zero_lt_one.trans_le b) pos
    have t := h.slab u a I w i p xy m n pos' le_rfl I.pos.le (d:=d) (d':=d')
      (by rwa [k u c,sub_zero,eq])
    rwa [age, dite_eq_right (lt_irrefl _), sp, Specialization.sp_bot, bot_sup_eq] at t

end

public lemma coarsen [Arith.HaveCanSpec]
    (kit : ∀ (B : Base) [B.Valid], B.R.GroupingKit) (t : ExactGeometry) :
    Persistence where
  sites F s := sites s id F
  sectors {B} _ _ J h _ v _ _ a I w hp xy := by
    have := kit B
    exact persistent J v a I w hp xy h (t.extra J h) (t.exactness J h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
