module
public import OAI.NumberTheory.BSD.C03.Place.Prefix
public import OAI.NumberTheory.BSD.Cat.Env.Over

/-!
# Coprime places

We use comaximality on a bundle as a test. It passes to bundle subquotients,
so it suffices to test on a generating family.

Local quotients at pairwise coprime places form a direct sum.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} {v w : A.BarePlace} {X Y : A.C.Obj} {s t : ℝ}

variable (v)

theorem ideal_top_iff :
    v.ideal t X = ⊤ ↔ Subsingleton ((v.red t).obj X) := by
  rw [← ker_proj, Hom.ker_top_iff]
  constructor
  · intro he
    exact ⟨fun x y => by
      obtain ⟨x,rfl⟩ := v.proj_surjective t X x
      obtain ⟨y,rfl⟩ := v.proj_surjective t X y
      rw [he]; rfl⟩
  · intro h; exact Hom.ext (fun _ => h.elim _ _)

theorem killed_quot_iff (U : X.Cut) :
    v.Killed t U.quot ↔ v.ideal t X ≤ U := by
  rw [Killed, ← v.map_ideal t U.proj_surjective, ← le_bot_iff, U.proj.gc,
    Hom.comap_bot, Cut.ker_proj]

theorem killed_quot_ideal (t) (X : A.C.Obj) : v.Killed t (v.ideal t X).quot := v.killed_red t X

theorem ideal_top_of_surjective {f : X ⟶ₒ Y} (hf : Surjective f)
    (h : v.ideal t X = ⊤) : v.ideal t Y = ⊤ := by
  rw [← v.map_ideal t hf, h, Hom.map_top, Hom.range_eq_top.mpr hf]

private theorem enter_iff (ht : t ≤ 0) (hX : X.vol = 0) :
    Injective (v.enter ht X) ↔ Surjective (v.enter ht X) := by
  have h : A.degree ((v.SH t).obj X) = A.degree X := by simp [degree_SH, hX]
  exact ⟨fun hf => A.surjective_of_degree hf (v.vol_SH _ _) h.ge,
    fun hf => A.injective_of_degree hf (v.vol_SH _ _) h.le⟩

theorem ideal_top_of_injective {f : X ⟶ₒ Y} (hY : Y.vol = 0) (hf : Injective f)
    (h : v.ideal t Y = ⊤) : v.ideal t X = ⊤ := by
  have hX : X.vol = 0 := by
    exact le_antisymm ((Hom.rk_of_injective hf).symm.trans_le
      (f.rk_le_tgt.trans_eq hY)) X.vol_nonneg
  rw [ideal, Hom.range_eq_top, ← v.enter_iff _ hY] at h
  rw [ideal, Hom.range_eq_top, ← v.enter_iff _ hX]
  intro x y he
  apply (v.SH _).map_injective hf
  apply h
  rw [enter_natural_apply, enter_natural_apply, he]

variable (w)

theorem sup_ideal_iff :
    v.ideal s X ⊔ w.ideal t X = ⊤ ↔ v.ideal s ((w.red t).obj X) = ⊤ := by
  have e :
      (w.proj t X).comap (v.ideal s ((w.red t).obj X)) =
        v.ideal s X ⊔ w.ideal t X := by
    rw [← v.map_ideal s (w.proj_surjective t X), Hom.comap_map, ker_proj, sup_comm]
  rw [← e]
  rw [← top_le_iff, ← Hom.gc, Hom.map_top,
    Hom.range_eq_top.mpr (w.proj_surjective t X), top_le_iff]

theorem sup_ideal_of_interval {B D : A.Bundle} (h : B.IsIntervalOf D)
    (hD : v.ideal s D.obj ⊔ w.ideal t D.obj = ⊤) :
    v.ideal s B.obj ⊔ w.ideal t B.obj = ⊤ := by
  obtain ⟨U,hU,q,hq⟩ := h
  rw [sup_ideal_iff] at *
  exact v.ideal_top_of_surjective ((w.red t).map_surjective hq)
    (v.ideal_top_of_injective (w.vol_red _ _) (w.red_injective t U.short.lexact hU) hD)

theorem coprime_of_test
    (comm : ∀ (s t) {X} (L : A.Form X),
      v.shift s (w.shift t L) = w.shift t (v.shift s L))
    (test : ∀ s > 0, ∀ t > 0, ∀ B : A.Bundle, v.ideal s B.obj ⊔ w.ideal t B.obj = ⊤) :
    v.coprime w := by
  refine ⟨comm, fun X hv hw => ?_⟩
  obtain ⟨s,hs,hv⟩ := hv.exists_pos
  obtain ⟨t,ht,hw⟩ := hw.exists_pos
  obtain ⟨B,f,hf⟩ := hw.exists_cover
  have e := test s hs t ht B
  rw [sup_ideal_iff] at e
  have := v.ideal_top_iff.mp (v.ideal_top_of_surjective hf e)
  exact hv.proj_bijective.1.subsingleton

theorem coprime_of_generates {ι : Sort*} {B : ι → A.Bundle}
    (comm : ∀ (s t) {X} (L : A.Form X),
      v.shift s (w.shift t L) = w.shift t (v.shift s L))
    (gen : Generates B)
    (test : ∀ s > 0, ∀ t > 0, ∀ i, v.ideal s (B i).obj ⊔ w.ideal t (B i).obj = ⊤) :
    v.coprime w := by
  apply v.coprime_of_test w comm
  intro s hs t ht D
  obtain ⟨i,hi⟩ := gen D
  exact v.sup_ideal_of_interval w hi (test s hs t ht i)

variable {v w}

namespace coprime
variable (h : v.coprime w)
include h

theorem symm : w.coprime v where
  commute s t _ L := (h.commute t s L).symm
  disjoint Z hw hv := h.disjoint Z hv hw

theorem subsingleton_red (s : ℝ) (hX : w.IsLocal X) :
    Subsingleton ((v.red s).obj X) :=
  h.disjoint _ (v.isLocal_red s X)
    (hX.of_surjective _ (v.proj_surjective s X))

theorem ideal_top (s : ℝ) (hX : w.IsLocal X) : v.ideal s X = ⊤ :=
  v.ideal_top_iff.mpr (h.subsingleton_red s hX)

theorem sup_ideal (s t : ℝ) (X : A.C.Obj) :
    v.ideal s X ⊔ w.ideal t X = ⊤ :=
  (v.sup_ideal_iff w).mpr (h.ideal_top _ (w.isLocal_red ..))

end coprime

theorem range_enter (v : A.BarePlace) (ht : t ≤ 0) (X) :
    (v.enter ht X).range = v.ideal (-t) X := by
  obtain ⟨t,rfl⟩ : ∃ t', t = -t' := ⟨_,(neg_neg t).symm⟩
  rw [neg_neg, v.ideal_eq (neg_nonpos.mp ht)]

theorem killed_quot_enter (v : A.BarePlace) (ht : t ≤ 0) (X) :
    v.Killed (-t) (v.enter ht X).range.quot := by
  rw [range_enter]
  exact v.killed_quot_ideal _ _

theorem killed_quot_transition (v : A.BarePlace) (hst : s ≤ t) (X) :
    v.Killed (t-s) (v.transition hst X).range.quot := by
  rw [range_transition]
  exact v.killed_quot_ideal _ _

namespace coprime
variable (h : v.coprime w)
include h

theorem enter_bijective (hs : s ≤ 0) (hX : w.IsLocal X) : Bijective (v.enter hs X) := by
  have hs' : Surjective (v.enter hs X) := by
    rw [← Hom.range_eq_top, range_enter]
    exact h.ideal_top _ hX
  exact ⟨(v.enter_iff hs hX.vol).mpr hs', hs'⟩

theorem red_surjective (s) {f : X ⟶ₒ Y} (hq : w.IsLocal f.range.quot) :
    Surjective ((v.red s).map f) := by
  have e := ((v.red s).map_rexact f.rexact_range).exact.range
  rw [← Hom.range_eq_top, e]
  exact top_unique (fun _ _ => Hom.mem_ker.mpr ((h.subsingleton_red s hq).elim _ _))

theorem red_bijective_of_local (s) {f : X ⟶ₒ Y}
    (hk : w.IsLocal f.ker.sub) (hq : w.IsLocal f.range.quot) :
    Bijective ((v.red s).map f) := by
  have hk' : f.ker ≤ v.ideal s X := by
    have h' := v.map_ideal_le s f.ker.incl
    rwa [h.ideal_top s hk, Hom.map_top, Cut.range_incl] at h'
  refine ⟨Hom.ker_eq_bot.mp (bot_unique (fun x hx => ?_)), h.red_surjective s hq⟩
  obtain ⟨x,rfl⟩ := v.proj_surjective s X x
  rw [Hom.mem_ker, red_map_proj, proj_eq_zero] at hx
  rw [Cut.mem_bot, proj_eq_zero]
  let u := -(max s 0)
  have hu : u ≤ 0 := neg_nonpos.mpr (le_max_right ..)
  obtain ⟨y,hy⟩ : ∃ y, v.enter hu Y y = f x := Hom.mem_range.mp hx
  have hy' : (v.SH u).map f.range.proj y = 0 := by
    apply (h.enter_bijective hu hq).1
    rw [enter_natural_apply, hy, map_zero, f.rexact_range.exact.apply_eq_zero]
  obtain ⟨z,rfl⟩ := ((v.SH u).map_rexact f.rexact_range).exact.exists_eq hy'
  rw [enter_natural_apply] at hy
  have hz : x - v.enter hu X z ∈ f.ker := by rw [Hom.mem_ker, map_sub, hy, sub_self]
  rw [← sub_add_cancel x (v.enter hu X z)]
  exact (v.ideal s X).add_mem (hk' hz) (Hom.range_mem _ z)

theorem red_bijective (s) {f : X ⟶ₒ Y}
    (hf : Injective f) (hq : w.IsLocal f.range.quot) :
    Bijective ((v.red s).map f) := by
  apply h.red_bijective_of_local s _ hq
  have : Subsingleton f.ker.sub :=
    ⟨fun x y => f.ker.incl_injective <| hf <| (Hom.mem_ker.mp (f.ker.incl_mem x)).trans
      (Hom.mem_ker.mp (f.ker.incl_mem y)).symm⟩
  exact w.isLocal_of_subsingleton _

end coprime

theorem enter_map_self (v : A.BarePlace) (ht : t ≤ 0) (X) :
    v.enter ht ((v.SH t).obj X) = (v.SH t).map (v.enter ht X) :=
  (Hom.cancel_right ((v.shAdd (Eq.refl (t+t))).app X).bijective.2).mp
    ((v.transition_eq ht (Eq.refl (t+t)) X).symm.trans (v.transition_via_map ht rfl X))

theorem killed_ker_enter (v : A.BarePlace) (ht : t ≤ 0) (X) :
    v.Killed (-t) (v.enter ht X).ker.sub := by
  rw [Killed, ← v.range_enter ht, Hom.range_bot_iff]
  apply (Hom.cancel_left (v.enter ht X).ker.incl_injective).mp
  rw [Hom.comp_zero, ← enter_natural, enter_map_self, ← AddFun.map_comp,
    (v.enter ht X).lexact_ker.exact.comp_zero, AddFun.map_zero]

namespace coprime
variable (h : v.coprime w)
include h

theorem red_enter_bijective (s) (ht : t ≤ 0) (X) :
    Bijective ((v.red s).map (w.enter ht X)) :=
  h.red_bijective_of_local s (w.killed_ker_enter ht X).isLocal (w.killed_quot_enter ht X).isLocal

theorem red_transition_bijective (r) (hst : s ≤ t) (X) :
    Bijective ((v.red r).map (w.transition hst X)) := by
  rw [w.transition_eq (sub_nonpos.mpr hst) (sub_add_cancel s t).symm, AddFun.map_comp]
  exact (h.red_enter_bijective ..).comp ((v.red r).mapIso _).bijective

end coprime

/-! ## Simultaneous surjectivity -/

theorem surjective_pi_of_local {ι : Type} [Finite ι] {Z : ι → A.C.Obj}
    (v : ι → A.BarePlace) (hc : Pairwise fun i j => (v i).coprime (v j))
    (hz : ∀ i, (v i).IsLocal (Z i)) (f : ∀ i, X ⟶ₒ Z i) (hf : ∀ i, Surjective (f i)) :
    Surjective (Hom.pi f) := by
  classical
  let := Fintype.ofFinite ι
  intro z
  have one (i : ι) : ∃ x : X, f i x = z i ∧ ∀ j ≠ i, f j x = 0 := by
    have aux (S : Finset ι) (hi : i ∉ S) :
        ∃ (P : A.C.Obj) (g : P ⟶ₒ X), Surjective (f i ∘ₒ g) ∧
          ∀ j ∈ S, f j ∘ₒ g = 0 := by
      induction S using Finset.induction_on with
      | empty => exact ⟨X,X.id,hf i,by simp⟩
      | @insert j S _ ih =>
        rw [Finset.mem_insert, not_or] at hi
        obtain ⟨P,g,hg,hS⟩ := ih hi.2
        obtain ⟨t,ht⟩ := hz j
        let U := (v j).ideal t P
        refine ⟨U.sub, g ∘ₒ U.incl, ?_, ?_⟩
        · rw [← Hom.assoc, ← Hom.range_eq_top, Hom.range_comp, Cut.range_incl]
          exact ((v j).map_ideal t hg).trans ((hc (Ne.symm hi.1)).ideal_top t (hz i))
        · intro k hk
          rw [← Hom.assoc]
          rcases Finset.mem_insert.mp hk with rfl | hk
          · rw [← Hom.range_le_ker, Cut.range_incl]
            exact ht.ideal_le_ker _
          · rw [hS k hk, Hom.zero_comp]
    obtain ⟨P,g,hg,hS⟩ := aux (Finset.univ.erase i) (by simp)
    obtain ⟨x,hx⟩ := hg (z i)
    exact ⟨g x, hx, fun j hji => DFunLike.congr_fun (hS j (by simpa using hji)) x⟩
  choose x he hz using one
  refine ⟨∑ i, x i, funext fun i => ?_⟩
  rw [Hom.pi_apply, map_sum, Finset.sum_eq_single i, he]
  · exact fun j _ h => hz j i h.symm
  · simp

theorem sum_degree_red_le {ι : Type*} (v : ι → A.BarePlace) (t : ι → ℝ) (S : Finset ι)
    (hc : (S : Set ι).Pairwise fun i j => (v i).coprime (v j)) (h : X.vol = 0) :
    ∑ i ∈ S, A.degree (((v i).red (t i)).obj X) ≤ A.degree X := by
  classical
  let e := (Fintype.equivFin S).symm
  have hc' : Pairwise fun i j => (v (e i)).coprime (v (e j)) :=
    fun {i j} hij => hc (e i).property (e j).property
      (fun he => hij (e.injective (Subtype.ext he)))
  have hs := surjective_pi_of_local (fun i => v (e i)) hc'
    (fun i => (v (e i)).isLocal_red (t (e i)) X)
    (fun i => (v (e i)).proj (t (e i)) X)
    (fun i => (v (e i)).proj_surjective (t (e i)) X)
  rw [← Finset.sum_attach]
  change ∑ i : S, A.degree (((v i).red (t i)).obj X) ≤ _
  rw [← Equiv.sum_comp e, ← A.degree_pi]
  exact A.degree_le_of_surjective hs (by rw [h, vol_pi]; simp)

end OAI.NumberTheory.BSD.AC.BarePlace
