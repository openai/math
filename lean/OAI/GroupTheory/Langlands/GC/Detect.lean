module

public import OAI.GroupTheory.Langlands.GC.Criterion
public import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.Module.ZMod

/-!
# Detecting via cyclotomic extensions
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

variable (G : Type) [Group G] [TopologicalSpace G] (p : ℕ)

abbrev cyclic := GMod.trivial G (ZMod p)

abbrev cyclicLine : Line p (cyclic G p) :=
  ⟨fun _ _ ↦ rfl,inferInstance,AddEquiv.refl _⟩

variable {G p} {A D : GMod G}

def scalar [DiscreteTopology A] (k : Kills p A) :
    GMod.Pair (cyclic G p) A A :=
  letI := AddCommGroup.zmodModule k
  ⟨biadd (fun (x : ZMod p) a ↦ x • a) (fun _ _ _ ↦ add_smul ..) (fun _ _ _ ↦ smul_add ..),
    continuous_of_discreteTopology,fun g x y ↦ (ZMod.map_smul (A.ρ g) x y).symm⟩

theorem scalar_one [DiscreteTopology A] (k : Kills p A) (a) :
    (scalar k).mul 1 a = a :=
  letI := AddCommGroup.zmodModule k
  one_smul (ZMod p) a

variable [NeZero p]

abbrev Dualizing.unit (d : Dualizing p D) : DM p D :=
  letI := d.discrete
  let e := scalar (D.kills_tor p)
  ⟨_,_,e.post (D.torIncl p),(cyclicLine G p).finiteP,d.finiteP_tor,by
    refine Nondegenerate.post ?_ (fun _ _ ↦ Subtype.ext)
    refine ⟨?_,fun _ h ↦ (scalar_one ..).symm.trans (h 1)⟩
    intro x hx
    obtain ⟨z,hz,_⟩ := d.good (show p ∣ p ^ 1 by rw [pow_one])
    let a : D.tor p := ⟨z,show p • z = 0 from hz ▸ addOrderOf_nsmul_eq_zero _⟩
    specialize hx a
    have he : (ZMod.val x) • (1 : ZMod p) = x := by simp
    rw [← he,map_nsmul,AddMonoidHom.smul_apply,scalar_one] at hx
    have hm := addOrderOf_dvd_of_nsmul_eq_zero (show ZMod.val x • z = 0 from
      congrArg Subtype.val hx)
    rw [← he,← addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [ZMod.addOrderOf_one]
    rwa [hz] at hm,d⟩

variable [IsTopologicalGroup G]

theorem exists_extension [DiscreteTopology A] [Finite A] (k : Kills p A) (x : A.H 1) :
    ∃ (B : GMod G) (i : GMod.Hom A B) (r : GMod.Hom B (cyclic G p)),
      B.FiniteP p ∧ Kills p B ∧ SES i.f r.f ∧ i.H 1 x = 0 := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  let e := scalar k
  let f := A.eval1 x
  let B : GMod G := {
    carrier := A × cyclic G p
    ρ g := AddMonoidHom.mk' (fun y ↦ (A.ρ g y.1 + e.mul y.2 (f g),y.2)) fun _ _ ↦
      Prod.ext (by simp only [Prod.fst_add,Prod.snd_add,map_add,AddMonoidHom.add_apply]; abel) rfl
    act_one y := Prod.ext (show A.ρ 1 y.1 + e.mul y.2 (A.eval1 x 1) = _
      by rw [GMod.eval1_one hx,A.act_one,map_zero,add_zero]) rfl
    act_mul g h y := by
      refine Prod.ext ?_ rfl
      change A.ρ (g*h) y.1 + e.mul y.2 (A.eval1 x (g*h)) =
        A.ρ g (A.ρ h y.1 + e.mul y.2 (f h)) + e.mul y.2 (f g)
      rw [A.act_mul, (A.d1_zero x).mp hx,map_add,map_add,← e.comm]
      exact (add_assoc ..).symm.trans (add_right_comm ..)
    continuous_act :=
      ((A.continuous_act_comp continuous_fst continuous_snd.fst).add
        (e.cont.comp (continuous_snd.snd.prodMk
          ((A.continuous_eval1 x).comp continuous_fst)))).prodMk continuous_snd.snd }
  let i : GMod.Hom A B :=
    ⟨AddMonoidHom.inl _ _,continuous_of_discreteTopology,
      fun g x ↦ Prod.ext (show A.ρ g x = A.ρ g x + e.mul 0 (f g) by simp) rfl⟩
  let r : GMod.Hom B (cyclic G p) :=
    ⟨AddMonoidHom.snd ..,continuous_snd, fun _ _ ↦ rfl⟩
  have hk : Kills p B := fun _ ↦ Prod.ext (k _) ((cyclicLine G p).kills _)
  refine ⟨B,i,r,⟨by unfold B; infer_instance,by unfold B; infer_instance,
    1,by rw [pow_one]; exact hk⟩,hk,
    ⟨fun _ _ ↦ congrArg Prod.fst,fun y ↦ ⟨fun h ↦ ⟨y.1,Prod.ext rfl h.symm⟩,
      by rintro ⟨_,rfl⟩; rfl⟩,fun z ↦ ⟨(0,z),rfl⟩⟩,?_⟩
  rw [GMod.Hom.H,i.map.h_cls hx,B.cls1_eq_zero (i.map.cycle hx)]
  refine ⟨(0,1),fun g ↦ ?_⟩
  rw [GMod.eval1_map]
  exact Prod.ext (show A.ρ g 0 + e.mul 1 (f g) - 0 = f g
    by rw [map_zero,zero_add,sub_zero,scalar_one]) (sub_self _)

variable {L : Loc G}

omit [IsTopologicalGroup G] in
theorem Loc.forget_δ {B C : GMod G} {i : GMod.Hom A B} {g : GMod.Hom B C}
    (a : Cx.Exact i.map g.map) (b : Cx.Exact (i.mapCompact L) (g.mapCompact L))
    (n x) :
    L.forget A (n+1) (b.δ n x) = a.δ n (L.forget C n x) := by
  obtain ⟨x,hx,rfl⟩ := (L.compact C).exists_cls x
  obtain ⟨y,z,hy,hz⟩ := b.exists_boundary_pair hx
  rw [b.δ_cls hx _ _ hy hz,forget,forget,Cx.Hom.h_cls _ (b.cycle_left hz),Cx.Hom.h_cls _ hx,
    Cx.Hom.relFst_apply,Cx.Hom.relFst_apply]
  rw [GMod.Hom.mapCompact_f] at hy
  rw [GMod.Hom.mapCompact_f,Cx.Hom.rel_d] at hz
  exact (a.δ_cls (((L.loc C).rel_cycle x).mp hx).1 y.1 z.1
    (congrArg Prod.fst hy) (congrArg Prod.fst hz)).symm

theorem Test.detect {t} {X : DM p D}
    (q : (compact L p t).Quality X) (k : Kills p X.A)
    (d : Detected L X.B)
    (x : L.Hc X.B 2) (hx : x ≠ 0) :
    ∃ (B : GMod G) (f : GMod.Hom (D.tor p) B) (g : GMod.Hom B X.B)
        (e : Cx.Exact (f.mapCompact L) (g.mapCompact L)),
      B.FiniteP p ∧ Kills p B ∧ SES f.f g.f ∧
      (e.δ 2).range ≤ (L.bd (D.tor p) 2).range ∧
      e.δ 2 x ≠ 0 := by
  obtain ⟨y,hy⟩ : ∃ y, (compact L p t).second X y x ≠ 0 := by
    by_contra! h
    exact hx (q.second x h)
  obtain ⟨A,i,r,hA,kA,s,hi⟩ := exists_extension k y
  let Y := DM.left X.d A hA
  let f := Y.adjoint X.d.unit r
  let g := X.adjoint Y i
  have h : SES f.f g.f := X.ses_adjoint Y X.d.unit s
  let := Y.hB.discrete
  have a := GMod.exact_map_discrete f g h.inj h.exact h.surj
  have e := GMod.exact_mapCompact_discrete L f g h.inj h.exact h.surj
  refine ⟨Y.B,f,g,e,Y.hB,Y.kills kA,h,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    have hz : L.forget X.B 2 z = 0 := d.two ((L.exact_loc X.B 2).apply_apply_eq_zero z |>.trans
      (map_zero _).symm)
    exact (L.exact_forget _ 2 _).mp (by rw [Loc.forget_δ a,hz,map_zero])
  · intro he
    obtain ⟨z,rfl⟩ := (e.exact_right 2 _).mp he
    apply hy
    exact ((compact L p t).second_ad X Y i y z).symm.trans
      (by rw [hi,AddMonoidHom.map_one₂])

end OAI.GroupTheory.Langlands.GC
