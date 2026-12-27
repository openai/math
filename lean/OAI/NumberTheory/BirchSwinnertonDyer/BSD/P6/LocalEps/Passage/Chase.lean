module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Passage

/-!
## A diagram chase

For the ET comparison. Abstractly we have three trios A, M, N
(later continuous cochains through degree two on the étale family and
on its extension to two period rings), linked as a short exact sequence
(for the last term we don't need surjectivity). M and N receive special
column quasi-isomorphisms from two-term complexes. Totaling the columns
gives a trio. We construct an explicit quasi-isomorphism from that total
to A, using splittings.
-/

open Function

variable {R : Type} [CommRing R] {D E : Type}
  [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]

structure Column (M : Trio R) (D : Type) [AddCommGroup D] [Module R D] where
  v : D →ₗ[R] D
  j : D →ₗ[R] M.X0
  k : D →ₗ[R] M.X1
  dj (x) : M.d0 (j x) = k (v x)
  dk (x) : M.d1 (k x) = 0
  ij : Injective j
  ik : Injective k
  rise {x y} : M.d0 x = k y → ∃ z, j z = x
  cover {x} : M.d1 x = 0 → ∃ y z, x = k y - M.d0 z
  top : Surjective M.d1

structure Ladder (A M N : Trio R) (D E : Type)
    [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E] where
  l : Column M D
  r : Column N E
  u : D →ₗ[R] E
  i : Trio.Hom A M
  g : Trio.Hom M N
  s : N.X0 →ₗ[R] M.X0
  t : N.X1 →ₗ[R] M.X1
  gj (x) : g.f0 (l.j x) = r.j (u x)
  gk (x) : g.f1 (l.k x) = r.k (u x)
  inj0 : Injective i.f0
  inj1 : Injective i.f1
  inj2 : Injective i.f2
  ex0 (x) : g.f0 x = 0 ↔ ∃ y, i.f0 y = x
  ex1 (x) : g.f1 x = 0 ↔ ∃ y, i.f1 y = x
  ex2 (x) : g.f2 x = 0 ↔ ∃ y, i.f2 y = x
  gs (x) : g.f0 (s x) = x
  gt (x) : g.f1 (t x) = x

namespace Ladder

variable {A M N : Trio R} (L : Ladder A M N D E)

lemma gi0 (x) : L.g.f0 (L.i.f0 x) = 0 := (L.ex0 _).mpr ⟨_,rfl⟩
lemma gi1 (x) : L.g.f1 (L.i.f1 x) = 0 := (L.ex1 _).mpr ⟨_,rfl⟩
lemma gi2 (x) : L.g.f2 (L.i.f2 x) = 0 := (L.ex2 _).mpr ⟨_,rfl⟩

abbrev total : Trio R where
  X0 := D
  X1 := D × E
  X2 := E
  d0 := L.l.v.prod L.u
  d1 := L.u.comp (LinearMap.fst ..) - L.r.v.comp (LinearMap.snd ..)
  sq x := by
    refine sub_eq_zero.mpr (show L.u (L.l.v x) = L.r.v (L.u x) from L.r.ik ?_)
    rw [← L.gk, ← L.l.dj, ← L.g.comm0, L.gj, L.r.dj]

lemma d0 (x) : L.total.d0 x = (L.l.v x, L.u x) := rfl
lemma d1 (x) : L.total.d1 x = L.u x.1 - L.r.v x.2 := rfl

private lemma lift {X Y Z : Type}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
    (f : X →ₗ[R] Z) {i : Y →ₗ[R] Z} (hi : Injective i) (h : ∀ x, ∃ y, i y = f x) :
    ∃ g : X →ₗ[R] Y, ∀ x, i (g x) = f x := by
  choose g hg using h
  exact ⟨⟨⟨g, fun _ _ => hi (by rw [map_add,hg,hg,hg,map_add])⟩,
    fun a x => show g (a • x) = a • g x from hi (by rw [map_smul,hg,hg,map_smul])⟩, hg⟩

private lemma lift0 :
    ∃ f : D →ₗ[R] A.X0, ∀ x,
      L.i.f0 (f x) = L.l.j x - L.s (L.r.j (L.u x)) := by
  refine lift (L.l.j - L.s.comp (L.r.j.comp L.u)) L.inj0 ?_
  intro x
  apply (L.ex0 _).mp
  change L.g.f0 (_ - L.s (L.r.j (L.u x))) = _
  rw [map_sub, L.gj, L.gs, sub_self]

private lemma lift1 :
    ∃ f : L.total.X1 →ₗ[R] A.X1, ∀ x,
      L.i.f1 (f x) = L.l.k x.1 - M.d0 (L.s (L.r.j x.2)) - L.t (L.r.k (L.total.d1 x)) := by
  refine lift (L.l.k.comp (LinearMap.fst ..) -
    M.d0.comp (L.s.comp (L.r.j.comp (LinearMap.snd ..))) -
    L.t.comp (L.r.k.comp L.total.d1)) L.inj1 ?_
  intro x
  apply (L.ex1 _).mp
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply]
  rw [map_sub,map_sub,L.gk,← L.g.comm0,L.gs,L.r.dj,L.gt,map_sub,sub_self]

private lemma lift2 :
    ∃ f : E →ₗ[R] A.X2, ∀ x,
      L.i.f2 (f x) = -M.d1 (L.t (L.r.k x)) := by
  refine lift (-(M.d1.comp (L.t.comp L.r.k))) L.inj2 ?_
  intro x
  apply (L.ex2 _).mp
  change L.g.f2 (-M.d1 (L.t (L.r.k x))) = _
  rw [map_neg, ← L.g.comm1,L.gt,L.r.dk,neg_zero]

@[no_expose] def cmp : Trio.Hom L.total A where
  f0 := L.lift0.choose
  f1 := L.lift1.choose
  f2 := L.lift2.choose
  comm0 x := L.inj1 (by
    rw [← L.i.comm0,L.lift0.choose_spec,L.lift1.choose_spec,L.total.sq,map_zero,map_zero,
      sub_zero,L.d0,map_sub,L.l.dj])
  comm1 x := L.inj2 (by
    rw [← L.i.comm1,L.lift1.choose_spec,L.lift2.choose_spec,map_sub,map_sub,L.l.dk,M.sq,sub_self,zero_sub])

lemma cmp0 (x) :
    L.i.f0 (L.cmp.f0 x) = L.l.j x - L.s (L.r.j (L.u x)) :=
  L.lift0.choose_spec x

lemma cmp1 (x) :
    L.i.f1 (L.cmp.f1 x) =
      L.l.k x.1 - M.d0 (L.s (L.r.j x.2)) - L.t (L.r.k (L.total.d1 x)) :=
  L.lift1.choose_spec x

lemma cmp2 (x) :
    L.i.f2 (L.cmp.f2 x) = -M.d1 (L.t (L.r.k x)) :=
  L.lift2.choose_spec x

lemma cmp_h0 (x : L.total.H0) :
    L.i.f0 (L.cmp.h0 x).val = L.l.j x := by
  have hx : L.u x = 0 := congrArg Prod.snd (show L.total.d0 x = 0 from x.property)
  rw [Trio.Map.h0_val,L.cmp0,hx,map_zero,map_zero,sub_zero]

lemma bij0 : Bijective L.cmp.h0 := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply L.l.ij
    rw [← L.cmp_h0, ← L.cmp_h0, e]
  · intro a
    have hz : M.d0 (L.i.f0 a) = 0 := by
      rw [L.i.comm0, show A.d0 a = 0 from a.property, map_zero]
    obtain ⟨x,hx⟩ := L.l.rise (hz.trans (map_zero L.l.k).symm)
    have h : L.total.d0 x = 0 := by
      rw [L.d0]
      exact Prod.ext (show L.l.v x = 0 from L.l.ik (by rw [← L.l.dj,hx,hz,map_zero]))
        (show L.u x = 0 from L.r.ij (by rw [← L.gj,hx,L.gi0,map_zero]))
    exact ⟨⟨x,h⟩, Subtype.ext (L.inj0 ((L.cmp_h0 _).trans hx))⟩

lemma cmp_z (x : L.total.Z) :
    L.i.f1 (L.cmp.z x).val = L.l.k x.val.1 - M.d0 (L.s (L.r.j x.val.2)) := by
  rw [Trio.Map.z_val, L.cmp1, show L.total.d1 x = 0 from x.property, map_zero,map_zero,sub_zero]

lemma cmp_class (x : L.total.Z) (a : A.Z) {b}
    (ha : L.i.f1 a = L.l.k x.val.1 - M.d0 b)
    (hb : L.g.f0 b = L.r.j x.val.2) :
    L.cmp.h1 (L.total.q1 x) = A.q1 a := by
  rw [Trio.Map.h1_q1,A.q1_eq]
  obtain ⟨z,hz⟩ := (L.ex0 (b - L.s (L.r.j x.val.2))).mp
    (by rw [map_sub,hb,L.gs,sub_self])
  refine ⟨z,L.inj1 ?_⟩
  rw [← L.i.comm0,hz,map_sub,map_sub,L.cmp_z,ha]
  abel

lemma cmp_out (a : A.Z) {x b}
    (ha : L.i.f1 a = L.l.k x - M.d0 b) :
    ∃ y : L.total.Z, y.val.1 = x ∧ L.cmp.h1 (L.total.q1 y) = A.q1 a := by
  have h := L.gi1 a
  rw [ha,map_sub,L.gk,← L.g.comm0,sub_eq_zero] at h
  obtain ⟨z,hz⟩ := L.r.rise h.symm
  have eq : L.total.d1 (x,z) = 0 := sub_eq_zero.mpr (show L.u x = L.r.v z from
    L.r.ik (by rw [h,← L.r.dj,hz]))
  exact ⟨⟨(x,z),eq⟩,rfl,L.cmp_class _ _ ha hz.symm⟩

lemma cmp_in (x : L.total.Z) {b} (hb : L.g.f0 b = L.r.j x.val.2) :
    ∃ a : A.Z,
      L.i.f1 a = L.l.k x.val.1 - M.d0 b ∧ L.cmp.h1 (L.total.q1 x) = A.q1 a := by
  have e : L.u x.val.1 = L.r.v x.val.2 := sub_eq_zero.mp x.property
  obtain ⟨a,ha⟩ := (L.ex1 (L.l.k x.val.1 - M.d0 b)).mp
    (by rw [map_sub,L.gk,← L.g.comm0,hb,L.r.dj,e,sub_self])
  have h : A.d1 a = 0 :=
    L.inj2 (by rw [map_zero,← L.i.comm1,ha,map_sub,L.l.dk,M.sq,sub_self])
  exact ⟨⟨a,h⟩,ha,L.cmp_class _ _ ha hb⟩

lemma bij1 : Bijective L.cmp.h1 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := L.total.q1_surjective x
    rw [Trio.Map.h1_q1,A.q1_eq_zero,L.total.q1_eq_zero]
    rintro ⟨a,ha⟩
    let b := L.i.f0 a + L.s (L.r.j x.val.2)
    have h : M.d0 b = L.l.k x.val.1 := by
      unfold b
      rw [map_add,L.i.comm0,ha,L.cmp_z,sub_add_cancel]
    obtain ⟨z,hz⟩ := L.l.rise h
    refine ⟨z, ?_⟩
    suffices L.l.v z = x.val.1 ∧ L.u z = x.val.2 from Prod.ext this.1 this.2
    refine ⟨L.l.ik (by rw [← L.l.dj,hz,h]),L.r.ij ?_⟩
    rw [← L.gj,hz]
    unfold b
    rw [map_add,L.gi0,L.gs,zero_add]
  · intro x
    obtain ⟨x,rfl⟩ := A.q1_surjective x
    obtain ⟨y,b,h⟩ := L.l.cover (x:=L.i.f1 x) (L.i.z x).property
    obtain ⟨z,_,hz⟩ := L.cmp_out x h
    exact ⟨_,hz⟩

lemma inj_h2 : Injective L.cmp.h2 := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := L.total.q2_surjective x
  rw [Trio.Map.h2_q2,A.q2_eq_zero,L.total.q2_eq_zero]
  rintro ⟨a,ha⟩
  have h : M.d1 (L.i.f1 a + L.t (L.r.k x)) = 0 := by
    rw [map_add,L.i.comm1,ha,L.cmp2,neg_add_cancel]
  obtain ⟨y,b,hb⟩ := L.l.cover h
  have e := congrArg L.g.f1 hb
  rw [map_add,L.gi1,L.gt,zero_add,map_sub,L.gk,← L.g.comm0] at e
  have h' : N.d0 (L.g.f0 b) = L.r.k (L.u y - x) := by
    rw [map_sub,e]; abel
  obtain ⟨z,hz⟩ := L.r.rise h'
  refine ⟨(y,z), show L.u y - L.r.v z = x from L.r.ik ?_⟩
  rw [map_sub, ← L.r.dj,hz]
  exact e.symm

lemma sur_h2 : Surjective L.cmp.h2 := by
  intro a
  obtain ⟨a,rfl⟩ := A.q2_surjective a
  obtain ⟨b,hb⟩ := L.l.top (-L.i.f2 a)
  have h : N.d1 (L.g.f1 b) = 0 := by rw [L.g.comm1,hb,map_neg,L.gi2,neg_zero]
  obtain ⟨x,z,hz⟩ := L.r.cover h
  refine ⟨L.total.q2 x, ?_⟩
  rw [Trio.Map.h2_q2,A.q2_eq]
  obtain ⟨e,he⟩ := (L.ex1 (b + M.d0 (L.s z) - L.t (L.r.k x))).mp (by
    rw [map_sub,map_add,hz,← L.g.comm0,L.gs,L.gt,sub_add_cancel,sub_self])
  refine ⟨e,L.inj2 ?_⟩
  rw [map_sub,L.cmp2,← L.i.comm1,he,map_sub,map_add,hb,M.sq]
  abel

lemma quasi : L.cmp.Quasi := ⟨L.bij0,L.bij1,L.inj_h2,L.sur_h2⟩

-- A chase for the d1-surjectivity estimate.
lemma sur_chase {a b} (hb : M.d1 b = L.i.f2 a)
    {x} (hx : N.d0 (L.g.f0 x) = L.g.f1 b) :
    ∃ e, A.d1 e = a ∧ L.i.f1 e = b - M.d0 x := by
  obtain ⟨e,he⟩ := (L.ex1 (b - M.d0 x)).mp (by rw [map_sub, ← L.g.comm0,hx,sub_self])
  exact ⟨e,L.inj2 (by rw [← L.i.comm1,he,map_sub,hb,M.sq,sub_zero]),he⟩

variable {S : Type} [CommRing S] {D' E' : Type}
  [AddCommGroup D'] [Module S D'] [AddCommGroup E'] [Module S E']
  {A' M' N' : Trio S} {σ : R →+* S} (L' : Ladder A' M' N' D' E')

lemma natural (α : Trio.Map σ A A') (β : Trio.Map σ L.total L'.total)
    (m : Trio.Map σ M M') (n : Trio.Map σ N N')
    (i0 : ∀ x, m.f0 (L.i.f0 x) = L'.i.f0 (α.f0 x))
    (i1 : ∀ x, m.f1 (L.i.f1 x) = L'.i.f1 (α.f1 x))
    (i2 : ∀ x, m.f2 (L.i.f2 x) = L'.i.f2 (α.f2 x))
    (lj : ∀ x, m.f0 (L.l.j x) = L'.l.j (β.f0 x))
    (lk : ∀ x, m.f1 (L.l.k x) = L'.l.k (β.f0 x))
    (rj : ∀ x, n.f0 (L.r.j x) = L'.r.j (β.f2 x))
    (rk : ∀ x, n.f1 (L.r.k x) = L'.r.k (β.f2 x))
    (s : ∀ x, m.f0 (L.s x) = L'.s (n.f0 x))
    (t : ∀ x, m.f1 (L.t x) = L'.t (n.f1 x))
    (mid : ∀ x, β.f1 x = (β.f0 x.1, β.f2 x.2)) :
    α.comp L.cmp = L'.cmp.comp β := by
  apply Trio.Map.ext <;> apply LinearMap.ext <;> intro x
  · rw [Trio.Map.comp_f0,Trio.Map.comp_f0]
    apply L'.inj0
    have e := β.comm0 x
    rw [mid] at e
    have h : L'.u (β.f0 x) = β.f2 (L.u x) := congrArg Prod.snd e
    rw [← i0,cmp0,cmp0,map_sub,lj,s,rj,h]
  · rw [Trio.Map.comp_f1,Trio.Map.comp_f1]
    apply L'.inj1
    rw [← i1,cmp1,cmp1,map_sub,map_sub,lk,← m.comm0,s,rj,t,rk,β.comm1,mid]
  · rw [Trio.Map.comp_f2,Trio.Map.comp_f2]
    apply L'.inj2
    rw [← i2,cmp2,cmp2,map_neg, ← m.comm1,t,rk]

end Ladder
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Passage
