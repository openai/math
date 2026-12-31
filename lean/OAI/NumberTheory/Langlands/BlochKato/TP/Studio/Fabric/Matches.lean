module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Put
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Comparing operators with distinct fees

`f.Matches g` tests agreement at every common fee. This is inherited
by cut restriction and is strong enough to read formulas without a
fee-conversion overhead. Transitivity needs control on the excess fee
of the middle term. We call excess cost `Floating` if it is dominated
by a monic increase; in many applications all unary fees float.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H I : Fabric R D} {K L : Set D} {a b c d e r s t u v : D}

/-- Excess can safely be paid. -/
def Floating (G : Fabric R D) (K : Set D) (r : D) : Prop :=
  ∃ c, G.Monic K c ∧ r ≤ c

theorem Monic.floating (h : G.Monic K c) : G.Floating K c :=
  ⟨_, h, le_rfl⟩

namespace Floating

theorem mono (h : G.Floating K c) (le : a ≤ c) : G.Floating K a :=
  h.imp fun _ ⟨m,h⟩ ↦ ⟨m, le.trans h⟩

theorem monic (h : G.Floating K c) (hc : 0 ≤ c) : G.Monic K c := by
  obtain ⟨_,m,i⟩ := h
  exact m.of_le hc i

theorem zero : G.Floating K 0 := by
  apply Monic.floating
  refine ⟨le_rfl, fun d ↦ ?_⟩
  suffices ∀ {b} (e : d = b), Injective (G.up K e.ge).f from this (sub_zero d).symm
  rintro b rfl x y h
  simpa only [G.up_self] using h

theorem of_nonpos (h : c ≤ 0) : G.Floating K c := zero.mono h

theorem add (h : G.Floating K a) (k : G.Floating K b) : G.Floating K (a+b) := by
  obtain ⟨u,m,i⟩ := h
  obtain ⟨v,n,j⟩ := k
  refine ⟨_, ⟨add_nonneg m.nonneg n.nonneg, ?_⟩, add_le_add i j⟩
  intro d x y eq
  apply m.inj_add
  have hc : d = d - (u + v) + u + v := by rw [add_assoc, sub_add_cancel]
  apply n.inj_of ((le_add_of_nonneg_right n.nonneg).trans hc.ge) hc.le
  rwa [G.up_up, G.up_up]

end Floating

namespace Op

/-- Agreement at any common fee. -/
def Matches (f : F.Op G K r) (g : F.Op G K s) : Prop :=
  ∀ ⦃t⦄ (i : r ≤ t) (j : s ≤ t), f.pay i = g.pay j

namespace Matches

variable {f : F.Op G K r} {g : F.Op G K s}

@[refl] theorem refl (f : F.Op G K r) : f.Matches f :=
  fun _ _ _ ↦ rfl

@[symm] theorem symm (h : f.Matches g) : g.Matches f :=
  fun _ i j ↦ (h j i).symm

theorem eq {g : F.Op G K r} (h : f.Matches g) : f = g :=
  h le_rfl le_rfl

theorem pay_eq (h : f.Matches g) (i : r ≤ s) : f.pay i = g :=
  h i le_rfl

theorem map (h : f.Matches g) (i : d+r ≤ e) (j : d+s ≤ e) : f.map i = g.map j :=
  congrArg (fun z ↦ z.map (add_sub_cancel d e).le) (h (le_sub_iff_add_le'.mpr i)
    (le_sub_iff_add_le'.mpr j))

theorem of_map (h : ∀ d e (i : d+r ≤ e) (j : d+s ≤ e), f.map i = g.map j) :
    f.Matches g := fun _ _ _ ↦ Op.ext fun _ _ _ ↦ h _ _ _ _

theorem pay_left (h : f.Matches g) (i : r ≤ t) : (f.pay i).Matches g :=
  fun _ a b ↦ h (i.trans a) b

theorem pay_right (h : f.Matches g) (i : s ≤ t) : f.Matches (g.pay i) :=
  (h.symm.pay_left i).symm

theorem restrict (h : f.Matches g) (i : G.Covers K L) :
    (f.restrict i).Matches (g.restrict i) :=
  fun _ a b ↦ by rw [← restrict_pay, ← restrict_pay, h a b]

theorem cut (h : f.Matches g) (i : K ⊆ L) :
    (f.cut i).Matches (g.cut i) :=
  h.restrict _

theorem compLeft (h : f.Matches g) (a : G.Op H K t) :
    (a.comp f).Matches (a.comp g) := by
  apply of_map
  intro d e i j
  have x : d+r ≤ e-t := le_sub_iff_add_le.mpr ((add_assoc ..).le.trans i)
  have y : d+s ≤ e-t := le_sub_iff_add_le.mpr ((add_assoc ..).le.trans j)
  rw [comp_map _ _ x (sub_add_cancel ..).le,
      comp_map _ _ y (sub_add_cancel ..).le, h.map x y]

theorem compRight (h : f.Matches g) (a : H.Op F K t) :
    (f.comp a).Matches (g.comp a) := by
  apply of_map
  intro d e i j
  rw [comp_map', comp_map', h.map _ ((add_assoc ..).le.trans j)]

theorem trans {a : F.Op G K t} (h : f.Matches g) (k : g.Matches a)
    (hs : G.Floating K (s-r)) : f.Matches a := by
  obtain ⟨c,m,hs⟩ := hs
  intro u i j
  have hu : u ≤ u+c := le_add_of_nonneg_right m.nonneg
  have hs' : s ≤ u+c := (sub_le_iff_le_add'.mp hs).trans (add_le_add_left i c)
  apply m.pay_inj hu le_rfl
  exact (h (i.trans hu) hs').trans (k hs' (j.trans hu))

theorem trans' {a : F.Op G K t} (h : f.Matches g) (k : g.Matches a)
    (hs : G.Floating K (s-t)) : f.Matches a :=
  (k.symm.trans h.symm hs).symm

theorem unpay_left {i : r ≤ t} (h : (f.pay i).Matches g)
    (ht : G.Floating K (t-r)) : f.Matches g :=
  ((refl f).pay_right i).trans h ht

theorem of_pay (i : r ≤ t) (j : s ≤ t) (e : f.pay i = g.pay j)
    (ht : G.Floating K (t-r)) : f.Matches g := by
  refine unpay_left (i := i) ?_ ht
  rw [e]
  exact (refl g).pay_left _

theorem comp {a : G.Op H K u} {b : G.Op H K v}
    (ha : a.Matches b) (h : f.Matches g) (hs : H.Floating K (s-r)) :
    (a.comp f).Matches (b.comp g) :=
  (h.compLeft a).trans (ha.compRight g) (by simpa using hs)

theorem cancelLeft (a : G.Op H K u)
    (ha : ∀ d, Injective (a.map (le_refl (d+u))).f)
    (h : (a.comp f).Matches (a.comp g)) : f.Matches g := by
  apply of_map
  intro d e i j
  ext x
  have he := h.map ((add_assoc ..).symm.le.trans (add_le_add_left i u))
    ((add_assoc ..).symm.le.trans (add_le_add_left j u))
  apply ha e
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← Hom.comp_f, ← Hom.comp_f, ← comp_map, ← comp_map]
  exact congrArg (fun z ↦ z.f x) he

theorem add {a : F.Op G K r} {b : F.Op G K s}
    (h : f.Matches g) (k : a.Matches b) : (f+a).Matches (g+b) :=
  fun _ i j ↦ by rw [pay_add, pay_add, h i j, k i j]

theorem neg (h : f.Matches g) : (-f).Matches (-g) :=
  fun _ i j ↦ by rw [pay_neg, pay_neg, h i j]

theorem zsmul (h : f.Matches g) (n : ℤ) : (n • f).Matches (n • g) :=
  of_map fun _ _ i j ↦ by rw [zsmul_map, zsmul_map, h.map i j]

theorem sum {ι : Type*} (w : Finset ι)
    (f : ι → F.Op G K r) (g : ι → F.Op G K s)
    (h : ∀ i ∈ w, (f i).Matches (g i)) :
    (∑ i ∈ w, f i).Matches (∑ i ∈ w, g i) := by
  intro t i j
  rw [pay_sum, pay_sum]
  exact Finset.sum_congr rfl fun k hk ↦ h k hk i j


theorem putLeft (h : f.Matches g) (a : G.Op H K 0) :
    (a.putL f).Matches (a.putL g) :=
  ((h.compLeft a).pay_left _).pay_right _

theorem putRight (h : f.Matches g) (a : H.Op F K 0) :
    (f.putR a).Matches (g.putR a) :=
  ((h.compRight a).pay_left _).pay_right _

end Matches

theorem id_comp_match (f : F.Op G K r) : ((Op.id _ _).comp f).Matches f := by
  apply Matches.of_map
  intro d e i j
  exact congrArg (fun g : F.Op G K r ↦ g.map j) (id_putL f)

theorem comp_id_match (f : F.Op G K r) : (f.comp (Op.id _ _)).Matches f := by
  apply Matches.of_map
  intro d e i j
  exact congrArg (fun g : F.Op G K r ↦ g.map j) (putR_id f)

end Op

/-- Identity can be afforded at a given cost (including signed), with
enough regularity to charge this cost relative to other operators. -/
structure Grants (G : Fabric R D) (K : Set D) (r : D) : Prop where
  float : G.Floating K (-r)
  witness : ∃ f : G.Op G K r, f.Matches (Op.id G K)

theorem Monic.grants (h : G.Monic K c) (g : G.Guard (insert c K) a) : G.Grants K (a-c) :=
  ⟨h.floating.mono (by rw [neg_sub]; exact sub_le_self _ g.nonneg),
    h.relay g, Op.Matches.of_pay _ _ (h.relay_pay g)
    (h.floating.mono (by simp))⟩

namespace Grants

open Op

theorem of_nonneg (h : 0 ≤ r) : G.Grants K r :=
  ⟨Floating.of_nonpos (neg_nonpos.mpr h), _, (Matches.refl _).pay_left h⟩

theorem mono (h : G.Grants K r) (i : r ≤ s) : G.Grants K s := by
  obtain ⟨f,hf⟩ := h.witness
  exact ⟨h.float.mono (neg_le_neg i), _, hf.pay_left i⟩

theorem extend (h : G.Grants K s) (f : F.Op G K r) :
    ∃ g : F.Op G K (r+s), g.Matches f := by
  obtain ⟨a,k⟩ := h.witness
  refine ⟨_, (k.compRight f).trans' (id_comp_match f) ?_⟩
  simpa using (Floating.zero (G := G) (K := K))

theorem extend_to (h : G.Grants K (s-r)) (f : F.Op G K r) :
    ∃ g : F.Op G K s, g.Matches f := by
  obtain ⟨g,k⟩ := h.extend f
  exact ⟨_, k.pay_left (add_sub_cancel _ _).le⟩

theorem add (h : G.Grants K r) (k : G.Grants K s) :
    G.Grants K (r+s) := by
  obtain ⟨f,hf⟩ := h.witness
  obtain ⟨g,hg⟩ := k.extend f
  refine ⟨?_, g, hg.trans hf ?_⟩
  · rw [neg_add_rev]
    exact k.float.add h.float
  · simpa using k.float

theorem sum {ι : Type*} (w : Finset ι) (f : ι → D)
    (h : ∀ i ∈ w, G.Grants K (f i)) : G.Grants K (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact of_nonneg le_rfl
  | @insert i w hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add <|
      ih fun j hj ↦ h _ (Finset.mem_insert_of_mem hj)

theorem unique (h : G.Grants K r) {f g : G.Op G K r}
    (hf : f.Matches (Op.id G K)) (hg : g.Matches (Op.id G K)) : f = g :=
  (hf.trans hg.symm (by simpa using h.float)).eq

end Grants
end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
