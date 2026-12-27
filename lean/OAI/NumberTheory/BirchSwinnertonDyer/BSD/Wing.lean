module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Stock

/-!
Character identity for second Adams operation by splitting.
Only need a map presenting the wedge as a quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

namespace Wing

open VRep Function
open scoped TensorProduct

section

variable {I : Type} [LinearOrder I] [Fintype I] {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable {W : Type} [AddCommGroup W] [Module ℂ W]

open scoped Classical in
/-- Fiber lemma: the ordered pairs suffice. Parameterize insertions
instead of fixing Pi.single (to not depend on a choice of decidable equality). -/
private theorem spans (rank : ∀ i, Module.finrank ℂ (V i) = 1)
    (inc : ∀ i, V i →ₗ[ℂ] (∀ j, V j))
    (sum : ∀ v : ∀ i, V i, (∑ i, inc i (v i)) = v)
    (f : (∀ i, V i) ⊗[ℂ] (∀ i, V i) →ₗ[ℂ] W)
    (hf : Surjective f) (alt : ∀ v, f (v ⊗ₜ v) = 0)
    (S : Submodule ℂ W)
    (le : ∀ i j, i < j → ∀ v w, f (inc i v ⊗ₜ inc j w) ∈ S) (y : W) :
    y ∈ S := by
  have skew v w : f (v ⊗ₜ w) = -f (w ⊗ₜ v) := by
    have t := alt (v+w)
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add,
      map_add,map_add,map_add,alt,alt,add_zero,zero_add] at t
    exact eq_neg_of_add_eq_zero_left t
  obtain ⟨x,rfl⟩ := hf y
  induction x with
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | tmul v w =>
    rw [← sum v, ← sum w, TensorProduct.sum_tmul, map_sum]
    apply S.sum_mem
    intro i _
    rw [TensorProduct.tmul_sum,map_sum]
    apply S.sum_mem
    intro j _
    rcases lt_trichotomy i j with h|rfl|h
    · exact le _ _ h _ _
    · by_cases h : v i = 0
      · simp [h]
      have hw : w i ∈ ℂ ∙ v i := by
        rw [(finrank_eq_one_iff_of_nonzero _ h).mp (rank i)]
        exact trivial
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw
      rw [← hc,map_smul,TensorProduct.tmul_smul,map_smul,alt]
      simp
    · rw [skew]
      exact S.neg_mem (le _ _ h _ _)

end

universe u v
variable {C : Type u} [Category.{v} C]
variable {X Y : C ⥤ QP ℚ} {G G' H : VRep X}

def Offers (G H : VRep X) : Prop :=
  ∃ f : G.tensor G ⟶ H, Surj f ∧ ∀ i x v, (f.app i).atPt x (v ⊗ₜ v) = 0

theorem Offers.pull (h : Offers G H) (t : Y ⟶ X) : Offers (G.pull t) (H.pull t) :=
  let ⟨f,s,k⟩ := h
  ⟨f.pull t,s.pull t,fun _ _ _ => k _ _ _⟩

theorem Offers.iso (h : Offers G H) (e : G' ≅ G) : Offers G' H :=
  let ⟨f,s,k⟩ := h
  ⟨(tensorIso e e).hom ≫ f,(surj _).comp s,fun i x v => k i x ((e.hom.app i).atPt x v)⟩

variable {I : Type} [Fintype I]

private theorem descends {E : I → VRep X} (a : ∀ i, E i ⟶ H) :
    ∃ f : sumBundle E ⟶ H, ∀ i, sumι E i ≫ f = a i := by
  refine ⟨∑ i, sumπ E i ≫ a i, fun i => ?_⟩
  rw [Preadditive.comp_sum,Finset.sum_eq_single i]
  · rw [← Category.assoc,ι_π,Category.id_comp]
  · intro j _ h
    rw [← Category.assoc,ι_π_ne _ h.symm,Limits.zero_comp]
  · simp

private theorem summing (E : I → VRep X) (i : C) (x) (v) :
    (∑ j, ((sumι E j).app i).atPt x (v j)) = v := by
  have e := congrArg (fun f : sumBundle E ⟶ sumBundle E => (f.app i).atPt x v) (sum_total E)
  rw [sum_app,VB.sum_atPt,LinearMap.sum_apply] at e
  exact e

abbrev Upper (I : Type) [LT I] := {p : I × I // p.1 < p.2}

section
variable [LinearOrder I] (L : I → Leaf X)

abbrev crest (p : Upper I) : Leaf X := (L p.val.1).tensor (L p.val.2)

private theorem onto (h : Offers (Leaf.total L) H) :
    ∃ f : Leaf.total (crest L) ⟶ H, Surj f := by
  obtain ⟨g,s,k⟩ := h
  let inc := sumι (fun i => (L i).bundle)
  obtain ⟨f,z⟩ := descends (E := fun i => (crest L i).bundle)
    (fun p => (inc p.val.1).tensor (inc p.val.2) ≫ g)
  refine ⟨f, fun i x y => ?_⟩
  refine spans (V := fun j => ((L j).bundle.obj i).fiber x)
    (fun j => (L j).rank i x) (fun j => ((inc j).app i).atPt x) (summing _ i x)
    ((g.app i).atPt x) (s i x) (k i x) (LinearMap.range _) ?_ y
  intro j l e v w
  exact ⟨_, congrArg (fun t => (Hom.app t i).atPt x (v ⊗ₜ w)) (z ⟨(j,l),e⟩)⟩

theorem at_wedge (h : Offers (Leaf.total L) H)
    {s} (hs : Fintype.card (Upper I) = s) (r : H.Rank s) (D : Dia C) :
    r.chi D = ∑ p, (crest L p).exp D := by
  obtain ⟨f,g⟩ := onto L h
  have b := Leaf.total_rank (crest L) hs
  have : IsIso f := isIso _ fun i =>
    (g i).isIso (fun x => (b i x).trans (r i x).symm)
  rw [r.chi_iso b (asIso f).symm,Leaf.total_chi _ hs]

private def weave : I ⊕ Upper I ⊕ Upper I → I × I
  | .inl i => (i,i)
  | .inr (.inl p) => p.val
  | .inr (.inr p) => p.val.swap

private def rip (p : I × I) : I ⊕ Upper I ⊕ Upper I :=
  if h : p.1 < p.2 then .inr (.inl ⟨p,h⟩)
  else if h : p.2 < p.1 then .inr (.inr ⟨p.swap,h⟩)
  else .inl p.1

private def weaveEquiv : (I ⊕ Upper I ⊕ Upper I) ≃ I × I where
  toFun := weave
  invFun := rip
  left_inv := by
    rintro (i|p|p)
    · simp [weave,rip]
    · simp [weave,rip,p.property]
    · simp [weave,rip,p.property,p.property.not_gt]
  right_inv p := by
    rw [rip]; split
    · rfl
    · rename_i h
      split
      · rfl
      · rename_i k
        exact Prod.ext rfl (le_antisymm (not_lt.mp k) (not_lt.mp h))

theorem weave_pair {A : Type*} [AddCommMonoid A] (f : I → I → A) :
    ∑ p : I × I, f p.1 p.2 =
      (∑ i, f i i) + (∑ p : Upper I, (f p.val.1 p.val.2 + f p.val.2 p.val.1)) := by
  rw [← weaveEquiv.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type,Finset.sum_add_distrib]
  rfl

private theorem weave_sum {A : Type*} [AddCommMonoid A] (f : I → I → A)
    (symm : ∀ i j, f i j = f j i) :
    ∑ p : I × I, f p.1 p.2 = (∑ i, f i i) + 2 • ∑ p : Upper I, f p.val.1 p.val.2 := by
  rw [weave_pair,Finset.sum_add_distrib,two_smul ℕ]
  congr 1
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => symm _ _)

private theorem exp_twice (L : Leaf X) (D : Dia C) (m : ℕ) :
    ((L.tensor L).exp D).wt m = (2:ℚ)^m • (L.exp D).wt m := by
  rw [Leaf.exp,Leaf.exp, ← ((L.tensor L).rank.pure_c D).helix_fact,
    ← (L.rank.pure_c D).helix_fact,M.wt_scaleW,M.wt_scaleW,
    ((L.tensor L).rank.pure_c D).wt_helix,(L.rank.pure_c D).wt_helix]
  simp
  rw [_root_.ite_eq_right (by omega),_root_.ite_eq_right (by omega)]
  change _ • ((L.tensor L).c D)^m = _
  rw [Leaf.c_tensor,← two_smul ℚ,smul_pow,smul_comm]

private theorem split_case {r s} (e : G ≅ Leaf.total L)
    (hr : Fintype.card I = r) (hs : Fintype.card (Upper I) = s)
    (a : G.Rank r) (b : H.Rank s) (h : Offers G H)
    (D : Dia C) (m : ℕ) :
    ((a.tensor a).chi D).wt m - (2:ℚ) • (b.chi D).wt m =
      (2:ℚ)^m • (a.chi D).wt m := by
  let p : Split G r := ⟨I,L,hr,e⟩
  rw [(p.tensor p).chi,at_wedge L (h.iso e.symm) hs,p.chi]
  let f (i j) := ((L i).tensor (L j)).exp D
  have symm i j : f i j = f j i := by simp [f,Leaf.exp,Leaf.c_tensor,add_comm]
  change (∑ p : I × I, f p.1 p.2).wt _ - _ = _
  rw [weave_sum f symm,two_smul ℕ,M.wt_add,M.wt_add,two_smul ℚ]
  apply sub_eq_iff_eq_add.mpr
  congr 1
  change _ = _ • (∑ i, (L i).exp D).wt _
  rw [M.wt_sum,M.wt_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => exp_twice ..)

end

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Moves.wt {A B A' B' : M.Obj}
    {u : M A A'} {v : M B B'} {f : M A B} {g : M A' B'}
    (p : u.Moves v f g) (hu : u.Wt 0) (hv : v.Wt 0) (m : ℤ) :
    u.Moves v (f.wt m) (g.wt m) := by
  rw [M.Moves,← hv.wt_pre₀,← hu.wt_comp₀,p.eq]

theorem adams {r s} (a : G.Rank r) (b : H.Rank s)
    (hs : Fintype.card (Upper (Fin r)) = s)
    (h : Offers G H) (D : Dia C) (m : ℕ) :
    ((a.tensor a).chi D).wt m - (2:ℚ) • (b.chi D).wt m =
      (2:ℚ)^m • (a.chi D).wt m := by
  obtain ⟨_,u,eu,⟨p⟩⟩ := a.splits D
  have w := (D.pure_step u).weight
  apply ((((a.tensor a).chi_pull u D).wt w w _).sub
    (((b.chi_pull u D).wt w w _).smul _)).left eu
    (((a.chi_pull u D).wt w w _).smul _)
  let e := (Fintype.equivFinOfCardEq p.len).symm
  exact split_case (p.l ∘ e) (p.iso ≪≫ sumReindex _ e) (Fintype.card_fin _) hs
    (a.pull u) (b.pull u) (h.pull u) D m

end Wing
end BSD.P6.PathMark.Character

end OAI.NumberTheory.BirchSwinnertonDyer
