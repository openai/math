module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Skyline
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.TLow
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed
import OAI.AlgebraicGeometry.Langlands.Betti.An.AnLocal
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-! # Étale cohomology to T -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space Topology Function
local notation "Ab" => EtaleTheory.Ab

variable {X Y Z : Over (spec ℂ)} {A B D : Ab} {i j k : ℕ}
variable {U : Spc}

abbrev constSheaf (X : Spc) (A : Ab) := Sh.const etale X A
abbrev source (X : Spc) (A : Ab) := (constSheaf X A).psh.one

private lemma loc_tag (x : An X) : (tag x).loc = x.pt := by
  exact ((tag x).loc_eq _).trans ((ptMap_ofPoint x.val _).trans
    (congrArg _ ((ptSpec _).apply_symm_apply An.origin)))

section
variable [Concrete]

private lemma lc (s : (constSheaf U A).gammaObj) (p : etale.Pt U) :
    ∃ t ∈ 𝓝 p.loc, ∀ q : etale.Pt U, q.loc ∈ t → s.1 q = s.1 p := by
  obtain ⟨t,ht,h⟩ := (p.near_iff_loc {q | s.1 q = s.1 p}).mp
    ((Sh.const_mem_iff ..).mp s.2 p)
  exact ⟨t,ht,fun _ hq => h hq⟩

variable (X) in
lemma loc_const (s : (constSheaf X.left A).gammaObj) :
    IsLocallyConstant (Y := A) (fun x : An X => s.1 (tag x)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨t,ht,h⟩ := lc s (tag x)
  rw [loc_tag] at ht
  filter_upwards [An.continuous_pt.continuousAt ht] with y hy
  exact h (tag y) (by rw [loc_tag]; exact hy)

variable (X A) in
def skyAt : (source X.left A).Ob.Hom (T (An X) A) :=
  let a : (constSheaf X.left A).gammaObj →+ (An X → A) :=
    .mk' (fun s x => s.1 (tag x)) (fun _ _ => rfl)
  Cx.augment (T.fn.comp a) (fun s => (T.d_fn_zero _).mpr (loc_const X s))

variable (X A) in
def skyMap : (source X.left A).Hom (AT X A) where
  app u := skyAt (dom X u) A
  natural u f i s := by
    cases i with
    | succ i =>
      have e : s = 0 := rfl
      rw [e,map_zero,map_zero,map_zero,map_zero]
    | zero =>
      let j := inDom (dom X u) f
      change T.fn (A := A) (fun x => s.1 (tag (An.map j x))) =
        T.fn (fun x => s.1 ((tag x).map f))
      congr 1
      funext x
      rw [tag_map]
      rfl

variable (X)

private lemma sky_coeff (a : A →+ B) :
    (AT.coeff X a).comp (skyMap X A) =
    (skyMap X B).comp (Sh.constMap etale X.left a).psh.one := by
  ext U u (_|i) s
  · rfl
  · have e : s = 0 := rfl
    rw [e,map_zero,map_zero]

private lemma sky_pair (p : A →+ B →+ D) :
    (Sh.constPair etale X.left p).psh.one.Comm (AT.pair X p)
      (skyMap X A) (skyMap X B) (skyMap X D) := by
  intro _ _ i j _ e x y
  cases i with
  | succ i =>
    have h : x = 0 := rfl
    rw [h]
    simp
  | zero =>
    cases j with
    | succ j =>
      have h : y = 0 := rfl
      rw [h]
      simp
    | zero => cases e; rfl

variable [LocalAn] [IsScheme X.left]

/-- Comparison map for any constant coefficients. -/
def cmp (A i) : (constSheaf X.left A).H i →+ (T (An X) A).H i :=
  (AddEquiv.ofBijective _ (AT.enter_bijective X A i)).symm.toAddMonoidHom.comp
    ((skyMap X A).HH etale i)

lemma enter_cmp (A i x) :
    (AT X A).enter etale i (cmp X A i x) = (skyMap X A).HH etale i x :=
  (AddEquiv.ofBijective _ (AT.enter_bijective X A i)).apply_symm_apply _

lemma coeff_cmp (a : A →+ B) (i x) :
    (T.coeff _ a).H i (cmp X A i x) = cmp X B i ((Sh.constMap etale _ a).H i x) := by
  apply (AT.enter_bijective X B i).1
  change (AT X B).enter etale i ((AT.coeff X a).atX.H i _) = _
  rw [← Coeff.Hom.HH_enter,enter_cmp,enter_cmp,← AddMonoidHom.comp_apply,
    ← Coeff.Hom.comp_HH,sky_coeff,Coeff.Hom.comp_HH]
  rfl

lemma cmp_pair (p : A →+ B →+ D) (e : i+j=k) (x y) :
    cmp X D k ((Sh.constPair etale X.left p).cup e x y) =
      (T.pair _ p).H e (cmp X A i x) (cmp X B j y) := by
  apply (AT.enter_bijective X D k).1
  change _ = (AT X D).enter etale k ((AT.pair X p).atX.H e _ _)
  rw [Coeff.Pair.enter,enter_cmp,enter_cmp,enter_cmp]
  exact (sky_pair X p).cup etale e x y

lemma cmp_unit (A : Ab) (a : A) :
    cmp X A 0 ((constSheaf X.left A).enter ⟨fun _ => a,Sh.const_mem etale (𝟙 X.left) a⟩) = T.unit _ A a := by
  apply (AT.enter_bijective X A 0).1
  rw [enter_cmp]
  let s : (constSheaf X.left A).gammaObj := ⟨fun _ => a,Sh.const_mem etale (𝟙 X.left) a⟩
  exact (skyMap X A).HH_enter etale 0 ((source X.left A).Ob.cls s rfl)

lemma cmp_fn (s : (constSheaf X.left A).gammaObj) :
    (T (An X) A).H0 (cmp X A 0 ((constSheaf X.left A).enter s)) =
      T.fn (fun x => s.1 (tag x)) := by
  let b := (source X.left A).Ob.cls (i := 0) s rfl
  have e : cmp X A 0 ((constSheaf X.left A).enter s) =
      (skyMap X A).atX.H 0 b :=
    (AT.enter_bijective X A 0).1 ((enter_cmp ..).trans ((skyMap X A).HH_enter etale 0 b))
  rw [e]
  rfl

private lemma dom_cmp (u : U ⟶ X.left) [IsScheme (dom X u).left] (A i x) :
    (T.pull A (An.continuous (inDom X u))).H i (cmp X A i x) =
      cmp (dom X u) A i ((constSheaf X.left A).pullH u i x) := by
  apply (AT.enter_bijective (dom X u) A i).1
  erw [enter_cmp]
  exact ((AT X A).pullH_enter etale u i _).symm.trans <|
    (congrArg _ (enter_cmp ..)).trans ((skyMap X A).pullH etale u i x)

variable {X}

lemma pull_cmp (f : Y ⟶ X) [hy : IsScheme Y.left] (A i x) :
    (T.pull A (An.continuous f)).H i (cmp X A i x) =
      cmp Y A i ((constSheaf X.left A).pullH f.left i x) := by
  obtain ⟨U,_,v⟩ := Y
  obtain ⟨u,_,e⟩ := f
  change U ⟶ X.left at u
  have : u ≫ X.hom = v := e
  subst v
  have : IsScheme (dom X u).left := hy
  exact dom_cmp X u A i x

end

section conjugate

variable {f : Y.left ⟶ X.left} (w : f ≫ X.hom = Y.hom ≫ sp (starRingEnd ℂ))

private lemma antiDom (u : U ⟶ Y.left) (w : f ≫ X.hom = Y.hom ≫ sp (starRingEnd ℂ)) :
    𝟙 U ≫ (dom X (u ≫ f)).hom = (dom Y u).hom ≫ sp (starRingEnd ℂ) :=
  congrArg (u ≫ ·) w

private def mirror (A) : ((AT X A).pull f).Hom (AT Y A) :=
  { app := fun u => T.pull _ (An.continuous_anti (Y := dom X (u ≫ f)) (X := dom Y u)
      (𝟙 _) (antiDom u w))
    natural := by
      intro U V u v i x
      obtain ⟨x,rfl⟩ := T.surj (X := An (dom X (u ≫ f))) x
      change (T.pull _ (An.continuous (inDom (dom Y u) v))).f i _ =
        (T.pull _ _).f i ((T.pull _ (An.continuous (inDom (dom X (u ≫ f)) v))).f i _)
      rw [T.pull_q,T.pull_q,T.pull_q,T.pull_q]
      congr 1
      funext t; congr 1
      funext j
      change An.antiMap _ _ (An.map _ _) = An.map _ (An.antiMap _ _ _)
      apply An.hom_injective
      rw [An.hom_antiMap,An.hom_map,An.hom_map,An.hom_antiMap]
      rfl }

private lemma mirror_pull (A) :
    (mirror w A).atX.comp ((AT X A).ρ f) =
      T.pull A (An.continuous_anti f w) := by
  refine (T.pull_comp (An.continuous (inDom X f)) _).symm.trans ?_
  apply T.pull_congr
  intro y
  apply An.hom_injective
  rw [comp_apply,An.hom_map,An.hom_antiMap,An.hom_antiMap]
  rfl

variable [Concrete]

private lemma mirror_sky (A) :
    (mirror w A).comp ((skyMap X A).pull f) = skyMap Y A := by
  ext U u (_|i) s
  · let j : An (dom Y u) → An (dom X (u ≫ f)) := An.antiMap (𝟙 _) (antiDom u w)
    change T.fn (A := A) (fun x => s.1 (tag (j x))) = T.fn (fun x => s.1 (tag x))
    congr 1
    funext x
    have e : (tag (j x)).loc = (tag x).loc := by
      let t : (spec ℂ).Pt := (ptSpec _).symm An.origin
      rw [Site.Pt.loc_eq _ t,Site.Pt.loc_eq (tag x) (ptMap (sp (starRingEnd ℂ)) t)]
      change ptMap (An.antiMap _ _ _).hom _ = _
      rw [An.hom_antiMap,ptMap_comp]
      rfl
    obtain ⟨_,ht,h⟩ := lc (U := U) (A := A) s (tag x)
    exact h _ (e.symm ▸ mem_of_mem_nhds ht)
  · have e : s = 0 := rfl
    rw [e,map_zero,map_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma anti_cmp [LocalAn] [IsScheme X.left] [IsScheme Y.left] (A i x) :
    (T.pull A (An.continuous_anti f w)).H i (cmp X A i x) =
      cmp Y A i ((constSheaf X.left A).pullH f i x) := by
  apply (AT.enter_bijective Y A i).1
  rw [← mirror_pull]
  change (AT Y A).enter etale i ((((mirror w A).atX.comp ((AT X A).ρ f)).H i) _) = _
  rw [Cx.Hom.comp_H, AddMonoidHom.comp_apply,← Coeff.Hom.HH_enter,
    ← Coeff.pullH_enter,enter_cmp,enter_cmp,Coeff.Hom.pullH,
    ← AddMonoidHom.comp_apply, ← Coeff.Hom.comp_HH, mirror_sky]
  rfl

end conjugate
end OAI.AlgebraicGeometry.Langlands.Betti.Nest
