module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Plying
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AtlanticHigh

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vertical


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Category Limits
open SharedCat Depth Shore

variable {C : Type*} [Category* C] [Abelian C]

namespace Spindle

variable {R : P2.Realization} (X : Shore R) (J : Air R ⥤ C)

abbrev gustIP : RCat R.W.tameA .G ⥤ IP C :=
  Air.ocean R ⋙ J ⋙ IP.const

abbrev tempest (R : P2.Realization) : L R ⥤ RCat R.W.tameA .G :=
  RCat.up _ (Regime.L_le _)

abbrev rainIP := flash (Air.lee J)

omit [Abelian C] in
lemma rain_eq : rainIP J = tempest R ⋙ gustIP J := rfl

section

variable {F G : RCat R.W.tameA .G}

def Under (k : ℤ) {U} (x : U ⟶ (gustIP J).obj F) : Prop :=
  x ≫ (gustIP J).map (F.mask (F.ge k)) = x

variable {J} {k : ℤ} {U : IP C}

omit [Abelian C] in
lemma Under.comp {x : U ⟶ (gustIP J).obj F} (h : Under J k x) (f : F ⟶ G)
    (m : f.mat.Allows k k) : Under J k (x ≫ (gustIP J).map f) := by
  unfold Under at *
  rw [← h, assoc,assoc,← Functor.map_comp, ← Functor.map_comp, assoc, ← Functor.map_comp,
      RCat.mask, assoc, assoc, (RCat.allows_iff_tail f).mp m]

variable [J.Additive]

lemma under_iff (x : U ⟶ (gustIP J).obj F) :
    Under J k x ↔ x ≫ (gustIP J).map (F.proj (F.lt k)) = 0 := by
  unfold Under
  constructor
  · intro h
    rw [← h,assoc,← Functor.map_comp, RCat.mask,assoc,
      RCat.incl_proj_zero _ _ _ (fun _ h => not_lt_of_ge h), comp_zero,Functor.map_zero,comp_zero]
  · intro h
    have z : x ≫ (gustIP J).map (F.mask (F.lt k)) = 0 := by
      rw [RCat.mask, Functor.map_comp, ← assoc,h,zero_comp]
    rw [← add_zero (_ ≫ _), ← z, ← Preadditive.comp_add, ← Functor.map_add,
        F.tail_head_add, (gustIP J).map_id,comp_id]

end

def spring (c : ℝ) :
    (tempest R).obj (X.LA c arch) ≅ (tempest R).obj X.B where
  hom := (tempest R).map (X.beta c)
  inv := (X.single.invBetaR c).toHom
  hom_inv_id := byLiteral (X.betaLA_inv c)
  inv_hom_id := byLiteral (X.inv_betaLA c)

abbrev headCut (c : ℝ) (k : ℤ) :=
  (X.LA c arch).proj ((X.LA c arch).lt k)

/-- The literal Laurent head at an integer depth, via inverse Beta in
the maximal regime. -/
abbrev comb (c : ℝ) (k : ℤ) :
    (rainIP J).obj X.B ⟶ (rainIP J).obj ((X.LA c arch).restr ((X.LA c arch).lt k)) :=
  (gustIP J).map (spring X c).inv ≫ (rainIP J).map (headCut X c k)


variable [J.Additive]

lemma comb_iff (c : ℝ) (k : ℤ) {U} (x : U ⟶ (rainIP J).obj X.B) :
    x ≫ comb X J c k = 0 ↔ x ≫ shadeIP X J k = x := by
  let z := x ≫ (gustIP J).map (spring X c).inv
  rw [comb, ← assoc]
  change z ≫ _ = 0 ↔ Under J k (F := (tempest R).obj X.B) x
  refine (under_iff (F := (tempest R).obj (X.LA c arch)) z).symm.trans ?_
  constructor
  · intro h
    have h := h.comp (spring X c).hom
      (Mat.Drop.allows (X.betaLA_drop c) (by simp))
    unfold z at h
    erw [assoc, ← Functor.map_comp,Iso.inv_hom_id,(gustIP J).map_id,comp_id] at h
    exact h
  · intro h
    exact h.comp (spring X c).inv (Mat.Drop.allows (X.invBetaLA_drop c) (by simp))

/-- At a high stage aligned at infinity this comb is the split
projection out of completed Γ from the high pole splitting. -/
def combSplit (c : ℝ) {a : Caps} (ha : (X.X c).High a)
    {k : ℤ} (hk : (k:ℝ) = -a arch) :
    Wide.Splitting ((rainIP J).map (X.embed c a ha (.refl _)))
      ((rainIP J).map (X.β c a) ≫ comb X J c k) := by
  have h : (rainIP J).map (X.beta c) ≫ (gustIP J).map (spring X c).inv = 𝟙 _ := by
    change (gustIP J).map (spring X c).hom ≫ _ = _
    erw [← Functor.map_comp,Iso.hom_inv_id]
    exact (gustIP J).map_id _
  erw [β_eq, comb, Functor.map_comp_assoc, ← assoc ((rainIP J).map (X.beta c)),
       h, id_comp, ← Functor.map_comp]
  exact ((X.sea c).highSingle (a := a) arch_mem (fun _ h => Finset.mem_singleton.mp h) ha
    (fun _ _ => rfl) hk).map _

variable (c : ℝ) {a : Caps} (ha : (X.X c).High a) {k : ℤ} (hk : (k:ℝ) = -a arch)

include ha hk

lemma comb_span :
    ∃ x y, x ≫ (rainIP J).map (X.β c a) + y ≫ (silk J X).see = 𝟙 _ := by
  let x := comb X J c k ≫ (combSplit X J c ha hk).s
  let z := 𝟙 _ - x ≫ (rainIP J).map (X.β c a)
  have h : z ≫ comb X J c k = 0 := by
    unfold z x
    rw [Preadditive.sub_comp, id_comp, assoc,assoc, Wide.Splitting.s_p, comp_id,sub_self]
  obtain ⟨y,w⟩ := see_exists X J z ((comb_iff ..).mp h)
  exact ⟨x,y,add_eq_of_eq_sub' w⟩

lemma comb_glue {U} (x : U ⟶ (rainIP J).obj (X.Γ c a))
    (h : (x ≫ (rainIP J).map (X.β c a)) ≫ shadeIP X J k = x ≫ (rainIP J).map (X.β c a)) :
    ∃ y, y ≫ (rainIP J).map (X.embed c a ha (.refl _)) = x := by
  have h := (comb_iff X J c k _).mpr h
  rw [assoc] at h
  exact ⟨_, (combSplit X J c ha hk).ses.isSES.lift_f _ h⟩

end Spindle

namespace Basin

open Rect Spindle

variable (B : Basin) (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)
variable (s : B.Rim)

lemma dense_paid (c : ℝ) {b : Caps} (hb : Support p.S b) (l : ℤ) :
    ∃ a k, B.paid p s c a ∧ (k:ℤ) ≤ l ∧ (k:ℝ) = -prolong a arch ∧ Below b (prolong a) := by
  obtain ⟨b,rfl⟩ := exists_prolong (S := p.S) b (by
    intro v h
    cases v with
    | finite q => exact hb q h
    | infinite _ => exact (h trivial).elim)
  obtain ⟨a,ha,le⟩ := (((B.back.rate p).eventually_high (B.play p s) c).and
    (Filter.eventually_ge_atTop b)).exists
  let k := min l ⌊-a p.arch⌋
  have h := (Wide.Bump.update (show a p.arch ≤ -(k:ℝ) from
    le_neg.mpr ((Int.cast_le.mpr (min_le_right ..)).trans (Int.floor_le _)))).le
  refine ⟨_,k,ha.mono h,min_le_left ..,?_,.of_le (prolong_le_prolong.mpr (le.trans h))⟩
  rw [show arch = p.arch.val from rfl,prolong_val]
  classical
  erw [Finsupp.update_apply, ite_eq_left rfl, neg_neg]

abbrev fellStage (c) (a : PVec p.cfg) :
    (B.strandJ J).obj ((B.yarn y s).Γ c (prolong a)) ⟶ (B.rimX J y).obj s :=
  (B.yarn y s).ι _ c (yarn_support a)

omit [J.Additive] in
lemma fellStage_i (c) (a : PVec p.cfg) :
    B.fellStage J y s c a ≫ (B.rimI J y).app s =
      (B.strandJ J).map ((B.yarn y s).β c (prolong a)) := by
  exact ι_merBetti (Air.lee J) (B.yarn y s) c (yarn_support a)

omit [J.Additive] in
lemma reach_fellStage {U} (x : Ind.yoneda.obj U ⟶ (B.rimX J y).obj s) (l : ℤ) :
    ∃ c a k, B.paid p s c a ∧ (k:ℤ) ≤ l ∧ (k:ℝ) = -prolong a arch ∧
      ∃ v, v ≫ B.fellStage J y s c a = x := by
  obtain ⟨⟨c,b,hb⟩,u,rfl⟩ := Ind.stage (colimit.isColimit
    ((B.yarn y s).bulgeDiagram (Air.lee J) p.S)) x
  obtain ⟨a,k,ha,le,e,i⟩ := B.dense_paid s c hb l
  refine ⟨c,a,k,ha,le,e,u ≫ (B.strandJ J).map ((B.yarn y s).raise (le_refl c) i),?_⟩
  rw [assoc]
  exact u ≫= ((B.yarn y s).raise_ι (Air.lee J) le_rfl i hb _)

lemma sections_fell (mono : ∀ s, Mono ((B.ply J y).app s)) :
    Seam (B.ply J y) (B.fringeLift J y) (B.rimI J y) (-B.tassel J y) := by
  refine Seam.of_app fun s => ?_
  rw [NatTrans.app_neg]
  refine principal ?_ ?_ ?_
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, fringeLift_tassel]
  · obtain ⟨a,k,ha,-,hk,-⟩ := B.dense_paid s 0 (yarn_support (p := p) 0) 0
    obtain ⟨x,z,h⟩ := comb_span (B.yarn y s) J 0 (B.yarn_high y ha) hk
    refine ⟨x ≫ B.fellStage J y s 0 a,z,?_⟩
    rw [assoc,fellStage_i]
    exact h
  intro U x z w
  obtain ⟨l,hl⟩ := see_bound (B.yarn y s) J z
  obtain ⟨c,a,k,ha,le,hk,v,rfl⟩ := B.reach_fellStage J y s x l
  rw [assoc, fellStage_i] at w
  obtain ⟨u,rfl⟩ := comb_glue (B.yarn y s) J c (B.yarn_high y ha) hk v (by
    erw [w,assoc]
    exact hl k le)
  refine ⟨u ≫ B.rimEnter J y ha, ?_⟩
  erw [assoc, enter_ply,rimEmbed,assoc]


end Basin

/-! ### Designated sequence -/

namespace Spindle

variable {R : P2.Realization} (J : Air R ⥤ C) [J.Additive]

def hopper (X : Shore R) (c) :
    (rainIP J).obj (X.LA c arch) ≅ (rainIP J).obj X.B :=
  (gustIP J).mapIso (spring X c)

variable {X Y Z : Calm R} (f : X ⟶ Y) (g : Y ⟶ Z) (c : ℝ)

omit [Abelian C] [J.Additive] in
lemma hopper_nat :
    (hopper J X.toShore c).hom ≫ (rainIP J).map f.carry.betti =
    (rainIP J).map ((f.sea c).localMap arch) ≫ (hopper J Y.toShore c).hom := by
  have h := congrArg (rainIP J).map (f.rep c).beta
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h

lemma fell_betti {e : Wide.ESES (f.app c) (g.app c)}
    (h : Wide.ESES.Tame R.W.tameA Place.sizeR (fun _ : Unit => 0) (fun _ => e)) :
    IsSES ((rainIP J).map f.carry.betti) ((rainIP J).map g.carry.betti) := by
  have w : Wide.Splitting ((f.sea c).localMap arch) ((g.sea c).localMap arch) :=
    Atlantic.ofSmooth_local_ses (hf := (f.wet c).lifts) (hg := (g.wet c).lifts) h
      (f.steady 0 id (.const ..) (.const _ c))
      (g.steady 0 id (.const ..) (.const _ c)) _
  exact (w.map (rainIP J)).ses.isSES.of_iso _ _ _ (hopper_nat J f c) (hopper_nat J g c)

end Spindle

namespace Basin

lemma rimB_SES (B : Basin) (J : Air B.R ⥤ C) [J.Additive]
    {p : Rect.Site} {Y Z U : Primary} (y : p.Admits Y) (z : p.Admits Z) (u : p.Admits U)
    {f : Y ⟶ Z} {g : Z ⟶ U} (h : Coeff.Designated f.hom g.hom) :
    IsSES (B.rimBMap J y z f) (B.rimBMap J z u g) := by
  refine IsSES.of_app fun s => ?_
  have hx := B.rock_valid (B.yarnRock s)
  exact Spindle.fell_betti J (hx.coeff f) (hx.coeff g) 0 (e := Ribbon.primary_eses hx h 0)
    (Ribbon.primary_eses_tame hx h 0 _)

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
