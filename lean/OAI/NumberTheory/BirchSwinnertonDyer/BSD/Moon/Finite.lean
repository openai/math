module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geometric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExactDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unitor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom

/-! Preservation of cofiniteness by tensor. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate
open Limits

variable {X : Land} {p : Nat.Primes}

private theorem zero_constant (M : Type) [AddCommGroup M] [Subsingleton M] :
    IsZero (constant X M) := by
  rw [isZero_iff]
  intro x
  rw [DG.acyclic_iff]
  have : Subsingleton ((constant X M).stalk x) := ‹Subsingleton M›
  intro y
  obtain ⟨y,h,rfl⟩ := DG.exists_cl _ y
  simp [Subsingleton.elim y 0]

private theorem constant_ses {M N R : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup R]
    (f : M →+ N) (g : N →+ R) (i : Function.Injective f) (h : Function.Exact f g)
    (j : Function.Surjective g) :
    (constant.map X f).SES (constant.map X g) :=
  ⟨constant.closed_map .., constant.closed_map .., fun _ => i, fun _ => h, fun _ => j⟩

private theorem constant_ind {P : Box X → Prop}
    (zero : ∀ A, IsZero A → P A)
    (unit : P (U p X))
    (ext : ∀ {A B C} {f : A ⟶ B} {g : B ⟶ C} {h}, Triangle f g h → P A → P C → P B)
    {M : Type} [AddCommGroup M] (hm : Cofin p M) (d : Divisible M) :
    P (constant X M) := by
  refine Cofin.div_induction (fun M [_] => P (constant X M))
    (fun M _ _ => zero _ (zero_constant M)) ?_ hm d
  intro M N _ _ f g i h j _ _ m
  exact ext (constant_ses f g i h j).triangle m unit

private theorem fold_single (D : DG) (d : D.Single 0) (b : D.BddBelow) :
    ∃ f : constant X D ⟶ const X D b, Deg 0 f ∧ IsIso f := by
  let u : (DG.single D).Hom D := DG.Hom.mkZero (AddMonoidHom.id _)
    (by
      intro i x dx
      by_cases h : i = 0
      · subst i; exact d x
      rw [(DG.single_single D 0).vanishes h dx,map_zero]
      exact D.deg_zero _)
    (fun x => (d.d x))
  have bs : (DG.single D).BddBelow := ⟨_,(DG.single_single D 0).ge⟩
  let v := const.map X bs b (DG.iHom.ofHom u)
  have cv : v.Closed 0 :=
    ⟨(const.map X bs b).deg₀ (DG.iHom.deg_ofHom u), (const.map X bs b).cycle (DG.iHom.cycle_ofHom u)⟩
  exact ⟨dcl v,cv.deg_dcl,(cv.qi_of_bij (fun _ => Function.bijective_id)).iso⟩

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
variable (P : Box (spec K) → Prop)
variable {A : Box (spec K)} {x : (spec K).Pt}

theorem ac_div_induction
    (zero : ∀ A, IsZero A → P A)
    (unit : P (U p _))
    (iso : ∀ {A B} (f : A ⟶ B), Deg 0 f → IsIso f → P A → P B)
    (ext : ∀ {A B C} {f : A ⟶ B} {g : B ⟶ C} {h}, Triangle f g h → P A → P C → P B)
    (ha : Cofin p (A.stalk x).H) (sa : (A.stalk x).H.Single 0) (da : Divisible (A.stalk x).H) :
    P A := by
  obtain ⟨f,df,hf⟩ := ac_split x A
  obtain ⟨g,dg,hg⟩ := fold_single (X:=spec K) _ sa (A.cohom_tail x)
  exact iso f df hf (iso g dg hg (constant_ind zero unit ext ha da))

theorem ac_cofin_induction
    (zero : ∀ A, IsZero A → P A)
    (unit : P (U p _))
    (iso : ∀ {A B}, (A ≅ B) → P A → P B)
    (ext : ∀ {A B C} {f : A ⟶ B} {g : B ⟶ C} {h}, Triangle f g h → P A → P C → P B)
    (ker : ∀ {A B C} {f : A ⟶ B} {g : B ⟶ C} {h}, Triangle f g h → P B → P C → P A)
    (ha : Cofin p (A.stalk x).H) : P A := by
  obtain ⟨e⟩ := ac_cofin_fold x A ha
  refine iso e.symm (ha.resolve ?_)
  intro M N _ _ f g i h j m d n d'
  exact ker (constant_ses f g i h j).triangle (constant_ind zero unit ext m d)
    (constant_ind zero unit ext n d')

private theorem div_ext {M N R : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup R]
    (f : M →+ N) (g : N →+ R) (h : Function.Exact f g) (s : Function.Surjective g)
    (d : Divisible M) (e : Divisible R) :
    Divisible N := by
  intro n hn y
  obtain ⟨z,t⟩ := e n hn (g y)
  obtain ⟨w,rfl⟩ := s z
  dsimp only at t
  obtain ⟨x,hx⟩ := (h (y - n • w)).mp (by rw [map_sub,map_nsmul,t,sub_self])
  obtain ⟨x,rfl⟩ := d n hn x
  exact ⟨f x + w, by dsimp only at hx ⊢; rw [smul_add,← map_nsmul,hx,sub_add_cancel]⟩

private theorem sd_ext {D E F : DG} {f : D.Hom E} {g : E.Hom F} {h : F.Hom D 1}
    (s : DG.LES f g h) {i} (d : D.Single i ∧ Divisible D) (e : F.Single i ∧ Divisible F) :
    E.Single i ∧ Divisible E := by
  constructor
  · intro y
    obtain ⟨x,hx⟩ := (s.middle (E.part i y - y)).mp
      (by rw [map_sub,← g.graded.part,(e.1 _).eq,sub_self])
    have : f x = 0 := by
      nth_rw 1 [← (f.deg₀ (d.1 x)).eq]
      rw [hx,map_sub,(E.deg_part _ _).eq,sub_self]
    exact sub_eq_zero.mp (hx.symm.trans this)
  · refine div_ext f.toAddMonoidHom g.toAddMonoidHom s.middle ?_ d.2 e.2
    intro z
    exact (s.right z).mp (d.1.vanishes (by omega) (h.deg (e.1 z)))

private theorem tensor_zero (p : Nat.Primes) (A B : Box X) (za : IsZero A) (x : X.Pt) :
    Subsingleton ((A ⊙[p] B).stalk x).H := by
  have h : IsZero (A ⊙[p] B) := by
    rw [IsZero.iff_id_eq_zero,← whiskerRight_id,za.eq_of_tgt (𝟙 A) 0,map_zero]
  exact (isZero_iff.mp h x).subsingleton

private theorem ac_cofin_tensor (B : Box (spec K))
    (ha : Cofin p (A.stalk x).H) (hb : Cofin p (B.stalk x).H) :
    Cofin p ((A ⊙[p] B).stalk x).H := by
  refine ac_cofin_induction (fun A => Cofin p ((A ⊙[p] B).stalk x).H) ?_ ?_ ?_ ?_ ?_ ha
  · intro N z
    have := tensor_zero p _ B z x
    exact Cofin.of_subsingleton
  · have := isIso_leftUnitor (primary_pt B hb.primary)
    exact hb.of_injective (bij_Hmap (leftUnitor p B) x).1
  · exact fun e h => h.of_surjective (bij_Hmap (e.hom ▷[p] B) x).2
  · intro _ _ _ _ _ _ s a c
    exact Cofin.of_exact ((s.whiskerRight p B).hAt x).middle a c
  · intro _ _ _ _ _ _ s b c
    exact Cofin.of_exact ((s.whiskerRight p B).hAt x).left c b

private theorem sd_iso {A B : Box X} {x : X.Pt} {f : A ⟶ B} {i}
    (df : Deg 0 f) [IsIso f] (h : (A.stalk x).H.Single i ∧ Divisible (A.stalk x).H) :
    (B.stalk x).H.Single i ∧ Divisible (B.stalk x).H :=
  ⟨h.1.of_surjective _ (df.bij_hAt x).2,h.2.of_surjective (df.bij_hAt x).2⟩

private theorem ac_sd_tensor (B : Box (spec K)) {i}
    (ha : Cofin p (A.stalk x).H) (sa : (A.stalk x).H.Single 0) (da : Divisible (A.stalk x).H)
    (hb : primary p (B.stalk x).H) (sb : (B.stalk x).H.Single i) (db : Divisible (B.stalk x).H) :
    ((A ⊙[p] B).stalk x).H.Single i ∧ Divisible ((A ⊙[p] B).stalk x).H := by
  refine ac_div_induction (fun A =>
    ((A ⊙[p] B).stalk x).H.Single i ∧ Divisible ((A ⊙[p] B).stalk x).H) ?_ ?_ ?_ ?_ ha sa da
  · intro N z
    have := tensor_zero p _ B z x
    exact ⟨fun _ => Subsingleton.elim ..,fun _ _ _ => ⟨0,Subsingleton.elim ..⟩⟩
  · have := isIso_leftUnitor (primary_pt B hb)
    exact sd_iso deg_leftUnitor.inv₀ ⟨sb,db⟩
  · intro _ _ f d e
    exact sd_iso (d.whiskerRight p B)
  · intro _ _ _ _ _ _ s
    exact sd_ext ((s.whiskerRight p B).hAt x)

variable {A B : Box X} {x : X.Pt}

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cofin.tensor
    (ha : Cofin p (A.stalk x).H) (hb : Cofin p (B.stalk x).H) :
    Cofin p ((A ⊙[p] B).stalk x).H :=
  ac_cofin_tensor (A:=pull x.asArrow A) (x:=center x.color) (pull x.asArrow B) ha hb

theorem sd_tensor {i}
    (ha : Cofin p (A.stalk x).H) (sa : (A.stalk x).H.Single 0) (da : Divisible (A.stalk x).H)
    (hb : primary p (B.stalk x).H) (sb : (B.stalk x).H.Single i) (db : Divisible (B.stalk x).H) :
    ((A ⊙[p] B).stalk x).H.Single i ∧ Divisible ((A ⊙[p] B).stalk x).H :=
  ac_sd_tensor (A:=pull x.asArrow A) (x:=center x.color) (pull x.asArrow B) ha sa da hb sb db

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
