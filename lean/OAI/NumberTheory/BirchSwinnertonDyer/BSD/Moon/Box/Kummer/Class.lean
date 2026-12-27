module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.KummerFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Ribbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Reflect

/-!
# A first Chern class; low-degree Kummer theory

With p invertible, compose the Bockstein from ℚₚ/ℤₚ to ℤ
with the degree-one class of a line bundle in the unit sheaf.
In the derived category this composite factors uniquely through
the sheaf of p-power roots of unity. The resulting degree-two map
is the Chern class `first`.
-/

/-!
## Low-degree Kummer theory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate Modular.Auto
variable {X Y Z : Land} {p : Nat.Primes} {v : X.Inv p} {n : ℕ}
variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
open Preadditive

/-- No degree-two Gm cohomology. -/
def BrauerZero (X : Land) : Prop := ∀ z : constant X ℤ ⟶ Gm X, Deg 2 z → z = 0

lemma gm_zero_divides {f : X ⟶ spec K} (v : (spec K).Inv p) (h : Ribbon f)
    (n : ℕ) {a : constant X ℤ ⟶ Gm X} (da : Deg 0 a) :
    ∃ b, a = p.val ^ n • b := by
  obtain ⟨s,d,c,rfl⟩ := exists_resolved da
  obtain ⟨u,r⟩ := (single_Gm X).exists_embed_sec (𝟙 _) d c
  obtain ⟨t,e⟩ := h.unit _ (Fr.ac_unit v n) (gmUnit _ u)
  obtain ⟨b,rfl⟩ := (gmUnit_bij (.id X)).2 t
  rw [←gmUnit_nsmul] at e
  cases (gmUnit_bij (.id X)).1 e
  have cs := closed_single (constant_rawSingle X ℤ) (single_Gm X) (fromInt b)
  refine ⟨dcl (fromInt b),?_⟩
  rw [← cancel_mono (dcl (Gm X).embed),resolved_embed,nsmul_comp,
    ← (Gm X).closed_embed.dcl_comp cs,
    ← dcl_nsmul ((Gm X).closed_embed.comp cs).cyc]
  congr 1
  apply bijective_atOne.1
  rw [atOne_fromInt,map_nsmul,atOne_comp,atOne_fromInt,← map_nsmul]
  exact (sec.ext r).symm

namespace Fr

variable (s : Fr v n)

lemma one_pic {a : constant X ℤ ⟶ Cyc p n X} (da : Deg 1 a) :
    ∃ L, Killed p n L ∧ hue L = a ≫ dcl s.unit := by
  have t := s.ses.triangle
  obtain ⟨L,e⟩ := hue_surj (da.comp t.df)
  refine ⟨L, (hue_injective X) ?_,e⟩
  rw [map_zero,map_nsmul,e, ← Category.comp_id (a ≫ _), ← comp_nsmul,
    ← dcl_mul, Category.assoc,t.middle.zero,Limits.comp_zero]

lemma one_exists {L : X.Pic} (k : Killed p n L) :
    ∃ a, Deg 1 a ∧ a ≫ dcl s.unit = hue L :=
  s.ses.triangle.middle.lift_deg s.ses.triangle.df (deg_hue L) (by
    rw [dcl_mul,comp_nsmul,Category.comp_id,← map_nsmul,k.eq,map_zero])

lemma one_inj {f : X ⟶ spec K} (v₀ : (spec K).Inv p) (h : Ribbon f)
    {a b : constant X ℤ ⟶ Cyc p n X} (da : Deg 1 a) (db : Deg 1 b)
    (e : a ≫ dcl s.unit = b ≫ dcl s.unit) : a = b := by
  have t := s.ses.triangle
  obtain ⟨c,dc,r⟩ := t.left.lift_deg t.dh (da.sub db) (by rw [sub_comp,e,sub_self])
  obtain ⟨d,rfl⟩ := gm_zero_divides v₀ h n dc
  rw [show p.val ^ n • d = d ≫ dcl (p.val ^ n • rid (Gm X)) by
    rw [dcl_mul,comp_nsmul,Category.comp_id],
    Category.assoc,t.right.zero,Limits.comp_zero] at r
  exact sub_eq_zero.mp r.symm

include s in
lemma two_zero (h : BrauerZero X) (d : ∀ L : X.Pic, ∃ M, p.val ^ n • M = L)
    (a : constant X ℤ ⟶ Cyc p n X) (da : Deg 2 a) : a = 0 := by
  have t := s.ses.triangle
  obtain ⟨c,dc,rfl⟩ := t.left.lift_deg t.dh da (h _ (da.comp t.df))
  obtain ⟨L,rfl⟩ := hue_surj dc
  obtain ⟨M,rfl⟩ := d L
  rw [map_nsmul,← Category.comp_id (hue M), ← comp_nsmul,
    ← dcl_mul, Category.assoc,t.right.zero,Limits.comp_zero]

lemma pull_pull (f : Y ⟶ X) (g : Z ⟶ Y) :
    (s.pull f).pull g = s.pull (g ≫ f) := rfl

lemma one_nat (f : Y ⟶ X) {L : X.Pic} {a}
    (e : a ≫ dcl s.unit = hue L) :
    pb f a ≫ dcl (s.pull f).unit = hue (f.pic L) := by
  rw [← pb_unit,← Category.assoc,← pb_comp,e,pb_hue]

end Fr

lemma fiber_one_impl {f : X ⟶ Y} {x : spec K ⟶ Y} {i : Z ⟶ X} {g : Z ⟶ spec K}
    (vy : Y.Inv p) (h : Ribbon f) (sq : PB i g f x)
    (n : ℕ) (z : constant Z ℤ ⟶ Cyc p n Z) (dz : Deg 1 z) :
    ∃ (Y₁ : Land) (d : spec K ⟶ Y₁) (b : Y₁ ⟶ Y), Et b ∧ d ≫ b = x ∧
      ∃ (X₁ : Land) (a : X₁ ⟶ X) (f₁ : X₁ ⟶ Y₁), PB a f₁ f b ∧
        ∃ r : Z ⟶ X₁, r ≫ a = i ∧ r ≫ f₁ = g ≫ d ∧
          ∃ z₁ : constant X₁ ℤ ⟶ Cyc p n X₁, Deg 1 z₁ ∧ pb r z₁ = z := by
  have v₀ := vy.pull x
  obtain ⟨_,b,hb,⟨d,rfl⟩,⟨t⟩⟩ := Fr.exists_at vy n x
  obtain ⟨_,a,f₁,r,P,Q,rfl⟩ := AffineLift.factor sq d b rfl hb
  let s := t.pull f₁
  obtain ⟨L,e,col⟩ := (s.pull r).one_pic dz
  obtain ⟨_,_,a',_,b',_,r',hb',P',Q',rfl,rfl,M,w,w'⟩ :=
    (h.bc P).root Q _ (Fr.ac_unit v₀ n) 0 L (by rw [map_zero]; exact e)
  rw [map_zero] at w
  obtain ⟨u,du,cu⟩ := (s.pull a').one_exists (L := M) w
  refine ⟨_,_,_,hb'.comp hb,rfl,_,_,_,P'.paste_horiz P,_,rfl,Q'.w,u,du,?_⟩
  apply ((s.pull a').pull r').one_inj v₀ (h.bc sq) (du.pb r') dz
  rw [(s.pull a').one_nat r' cu,w']
  exact col

end Box.Kummer
end BSD.Moon

/-!
## First Chern classes
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Preadditive Land Plate Modular.Auto
variable {X Y : Land} {p : Nat.Primes} (v : X.Inv p)

lemma root_bij {A : Box X} (h : Primary p A) :
    Function.Bijective (post (A := A) (dcl (rootMap v))) := by
  apply CoreIso.post_bijective _ h
  refine CoreIso.of_monic (closed_rootMap v) (rootMap_monic v)
    (rawPrimary_Tate _ _) (IsDivMod.of_surjective ?_) (fun x a => (rootMap_range v x a).mpr)
  intro x a
  obtain ⟨b,e⟩ := gm_divisible v 1 x a
  rw [pow_one] at e
  exact ⟨b,e⟩

def first : X.Pic →+ (U p X ⟶ Tate v 1) :=
  (AddEquiv.ofBijective _ (root_bij v (primary_U p X))).symm.toAddMonoidHom.comp
    ((Box.pre (bock p X)).comp hue)

lemma first_root (L) : first v L ≫ dcl (rootMap v) = bock p X ≫ hue L :=
  (AddEquiv.ofBijective _ (root_bij v (primary_U p X))).apply_symm_apply _

lemma deg_first (L) : Deg 2 (first v L) := by
  have h : Deg 2 (first v L ≫ dcl (rootMap v)) := by
    rw [first_root]; exact (deg_bock ..).comp (deg_hue L)
  exact (root_bij v (primary_U p X)).1 (by
    rw [post_apply, post_apply, ← (closed_rootMap v).deg_dcl.comp_part₀]
    exact h)

lemma pb_first (f : Y ⟶ X) (L) :
    pb f (first v L) = first (v.pull f) (f.pic L) := by
  apply (root_bij (v.pull f) (primary_U p Y)).1
  have e : pb f (dcl (rootMap v)) ≫ dcl (gmMap f) = dcl (rootMap (v.pull f)) := by
    rw [pb_dcl f (closed_rootMap v).cyc,
      ← (closed_gmMap f).dcl_comp ((closed_rootMap v).rp f),rootMap_nat]
  rw [post_apply,post_apply, first_root,← e,← Category.assoc,← pb_comp,first_root,
    pb_comp,pb_bock,Category.assoc,pb_hue]

lemma tip_first (L) (n) :
    (dcl (tip p n X) ≫ first v L) ≫ dcl (rootMap v) = (finite_ses p n X).δ ≫ hue L := by
  rw [Category.assoc,first_root,← Category.assoc,tip_bock]

lemma tip_zero {L} {n} (h : dcl (tip p n X) ≫ first v L = 0) :
    ∃ M, L = p.val ^ n • M := by
  have t := (finite_ses p n X).triangle
  obtain ⟨s,d,e⟩ := t.left.desc_deg t.df (deg_hue L) (by
    rw [← tip_first v,h,Limits.zero_comp])
  obtain ⟨M,rfl⟩ := hue_surj d
  exact ⟨M,hue_injective X (by rw [←e,dcl_mul,nsmul_comp,Category.id_comp,map_nsmul])⟩

lemma div_first (L) (n : ℕ) (h : ∃ t, first v L = p.val ^ n • t) :
    ∃ M, L = p.val ^ n • M := by
  obtain ⟨t,e⟩ := h
  apply tip_zero v
  rw [e,comp_nsmul,← Category.id_comp (_ ≫ t), ← nsmul_comp,
    cyc_killed_id,Limits.zero_comp]

lemma dart_zero
    (vanish : ∀ t : constant X ℤ ⟶ Tate v 1, Deg 1 t → t = 0)
    {L} {n} (h : dart p X (PMod.gen n) ≫ first v L = 0) :
    ∃ M, L = p.val ^ n • M := by
  apply tip_zero v
  rw [dart_gen,Category.assoc] at h
  have t := (finite_ses p n X).triangle
  obtain ⟨z,d,e⟩ := t.right.desc_deg t.dh ((closed_tip ..).deg_dcl.comp (deg_first ..)) h
  rw [← e,vanish z d,Limits.comp_zero]

/-- A torsion class in H² of Tate coefficients, when H² of units
vanishes, is a Chern class evaluated on a constant argument. -/
lemma exists_dart (h : BrauerZero X) {n}
    {z : constant X ℤ ⟶ Tate v 1} (d : Deg 2 z) (k : Killed p n z) :
    ∃ L, dart p X (PMod.gen n) ≫ first v L = z := by
  have t := (finite_ses p n X).triangle
  obtain ⟨u,du,rfl⟩ := t.middle.desc_deg t.dg d (by
    rw [dcl_mul,nsmul_comp,Category.id_comp]; exact k)
  obtain ⟨a,da,e⟩ := t.right.desc_deg t.dh (du.comp (closed_rootMap v).deg_dcl)
    (h _ (t.dg.comp (du.comp (closed_rootMap v).deg_dcl)))
  obtain ⟨L,rfl⟩ := hue_surj da
  have eu : dcl (tip p n X) ≫ first v L = u :=
    (root_bij v (rawPrimary_Cyc p n X).primary).1 ((tip_first ..).trans e)
  exact ⟨L,by rw [dart_gen,Category.assoc,eu]⟩

end Box.Kummer
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
