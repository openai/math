module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Right

/-!
# Realizing stable arrows on Betti

Use generator coordinates on both ends of a padded representative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z W : Obj} {p q r u v : Pad}

/-! ## Pad coordinates -/

def addPad (p) (X : Obj) : H X ⇒ᶜ (H (X ⟦ᵖ p⟧)).twist p.w := (line p).insert X

lemma addPad_pair (p X x) : addPad p X x = pair _ _ (gen p) x :=
  Line.insert_apply ..

lemma addPad_bij (p X) : Bijective (addPad p X) := (line p).insert_bij _

lemma see_addPad (p) (f : X ⟶ Y) (y) :
    see (L p ◁ f) (addPad p Y y) = addPad p X (see f y) :=
  (line p).insert_natural ..

lemma see_gather (a : Fuse r p u) (X x) :
    see (gather a X).hom (addPad u X x) = addPad r _ (addPad p X x) := by
  simp only [gather_hom,addPad_pair,see_comp,CM.comp_apply,see_pairR,see_merge,see_assoc_inv]

lemma addPad_grade (p) (X : Obj) :
    X.BQ.OfDeg (X ⟦ᵖ p⟧).BQ p.d (addPad p X) := (line p).insert_degree X

lemma addPad_part (p) (X : Obj) {i j} (e : j - p.d = i) (x) :
    addPad p X (proj X i x) = proj _ j (addPad p X x) := by
  rw [← e, proj_apply, proj_apply]
  exact ((addPad_grade p X).part ..).symm

lemma deg_addPad {i j} (e : j - p.d = i) {x} :
    (X ⟦ᵖ p⟧).BQ.Deg j (addPad p X x) ↔ X.BQ.Deg i x := by
  change proj _ j _ = _ ↔ proj X i x = x
  rw [← addPad_part _ _ e,(addPad_bij ..).1.eq_iff]

lemma pad_vanish {i j} (e : j - p.d = i) (h : X.BQ.Vanishes i) :
    (X ⟦ᵖ p⟧).BQ.Vanishes j := by
  intro z hz
  obtain ⟨x,rfl⟩ := (addPad_bij p X).2 z
  rw [h ((deg_addPad e).mp hz),map_zero]

/-! ## Pull -/

private lemma transfer (p q : Pad) :
    ∃ m : (X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) →+ H Y ⇒ᶜ (H X).twist (q.w - p.w),
      ∀ f y, addPad p X (m f y) = see f (addPad q Y y) := by
  let k := (addPad p X).rise (q.w-p.w) q.w (by omega)
  have hk : Bijective k := addPad_bij ..
  obtain ⟨l,e,-⟩ := CM.inv_exists hk
  refine ⟨AddMonoidHom.mk' (fun f => l ⊚ (see f).twist q.w ⊚ addPad q Y)
    (by intros; ext; simp), fun f y => DFunLike.congr_fun e _⟩

private lemma pull_exists :
    ∃ m : (X ⟶ˢ Y) →+ (Y.BQ →ₗ[ℚ] X.BQ),
      ∀ {p q} (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) y, addPad p X (m (stamp f) y) = see f (addPad q Y y) := by
  choose m hm using transfer (X := X) (Y := Y)
  let n (p q : Pad) : (X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) →+ (Y.BQ →ₗ[ℚ] X.BQ) :=
    (AddMonoidHom.mk' CM.lin (fun _ _ => rfl)).comp (m p q)
  obtain ⟨k,hk⟩ := lift (fun {p q} => n p q) (by
    intro p q u v r a b f
    ext y
    change m u v _ y = m p q _ y
    apply (addPad_bij u X).1
    rw [hm]
    apply (see_bij (gather a X).hom).1
    rw [← CM.comp_apply,← see_comp,up_def,hom_migrate,see_comp,CM.comp_apply,
      see_gather,see_gather,hm,see_addPad])
  exact ⟨k, fun {p q} f y => by rw [hk]; exact hm p q f y⟩

@[no_expose] def pull : (X ⟶ˢ Y) →+ (Y.BQ →ₗ[ℚ] X.BQ) := pull_exists.choose

lemma pull_stamp (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (y) :
    addPad p X (pull (stamp f) y) = see f (addPad q Y y) :=
  pull_exists.choose_spec f y

lemma pull_seq (x : X ⟶ˢ Y) (y : Y ⟶ˢ Z) (z) :
    pull (x ≫ˢ y) z = pull x (pull y z) := by
  refine induction₂ x y ?_ ?_ ?_
  · intro p q r f g
    apply (addPad_bij p X).1
    rw [stamp_seq,pull_stamp,pull_stamp,pull_stamp,see_comp,CM.comp_apply]
  · intro _ _ _ h k
    rw [add_seq,map_add,map_add,LinearMap.add_apply,h,k,LinearMap.add_apply]
  · intro _ _ _ h k
    rw [seq_add,map_add,map_add,LinearMap.add_apply,h,k,LinearMap.add_apply,map_add]

lemma pull_carry {i} (f : X.Hom Y i) (y) : pull (carry f) y = f.BQ y := by
  rw [carry_eq 0 i (zero_add _)]
  apply (addPad_bij (Pad.shift 0) X).1
  rw [pull_stamp]
  exact put_box_seen _ _ _

lemma pull_eff (f : X ⟶ Y) (y) : pull (eff f) y = see f y := by
  apply (addPad_bij 0 X).1
  rw [eff_eq _ 0,pull_stamp,see_addPad]

lemma equivariant {d} {x : X ⟶ˢ Y} (h : Pure d x) :
    (H Y).HomQ ((H X).twist d.2) (pull x) := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr h
  obtain ⟨m,hm⟩ := transfer (X := X) (Y := Y) p q
  have : pull (stamp f) = (m f).lin := by
    ext y
    apply (addPad_bij p X).1
    rw [pull_stamp]
    exact (hm f y).symm
  rw [this]
  exact (m f).hom

lemma pull_grade {d} {x : X ⟶ˢ Y} (h : Pure d x) :
    Y.BQ.OfDeg X.BQ d.1 (pull x) := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr h
  intro j y hy
  have hg := see_grade f (addPad_grade q Y hy)
  rw [← pull_stamp] at hg
  exact (deg_addPad (add_sub_assoc ..)).mp hg

lemma addPad_assoc (p) (X Z : Obj) (x z) :
    see (α_ (L p) X Z).hom (addPad p (X ⊗ Z) (pair X Z x z)) =
      pair _ _ (addPad p X x) z := by rw [addPad_pair,see_assoc,addPad_pair]

lemma beta (x : X ⟶ˢ Y) (Z) (y z) :
    pull (right Z x) (pair Y Z y z) = pair X Z (pull x y) z := by
  refine induction x ?_ ?_
  · intro p q f
    apply (addPad_bij p _).1
    apply (see_bij (α_ _ _ _).hom).1
    rw [right_stamp,pull_stamp,addPad_assoc,pull_stamp,
      ← CM.comp_apply,← see_comp,tail_def,hom_migrate,
      see_comp,CM.comp_apply,addPad_assoc,see_pairR]
  · intro _ _ h k
    simp only [map_add,LinearMap.add_apply,h,k]

lemma ghost_stamp (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :
    pull (stamp f) = 0 ↔ see f = 0 := by
  constructor
  · intro h
    ext y
    obtain ⟨y,rfl⟩ := (addPad_bij q Y).2 y
    rw [← pull_stamp,h,LinearMap.zero_apply,map_zero,CM.zero_apply]
  · intro h
    ext y
    apply (addPad_bij p X).1
    rw [pull_stamp,h,CM.zero_apply,LinearMap.zero_apply,map_zero]

lemma bij_stamp (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :
    Bijective (pull (stamp f)) ↔ Bijective (see f) := by
  have e : addPad p X ∘ pull (stamp f) = see f ∘ addPad q Y := funext (pull_stamp f)
  rw [← (addPad_bij p X).of_comp_iff',e,(addPad_bij q Y).of_comp_iff]

/-! ## Consequences -/

lemma isoS {d} {x : X ⟶ˢ Y} (h : Pure d x) (b : Bijective (pull x)) :
    ∃ y, Pure (-d) y ∧ (x ≫ˢ y = carry X.id) ∧ (y ≫ˢ x = carry Y.id) := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr h
  have := see_iso ((bij_stamp _).mp b)
  rw [neg_sub]
  exact ⟨stamp (inv f),pure _,
    by rw [stamp_seq,IsIso.hom_inv_id,carry_id,eff_id _ p],
    by rw [stamp_seq,IsIso.inv_hom_id,carry_id,eff_id _ q]⟩

lemma padIso (p : Pad) (e : Y ≅ X ⟦ᵖ p⟧) :
    ∃ x : Y ⟶ˢ X, Pure p.pt x ∧ Bijective (pull x) := by
  obtain ⟨i⟩ := zero_iso
  let t : Y ⟦ᵖ 0⟧ ≅ X ⟦ᵖ p⟧ := whiskerRightIso i Y ≪≫ λ_ _ ≪≫ e
  refine ⟨stamp t.hom,?_,(bij_stamp _).mpr (see_bij _)⟩
  simpa only [Pad.pt_zero,sub_zero] using pure t.hom

lemma padS (X : Obj) (d : Grid) (h : 0 ≤ d.2) :
    ∃ Y, ∃ x : Y ⟶ˢ X, Pure d x ∧ Bijective (pull x) :=
  ⟨_,padIso ⟨d,h⟩ (Iso.refl _)⟩

lemma pure_eff (f : X ⟶ Y) : Pure 0 (eff f) := by
  rw [eff_eq _ 0]
  simpa only [sub_self] using pure (L 0 ◁ f)

lemma gmS : ∃ x : Gm ⟶ˢ 𝟙_ Obj, Pure (1,1) x ∧ pull x ≠ 0 := by
  obtain ⟨e⟩ := seed_iso
  obtain ⟨x,h,b⟩ := padIso seedPad (e.symm ≪≫ (ρ_ _).symm)
  refine ⟨eff seed.proj ≫ˢ x,?_,fun hm => ?_⟩
  · simpa only [zero_add] using! pure_seq (pure_eff seed.proj) h
  apply one_ne_zero (α := ℚ)
  apply QP.trivial_bqOne.1
  apply b.1
  apply seed.inj
  simp only [← pull_eff, ← pull_seq,hm,LinearMap.zero_apply]

lemma gapS {d} {x : X ⟶ˢ Y} (h : Pure d x) (z : pull x = 0)
    (k : ∀ i, ¬ Y.BQ.Vanishes i → X.BQ.Vanishes (i+d.1-1)) : x = 0 := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr h
  suffices f = 0 by rw [this,map_zero]
  apply gap ((ghost_stamp _).mp z)
  intro j hj
  exact pad_vanish (by rw [Prod.fst_sub]; unfold Pad.d; omega)
    (k (j-q.d) (mt (pad_vanish rfl) hj))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
