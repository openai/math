module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CupVP

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# The slot Chinese remainder sequence

The number of markers is fixed but the places can move within the family.
The quotients are taken at the final cap; we can introduce that cap already
for an intermediate single-place step because changes away from the marker
are invertible. This also exhibits the single-bump slot sequences mapping
to the mixed one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.WX

open P2 Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Context} (W : WX C)

/-- Data for a cap change at disjoint markers indexed by J.
In the sequence we use J finite. -/
structure Scatter (J : Type) where
  a : W.Cap
  b : W.Cap
  le : a ≤ b
  v : J → W.Plc
  distinct : ∀ i, Function.Injective (fun j => v j i)
  away : ∀ i w, (∀ j, w ≠ v j i) → a i w = b i w
  k : J → W.Depth
  l : J → W.Depth
  start (j) : (v j).get b = -k j
  stop (j) : (v j).get a = -l j

variable {W} {J : Type}

namespace Scatter

variable (s : W.Scatter J) (j : J) {c : W.Cap}

abbrev width := s.l j - s.k j

/-- Change just this marker. -/
abbrev one := (s.v j).set s.a (-s.k j)

/-- Drop just this marker. -/
abbrev drop (c) := (s.v j).set c (-s.l j)

lemma start' : s.k j = -(s.v j).get s.b := by rw [s.start,neg_neg]

lemma valid : s.k j ≤ s.l j := by
  have := (s.v j).get_mono s.le
  rwa [s.stop,s.start,neg_le_neg_iff] at this

lemma shot : (s.v j).Shot s.a (s.one j) (s.k j) (s.l j) :=
  .put (s.stop j) (s.valid j)

lemma one_le : s.one j ≤ s.b := by
  simpa only [one,← s.start,Places.set_get] using
    (s.v j).set_mono s.le (le_refl (-s.k j))

lemma one_away (h : J) (ne : h ≠ j) :
    (s.v h).get (s.one j) = -s.l h := by
  rw [← s.stop]
  exact Ctrl.ext (funext fun i => ((s.shot j).bump i |>.away (s.distinct i |>.ne ne)).symm)

lemma drop_shot (he : (s.v j).get c = -s.k j) :
    (s.v j).Shot (s.drop j c) c (s.k j) (s.l j) := by
  refine ⟨?_,he,(s.v j).get_set ..⟩
  simpa only [← he,Places.set_get] using
    Places.Bump.sets (s.v j) c (neg_le_neg (s.valid j))

lemma le_drop {d : W.Cap} (dc : d ≤ c) (hd : (s.v j).get d = -s.l j) :
    d ≤ s.drop j c := by
  simpa only [drop,← hd,Places.set_get] using (s.v j).set_mono dc (le_refl (-s.l j))

structure Partial (t : Finset J) (c : W.Cap) : Prop where
  left : s.a ≤ c
  right : c ≤ s.b
  done : ∀ h ∈ t, (s.v h).get c = -s.k h
  waiting : ∀ h ∉ t, (s.v h).get c = -s.l h

variable {s}

lemma Partial.eq (p : s.Partial ∅ c) : c = s.a := by
  ext i w
  by_cases h : ∃ j, w = s.v j i
  · obtain ⟨h,rfl⟩ := h
    exact congrArg (fun d : W.Depth => d i)
      ((p.waiting h (by simp)).trans (s.stop h).symm)
  · exact le_antisymm ((p.right i w).trans_eq (s.away _ _ (not_exists.mp h)).symm)
      (p.left i w)

lemma Partial.prev [DecidableEq J] {t : Finset J} (p : s.Partial (insert j t) c) (nj : j ∉ t) :
    s.Partial t (s.drop j c) := by
  have e := s.drop_shot j (p.done j (by simp))
  have unchanged h (ne : h ≠ j) : (s.v h).get (s.drop j c) = (s.v h).get c :=
    Ctrl.ext (funext fun i => (e.bump i).away ((s.distinct i).ne ne))
  refine ⟨s.le_drop j p.left (s.stop _), e.le.trans p.right, ?_, ?_⟩
  · intro h ht
    rw [unchanged h (by rintro rfl; contradiction)]
    exact p.done _ (Finset.mem_insert_of_mem ht)
  · intro h hn
    by_cases eq : h = j
    · subst h; exact e.stop
    · rw [unchanged _ eq]; exact p.waiting _ (by simp [eq,hn])

end Scatter

namespace WireBox

variable (x : W.WireBox) (s : W.Scatter J)

abbrev scatterQ (j : J) :=
  (x.boxR (s.v j) s.b (s.width j)).leafChart

/-- Projection to marker j from any lower cap. -/
abbrev scatterπ (j : J) {c : W.Cap} (cb : c ≤ s.b) :
    (x.boxE c).leafChart ⟶ x.scatterQ s j :=
  (x.refinesER (s.v j) (s.width j) cb).leafChart

@[reassoc]
lemma leaf_scatterπ (j : J) {d c : W.Cap} (dc : d ≤ c) (cb : c ≤ s.b) :
    (x.refinesE dc).leafChart ≫ x.scatterπ s j cb = x.scatterπ s j (dc.trans cb) :=
  Box.Refines.leaf_comp _ _

/-- Mixed marker quotient map. -/
def scatterProj [Finite J] :
    (x.boxE s.b).leafChart ⟶ ⨁ x.scatterQ s :=
  biproduct.lift (fun j => x.scatterπ s j le_rfl)

@[reassoc]
lemma scatterProj_π [Finite J] (j) :
    x.scatterProj s ≫ biproduct.π _ j = x.scatterπ s j le_rfl :=
  biproduct.lift_π ..

namespace Valid

variable {x} (hx : x.Valid)
include hx

lemma edge_π (j) {d c : W.Cap} (cb : c ≤ s.b) (r : (s.v j).Shot d c (s.k j) (s.l j)) :
    IsSES (x.refinesE r.le).leafChart (x.scatterπ s j cb) := by
  have hh := hx.cup_away (s.v j) (s.width j) cb (r.start.trans (s.start j).symm)
  refine (hx.shot_ses r).of_iso (Iso.refl _) (Iso.refl _)
    (asIso (x.refinesR (s.v j) (s.width j) cb).leafChart) (by simp) ?_
  rw [Iso.refl_hom, Category.id_comp, asIso_hom, Box.Refines.leaf_comp]

lemma zero_π (j) {c : W.Cap} (cb : c ≤ s.b) (h : (s.v j).get c = -s.l j) :
    x.scatterπ s j cb = 0 := by
  have r := s.drop_shot j (s.start j)
  rw [← x.leaf_scatterπ s j (s.le_drop j cb h) r.le,
    ← x.leaf_scatterπ s j r.le le_rfl, (hx.edge_π s j le_rfl r).zero, comp_zero]

open SharedCat

private lemma partial_kernel (t : Finset J) {c : W.Cap} (p : s.Partial t c) :
    Mono (x.refinesE p.left).leafChart ∧
      ∀ ⦃Z : Chart W.I ⥤ Obj W.vp⦄ (f : Z ⟶ (x.boxE c).leafChart),
        (∀ j, f ≫ x.scatterπ s j p.right = 0) →
        ∃ g, g ≫ (x.refinesE p.left).leafChart = f := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    obtain rfl := p.eq
    rw [Box.Refines.leaf_id]
    exact ⟨inferInstance, fun _ f _ => ⟨f,Category.comp_id _⟩⟩
  | @insert j t nj ih =>
    have r := s.drop_shot j (p.done j (by simp))
    have e := hx.edge_π s j p.right r
    obtain ⟨hm,ih⟩ := ih (p.prev j nj)
    have := e.mono
    rw [← Box.Refines.leaf_comp (x.refinesE (p.prev j nj).left) (x.refinesE r.le)]
    refine ⟨inferInstance,?_⟩
    intro Z f hf
    obtain ⟨g,hg⟩ := ih (e.lift f (hf j)) (fun h => by
      rw [← x.leaf_scatterπ s h r.le p.right, e.lift_f_assoc, hf])
    exact ⟨g, by rw [← Category.assoc,hg,e.lift_f]⟩

variable [Finite J]

@[reassoc]
lemma one_square (j : J) :
    (x.refinesE (s.one_le j)).leafChart ≫ x.scatterProj s =
      x.scatterπ s j (s.one_le j) ≫ biproduct.ι _ j := by
  classical
  apply biproduct.hom_ext
  intro h
  rw [Category.assoc,scatterProj_π,x.leaf_scatterπ s h (s.one_le j) le_rfl,Category.assoc]
  by_cases ne : h = j
  · subst h; simp
  · rw [biproduct.ι_π, dite_eq_right (Ne.symm ne), comp_zero]
    exact hx.zero_π s h (s.one_le j) (s.one_away j h ne)

lemma epi_scatterProj : Epi (x.scatterProj s) where
  left_cancellation f g h := by
    apply biproduct.hom_ext'
    intro j
    have := (hx.edge_π s j (s.one_le j) (s.shot j)).epi
    rw [← cancel_epi (x.scatterπ s j (s.one_le j)),
      ← hx.one_square_assoc, ← hx.one_square_assoc, h]

/-- The mixed slot sequence. -/
lemma scatter_ses : IsSES (x.refinesE s.le).leafChart (x.scatterProj s) := by
  let := Fintype.ofFinite J
  have q : s.Partial Finset.univ s.b :=
    ⟨s.le, le_rfl, fun j _ => s.start j, by simp⟩
  obtain ⟨hm,h⟩ := hx.partial_kernel s _ q
  have w : (x.refinesE s.le).leafChart ≫ x.scatterProj s = 0 := by
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc,scatterProj_π,x.leaf_scatterπ s j s.le le_rfl,zero_comp]
    exact hx.zero_π s j s.le (s.stop j)
  exact ⟨.of_isKernel w (KernelFork.IsLimit.ofι' _ _ fun f hf =>
    let z := h f (fun j => by rw [← scatterProj_π, ← Category.assoc,hf,zero_comp])
    ⟨z.choose,z.choose_spec⟩),
    hm,hx.epi_scatterProj s⟩

open SlotLES
attribute [local instance_reducible] Γ

/-- Sections of the quotient read as bands. -/
@[no_expose] def scatterBand :
    W.slotΓ.obj (⨁ x.scatterQ s) ≅ ⨁ (fun j => x.secB (s.v j) (s.k j) (s.l j)) :=
  bundleIso W.slotΓ fun j => hx.toBand _ _ _ _ (s.start j)

lemma scatter_read :
    W.slotΓ.map (x.scatterProj s) ≫ (hx.scatterBand s).hom =
      biproduct.lift (fun j => hx.read (s.v j) (s.l j) (s.start' j).le) := by
  apply biproduct.hom_ext
  intro j
  rw [biproduct.lift_π,Category.assoc,scatterBand,bundleIso_π,
    ← Category.assoc, ← Functor.map_comp,scatterProj_π]
  exact (hx.read_eq _ _ (s.start' j).le le_rfl (s.start j)).symm

/-- Mixed boundary is the tuple of individual boundaries. -/
lemma scatter_boundary :
    boundary (hx.scatter_ses s) (hx.scatterBand s) =
      biproduct.desc (fun j => hx.delta (s.shot j)) := by
  apply biproduct.hom_ext'
  intro j
  let q := (s.shot j)
  let e := hx.toBand _ _ _ (s.l j) q.start
  rw [biproduct.ι_desc,delta, ← Category.comp_id (boundary _ e)]
  rw [← CategoryTheory.Functor.map_id]
  refine naturality (hx.shot_ses q) e (hx.scatter_ses s) (hx.scatterBand s)
    (𝟙 _) (x.refinesE (s.one_le j)).leafChart
    ((x.refinesR (s.v j) (s.width j) (s.one_le j)).leafChart ≫ biproduct.ι (x.scatterQ s) j)
    ?_ ?_ _ ?_
  · rw [Category.id_comp,Box.Refines.leaf_comp]
  · rw [hx.one_square, Box.Refines.leaf_comp_assoc]
  · rw [Functor.map_comp,Category.assoc,scatterBand,ι_bundleIso]
    exact (hx.increase_toBand_assoc _ _ q.start (s.start j) (s.one_le j) _).symm

lemma scatter_upper (ha : x.Low s.a) (hb : x.High s.b) :
    IsSES (biproduct.lift (fun j => hx.read (s.v j) (s.l j) (s.start' j).le))
      (biproduct.desc (fun j => hx.delta (s.shot j))) := by
  rw [← hx.scatter_read, ← hx.scatter_boundary]
  exact upper (hx.scatter_ses s) _ (hx.low _ ha) ((hx.soundE hb).cup_vanish one_ne_zero)

lemma scatter_lower (hb : x.Low s.b) :
    IsSES (biproduct.desc (fun j => hx.delta (s.shot j))) (x.hRise s.le) := by
  rw [← hx.scatter_boundary]
  refine lower (hx.scatter_ses s) _ (hx.low _ hb) ?_
  apply (W.slotH1.mapBiproduct (x.scatterQ s)).isZero_iff.mpr
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext
  intro j
  exact ((hx.soundR (s.v j) s.b (s.width j)).cup_vanish one_ne_zero).eq_of_tgt _ _

end Valid

namespace Records

open SlotLES

variable [Finite J] {x} {X : W.α → TreeWire C} (hx : x.Records X)

/-- Split mixed upper sequence in integral coordinates. -/
lemma scatter_upper (ha : x.Low s.a) (hb : x.High s.b) :
    Wide.Splits (biproduct.lift (fun j => hx.read (s.v j) (s.l j) hb (s.start' j).le))
      (biproduct.desc (fun j => hx.pot ha (s.shot j))) :=
  (bundleRep_lift _ (fun j =>
    (hx.lifts_read (s.v j) (s.l j) hb (s.start' j).le).rel)).wide_splits
    (bundleRep_desc _ (fun j => hx.pot_rel ha (s.shot j)))
    (hx.valid.scatter_upper s ha hb)

/-- Split mixed lower sequence in integral coordinates. -/
lemma scatter_lower (ha : x.Low s.a) (hb : x.Low s.b) :
    Wide.Splits (biproduct.desc (fun j => hx.pot ha (s.shot j)))
      (hx.valid.cupRise ha hb s.le) :=
  (bundleRep_desc _ (fun j => hx.pot_rel ha (s.shot j))).wide_splits
    (hx.valid.cupRise_rel ha hb s.le) (hx.valid.scatter_lower s hb)

end Records
end WireBox

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
