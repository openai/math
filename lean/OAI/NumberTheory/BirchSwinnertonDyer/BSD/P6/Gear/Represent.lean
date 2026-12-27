module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scene.Anchor

/-!
# Producing gear transfers

From a delayed splitting on long samples in the fast envelope, get legs
on short gears (in the original category). We track the matrix entries, so
as to read equivariance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear

variable {I G : Type} [LinearOrder I] [Group G] {u : Aster I G → Prop}
  {C : Type*} [Category* C] [Preadditive C]
  {X : Subtype u ⥤ C} {k : ℤ}
  {A B : Sample u} {K L : CochainComplex C ℤ}
  (a : Gear X A K) (b : Gear X B L)

def entry (f : PMor k K L) (n : ℤ) (i : FaceIx A.block) (j : FaceIx B.block) :
    X.obj (A.stars.obj i) ⟶ X.obj (B.stars.obj j) :=
  a.ι n i ≫ f.f n ≫ b.π n j

section

variable [HasFiniteBiproducts C]

abbrev CanonicalMor (k : ℤ) (X : Subtype u ⥤ C) (A B : Sample u) :=
  PMor k ((Sample.tower 0 X).obj A) ((Sample.tower 0 X).obj B)

abbrev canonicalEntry (f : CanonicalMor k X A B) :=
  (canonical X A).entry (canonical X B) f

def conjugate (f : CanonicalMor k X A B) : PMor k K L :=
  (PMor.ofHom k a.iso.hom).comp (f.comp (PMor.ofHom k b.iso.inv))


lemma entry_conjugate (f : CanonicalMor k X A B) (n i j) :
    a.entry b (a.conjugate b f) n i j = canonicalEntry f n i j := by
  erw [entry, conjugate, PMor.comp_f, PMor.comp_f, PMor.ofHom_f, PMor.ofHom_f,
    Category.assoc, Category.assoc, iso_inv_π, a.ι_comparison_hom_assoc]
  rfl

lemma arrow_conjugate (f : CanonicalMor k X A B) :
    a.arrow b (a.conjugate b f) = f.classOf := by
  rw [arrow,conjugate,PMor.classOf_comp,PMor.classOf_comp]
  change (a.node k).inv ≫ ((a.node k).hom ≫ f.classOf ≫ (b.node k).inv) ≫ (b.node k).hom = _
  simp

variable [FDel C]

include a in
omit [HasFiniteBiproducts C] in
lemma exists_delayed (f : PMor k K L) :
    ∃ r, f.Delayed r := by
  choose t ht using fun i => exists_del (f.f i)
  obtain ⟨r,h⟩ := (a.finite_support.image t).bddBelow
  refine ⟨r,fun n => ?_⟩
  by_cases e : IsZero (K.X n)
  · rw [e.eq_of_src (f.f n) 0]
    exact Del.zero
  · exact (ht n).mono (h ⟨n,e,rfl⟩)


lemma conjugate_delay (k : ℤ) (r : ℝ) :
    ∃ t, ∀ f : CanonicalMor k X A B, f.Delayed t → (a.conjugate b f).Delayed r := by
  obtain ⟨r₁,h₁⟩ := a.exists_delayed (PMor.ofHom k a.iso.hom)
  obtain ⟨r₂,h₂⟩ := (canonical X B).exists_delayed (PMor.ofHom k b.iso.inv)
  exact ⟨r-r₁-r₂, fun _ hf => (h₁.comp (hf.comp h₂)).mono (by linarith)⟩

end

namespace Scene

variable [FDel C] [HasFastSums C] {d : Base I G}
variable (s : Scene d X)

abbrev Raw (k : ℤ) (A B : Sample u) := CanonicalMor k s.wide (s.up A) (s.up B)

-- variable order
variable {a b s}

def descend (s : Scene d X) (a : Gear X A K) (b : Gear X B L)
    (f : s.Raw k A B) : PMor k K L :=
  PMor.preimage (FKar.of C) ((s.push a).conjugate (s.push b) f)

lemma map_descend (f : s.Raw k A B) :
    (s.descend a b f).map (FKar.of C) = (s.push a).conjugate (s.push b) f :=
  PMor.map_preimage ..


lemma arrow_descend (f : s.Raw k A B) :
    s.arrow a b (s.descend a b f) = f.classOf := by
  rw [arrow,map_descend,arrow_conjugate]

/-- Lift a short entry by the scene comparison. -/
def showEntry (s : Scene d X) {p q : Subtype u} (g : X.obj p ⟶ X.obj q) :
    s.wide.obj (widen s.dom.valid p) ⟶ s.wide.obj (widen s.dom.valid q) :=
  s.step.iso.inv.app p ≫ (FKar.of C).map g ≫ s.step.iso.hom.app q

omit [HasFastSums C] in
lemma entry_push (g : PMor k K L) (n i j) :
    (s.push a).entry (s.push b) (g.map (FKar.of C)) n i j =
      s.showEntry (a.entry b g n i j) := by
  erw [entry, Move.push_ι, Move.push_π, PMor.map_f, showEntry,
    entry, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, Category.assoc]

lemma entry_descend (f : s.Raw k A B) (n i j) :
    s.showEntry (a.entry b (s.descend a b f) n i j) = canonicalEntry f n i j := by
  erw [← entry_push,map_descend,entry_conjugate]


lemma descend_delay (s : Scene d X) (a : Gear X A K) (b : Gear X B L)
    (k : ℤ) (r : ℝ) :
    ∃ t, ∀ f : s.Raw k A B, f.Delayed t → (s.descend a b f).Delayed r := by
  obtain ⟨t,h⟩ := (s.push a).conjugate_delay (s.push b) k r
  refine ⟨t, fun f hf n => ?_⟩
  rw [← FKar.of_map_del, ← PMor.map_f, map_descend]
  exact h f hf n

/-- Pre-anchor, or raw transfer. -/
structure Leg (s : Scene d X) (a : Gear X A K) (b : Gear X B L)
    (f : PMor k K L) : Prop where
  loc : s.Local a b f
  stays : s.Stays a b f
  delayed : f.Delayed 10

lemma Leg.power {p : PMor k K K} (h : s.Leg a a p) :
    ∃ n > 0, s.Anchor a (p.iter n) :=
  exists_anchor_power h.loc h.stays h.delayed

lemma Leg.transfer [IsCodirectedOrder (Sample d.Valid)]
    {f : PMor k K L} {p : PMor k K K}
    (hf : s.Leg a b f) (hp : s.Anchor a p) :
    s.Transfer a b p (p.comp f) :=
  hp.post hf.loc.intertwines (hf.delayed.mono (by norm_num))


/-- Leg realization with an optional extra property on its matrix. -/
theorem exists_leg_of_split
    (s : Scene d X) (a : Gear X A K) (b : Gear X B L) (P : s.Raw k A B → Prop)
    (h : ∀ t, ∃ (S : Splitting (s.tower k) (s.up A)) (g : s.Raw k A B),
      g.classOf = S.run (s.up B) ∧ g.Delayed t ∧ P g) :
    s.Split k A ∧ ∃ f : PMor k K L, s.Leg a b f ∧ ∃ g, P g ∧
      ∀ n i j, s.showEntry (a.entry b f n i j) = canonicalEntry g n i j := by
  obtain ⟨t,d⟩ := s.descend_delay a b k 10
  obtain ⟨S,g,e,dg,hg⟩ := h t
  exact ⟨⟨S⟩, s.descend a b g,
    ⟨by rw [Local,arrow_descend,e]; exact S.localIntertwines _,
     by rw [Stays,arrow_descend,e]; exact S.persistent _, d g dg⟩,
    g,hg, fun n i j => entry_descend ..⟩

lemma exists_leg_of_split'
    (s : Scene d X) (a : Gear X A K) (b : Gear X B L)
    (h : ∀ t, ∃ (S : Splitting (s.tower k) (s.up A)) (g : s.Raw k A B),
      g.classOf = S.run (s.up B) ∧ g.Delayed t) :
    s.Split k A ∧ ∃ f : PMor k K L, s.Leg a b f := by
  obtain ⟨i,f,hf,_⟩ := s.exists_leg_of_split a b (fun _ : s.Raw k A B => True) (by simpa)
  exact ⟨i,f,hf⟩

end Scene


def Firm (ℓ : ℝ) (bw : I → ℝ) (k : ℤ) (A : Sample u) : Prop :=
  A.test.val.Firm ℓ bw ∧ k + 2 ≤ A.block.card

omit [LinearOrder I] in
lemma Firm.relax {v} {ℓ bw} (i : u ≤ v) (h : Firm ℓ bw k A) : Firm ℓ bw k (A.relax i) := h

abbrev Relation (X : Subtype u ⥤ C) :=
  ∀ i j, (X.obj i ⟶ X.obj j) → Prop

def Every (a : Gear X A K) (b : Gear X B L) (R : Relation X) (f : PMor k K L) :=
  ∀ n i j, R _ _ (a.entry b f n i j)

variable [FDel C] [HasFastSums C] {d : Base I G}

namespace Scene

/-- Supply of legs on firm kernels. -/
structure Productive (s : Scene d X) (ℓ : ℝ) (bw : I → ℝ)
    (R : Relation X := fun _ _ _ => True) : Prop where
  split {k : ℤ} {A : Sample u} (ha : Firm ℓ bw k A) : s.Split k A
  legs {k : ℤ} {A B : Sample u} {K L : CochainComplex C ℤ} (a : Gear X A K) (b : Gear X B L)
    (ha : Firm ℓ bw k A) :
    ∃ f : PMor k K L, s.Leg a b f ∧ a.Every b R f

namespace Productive

variable {s : Scene d X} {ℓ : ℝ} {bw : I → ℝ}
  {R : Relation X} (h : s.Productive ℓ bw R)
include h

lemma plain : s.Productive ℓ bw where
  split ha := h.split ha
  legs a b ha := by
    obtain ⟨f,hf,_⟩ := h.legs a b ha
    exact ⟨f,hf,fun _ _ _ => trivial⟩


theorem anchor (a : Gear X A K) (ha : Firm ℓ bw k A) :
    ∃ p : PMor k K K, s.Anchor a p := by
  obtain ⟨f,hf,_⟩ := h.legs a a ha
  obtain ⟨n,_,hn⟩ := hf.power
  exact ⟨_,hn⟩

lemma transfer [IsCodirectedOrder (Sample d.Valid)] {a : Gear X A K} (b : Gear X B L)
    (ha : Firm ℓ bw k A) {p : PMor k K K} (hp : s.Anchor a p) :
    ∃ f, s.Transfer a b p f := by
  obtain ⟨f,hf,_⟩ := h.legs a b ha
  exact ⟨_,hf.transfer hp⟩

end Productive

variable {s : Scene d X} {ℓ : ℝ} {bw : I → ℝ}

theorem productive_of_split
    (h : ∀ k A B, Firm ℓ bw k A → ∀ t,
      ∃ (S : Splitting (s.tower k) (s.up A)) (g : s.Raw k A B),
        g.classOf = S.run (s.up B) ∧ g.Delayed t) :
    s.Productive ℓ bw where
  split {k A} ha := ⟨(h k A A ha 0).choose⟩
  legs a b ha := by
    obtain ⟨-,f,hf⟩ := s.exists_leg_of_split' a b (h _ _ _ ha)
    exact ⟨f,hf,fun _ _ _ => trivial⟩


theorem productive_relation
    {R : Relation X}
    (P : Relation ((restrict s.dom.valid).obj s.wide))
    (ref : ∀ {i j} (g : X.obj i ⟶ X.obj j),
      P i j (s.showEntry g) → R i j g)
    (h : ∀ k A B, Firm ℓ bw k A → ∀ t,
      ∃ (S : Splitting (s.tower k) (s.up A)) (g : s.Raw k A B),
        g.classOf = S.run (s.up B) ∧ g.Delayed t ∧
          ∀ n i j, P (A.stars.obj i) (B.stars.obj j) (canonicalEntry g n i j)) :
    s.Productive ℓ bw R where
  split {k A} ha := ⟨(h k A A ha 0).choose⟩
  legs a b ha := by
    obtain ⟨-,f,hf,g,hg,e⟩ := s.exists_leg_of_split a b _ (h _ _ _ ha)
    refine ⟨f,hf,fun n i j => ref _ ?_⟩
    rw [e]
    exact hg n i j

end Scene
end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
