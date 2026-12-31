module

public import Mathlib.Topology.Maps.OpenQuotient
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSh

/-!
# The topology seen by probes

On probe points take chart images as basic opens. Apart from measuring
connectedness of probe points this supplies a convenient filter language
for local statements on sections.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Site Filter Topology Set

variable {S : Site} {X U V : Spc}

namespace Site.Pt

open NumberTheory.Langlands

theorem through {f : U ⟶ X} {g : V ⟶ X} {p : S.Pt U} {q : S.Pt V}
    (h : p.map f = q.map g) :
    ∃ r : S.Pt (AG.Space.pb f g), r.map (AG.Space.pb.fst ..) = p ∧
      r.map (AG.Space.pb.snd ..) = q := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  obtain ⟨rfl,h'⟩ := Pt.mk.inj h
  exact ⟨⟨i, AG.Space.pb.lift x y (eq_of_heq h')⟩,rfl,rfl⟩

/-- Opens tested on chart images. -/
instance : TopologicalSpace (S.Pt X) where
  IsOpen s := ∀ p ∈ s, p.Near (fun f => ∀ q, Pt.map q f ∈ s)
  isOpen_univ := fun p _ => ⟨_,_,S.id _,fun _ => trivial,p,rfl⟩
  isOpen_inter := by
    intro a b ha hb p hp
    obtain ⟨U,f,hf,huf,q,rfl⟩ := ha p hp.1
    obtain ⟨V,g,hg,hvg,t,h⟩ := hb _ hp.2
    obtain ⟨r,eq,_⟩ := through h.symm
    refine ⟨_,_,S.comp (S.fst f hg) hf,fun p => ⟨huf (p.map (AG.Space.pb.fst f g)),?_⟩,r,?_⟩
    · rw [AG.Space.pb.condition]; exact hvg (p.map (AG.Space.pb.snd f g))
    · subst q; rfl
  isOpen_sUnion := by
    rintro s hs p ⟨a,ha,hp⟩
    obtain ⟨U,f,hf,hu,hr⟩ := hs a ha p hp
    exact ⟨_,_,hf,fun q => ⟨a,ha,hu q⟩,hr⟩

theorem isOpenMap {f : U ⟶ X} (h : S.Chart f) :
    IsOpenMap (fun p : S.Pt U => p.map f) := by
  rintro a ha _ ⟨p,hp,rfl⟩
  obtain ⟨V,g,hg,hu,q,rfl⟩ := ha p hp
  exact ⟨_,_,S.comp hg h,fun r => ⟨_,hu r,rfl⟩,q,rfl⟩

theorem continuous (f : U ⟶ X) : Continuous (fun p : S.Pt U => p.map f) where
  isOpen_preimage := by
    intro a ha p hp
    obtain ⟨V,g,hg,hu,q,h⟩ := ha (p.map f) hp
    obtain ⟨r,eq,_⟩ := through h.symm
    refine ⟨_,_,S.fst f hg,fun t => ?_,r,eq⟩
    change t.map (AG.Space.pb.fst f g ≫ f) ∈ a
    rw [AG.Space.pb.condition]
    exact hu (t.map (AG.Space.pb.snd f g))

theorem eventually_iff {p : S.Pt X} {P : S.Pt X → Prop} :
    (∀ᶠ q in 𝓝 p, P q) ↔ p.Near (fun f => ∀ q, P (Pt.map q f)) := by
  constructor
  · intro h
    obtain ⟨a,ha,ho,hp⟩ := mem_nhds_iff.mp h
    obtain ⟨U,f,hf,hu,hr⟩ := ho p hp
    exact ⟨_,_,hf,fun q => ha (hu q),hr⟩
  · rintro ⟨U,f,hf,hu,q,rfl⟩
    exact ((isOpenMap hf).nhds_le q) (show ∀ᶠ t in 𝓝 q, P (t.map f) from Eventually.of_forall hu)

theorem eventually_of_chart {f : U ⟶ X} {p : S.Pt U} {P : S.Pt X → Prop}
    (hf : S.Chart f) (h : ∀ᶠ q in 𝓝 p, P (Pt.map q f)) :
    ∀ᶠ q in 𝓝 (p.map f), P q :=
  (isOpenMap hf).nhds_le p h

end Site.Pt

namespace Sh

variable {F : Sh S X} {u : U ⟶ X}

theorem eventually_zero {s : ∀ p, F.pt (Pt.map p u)}
    (h : F.Mem u s) {p} (e : s p = 0) :
    ∀ᶠ q in 𝓝 p, s q = 0 :=
  Pt.eventually_iff.mpr (F.zero_local h p e)

theorem eventually_eq {s t : ∀ p, F.pt (Pt.map p u)}
    (h : F.Mem u s) (k : F.Mem u t) {p} (e : s p = t p) :
    ∀ᶠ q in 𝓝 p, s q = t q := by
  simpa [sub_eq_zero] using eventually_zero (F.sub_mem h k) (p := p) (by simp [e])


variable {I : Type*}

/-- Simultaneous elimination for a finite family of stalk elements. -/
theorem repr_family (G : I → Sh S X) [Finite I] (u : U ⟶ X)
    (P : ∀ p : S.Pt U, (∀ i, (G i).pt (p.map u)) → Prop)
    (h : ∀ {V} (f : V ⟶ U), S.Chart f → ∀ s : ∀ i q, (G i).pt (Pt.map q (f ≫ u)),
      (∀ i, (G i).Mem (f ≫ u) (s i)) →
      ∀ q, P (Pt.map q f) (fun i => s i q)) :
    ∀ p x, P p x := by
  classical
  have aux (A : Finset I) {V} (f : V ⟶ U) (hf : S.Chart f)
      (s : ∀ i q, (G i).pt (Pt.map q (f ≫ u))) (hs : ∀ i, (G i).Mem (f ≫ u) (s i)) :
      ∀ q (x : ∀ i, (G i).pt (Pt.map q (f ≫ u))), (∀ i ∉ A, s i q = x i) → P (Pt.map q f) x := by
    induction A using Finset.induction_on generalizing V with
    | empty =>
      intro q x e
      have : (fun i => s i q) = x := funext fun i => e i (by simp)
      subst x
      exact h f hf s hs q
    | @insert i A _ ih =>
      have step (q : S.Pt V) (a : (G i).pt (q.map (f ≫ u))) :
          ∀ x : ∀ j, (G j).pt (q.map (f ≫ u)),
            (∀ j ∉ insert i A, s j q = x j) → a = x i → P (q.map f) x := by
        revert q a
        refine (G i).repr_pull _ _ (fun g hg t ht r x e ha => ?_)
        let s' := Function.update (fun j r' => s j (Pt.map r' g)) i t
        refine ih _ (S.comp hg hf) s' ?_ r x ?_
        · intro j
          by_cases eq : j = i
          · subst j; rw [show s' i = t from Function.update_self ..]; exact ht
          · rw [show s' j = _ from Function.update_of_ne eq ..]
            exact (G j).mem_pull (hs j) _
        · intro j hj
          by_cases eq : j = i
          · subst j; rw [show s' i = t from Function.update_self ..]; exact ha
          · rw [show s' j = _ from Function.update_of_ne eq ..]
            exact e j (by simp [eq,hj])
      exact fun q x e => step q _ x e rfl
  let := Fintype.ofFinite I
  exact fun p x => aux Finset.univ _ (S.id _) (fun _ => 0) (fun i => (G i).zero_mem _) p x
    (by simp)

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
