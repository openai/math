module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Kit.Edge

/-! # Residual devissage -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

namespace Kit

open GroupTheory.Langlands
open GC (GMod Cx)

variable {E : Point} {W : Nominal E.R}
    {S : Finset VPlace} (K : Kit W) (r : Reel W S)

abbrev Compared (A : GMod (GS S)) [Finite A] [DiscreteTopology A] :=
  (K.fold r A).Compared

variable {A B C : GMod (GS S)} [Finite A] [DiscreteTopology A]
    [Finite B] [DiscreteTopology B] [Finite C] [DiscreteTopology C]

lemma short (f : GMod.Hom A B) (g : GMod.Hom B C) (s : GC.SES f.f g.f) :
    DC.Short (chain r f) (chain r g) :=
  r.short _ _ (maps f) (maps g) s.inj s.exact s.surj

lemma extension (f : GMod.Hom A B) (g : GMod.Hom B C) (s : GC.SES f.f g.f)
    (a : K.Compared r A) (c : K.Compared r C) : K.Compared r B :=
  Fold.extension (K.square r A B f) (K.square r B C g)
    ((roomy S).exact_map f g s.inj s.exact s.surj)
    (GMod.exact_mapCompact_discrete _ _ _ s.inj s.exact s.surj)
    (short r f g s) a c

lemma kill_boundary (f : GMod.Hom A B) (g : GMod.Hom B C) (s : GC.SES f.f g.f)
    (e : Cx.Exact (f.mapCompact (GS.locs S)) (g.mapCompact (GS.locs S)))
    (le : (e.δ 2).range ≤ ((GS.locs S).bd A 2).range)
    (inj : Injective (K.edge r A)) (x) (hx : K.alpha r C 2 x = 0) :
    K.F.map (e.δ 2) x = 0 := by
  let J := ((GS.locs S).bd A 2).range
  let d := (e.δ 2).codRestrict J (fun y ↦ le ⟨y,rfl⟩)
  have z : K.F.map d x = 0 := by
    apply inj
    rw [map_zero]
    change K.alpha r A 3 (K.F.map J.subtype _) = 0
    rw [← K.F.comp]
    exact (Fold.connecting (K.square r A B f) (K.square r B C g)
      ((roomy S).exact_map f g s.inj s.exact s.surj) e (short r f g s) 2 x).trans
      ((congrArg _ hx).trans (map_zero _))
  change K.F.map (J.subtype.comp d) x = 0
  rw [K.F.comp, z, map_zero]

lemma testable {p : ℕ} (inj : Injective (K.edge r A))
    (test : GC.Detector.Testable p A C) : Injective (K.alpha r C 2) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨T,inst,fin,j,t,rfl,ht⟩ := K.F.tag x
  have z : j = 0 := by
    ext a
    by_contra ha
    obtain ⟨B,f,g,e,b,s,le,ne⟩ := test _ ha
    have := b.finite
    have := b.discrete
    have u : (e.δ 2).comp j = 0 := ht _ (by
      rw [K.F.comp]
      exact K.kill_boundary r f g s e le inj _ hx)
    exact ne (DFunLike.congr_fun u a)
  rw [z, K.F.zero, LinearMap.zero_apply]

lemma inj_retract (f : GMod.Hom A B) (g : GMod.Hom B A) (h : ∀ x, g.f (f.f x) = x)
    (inj : Injective (K.alpha r B 2)) : Injective (K.alpha r A 2) := by
  have e : g.comp f = GMod.Hom.id A := by
    have ext : ∀ j k : GMod.Hom A A, j.f = k.f → j = k := by
      rintro ⟨⟩ ⟨⟩ e
      cases e
      rfl
    exact ext _ _ (AddMonoidHom.ext h)
  have hi : Injective (f.Hc (GS.locs S) 2) := LeftInverse.injective
    (g := g.Hc (GS.locs S) 2) (fun x ↦ by rw [← g.comp_Hc, e, GMod.Hom.id_Hc])
  intro x y eq
  apply K.F.inj _ hi
  apply inj
  exact ((K.square r A B f).nat 2 x).trans
    ((congrArg _ eq).trans ((K.square r A B f).nat 2 y).symm)

lemma trivial {p : ℕ} {N : Level} (a : GC.Detector.Level p N A) :
    (coat A).TrivialOn N := by
  intro g h x
  obtain ⟨y,e⟩ := a.split g h x
  exact sub_eq_zero.mp (e.symm.trans (a.kills y))

lemma residual [Nonempty (↥S)] (scale : W.Scale) {p : ℕ} [Fact p.Prime]
    {b : Album W} {N N' : Level} (h : r.Exhibits b N' p)
    (facts : GC.Detector.Facts S p N N')
    (a : GC.Detector.Level p N A) : K.Compared r A := by
  have := facts.mu_level.finite
  have inj := K.edge_inj r scale h _ facts.bd_card (mu_tate facts.d facts.mu_card)
  refine facts.devissage
    (fun X ↦ ∀ [Finite X] [DiscreteTopology X], K.Compared r X) ?_ ?_ ?_ a
  · intro X x test _ _
    exact ⟨K.surj_one r X h (trivial x),K.testable r inj test⟩
  · intro X Y Z f g s x _ z px pz _ _
    have := x.finite
    have := x.discrete
    have := z.finite
    have := z.discrete
    exact K.extension r f g s px pz
  · intro X Y f g e x y py _ _
    have := y.finite
    have := y.discrete
    exact ⟨K.surj_one r X h (trivial x),K.inj_retract r f g e py.2⟩

omit [Finite A] [DiscreteTopology A] [Finite B] [DiscreteTopology B] in
lemma split_surj {p : ℕ} {N : Level} (a : GC.SplitModP p N A)
    (f : GMod.Hom A B) (surj : Surjective f.f) : GC.SplitModP p N B := by
  intro g h y
  obtain ⟨x,rfl⟩ := surj y
  obtain ⟨y,e⟩ := a g h x
  exact ⟨f.f y,by rw [← map_nsmul, e, map_sub, f.comm]⟩

lemma finiteP {p : ℕ} {N : Level} (a : (coat A).dye.SplitMod p N) :
    A.FiniteP p := by
  choose f hf using show ∀ x : A, ∃ n : ℕ, p^n • x = 0 from a.primary
  obtain ⟨m,h⟩ := (Set.finite_range f).bddAbove
  refine ⟨inferInstance,inferInstance,m,fun x ↦ ?_⟩
  rw [← Nat.sub_add_cancel (show f x ≤ m from h ⟨x,rfl⟩), pow_add, mul_smul, hf, smul_zero]

lemma compared [Nonempty (↥S)] (scale : W.Scale) {p : ℕ} [Fact p.Prime]
    {b : Album W} {N N' : Level} (h : r.Exhibits b N' p)
    (facts : GC.Detector.Facts S p N N') (a : (coat A).dye.SplitMod p N) :
    K.Compared r A := by
  obtain ⟨n,k⟩ := (finiteP a).killed
  have s : GC.SplitModP p N A := a.split
  clear a
  change GC.Kills (p^n) A at k
  induction n generalizing A with
  | zero =>
    rw [pow_zero] at k
    have := k.subsingleton
    exact K.residual r scale h facts
      ⟨⟨inferInstance,inferInstance,GC.Kills.of_subsingleton⟩,s⟩
  | succ n ih =>
    let P := (A.times p).range
    apply K.extension r P.incl P.proj P.ses
    · exact ih (split_surj s (A.times p).rangeRestrict (A.times p).range_surj) (A.kills_range p k)
    · exact K.residual r scale h facts
        ⟨⟨inferInstance,inferInstance,A.kills_mod p⟩,split_surj s P.proj P.ses.surj⟩

end Kit
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
