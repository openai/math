module

public import OAI.NumberTheory.BirchSwinnertonDyer.WebLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tensor

/-!
# Sections on étale neighborhoods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function BSD.Common
open BSD.Plate

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Web R} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
variable {b b' : R →+* ℂ}
variable {U : Type} [CommRing U]

namespace BSD.Common.RingPushout

lemma exists_ET (f : R →+* S) (g : R →+* T) :
    ∃ (U : Type) (_ : CommRing U) (i : S →+* U) (j : T →+* U),
      RingPushout f g i j := by
  algebraize [f,g]
  exact ⟨_,_,_,_,tensorProduct R S T⟩

variable {f : R →+* S} {g : R →+* T} {i : S →+* U} {j : T →+* U}

lemma isEtCover (h : RingPushout f g i j) (hf : f.IsEtCover) : j.IsEtCover :=
  hf.of_pushout h

lemma etale_ET (h : RingPushout f g i j) (hf : f.Etale) : j.Etale := by
  algebraize [f,g,i,j,i.comp f]
  have : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' h.comm
  have := (iff_algebra R S T U).mp h
  exact RingHom.Etale.isStableUnderBaseChange R S T U hf

end BSD.Common.RingPushout

lemma RingHom.Etale.comp_ET {f : R →+* S} {g : S →+* T}
    (hg : g.Etale) (hf : f.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition _ _ hf hg

lemma RingHom.Etale.gather {I : Type} [_root_.Finite I] {A : I → Type} [∀ i, CommRing (A i)]
    (f : ∀ i, R →+* A i) (hf : ∀ i, (f i).Etale)
    (c : ∀ i, A i →+* ℂ) (hc : ∀ i, (c i).comp (f i) = b) :
    ∃ (S : Type) (_ : CommRing S) (g : R →+* S) (d : S →+* ℂ),
      g.Etale ∧ ((∀ i, (f i).IsEtCover) → g.IsEtCover) ∧ d.comp g = b ∧
      ∀ i, ∃ k : A i →+* S, k.comp (f i) = g ∧ d.comp k = c i := by
  classical
  have H (t : Finset I) :
      ∃ (S : Type) (_ : CommRing S) (g : R →+* S) (d : S →+* ℂ),
        g.Etale ∧ ((∀ i, (f i).IsEtCover) → g.IsEtCover) ∧ d.comp g = b ∧
        ∀ i ∈ t, ∃ k : A i →+* S, k.comp (f i) = g ∧ d.comp k = c i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_,_,_,b,(IsEtCover.id R).etale,fun _ => .id R,rfl,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨S,_,g,d,hg,hfin,hd,h⟩ := ih
      obtain ⟨T,_,l,r,sq⟩ := RingPushout.exists_ET (f i) g
      refine ⟨_,_,r.comp g,sq.desc (c i) d ((hc i).trans hd.symm),
        (sq.etale_ET (hf i)).comp_ET hg, fun e => (sq.isEtCover (e i)).comp (hfin e),
        by rw [← RingHom.comp_assoc,sq.desc_right,hd], fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨l,sq.comm,sq.desc_left⟩
      · obtain ⟨k,hk,ek⟩ := h j hj
        exact ⟨r.comp k,by rw [RingHom.comp_assoc,hk],by rw [← RingHom.comp_assoc,sq.desc_right,ek]⟩
  let := Fintype.ofFinite I
  simpa only [Finset.mem_univ, forall_true_left] using H Finset.univ

namespace BSD.Plate.Web

/-- An element lifts to a section on some étale neighborhood. -/
def Extends (X : Web R) (x : X.F b) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (_ : f.Etale)
    (c : S →+* ℂ) (hc : c.comp f = b) (s : (X.bc f).Section), s.value c hc = x

def ExtendsFinite (X : Web R) (x : X.F b) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (_ : f.IsEtCover)
    (c : S →+* ℂ) (hc : c.comp f = b) (s : (X.bc f).Section), s.value c hc = x

variable {x : X.F b}

lemma ExtendsFinite.extends' (h : X.ExtendsFinite x) : X.Extends x :=
  let ⟨_,_,_,hf,c,hc,s,e⟩ := h
  ⟨_,_,_,hf.etale,c,hc,s,e⟩

lemma Section.extendsFinite (s : X.Section) (b : R →+* ℂ) : X.ExtendsFinite (s.app b) :=
  ⟨_,_,_,.id R,b,rfl,s,rfl⟩

lemma Extends.map (h : X.Extends x) (u : X ⟶ Y) : Y.Extends (u.app b x) := by
  obtain ⟨_,_,f,hf,c,hc,s,rfl⟩ := h
  exact ⟨_,_,_,hf,c,hc,s.map (u.bc f),s.map_value ..⟩

lemma ExtendsFinite.map (h : X.ExtendsFinite x) (u : X ⟶ Y) : Y.ExtendsFinite (u.app b x) := by
  obtain ⟨_,_,f,hf,c,hc,s,rfl⟩ := h
  exact ⟨_,_,_,hf,c,hc,s.map (u.bc f),s.map_value ..⟩

lemma Extends.of_bc {f : R →+* S} (hf : f.Etale) (c : S →+* ℂ) (hc : c.comp f = b)
    (h : (X.bc f).Extends (b := c) (X.cast hc.symm x)) :
    X.Extends x := by
  subst b
  obtain ⟨_,_,g,hg,d,rfl,s,e⟩ := h
  exact ⟨_,_,_,hg.comp_ET hf,d,rfl,s,e⟩

structure GoodAt (X : Web R) (b : R →+* ℂ) : Prop where
  finite : Finite (X.F b)
  lift : ∀ x : X.F b, X.Extends x

lemma GoodAt.of_bc {f : R →+* S} (hf : f.Etale) {c : S →+* ℂ} (hc : c.comp f = b)
    (h : (X.bc f).GoodAt c) : X.GoodAt b := by
  subst b
  exact ⟨h.finite, fun x => .of_bc hf c rfl (h.lift x)⟩

lemma GoodAt.of_surjective (h : X.GoodAt b) (u : X ⟶ Y) (hu : Surjective (u.app b)) :
    Y.GoodAt b := by
  have := h.finite
  refine ⟨Finite.of_surjective _ hu, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hu y
  exact (h.lift x).map u

variable {I : Type} [Finite I]

lemma GoodAt.const : (const R I).GoodAt b :=
  ⟨inferInstanceAs (Finite I), fun i => ((Hom.sec (𝟙 _) i).extendsFinite b).extends'⟩

private lemma gatherAux {D : I → Web R} (y : ∀ i, (D i).F b)
    (p : Prop)
    (he : ∀ i, (D i).Extends (y i))
    (hf : p → ∀ i, (D i).ExtendsFinite (y i)) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (_ : f.Etale)
      (_ : p → f.IsEtCover)
      (c : S →+* ℂ) (hc : c.comp f = b) (s : ∀ i, ((D i).bc f).Section),
      ∀ i, (s i).value c hc = y i := by
  have H (i) : ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (_ : f.Etale)
      (_ : p → f.IsEtCover)
      (c : S →+* ℂ) (hc : c.comp f = b) (s : ((D i).bc f).Section),
      s.value c hc = y i := by
    by_cases hp : p
    · obtain ⟨_,_,_,h,e⟩ := hf hp i
      exact ⟨_,_,_,h.etale,fun _ => h,e⟩
    · obtain ⟨_,_,_,h,e⟩ := he i
      exact ⟨_,_,_,h,fun q => (hp q).elim,e⟩
  choose S _ f hf hf' c hc s e using H
  obtain ⟨T,_,g,d,hg,hg',hd,fac⟩ := RingHom.Etale.gather f hf c hc
  choose k hk ek using fac
  refine ⟨_,_,_,hg,fun hp => hg' fun i => hf' i hp,d,hd,
    fun i => (s i).pull (k i) (hk i), fun i => ?_⟩
  rw [Section.pull_value, ← e i]
  exact (s i).value_congr _ _ (ek i)

lemma Extends.gather {D : I → Web R} (y : ∀ i, (D i).F b)
    (he : ∀ i, (D i).Extends (y i)) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (_ : f.Etale)
      (c : S →+* ℂ) (hc : c.comp f = b) (s : ∀ i, ((D i).bc f).Section),
      ∀ i, (s i).value c hc = y i := by
  obtain ⟨_,_,_,h,-,e⟩ := gatherAux y False he False.elim
  exact ⟨_,_,_,h,e⟩

lemma GoodAt.pi {D : I → Web R} (h : ∀ i, (D i).GoodAt b) : (pi D).GoodAt b := by
  have (i : I) := (h i).finite
  refine ⟨inferInstanceAs (Finite (∀ i, (D i).F b)), fun y => ?_⟩
  obtain ⟨_,_,f,hf,c,rfl,s,e⟩ := Extends.gather y (fun i => (h i).lift _)
  exact ⟨_,_,_,hf,c,rfl,
    ⟨fun d i => (s i).app d,
      fun p => funext fun i => (s i).tr p,
      fun r σ τ => funext fun i => (s i).gal r σ τ⟩,funext e⟩

lemma GoodAt.prod (hx : X.GoodAt b) (hy : Y.GoodAt b) : (prod X Y).GoodAt b := by
  let D : Bool → Web R := fun | false => X | true => Y
  have h : (Web.pi D).GoodAt b := .pi (fun | false => hx | true => hy)
  exact h.of_surjective (prodLift (piπ D false) (piπ D true)) (fun (x,y) =>
    ⟨(fun | false => x | true => y),rfl⟩)

private lemma splitAux (hr : Ardy R) (h : X.GoodAt b)
    (p : Prop) (hp : p → ∀ x : X.F b, X.ExtendsFinite x) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (c : S →+* ℂ),
      f.Etale ∧ (p → f.IsEtCover) ∧ c.comp f = b ∧
      Nonempty (const S (X.F b) ≅ X.bc f) := by
  have := h.finite
  obtain ⟨S,_,f,hf,hfin,c,rfl,s,e⟩ :=
    gatherAux (D := fun _ => X) (fun x => x) p h.lift hp
  let u := constDesc s
  have hu : Bijective (u.app c) := by
    change Bijective (show X.F (c.comp f) → X.F (c.comp f) from u.app c)
    exact (show u.app c = id from funext e) ▸ bijective_id
  obtain ⟨T,_,g,d,hg,hd,H⟩ := (hr.of_etale hf).refine_at u.invariant_bijective hu
  refine ⟨_,_,g.comp f,d,hg.etale.comp_ET hf,fun q => hg.comp (hfin q),
    congrArg (·.comp f) hd,⟨(u.bc g).iso H⟩⟩

lemma GoodAt.split (h : X.GoodAt b) (hr : Ardy R) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (c : S →+* ℂ),
      f.Etale ∧ c.comp f = b ∧ Nonempty (Web.const S (X.F b) ≅ X.bc f) := by
  obtain ⟨_,_,_,_,hf,-,e⟩ := splitAux hr h False False.elim
  exact ⟨_,_,_,_,hf,e⟩

lemma split_finite (hr : Ardy R) (h : Finite (X.F b))
    (he : ∀ x : X.F b, X.ExtendsFinite x) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (c : S →+* ℂ),
      f.IsEtCover ∧ c.comp f = b ∧ Nonempty (const S (X.F b) ≅ X.bc f) := by
  obtain ⟨_,_,_,_,-,hf,e⟩ := splitAux hr ⟨h,fun x => (he x).extends'⟩ True (fun _ => he)
  exact ⟨_,_,_,_,hf trivial,e⟩

/-- Test goodness on geometric points over a chosen embedding; obtain
an embedding into a constant finite web after a faithfully flat étale extension. -/
lemma embedding_of_goodAt {k : Type} [Field k]
    {a : k →+* R} (ha : a.Smooth) (σ : k →+* Ω) (τ : Ω →+* ℂ)
    (h : ∀ x : R →+* Ω, x.comp a = σ → X.GoodAt (τ.comp x)) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S),
      f.Etale ∧ f.FaithfullyFlat ∧
      ∃ (J : Type) (_ : Finite J) (v : X.bc f ⟶ const S J), ∀ c, Injective (v.app c) := by
  have hr : Ardy R := .of_embedding (τ.comp σ) a ha
  let D := {x : R →+* Ω // x.comp a = σ}
  choose S _ f c hf hc e using fun i : D => (h i i.2).split hr
  obtain ⟨t,ht⟩ := RingHom.exists_finite_etale_cover ha.finiteType_ET σ τ f hf
    (fun x hx => ⟨⟨x,hx⟩,_,hc ⟨x,hx⟩⟩)
  let J (i : t) := X.F (τ.comp i.val.val)
  have (i : t) : Finite (J i) := (h _ i.val.2).finite
  exact ⟨_,_,_,RingHom.etale_pi_cover (fun _ => hf _),ht,(Σ i, J i),inferInstance,
    embed_const (J := J) (fun i => (e i).some)⟩

end BSD.Plate.Web

end OAI.NumberTheory.BirchSwinnertonDyer
