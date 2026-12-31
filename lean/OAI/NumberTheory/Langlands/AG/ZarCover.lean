module

public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-!
# Zariski-density on perfect tests and Zariski image
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y Z : Space k}

lemma Subsp.Saturated.zariski [Zariski X] {S : Subsp X} (h : S.Saturated) :
    Zariski S.space where
  existsUnique_glue D hD f := by
    obtain ⟨x,e,r⟩ := Zariski.existsUnique_glue D hD (f ≫ S.ι)
    have hx : S.mem x := by
      apply h
      refine hD.mono fun φ hφ => ?_
      rw [e φ hφ]
      exact (f.app ⟨φ,hφ⟩).2
    refine ⟨⟨x,hx⟩,fun _ φ hφ => Subtype.ext (e φ hφ), ?_⟩
    intro y hy
    exact Subtype.ext (r y.1 fun _ φ hφ => congrArg Subtype.val (hy φ hφ))

lemma Subsp.Saturated.relZariski {S : Subsp X} (h : S.Saturated) : RelZariski S.ι := by
  intro A T i f j sq
  have := (h.preimage j).zariski
  exact (BaseStable.factor RelZariski (S.isPullback_preimage j).flip
    (AG.relZariski _) sq (𝟙 _) rfl).dom

def PerfectZarSurj (p : ℕ) (f : X ⟶ Y) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (y : Y A), (Subsp.range f).LocalMem y

lemma ZarSurj.perfectZarSurj {f : X ⟶ Y} (h : ZarSurj f) (p : ℕ) : PerfectZarSurj p f :=
  fun _ _ y => h y

variable {p : ℕ}

lemma PerfectZarSurj.fst {f : X ⟶ Y} (h : PerfectZarSurj p f) (g : Z ⟶ Y) :
    PerfectZarSurj p (pb.fst g f) := by
  intro A _ z
  refine (h (g.app z)).mono ?_
  rintro _ φ ⟨x,hx⟩
  exact ⟨⟨(_,x), (g.naturality φ z).trans hx.symm⟩,rfl⟩

lemma PerfectZarSurj.comp [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : PerfectZarSurj p f) (k : PerfectZarSurj p g) :
    PerfectZarSurj p (f ≫ g) := by
  intro A _ z
  apply Subsp.LocalMem.of_local
  intro r
  obtain ⟨s,hs,y,e⟩ := (k z r).exists_away
  have := perfectRing_away p s
  have hz : (Subsp.range (f ≫ g)).LocalMem (g.app y) := by
    refine (h y).mono ?_
    rintro _ φ ⟨x,hx⟩
    rw [← g.naturality, ← hx]
    exact ⟨x,rfl⟩
  refine .of_away hs fun ψ => ?_
  rw [Space.map_comp, ← e]
  exact hz.map ψ

/-- Zariski image. -/
def PerfectZarSurj.image (f : X ⟶ Y) := (Subsp.range f).saturate

namespace PerfectZarSurj
variable (f : X ⟶ Y)

lemma sat : (image f).Saturated := (Subsp.range f).saturated_saturate

def lift : X ⟶ (image f).space :=
  (image f).lift f (fun x => (Subsp.range f).le_saturate ⟨x,rfl⟩)

lemma surj : ZarSurj (lift f) := by
  intro A y
  have : (Subsp.range f).LocalMem y.1 := y.2
  refine this.mono ?_
  rintro _ _ ⟨x,hx⟩
  exact ⟨x,Subtype.ext hx⟩

lemma equiv {f : X ⟶ Y} (h : PerfectZarSurj p f) :
    PerfectEquiv p (image f).ι :=
  fun _ _ => ⟨Subtype.val_injective,fun y => ⟨⟨y,h y⟩,rfl⟩⟩

lemma mem {T} (g : T ⟶ Z) (u : Z ⟶ Y) (hg : ZarSurj g) (v : T ⟶ X)
    (e : v ≫ f = g ≫ u) {A} (z : Z A) :
    (image f).mem (u.app z) := by
  change (Subsp.range f).LocalMem _
  refine (hg z).mono ?_
  rintro _ φ ⟨t,ht⟩
  rw [← u.naturality, ← ht, ← Space.comp_app, ← e]
  exact ⟨_,rfl⟩

end PerfectZarSurj
end OAI.NumberTheory.Langlands.AG

