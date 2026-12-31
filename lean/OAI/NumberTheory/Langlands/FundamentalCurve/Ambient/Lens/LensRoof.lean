module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Recognize
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheafify
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverInduction

/-!
A roof in the ambient category locally hits every map from a realized test.
Realized tests are tight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}

namespace Lens

variable (L : Lens D C) {X Y : D.Test} {A B : C}

lemma see_roof (r : Roof A) {P : D.Sh} {s t : L.observe.obj A ⟶ P}
    (h : ∀ i, L.observe.map (r.p i) ≫ s = L.observe.map (r.p i) ≫ t) : s = t := by
  let e := L.observe.objObjPreimageIso P
  obtain ⟨s',hs⟩ := L.observe.map_surjective (s ≫ e.inv)
  obtain ⟨t',ht⟩ := L.observe.map_surjective (t ≫ e.inv)
  have : s' = t' := r.ext fun i => L.observe.map_injective (by
    rw [L.observe.map_comp,L.observe.map_comp,hs,ht,← Category.assoc,h,Category.assoc])
  exact (cancel_mono e.inv).mp (by rw [← hs, ← ht,this])

def parcel (r : Roof A) : D.Psh where
  obj X := Σ i : r.I, L.obj X.unop ⟶ r.obj i
  map p := ↾fun s => ⟨s.1, L.map p.unop ≫ s.2⟩
  map_id _ := by ext : 1; simp; rfl
  map_comp _ _ := by ext : 1; simp; rfl

def unpack (r : Roof A) : L.parcel r ⟶ L.test A where
  app _ := ↾fun s => s.2 ≫ r.p s.1
  naturality _ _ _ := by ext; exact Category.assoc ..

lemma lift_roof (r : Roof A) (f : L.obj X ⟶ A) :
    Locally X (fun _ p => ∃ i u, u ≫ r.p i = L.map p ≫ f) := by
  let P : D.Sh := ⟨_, sheafy (L.parcel r)⟩
  let t : P ⟶ L.observe.obj A := ⟨sheafifyLift _ (L.unpack r) (L.sheaf A)⟩
  have step {Y} (i) (g : L.obj Y ⟶ r.obj i) :
      asec t.hom Y (ηsec (L.parcel r) Y ⟨i,g⟩) = g ≫ r.p i :=
    sheafifyLift_ηsec (L.unpack r) (L.sheaf A) _
  have ht : Epi t := by
    constructor
    intro Q a b e
    apply L.see_roof r
    intro i
    ext Y g
    change asec a.hom _ (g ≫ r.p i) = asec b.hom _ (g ≫ r.p i)
    erw [← step]
    exact congrArg (fun h : P ⟶ Q => asec h.hom _ (ηsec (L.parcel r) _ ⟨i,g⟩)) e
  refine ((sheaf_epi_iff t).mp ht X f).bind ?_
  rintro Y p ⟨s,e⟩
  refine (locally_ηsec (F := L.parcel r) s).mono ?_
  rintro Z q ⟨⟨i,g⟩,h⟩
  refine ⟨i,g, ?_⟩
  rw [L.map_comp, Category.assoc, ← step,h]
  erw [← rsec_asec,e]
  rfl

/-- Canonical roof by realized tests. -/
def probes (A : C) : Roof A where
  I := Σ X, L.obj X ⟶ A
  obj i := L.obj i.1
  p i := i.2
  ext h := L.ext (fun f => h ⟨_,f⟩)

lemma cover_ext {ι : Type*} {Y : ι → D.Test} {p : ∀ i, Y i ⟶ X} (hp : Covering p)
    {u v : L.obj X ⟶ A} (h : ∀ i, L.map (p i) ≫ u = L.map (p i) ≫ v) : u = v :=
  hp.ext (L.sheaf A) h

lemma tight [IsSite D] (X) : Tight (L.obj X) := by
  classical
  intro r
  obtain ⟨c,hc⟩ := (L.lift_roof r (𝟙 _)).vcover
  choose i u hu using hc
  let := Fintype.ofFinite c.ι
  refine ⟨Finset.univ.image i, ?_⟩
  intro _ f g h
  apply L.cover_ext c.covering
  intro j
  have e := h (i j) (by simp)
  have w : L.map (c.f j) = u j ≫ r.p (i j) := by simpa using (hu j).symm
  rw [w,Category.assoc,e,Category.assoc]

end Lens
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
