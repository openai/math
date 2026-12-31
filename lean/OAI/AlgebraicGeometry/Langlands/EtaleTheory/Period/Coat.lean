module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Across
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Ride
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Tame

/-! A layer of paint: from an integral cohomology theory via its reduction B and a local identification with constants. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory

variable {T S X Y : Spc} {A : Coeff T} {D : Coeff S} {M N : Ab}

abbrev Tip (A : Coeff T) := Hat (X:=X) (tame properSite A)

abbrev letGo (A : Coeff T) := hm (X:=X) (loosen properSite A)

lemma letGo_iso {u : X ⟶ T} (h : properSite.Chart u) (i) :
    Function.Bijective (letGo A u i) :=
  ((loose_local properSite A).pull h).qi i

abbrev slash (g : S ⟶ T) (f : (A.pull g).Hom D) :=
  tameArrow properSite g f

lemma letGo_slash (g : S ⟶ T) (c : (A.pull g).Hom D) {u : X ⟶ T} {v : Y ⟶ S}
    (f : Y ⟶ X) (e : f ≫ u = v ≫ g) (i x) :
    hx g c f e i (letGo A u i x) =
      letGo D v i (hx g (slash g c) f e i x) :=
  hx_hm g (by ext; exact (loose_arrow properSite g c _ _ _).symm) f e i x

structure Coat (A : Coeff T) (M : Ab) where
  B : Coeff T
  red : A.Hom B
  key : (cache T M).Hom B
  hit : key.Local properSite

namespace Coat

variable (c : Coat A M)

abbrev rd := tameMap properSite c.red

abbrev th := threading properSite c.key

variable (u : X ⟶ T)

lemma iso (i) : Function.Bijective (hm c.th u i) :=
  (threading_local properSite c.hit u).qi i

def coat (i) : Tip A u i →+ Tickets X i M :=
  (AddEquiv.ofBijective _ (c.iso u i)).symm.toAddMonoidHom.comp (hm c.rd u i)

lemma edge (i x) : hm c.th u i (c.coat u i x) = hm c.rd u i x :=
  (AddEquiv.ofBijective _ (c.iso u i)).apply_symm_apply _

lemma loose_edge (i x) :
    hm c.key u i (c.coat u i x) = hm c.red u i (letGo A u i x) := by
  have l : (loosen properSite _).comp c.th = c.key := by
    ext; exact loose_thread ..
  have r : (loosen properSite _).comp c.rd = c.red.comp (loosen properSite _) := by
    ext; exact loose_map ..
  erw [← l,hm_comp,edge,← hm_comp,r]
  exact hm_comp ..

lemma coat_of (h : properSite.Chart u) {i x y}
    (e : hm c.key u i y = hm c.red u i (letGo A u i x)) :
    c.coat u i x = y :=
  have k : Function.Injective (hm c.key u i) := ((c.hit.pull h).qi i).1
  k ((c.loose_edge u i x).trans e.symm)

def Multiplicative (m : A.Pair A A) (p : M →+ M →+ M) : Prop :=
  ∃ n : c.B.Pair c.B c.B, m.Comm n c.red c.red c.red ∧
    (knit T p).Comm n c.key c.key c.key

lemma coat_cup {m : A.Pair A A} {p : M →+ M →+ M} (h : c.Multiplicative m p)
    {i j k : ℕ} (e : i+j=k) (x y) :
    c.coat u k (ht (tamePair properSite m) u e x y) =
      (knit X p).cup properSite e (c.coat u i x) (c.coat u j y) := by
  obtain ⟨n,l,r⟩ := h
  apply (c.iso u k).1
  rw [edge,rd,hm_ht _ (tame_comm properSite l)]
  refine Eq.trans ?_ (hm_ht u (thread_knit properSite p n _ _ _ r) e _ _).symm
  rw [← c.edge u i x, ← c.edge u j y]

variable {u} {v : Y ⟶ S} (d : Coat D N)

def Square (g : S ⟶ T) (a : (A.pull g).Hom D) (w : M →+ N) : Prop :=
  ∃ b : (c.B.pull g).Hom d.B,
    b.comp (c.red.pull g) = d.red.comp a ∧
    ∀ x, b.atX.f 0 ((c.key.app g).f 0 x) = item d.key (w x)

set_option backward.isDefEq.respectTransparency.types false in
lemma coat_arrow {g : S ⟶ T} {a : (A.pull g).Hom D} {w : M →+ N}
    (h : c.Square d g a w) (f : Y ⟶ X) (e : f ≫ u = v ≫ g) (i x) :
    d.coat v i (hx g (slash g a) f e i x) =
      (stash Y w).HH properSite i ((cache X M).pullH properSite f i (c.coat u i x)) := by
  obtain ⟨b,l,r⟩ := h
  apply (d.iso v i).1
  rw [edge]
  refine (hx_hm g (tame_square properSite g l) f e i x).symm.trans ?_
  rw [← c.edge u i x]
  refine (hx_hm g (thread_arrow properSite w g b c.key d.key r)
    f e i (c.coat u i x)).trans ?_
  rw [hx,AddMonoidHom.comp_apply,hr_cache]
  rfl

lemma coat_pull {t : Y ⟶ T} (f : Y ⟶ X) (e : f ≫ u = t) (i x) :
    c.coat t i (hr _ f e i x) =
      (cache X M).pullH properSite f i (c.coat u i x) := by
  apply (c.iso t i).1
  erw [edge,← hr_hm, ← c.edge u i x,hr_hm,hr_cache]
  rfl

lemma slash_id : slash (𝟙 T) A.id = (tame properSite A).id := by
  ext U v i x
  have e : (A.base properSite (𝟙 T) (y:=v) rfl).f i x = x := (A.term i).base_id x
  change (A.id.stalk properSite v).f i ((A.base properSite (𝟙 T) (y:=v) rfl).f i x) = x
  rw [e]
  obtain ⟨M,y,rfl⟩ := (A.term i).exists_germ x
  exact A.id.stalk_germ M i y

lemma coat_tick (d : Coat A N) {w : M →+ N}
    (h : c.Square d (𝟙 T) A.id w) (i x) :
    d.coat u i x = (stash X w).HH properSite i (c.coat u i x) := by
  have e := c.coat_arrow d h (𝟙 X) (u:=u) (v:=u) rfl i x
  rw [slash_id,hx,AddMonoidHom.comp_apply,hr_id,Coeff.pullH_id] at e
  erw [hm_id] at e
  exact e

end Coat
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
