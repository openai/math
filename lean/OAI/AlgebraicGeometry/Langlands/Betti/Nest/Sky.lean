module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Discontinuous

/-! # Discontinuous coefficients from probe-compatible coordinates -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory Function

variable {S : Site} {X Y Z : Spc}

structure Sky (S : Site) (A : Psh X) where
  pt {Y : Spc} : (Y ⟶ X) → Type
  map {Y Z : Spc} (u : Y ⟶ X) (f : Z ⟶ Y) : pt (f ≫ u) → pt u
  tag {Y : Spc} (u : Y ⟶ X) : pt u → S.Pt Y
  inj {Y : Spc} (u : Y ⟶ X) : Injective (tag u)
  tag_map {Y Z : Spc} (u : Y ⟶ X) (f : Z ⟶ Y) (y) :
    tag u (map u f y) = (tag _ y).map f
  fill {Y : Spc} (u : Y ⟶ X) (q : S.Pt Y) (x) :
    tag (𝟙 X) x = q.map u → ∃ y, tag u y = q
  tail {Y : Spc} (u : Y ⟶ X) : pt u → EtaleTheory.Ab
  peek {Y : Spc} (u : Y ⟶ X) (y) : A.val u →+ tail u y
  bij {Y : Spc} (u : Y ⟶ X) : Bijective (fun s y => peek u y s)
  localPeek {Y Z : Spc} (u : Y ⟶ X) (f : Z ⟶ Y) (hu : S.Chart u) (hv : S.Chart (f ≫ u)) (z) :
    ∃ e : tail u (map u f z) ≃+ tail _ z, ∀ s, peek _ z (A.r u f s) = e (peek _ _ s)

namespace Sky

variable {A : Psh X} (K : Sky S A) {u : Y ⟶ X}

abbrev base (u : Y ⟶ X) := K.map (𝟙 X) u

@[instance_reducible]
def stalk (p : S.Pt X) : EtaleTheory.Ab :=
  .of (∀ x : {x // K.tag (𝟙 X) x = p}, K.tail _ x.val)

lemma localBase (hu : S.Chart u) (y) (x)
    (h : K.tag (𝟙 X) x = (K.tag u y).map u) :
    ∃ e : K.tail u y ≃+ K.tail (𝟙 X) x,
      ∀ s, e (K.peek u y (A.ρ u s)) = K.peek _ x s := by
  have : x = K.base u y := K.inj _ (h.trans (K.tag_map (𝟙 X) u y).symm)
  subst x
  obtain ⟨e,he⟩ := K.localPeek (𝟙 X) u (S.id _) hu y
  exact ⟨e.symm,fun s => e.symm_apply_eq.mpr (he s)⟩

lemma seek (hu : S.Chart u) (q : S.Pt Y) (x)
    (h : K.tag (𝟙 X) x = q.map u) :
    ∃ a : A.val u →+ K.tail _ x,
      (∀ s, a (A.ρ u s) = K.peek _ x s) ∧
      ∀ y, K.tag u y = q → ∃ e : K.tail u y ≃+ K.tail _ x, ∀ t, a t = e (K.peek u y t) := by
  obtain ⟨y,rfl⟩ := K.fill _ _ _ h
  obtain ⟨e,he⟩ := K.localBase hu y x h
  refine ⟨e.toAddMonoidHom.comp (K.peek _ y),he,fun y' h' => ?_⟩
  obtain rfl := K.inj _ h'
  exact ⟨e,fun _ => rfl⟩

def coord (hu : S.Chart u) : A.val u →+ ∀ q : S.Pt Y, K.stalk (q.map u) :=
  AddMonoidHom.pi fun q => AddMonoidHom.pi fun x => (K.seek hu q _ x.property).choose

lemma coord_ρ (hu : S.Chart u) (s q x) :
    K.coord hu (A.ρ u s) q x = K.peek _ x.val s :=
  (K.seek hu q _ x.property).choose_spec.1 s

lemma coord_eq (hu : S.Chart u) (y q) (h : K.tag u y = q)
    (x : {x // K.tag (𝟙 X) x = q.map u}) :
    ∃ e : K.tail u y ≃+ K.tail _ x.val,
      ∀ t, K.coord hu t q x = e (K.peek u y t) :=
  (K.seek hu q _ x.property).choose_spec.2 y h

lemma peek_surj (y) : Surjective (K.peek u y) := by
  classical
  intro t
  obtain ⟨s,hs⟩ := (K.bij u).2 (Pi.single y t)
  exact ⟨s, (congrFun hs y).trans (Pi.single_eq_same ..)⟩

lemma coord_bijective (hu : S.Chart u) : Bijective (K.coord hu) := by
  let x y : {x // K.tag (𝟙 X) x = (K.tag u y).map u} :=
    ⟨_,K.tag_map (𝟙 X) u y⟩
  choose e he using fun y => K.coord_eq hu y _ rfl (x y)
  constructor
  · intro s t h
    exact (K.bij u).1 (funext fun y => (e y).injective (by rw [← he,← he,h]))
  · intro v
    obtain ⟨s,hs⟩ := (K.bij u).2 (fun y => (e y).symm (v _ (x y)))
    refine ⟨s,?_⟩
    funext q i
    obtain ⟨y,rfl⟩ := K.fill u q _ i.property
    have : i = x y := Subtype.ext (K.inj _ (i.property.trans (x y).property.symm))
    rw [this,he]
    exact (e y).eq_symm_apply.mp (congrFun hs y)

lemma natural (f : Z ⟶ Y) (hu : S.Chart u) (hv : S.Chart (f ≫ u)) (s q) :
    K.coord hv (A.r u f s) q = K.coord hu s (q.map f) := by
  funext x
  obtain ⟨z,k⟩ := K.fill _ _ _ x.property
  obtain ⟨t,ht⟩ := K.peek_surj x.val (K.coord hu s (q.map f) x)
  have k' : K.tag u (K.map u f z) = q.map f := by rw [K.tag_map,k]
  obtain ⟨e,he⟩ := K.coord_eq hu _ _ k' x
  obtain ⟨d,hd⟩ := K.coord_eq hv _ _ k x
  have p : K.peek u (K.map u f z) (A.ρ u t) = K.peek u (K.map u f z) s := by
    apply e.injective
    erw [← he,← he,K.coord_ρ,ht]
  obtain ⟨c,hc⟩ := K.localPeek u f hu hv z
  calc
    _ = K.coord hv (A.r u f (A.ρ u t)) q x := by rw [hd,hd,hc,hc,p]
    _ = _ := by rw [Psh.r_ρ,K.coord_ρ,ht]

include K in
lemma discontinuous : A.Discontinuous S :=
  ⟨⟨K.stalk,K.coord,K.coord_bijective,K.natural⟩⟩

end Sky
end OAI.AlgebraicGeometry.Langlands.Betti.Nest
