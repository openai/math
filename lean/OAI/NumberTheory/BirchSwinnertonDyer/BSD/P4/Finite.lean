module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreCategory

/-! # Finite readings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open P2 Wide Log Depth

namespace Shore

variable {R : Realization} {X Y Z : Shore R} {q r t : ℝ}

lemma finite_ne_arch (p : Nat.Primes) : (Place.finite p : Place ℚ) ≠ arch := by
  intro e
  cases e

/-- Finite integral band reading at the specified cutoffs. -/
abbrev floorMap (m : X.sea q ⟶ Y.sea r) (p : Nat.Primes) :
    X.floorBand q p ⟶ Y.floorBand r p :=
  m.finiteMap (.finite p) (finite_ne_arch _)

/-- Finite rational band reading. -/
abbrev read (m : X.sea q ⟶ Y.sea r) (p : Nat.Primes) :
    X.band p ⟶ Y.band p :=
  X.readBand p Y (floorMap m p)

variable (p : Nat.Primes) {f : X ⟶ Y}

lemma read_rise (X : Shore R) (a : q ≤ r) :
    read (X.rise a) p = 𝟙 _ :=
  X.readBand_inc ..

@[reassoc]
lemma read_comp (m : X.sea q ⟶ Y.sea r) (n : Y.sea r ⟶ Z.sea t) :
    read (m ≫ n) p = read m p ≫ read n p :=
  X.readBand_comp p Y Z (floorMap m p) (floorMap n p)

namespace Hom

namespace Rep

variable {q' r' : ℝ} {m : X.sea q ⟶ Y.sea r} {n : X.sea q' ⟶ Y.sea r'}

lemma read_compare (h : f.Rep m) (k : f.Rep n) (a : q ≤ q') (b : r ≤ r') :
    read m p = read n p := by
  have e := congrArg (read · p) (h.compare k a b)
  simpa only [read_comp,read_rise,Category.comp_id,Category.id_comp] using e


lemma read_unique (h : f.Rep m) (k : f.Rep n) : read m p = read n p := by
  obtain ⟨s,l⟩ := f.reaches (max q q')
  have u := (l.post (le_max_left s (max r r'))).spec
  rw [h.read_compare p u (le_max_left ..) (le_max_of_le_right (le_max_left ..)),
      k.read_compare p u (le_max_right ..) (le_max_of_le_right (le_max_right ..))]

end Rep

/-- The rational band reading, independent of representatives. -/
def band (f : X ⟶ Y) (p) : X.band p ⟶ Y.band p :=
  read (f.reaches 0).choose_spec.rep p

lemma Rep.band {m : X.sea q ⟶ Y.sea r} (h : f.Rep m) :
    f.band p = read m p :=
  (f.reaches 0).choose_spec.spec.read_unique p h

end Hom

@[simp] lemma id_band (X : Shore R) : Hom.band (𝟙 X) p = 𝟙 _ := by
  rw [(Hom.Rep.rise X (le_refl 0)).band,read_rise]

@[simp] lemma comp_band (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).band p = f.band p ≫ g.band p := by
  obtain ⟨r,h⟩ := f.reaches 0
  obtain ⟨t,k⟩ := g.reaches r
  rw [h.spec.band,k.spec.band,(h.spec.comp k.spec).band,read_comp]


@[simp] lemma add_band (f g : X ⟶ Y) :
    (f+g).band p = f.band p + g.band p := by
  obtain ⟨r,h⟩ := f.reaches 0
  obtain ⟨t,k⟩ := g.reaches 0
  have u := (h.post (le_max_left r t)).spec
  have v := (k.post (le_max_right r t)).spec
  rw [u.band,v.band,(u.add v).band]
  exact X.readBand_add ..

@[instance_reducible]
def finiteBand (R : Realization) (p : Nat.Primes) :
    Shore R ⥤ Band (Raw R.W.AQ) where
  obj X := X.band p
  map f := f.band p
  map_id := id_band p
  map_comp := comp_band p

instance (R : Realization) (p : Nat.Primes) : (finiteBand R p).Additive where
  map_add := add_band ..

@[simp] lemma zero_band : (0 : X ⟶ Y).band p = 0 :=
  (finiteBand R p).map_zero ..

@[simp] lemma neg_band (f : X ⟶ Y) : (-f).band p = -f.band p :=
  (finiteBand R p).map_neg

@[simp] lemma sub_band (f g : X ⟶ Y) : (f-g).band p = f.band p - g.band p :=
  (finiteBand R p).map_sub

lemma sum_band {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).band p = ∑ i ∈ s, (f i).band p :=
  (finiteBand R p).map_sum ..

namespace Hom

/-- Finite endpoint condition. -/
def Allows (f : X ⟶ Y) (p : Nat.Primes) (k l : ℝ) : Prop :=
  (f.band p).Allows k l

variable {p} {f' : X ⟶ Y} {g : Y ⟶ Z}
variable {k l k' l' j : ℝ} {m : X.sea q ⟶ Y.sea r}

lemma Rep.allows (h : f.Rep m) :
    f.Allows p k l ↔ (floorMap m p).Allows k l := by
  rw [Allows,h.band]; exact X.readBand_allows ..

@[reassoc] lemma Rep.slide_band (h : f.Rep m) (p) :
    X.slide p q 0 ≫ f.band p =
      (floorMap m p).push (rat R) (X.can p q) (Y.can p r) ≫ Y.slide p r 0 := by
  rw [h.band]
  exact X.readBand_naturality ..

lemma high (f : X ⟶ Y) (p) (l) : ∃ k, f.Allows p k l :=
  (f.band p).high _

lemma low (f : X ⟶ Y) (p) (k) : ∃ l, f.Allows p k l :=
  (f.band p).low _

namespace Allows

lemma band (h : f.Allows p k l) : (f.band p).Allows k l := h

lemma atRep (h : f.Allows p k l) (e : f.Rep m) : (floorMap m p).Allows k l :=
  e.allows.mp h

lemma mono (h : f.Allows p k l) (a : k ≤ k') (b : l' ≤ l) : f.Allows p k' l' :=
  h.band.mono a b

lemma id (a : l ≤ k) : Allows (𝟙 X) p k l := by
  rw [Allows,id_band]; exact .id _ a


lemma comp (a : f.Allows p k l) (b : g.Allows p l j) : (f ≫ g).Allows p k j := by
  rw [Allows,comp_band]; exact a.band.comp b

lemma zero : (0 : X ⟶ Y).Allows p k l := by
  rw [Allows,zero_band]; exact .zero ..

lemma add (a : f.Allows p k l) (b : f'.Allows p k l) : (f+f').Allows p k l := by
  rw [Allows,add_band]; exact a.band.add b

lemma neg (a : f.Allows p k l) : (-f).Allows p k l := by
  rw [Allows,neg_band]; exact a.band.neg

lemma sub (a : f.Allows p k l) (b : f'.Allows p k l) : (f-f').Allows p k l := by
  rw [sub_eq_add_neg]; exact a.add b.neg

lemma sum {I : Type*} {s : Finset I} {f : I → (X ⟶ Y)}
    (a : ∀ i ∈ s, (f i).Allows p k l) : (∑ i ∈ s, f i).Allows p k l :=
  Finset.sum_induction _ (Allows · p k l) (fun _ _ => add) zero a

end Allows

/-- Respect zero away from the designated finite places `S`
(which may be infinite in number). -/
def In (f : X ⟶ Y) (S : Set Nat.Primes) : Prop :=
  ∀ p ∉ S, f.Allows p 0 0

variable {S T : Set Nat.Primes}

lemma Rep.in_iff (h : f.Rep m) :
    f.In S ↔ ∀ p ∉ S, (floorMap m p).Allows 0 0 := by
  simp only [In,h.allows]


lemma almost (f : X ⟶ Y) : ∀ᶠ p in Filter.cofinite, f.Allows p 0 0 := by
  obtain ⟨_,h⟩ := f.reaches 0
  have i : Function.Injective (fun p : Nat.Primes => (Place.finite p : Place ℚ)) := by
    intro a b e
    cases e
    rfl
  exact (i.tendsto_cofinite.eventually h.rep.almost).mono fun _ b =>
    h.spec.allows.mpr (b _)

lemma exists_in (f : X ⟶ Y) : ∃ S : Finset Nat.Primes, f.In S :=
  ⟨(Filter.eventually_cofinite.mp f.almost).toFinset, fun p hp => by
    simpa only [Finset.mem_coe,Set.Finite.mem_toFinset,_root_.Set.mem_ofPred_eq,not_not] using hp⟩

namespace In

lemma mono (h : f.In S) (e : S ⊆ T) : f.In T :=
  fun p hp => h p (mt (@e p) hp)

lemma univ : f.In Set.univ :=
  fun p hp => (hp (Set.mem_univ p)).elim

lemma id : In (𝟙 X) S := fun _ _ => .id le_rfl

lemma comp (a : f.In S) (b : g.In S) : (f ≫ g).In S :=
  fun _ e => (a _ e).comp (b _ e)

lemma zero : (0 : X ⟶ Y).In S := fun _ _ => .zero

lemma add (a : f.In S) (b : f'.In S) : (f+f').In S :=
  fun _ e => (a _ e).add (b _ e)

lemma neg (a : f.In S) : (-f).In S := fun _ e => (a _ e).neg

lemma sub (a : f.In S) (b : f'.In S) : (f-f').In S :=
  fun _ e => (a _ e).sub (b _ e)

lemma sum {I : Type*} {s : Finset I} {f : I → (X ⟶ Y)}
    (a : ∀ i ∈ s, (f i).In S) : (∑ i ∈ s, f i).In S :=
  fun _ e => .sum (fun i m => a i m _ e)

end In
end Hom
end Shore

namespace Calm

open Shore
variable {R : Realization} {X Y : Calm R} (f : X ⟶ Y) (q : ℝ)
variable {p : Nat.Primes} {k l : ℝ} {S : Set Nat.Primes}

lemma carry_band (p) : f.carry.band p =
    X.readBand p Y.toShore ((f.app q).localMap (.finite p)) :=
  (f.rep q).band p

lemma carry_allows :
    f.carry.Allows p k l ↔ ((f.app q).localMap (.finite p)).Allows k l :=
  (f.rep q).allows

lemma carry_in :
    f.carry.In S ↔ ∀ p ∉ S, ((f.app q).localMap (.finite p)).Allows 0 0 :=
  (f.rep q).in_iff

variable {f} {a : Pole (Place ℚ)}

lemma Fits.carry_allows (h : Fits f a) (e : l ≤ k - a (.finite p)) :
    f.carry.Allows p k l := by
  apply (Calm.carry_allows f 0).mpr
  refine (h 0 (.finite p) k).mono le_rfl ?_
  rw [Fee.shift_apply, Toll.shift_edge]
  exact e

lemma Fits.carry_in (h : Fits f a) (e : ∀ p ∉ S, a (.finite p) ≤ 0) :
    f.carry.In S :=
  fun p hp => h.carry_allows (sub_nonneg.mpr (e p hp))

lemma Fits.strict_in (h : Fits f 0) : f.carry.In S :=
  h.carry_in (fun _ _ => le_rfl)

end Calm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
