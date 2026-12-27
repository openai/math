module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Mer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Maps

/-! # Finite Laurent readings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open SharedCat P2 Limits

namespace Shore

variable {R : Realization} {C : Type*} [Category* C] [Abelian C]
variable (J : Fog R ⥤ C)
variable {S T U : Set Nat.Primes}
variable {q r : ℝ} {a b : Caps}

open Log Wide

/-- Realize rational bands at depth zero. -/
@[instance_reducible] def cabinAQ (R : Realization) : Raw R.W.AQ ⥤ Fog R :=
  { Raw.baseChange R.W.aqΛ ⋙ cabin R with
    obj X := (cabin R).obj ((Raw.baseChange R.W.aqΛ).obj X)
    map f := (cabin R).map ((Raw.baseChange R.W.aqΛ).map f) }

instance : (cabinAQ R).Additive :=
  inferInstanceAs ((Raw.baseChange R.W.aqΛ ⋙ cabin R).Additive)

/-- The two paths to the cabin meet by definitional equality
(at default transparency). Named identity avoids rewriting across it. -/
def passage (U : Raw R.A) :
    (fog R).obj ((heart R).obj U) ⟶ (cabinAQ R).obj ((rat R).obj U) :=
  𝟙 ((cabinAQ R).obj ((rat R).obj U))

lemma passage_eq (U : Raw R.A) :
    passage U = 𝟙 ((fog R).obj ((heart R).obj U)) := rfl

instance (U : Raw R.A) : IsIso (passage U) :=
  inferInstanceAs (IsIso (𝟙 ((cabinAQ R).obj ((rat R).obj U))))

@[reassoc]
lemma passage_naturality {U V : Raw R.A} (f : U ⟶ V) :
    (fog R).map ((heart R).map f) ≫ passage V =
      passage U ≫ (cabinAQ R).map ((rat R).map f) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

variable (X : Shore R)
variable {p : Nat.Primes} {k l k' l' : ℝ}

open Band.Hom


private theorem appEq {D : Type*} [Category* D] [Preadditive D]
    {A B : Band D} {f g : A ⟶ B}
    {u : f.Allows k k'} {v : f.Allows l l'}
    {s : g.Allows k k'} {t : g.Allows l l'} (e : f = g) :
    f.app u v = g.app s t := by subst e; rfl

/-- Move between cutoffs on bands. -/
def drift (q) (p) (k l) :
    (rat R).obj ((X.floorBand q p).B k l) ⟶ (X.band p).B k l :=
  (X.slide p q 0).app (X.slide_col p q 0 k) (X.slide_col p q 0 l)

@[simp] lemma drift_zero (p) (k l) : X.drift 0 p k l = 𝟙 _ := by
  unfold drift
  exact (appEq (X.slide_refl p 0)).trans (app_id_self _ k l)

@[reassoc] lemma drift_tr (d : k' ≤ k) (e : l' ≤ l) :
    X.drift q p k l ≫ (X.band p).tr d e =
      (rat R).map ((X.floorBand q p).tr d e) ≫ X.drift q p k' l' := by
  change _ = (X.bandAt q p).tr d e ≫ _
  rw [drift,drift,tr_app,app_tr]

variable {Y : Shore R}

instance (q p k l) : IsIso (X.drift q p k l) :=
  (X.slide_strict p q 0).app k l


@[reassoc]
lemma Hom.Rep.drift_band {X : Shore R} {f : X ⟶ Y} {m : X.sea q ⟶ Y.sea r}
    (h : f.Rep m) (u : f.Allows p k k') (v : f.Allows p l l') :
    X.drift q p k l ≫ (f.band p).app u v =
      (rat R).map ((floorMap m p).app (u.atRep h) (v.atRep h)) ≫ Y.drift r p k' l' := by
  rw [drift,drift,app_app, ← push_app (rat R) (X.can p q) (Y.can p r),app_app]
  exact appEq (h.slide_band p)

/-- Change of coordinates on the physical band. -/
def bendBand (q p k l) :
    (fog R).obj ((heart R).obj ((X.floorBand q p).B k l)) ⟶
      (cabinAQ R).obj ((X.band p).B k l) :=
  passage _ ≫ (cabinAQ R).map (X.drift q p k l)

instance (q p k l) : IsIso (X.bendBand q p k l) := by unfold bendBand; infer_instance

lemma bendBand_zero (p k l) : X.bendBand 0 p k l = passage _ := by
  rw [bendBand,drift_zero,(cabinAQ R).map_id,Category.comp_id]

@[reassoc] lemma bendBand_tr (d : k' ≤ k) (e : l' ≤ l) :
    X.bendBand q p k l ≫ (cabinAQ R).map ((X.band p).tr d e) =
      (fog R).map ((heart R).map ((X.floorBand q p).tr d e)) ≫ X.bendBand q p k' l' := by
  rw [bendBand,bendBand,passage_naturality_assoc,Category.assoc,
    ← Functor.map_comp,← Functor.map_comp,drift_tr]

@[reassoc]
lemma Hom.Rep.bendBand_band {X : Shore R} {f : X ⟶ Y} {m : X.sea q ⟶ Y.sea r}
    (h : f.Rep m) (u : f.Allows p k k') (v : f.Allows p l l') :
    X.bendBand q p k l ≫ (cabinAQ R).map ((f.band p).app u v) =
      (fog R).map ((heart R).map ((floorMap m p).app (u.atRep h) (v.atRep h))) ≫
      Y.bendBand r p k' l' := by
  rw [bendBand,bendBand,passage_naturality_assoc,Category.assoc,
    ← Functor.map_comp,← Functor.map_comp,h.drift_band u v]


/-- Finite residue read at reference cutoff, in Fog. -/
def lip (q : ℝ) (a : Caps) (p : Nat.Primes) (l : ℝ)
    (h : k ≤ -a (.finite p)) :
    (fog R).obj (X.Γ q a) ⟶ (cabinAQ R).obj ((X.band p).B k l) :=
  (fog R).map (X.residue q a p l h) ≫ X.bendBand q p k l

@[reassoc] lemma lip_tr (h : k ≤ -a (.finite p)) (d : k' ≤ k) (e : l' ≤ l) :
    X.lip q a p l h ≫ (cabinAQ R).map ((X.band p).tr d e) =
      X.lip q a p l' (d.trans h) := by
  rw [lip,Category.assoc,bendBand_tr,← Category.assoc,← Functor.map_comp,residue_tr]
  rfl

@[reassoc]
lemma Hom.Pays.section_lip {X : Shore R} {f : X ⟶ Y} (h : f.Pays q a r b)
    (h₁ : k ≤ -a (.finite p)) (h₂ : k' ≤ -b (.finite p))
    (u : f.Allows p k k') (v : f.Allows p l l') :
    (fog R).map h.sectionMap ≫ Y.lip r b p l' h₂ =
      X.lip q a p l h₁ ≫ (cabinAQ R).map ((f.band p).app u v) := by
  rw [lip,lip,← Category.assoc,← Functor.map_comp,
    h.sectionMap_residue h.reaches.spec h₁ h₂ u v,Functor.map_comp,
    Category.assoc,Category.assoc,h.reaches.spec.bendBand_band]


@[reassoc] lemma raise_lip (e : q ≤ r) (d : Below a b) (l : ℝ)
    (h : k ≤ -b (.finite p)) :
    (fog R).map (X.raise e d) ≫ X.lip r b p l h =
      X.lip q a p l (h.trans (neg_le_neg (d p))) := by
  rw [raise,(Hom.Pays.id X e d).section_lip (h.trans (neg_le_neg (d p))) h
    (.id le_rfl) (.id le_rfl)]
  have t := (appEq (u := Hom.Allows.id le_rfl) (v := Hom.Allows.id le_rfl) (id_band p X)).trans (app_id_self _ k l)
  rw [t,(cabinAQ R).map_id,Category.comp_id]

variable [J.Additive]

@[instance_reducible]
def floorJ : Raw R.W.AQ ⥤ C :=
  { cabinAQ R ⋙ J with
    obj U := J.obj ((cabinAQ R).obj U)
    map f := J.map ((cabinAQ R).map f) }

instance : (floorJ J).Additive := inferInstanceAs ((cabinAQ R ⋙ J).Additive)

lemma reel_can (p) : (X.band p).CanPush (floorJ J) :=
  (((X.frame 0).band (.finite p)).push (rat R)).canPush _

/-- Finite band in realization. -/
abbrev reel (p : Nat.Primes) : Band C :=
  (X.band p).push (floorJ J) (X.reel_can J p)

variable {X}

def Hom.reel (f : X ⟶ Y) (p) : X.reel J p ⟶ Y.reel J p :=
  (f.band p).push _ _ _

@[instance_reducible]
def reels (p : Nat.Primes) : Shore R ⥤ Band C where
  obj X := X.reel J p
  map f := f.reel J p
  map_id X := by rw [Hom.reel,id_band,push_id]
  map_comp {X Y Z} f g := by
    rw [Hom.reel,comp_band,push_comp _ _ (Y.reel_can J p)]
    rfl

instance (p : Nat.Primes) : (reels J p).Additive where
  map_add := by
    dsimp only [reels,Hom.reel]; intro; intros
    rw [add_band,push_add]

lemma Hom.Allows.reel {f : X ⟶ Y} (u : f.Allows p k k') :
    (f.reel J p).Allows k k' :=
  u.band.push ..

lemma reel_app {f : X ⟶ Y} (u : f.Allows p k k') (v : f.Allows p l l') :
    (f.reel J p).app (u.reel J) (v.reel J) =
      (floorJ J).map ((f.band p).app u v) :=
  push_app ..


variable (X)

/-- Piece of a finite Laurent reading. -/
def piece (q : ℝ) (a : Caps) (p : Nat.Primes) (l : ℝ)
    (h : k ≤ -a (.finite p)) :
    (flash J).obj (X.Γ q a) ⟶ IP.const.obj ((X.reel J p).B k l) :=
  (mist J).map (X.lip q a p l h)

@[reassoc] lemma piece_tr (h : k ≤ -a (.finite p)) (d : k' ≤ k) (e : l' ≤ l) :
    X.piece J q a p l h ≫ IP.const.map ((X.reel J p).tr d e) =
      X.piece J q a p l' (d.trans h) :=
  ((mist J).map_comp ..).symm.trans (congrArg _ (X.lip_tr h d e))

lemma piece_zero (l : ℝ) (h : k ≤ -a (.finite p)) (hl : l ≤ -a (.finite p)) :
    X.piece J q a p l h = 0 := by
  simp [piece,lip,X.residue_zero q a p l h hl]

@[reassoc] lemma raise_piece (e : q ≤ r) (d : Below a b) (l : ℝ)
    (h : k ≤ -b (.finite p)) :
    (flash J).map (X.raise e d) ≫ X.piece J r b p l h =
      X.piece J q a p l (h.trans (neg_le_neg (d p))) :=
  ((mist J).map_comp ..).symm.trans (congrArg _ (X.raise_lip e d l h))

variable {X}

@[reassoc]
lemma Hom.Pays.section_piece {f : X ⟶ Y} (h : f.Pays q a r b)
    (h₁ : k ≤ -a (.finite p)) (h₂ : k' ≤ -b (.finite p))
    (u : f.Allows p k k') (v : f.Allows p l l') :
    X.piece J q a p l h₁ ≫
      IP.const.map ((f.reel J p).app (u.reel J) (v.reel J)) =
      (flash J).map h.sectionMap ≫ Y.piece J r b p l' h₂ := by
  rw [reel_app J u v]
  exact ((mist J).map_comp ..).symm.trans
    ((congrArg _ (h.section_lip h₁ h₂ u v).symm).trans ((mist J).map_comp ..))

variable (X)

def strand (q : ℝ) (a : Caps) (p : Nat.Primes) (h : k ≤ -a (.finite p)) :
    (flash J).obj (X.Γ q a) ⟶ (X.reel J p).tail k :=
  (X.reel J p).tailLift (fun l => X.piece J q a p l h)
    (fun _ _ e => X.piece_tr J h le_rfl e)


@[reassoc] lemma strand_π (h : k ≤ -a (.finite p)) (l : ℝ) :
    X.strand J q a p h ≫ (X.reel J p).tailπ k l = X.piece J q a p l h :=
  (X.reel J p).tailLift_π ..

@[reassoc] lemma strand_tr (h : k ≤ -a (.finite p)) (d : k' ≤ k) :
    X.strand J q a p h ≫ (X.reel J p).tailTr d = X.strand J q a p (d.trans h) :=
  (X.reel J p).tail_ext fun l => by
    rw [Category.assoc,Band.tailTr_π,strand_π_assoc,piece_tr,strand_π]

@[reassoc] lemma raise_strand (e : q ≤ r) (d : Below a b) (h : k ≤ -b (.finite p)) :
    (flash J).map (X.raise e d) ≫ X.strand J r b p h =
      X.strand J q a p (h.trans (neg_le_neg (d p))) :=
  (X.reel J p).tail_ext fun l => by rw [Category.assoc,strand_π,raise_piece,strand_π]

variable {X}

@[reassoc] lemma Hom.Pays.section_strand {f : X ⟶ Y} (h : f.Pays q a r b)
    (h₁ : k ≤ -a (.finite p)) (h₂ : k' ≤ -b (.finite p))
    (u : f.Allows p k k') :
    X.strand J q a p h₁ ≫ (f.reel J p).tailMap (u.reel J) =
      (flash J).map h.sectionMap ≫ Y.strand J r b p h₂ := by
  apply Band.tail_ext
  intro l
  obtain ⟨t,v⟩ := f.high p l
  rw [Category.assoc,tailMap_π _ (u.reel J) (v.reel J),strand_π_assoc,
    h.section_piece J h₁ h₂ u v,Category.assoc,strand_π]

variable (X)

/-- Laurent reading on all Mer. -/
def merLocal (S) (p) : X.mer J S ⟶ (X.reel J p).laur :=
  X.merDesc J
    (fun q {a} _ => X.strand J q a p le_rfl ≫ (X.reel J p).tailι _)
    (fun _ d _ _ => by
      rw [raise_strand_assoc, ← X.strand_tr J le_rfl (neg_le_neg (d p)),
        Category.assoc,Band.tailTr_ι])

@[reassoc] lemma ι_merLocal (q) (ha : Support S a) (h : k ≤ -a (.finite p)) :
    X.ι J q ha ≫ X.merLocal J S p = X.strand J q a p h ≫ (X.reel J p).tailι k := by
  rw [← X.strand_tr J le_rfl h,Category.assoc,Band.tailTr_ι]
  exact X.ι_merDesc J _ _ q ha

@[reassoc] lemma ι_merLocal_head (q) (ha : Support S a)
    (h : k ≤ -a (.finite p)) (l : ℝ) :
    X.ι J q ha ≫ X.merLocal J S p ≫ (X.reel J p).headπ l =
      X.piece J q a p l h ≫ (X.reel J p).headι k l := by
  rw [ι_merLocal_assoc _ _ _ _ h,Band.tailι_headπ,strand_π_assoc]

@[reassoc] lemma ι_merLocal_zero (q) (ha : Support S a)
    (h : k ≤ -a (.finite p)) :
    X.ι J q ha ≫ X.merLocal J S p ≫ (X.reel J p).headπ k = 0 := by
  rw [ι_merLocal_head _ _ _ _ h,piece_zero _ _ _ _ h,zero_comp]


@[reassoc] lemma widen_merLocal (d : S ⊆ T) (p) :
    X.widen J d ≫ X.merLocal J T p = X.merLocal J S p := by
  apply mer_ext
  intro q a ha
  rw [ι_widen_assoc,ι_merLocal _ _ _ _ le_rfl,ι_merLocal _ _ _ _ le_rfl]

variable {X}

@[reassoc]
lemma Hom.In.merMap_merLocal {f : X ⟶ Y} (h : f.In S) (p) :
    merMap J h ≫ Y.merLocal J S p = X.merLocal J S p ≫ (f.reel J p).laurMap := by
  apply mer_ext
  intro q a ha
  obtain ⟨r,b,hb,t⟩ := h.pays q ha
  rw [ι_merMap_assoc J h t ha hb,ι_merLocal_assoc _ _ _ _ le_rfl,
    ι_merLocal _ _ _ _ le_rfl,tailι_map _ ((t.spends p).reel J),
    t.section_strand_assoc J le_rfl le_rfl (t.spends p)]

namespace Restrict

@[instance_reducible] def reels (S) (p : Nat.Primes) :
    Restrict R S ⥤ Band C :=
  { forget R S ⋙ Shore.reels J p with
    obj X := X.reel J p
    map f := f.under.reel J p }

instance : (reels J S p).Additive :=
  inferInstanceAs ((forget R S ⋙ Shore.reels J p).Additive)

@[instance_reducible] def toLocal (S) (p : Nat.Primes) :
    waters J S ⟶ reels J S p ⋙ Band.laurFunctor C where
  app X := X.merLocal J S p
  naturality _ _ f := f.mem.merMap_merLocal J p

end Restrict
end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
