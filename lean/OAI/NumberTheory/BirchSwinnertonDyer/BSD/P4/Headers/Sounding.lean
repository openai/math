module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Heads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import Mathlib.CategoryTheory.Filtered.Final

/-! # Exactness in the coefficient, then realization -/

@[expose] public section
noncomputable section

/-! ## Coefficient sequences -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide P2 Rec Shore Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Towers Billed Voyage

variable {R : Realization} {S : Finset Nat.Primes}

namespace Voyage
open Log
variable (A : Voyage R) {a b : Route S} {t u : ℝ}

@[instance_reducible]
def bank : Billed R .L :=
  ⟨_,A.weather.banks.easy.lane⟩

@[instance_reducible]
def beta (t : ℝ) (a : Route S) : A.port t a ⟶ A.bank :=
  ⟨(fun i => ((A.X i).portFrame t (a.p i)).inl),
    R.W.extend_rembed.toRTransport.rwt (A.fair.fleet.docked (Raw.pack _) t a.tidy).incl⟩

lemma beta_app (t : ℝ) (a : Route S) (i) :
    (A.beta t a).app i = (fog R).map ((A.X i).β t (a.p i)) :=
  portFrame_inl ..

instance mono_beta (t : ℝ) (a : Route S) : Mono (A.beta t a) where
  right_cancellation _ _ h := Billed.ext fun i => by
    let p := (A.X i).portFrame t (a.p i)
    have q := congrArg (fun x => x.app i ≫ p.fst) h
    have g : (A.beta t a).app i ≫ p.fst = 𝟙 _ := p.inl_fst
    simpa [g] using q

@[reassoc]
lemma raise_beta (h : t ≤ u) (k : a.p ≤ b.p) :
    A.raise h k ≫ A.beta u b = A.beta t a :=
  Billed.ext fun _ => by rw [comp_app,beta_app,beta_app,raise_app,← Functor.map_comp,raise_β]

end Voyage

/-- Coefficient transport premise and estimates. -/
structure Manifest (A B : Voyage R) where
  f i : A.X i ⟶ B.X i
  pay i t p : (f i).Pays t p t p
  bill : Bill .L (fun i => (fog R).map (f i).betti)
  rate {S : Finset Nat.Primes} t (a : Route S) : Bill .L (fun i => (fog R).map (pay i t (a.p i)).sectionMap)

namespace Manifest

variable {A B C : Voyage R} (g : Manifest A B)

@[instance_reducible]
def bank : A.bank ⟶ B.bank :=
  ⟨_,g.bill⟩

@[instance_reducible]
def port (t : ℝ) (a : Route S) : A.port t a ⟶ B.port t a :=
  ⟨_,g.rate t a⟩

lemma beta (t : ℝ) (a : Route S) :
    g.port t a ≫ B.beta t a = A.beta t a ≫ g.bank :=
  Billed.ext fun i => by
    rw [comp_app,comp_app,beta_app,beta_app]
    simpa only [Functor.map_comp] using! congrArg (fog R).map (g.pay i t (a.p i)).sectionMap_β

lemma raise {t u : ℝ} {a b : Route S} (h : t ≤ u) (k : a.p ≤ b.p) :
    A.raise h k ≫ g.port u b = g.port t a ≫ B.raise h k := by
  rw [← cancel_mono (B.beta u b)]
  simp [beta,raise_beta_assoc,raise_beta]

variable (a : Route S)

@[instance_reducible]
def fixed : A.fixed a diagonal ⟶ B.fixed a diagonal where
  app n := g.port (diagonal n) a
  naturality _ _ e := g.raise (diagonal.monotone e.le) le_rfl

@[instance_reducible]
def free : A.free a diagonal ⟶ B.free a diagonal where
  app n := g.port (diagonal n) (a.loose n)
  naturality _ _ e := g.raise (diagonal.monotone e.le) (a.mono e.le)

lemma compact :
    A.entry a diagonal ≫ g.free a = g.fixed a ≫ B.entry a diagonal :=
  NatTrans.ext (funext fun n => g.raise le_rfl (a.step n))

def head : (A.heads a diagonal).tower ⟶ (B.heads a diagonal).tower :=
  ((A.heads a diagonal).map (B.heads a diagonal) _ _ (g.compact a)).choose

lemma principal :
    (A.heads a diagonal).π ≫ g.head a = g.free a ≫ (B.heads a diagonal).π :=
  ((A.heads a diagonal).map (B.heads a diagonal) _ _ (g.compact a)).choose_spec

end Manifest

variable {A B C : Voyage R}

/-- Clauses for the coefficient sequence at each stage. -/
structure Steady (f : Manifest A B) (g : Manifest B C) : Prop where
  bank : Splits f.bank g.bank
  port {S : Finset Nat.Primes} t (a : Route S) : Splits (f.port t a) (g.port t a)

lemma diagonal_mist (A : Voyage R) (a : Route S) :
    Splits ((post (mist R)).map (A.entry a diagonal)) ((post (mist R)).map (A.heads a diagonal).π) :=
  ⟨(A.diagonal_splits a).some.map (post (mist R))⟩

namespace Steady
variable {f : Manifest A B} {g : Manifest B C}
variable (h : Steady f g) (a : Route S)
include h

lemma fixed :
    Splits ((post (damp R)).map (f.fixed a)) ((post (damp R)).map (g.fixed a)) :=
  sweep _ _ (fun n => ⟨(h.port (diagonal n) a).some.map (damp R)⟩)
    (fun n => C.dry_raise (diagonal.monotone (Nat.le_succ n)) le_rfl)

lemma free :
    Splits ((post (damp R)).map (f.free a)) ((post (damp R)).map (g.free a)) :=
  sweep _ _ (fun n => ⟨(h.port (diagonal n) (a.loose n)).some.map (damp R)⟩)
    (fun n => C.dry_raise (diagonal.monotone (Nat.le_succ n)) (a.mono (Nat.le_succ n)))

lemma head :
    Splits ((post (mist R)).map (f.head a)) ((post (mist R)).map (g.head a)) := by
  let F := post (mist R (m:=.L))
  refine ⟨Splitting.finishRight (diagonal_mist A a).some
    (diagonal_mist B a).some (diagonal_mist C a).some
    (a:=F.map (f.fixed a)) (m:=F.map (g.fixed a))
    (b:=F.map (f.free a)) (n:=F.map (g.free a))
    ((h.fixed a).some.map (post (mist R))) ((h.free a).some.map (post (mist R))) ?_ ?_ ?_ ?_⟩
  all_goals simp only [F,← Functor.map_comp,Manifest.compact,Manifest.principal]

end Steady
end BSD.P4.Headers

/-! ## Helpers for colimits of towers -/

namespace BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide SharedCat

namespace Rise

variable {C D : Type*} [Category* C] [Category* D]

abbrev stay (D : Type*) [Category* D] : D ⥤ D where
  obj a := a
  map f := f

@[instance_reducible]
def ofIdentity {F : C ⥤ D} {X : ℕ ⥤ C} {x : D}
    (p : Rise (stay D) (X ⋙ F) x) : Rise F X x :=
  ⟨p.ι,p.comm,p.desc,p.ext⟩

@[instance_reducible]
def ofColim {X : ℕ ⥤ D} {c : Cocone X} (h : IsColimit c) :
    Rise (stay D) X c.pt where
  ι n := c.ι.app n
  comm p := c.w (homOfLE p)
  desc {w} f e :=
    let d : Cocone X := Cocone.mk w ⟨f,fun _ _ a => (e a.le).trans (comp_id _).symm⟩
    ⟨h.desc d,h.fac d⟩
  ext _ _ := h.hom_ext

-- Lastness criterion as in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/Slope/Perches.lean`
@[instance_reducible]
def last {I : Type*} [Category* I] [Quiver.IsThin I]
    (k : ℕ ⥤ I) (e : ∀ i, ∃ n, Nonempty (i ⟶ k.obj n))
    {X : I ⥤ D} {c : Cocone X} (h : IsColimit c) :
    Rise (stay D) (k ⋙ X) c.pt :=
  have : k.Final := k.final_of_exists_of_isFiltered e
    (fun _ _ => ⟨_,𝟙 _,Subsingleton.elim ..⟩)
  ofColim ((Functor.Final.isColimitWhiskerEquiv k c).symm h)

variable {I : Type} [Preadditive D]
variable {L : ℕ ⥤ D} {Y : I → ℕ ⥤ D} {y : I → D} {x : D}
variable (t : ∀ n, Parts (fun i => (Y i).obj n) (L.obj n))
variable (p : ∀ i, Rise (stay D) (Y i) (y i)) (u : Parts y x)
variable (e : ∀ {n m} (h : n ⟶ m) i, L.map h ≫ (t m).π i = (t n).π i ≫ (Y i).map h)

include e in
@[reassoc]
lemma leg {n m} (h : n ⟶ m) (i) :
    (t n).ι i ≫ L.map h = (Y i).map h ≫ (t m).ι i := by
  have : L.map h = (t n).diag (t m) (fun i => (Y i).map h) :=
    (t m).π_ext fun j => by rw [e,Parts.diag_π]
  rw [this,Parts.ι_diag]

@[instance_reducible]
def gather : Rise (stay D) L x where
  ι n := (t n).diag u (fun i => (p i).ι n)
  comm {n m} k := u.π_ext fun i => by
    rw [assoc,Parts.diag_π,reassoc_of% e,Parts.diag_π]
    exact congrArg _ ((p i).comm k)
  desc f hf := by
    have : ∀ i, ∃ g, ∀ n, (p i).ι n ≫ g = (t n).ι i ≫ f n := fun i =>
      (p i).desc _ fun {n m} k => by
        rw [← leg_assoc t e]
        exact congrArg _ (hf k)
    choose g hg using this
    exact ⟨u.desc g, fun n => (t n).ι_ext fun i => by rw [Parts.ι_diag_assoc,Parts.ι_desc,hg]⟩
  ext f g h := u.ι_ext fun i => (p i).ext _ _ fun n => by
    simpa only [Parts.ι_diag_assoc] using ((t n).ι i ≫= h n)

lemma gather_π (n i) :
    (gather t p u e).ι n ≫ u.π i = (t n).π i ≫ (p i).ι n :=
  Parts.diag_π ..

@[instance_reducible]
def finalParts (y : I → D) [Fintype I] [HasBiproduct y] : Parts y (⨁ y) where
  ι := biproduct.ι _
  π := biproduct.π _
  ι_π := biproduct.ι_π_self _
  ι_π_ne h := biproduct.ι_π_ne _ h
  sum_id := ⟨_,biproduct.total⟩

@[instance_reducible]
def twist {z : I → D} (e : ∀ i, y i ≅ z i) (s : Parts y x) : Parts z x where
  ι i := (e i).inv ≫ s.ι i
  π i := s.π i ≫ (e i).hom
  ι_π i := by simp
  ι_π_ne h := by rw [assoc,s.ι_π_ne_assoc h,zero_comp,comp_zero]
  sum_id := by simpa using s.sum_id

end Rise
end BSD.P4.Headers

/-! ## Taking the billed towers up to realization -/

namespace BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide SharedCat P2 Rec Shore Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Voyage Towers Filter

variable {R : Realization} {C : Type*} [Category* C] [Abelian C]
variable {S : Finset Nat.Primes}

/-- Realize one lane of a tower. -/
abbrev read (J : Fog R ⥤ C) (i : ℤ) : Billed R .safe ⥤ IP C :=
  Billed.eval i ⋙ mist J

namespace Voyage

abbrev ebb (R : Realization) := post (Billed.mist R (m:=.L))

variable (A : Voyage R) (J : Fog R ⥤ C) (a : Route S) (i : ℤ)

@[instance_reducible]
def coast : Rise (read J i) ((ebb R).obj (A.fixed a diagonal)) ((A.X i).fixed J (a.p i)) :=
  .ofIdentity <| Rise.last (diagonal.monotone.functor)
    (fun r => by obtain ⟨n,h⟩ := exists_nat_ge r; exact ⟨n,⟨homOfLE h⟩⟩)
    (colimit.isColimit ((A.X i).shelves J (a.p i)))

@[instance_reducible]
def route : ℕ →o Stage (S : Set Nat.Primes) where
  toFun n := ⟨diagonal n,(a.loose n).p i,(a.loose n).supp i⟩
  monotone' _ _ e := ⟨diagonal.monotone e,.of_le (a.mono e i)⟩

lemma last (p : Stage (S : Set Nat.Primes)) :
    ∃ n, Nonempty (p ⟶ route a i n) := by
  obtain ⟨m,h⟩ := exists_nat_ge p.q
  obtain ⟨n,k,l⟩ := ((eventually_ge_atTop m).and (a.eventually_lane i p.support)).exists
  exact ⟨n,⟨homOfLE ⟨h.trans (diagonal.monotone k),l⟩⟩⟩

@[instance_reducible]
def ocean : Rise (read J i) ((ebb R).obj (A.free a diagonal)) ((A.X i).mer J S) :=
  .ofIdentity <| Rise.last ((route a i).monotone.functor) (last a i)
    (colimit.isColimit ((A.X i).bulgeDiagram J S))

@[instance_reducible]
def dive (v : S) : ℕ →o ℝᵒᵈ where
  toFun n := (a.loose n).level i v
  monotone' _ _ e := neg_le_neg (a.mono e i _)

@[instance_reducible]
def lower (v : S) : ℕ ⥤ ℝᵒᵖ where
  obj n := .op (dive a i v n)
  map f := (homOfLE ((dive a i v).monotone f.le : (_ : ℝ) ≤ _)).op

variable [J.Additive]

@[instance_reducible]
def fins (v : S) : ℕ ⥤ IP C :=
  lower a i v ⋙ ((A.X i).reel J v).headDiagram (a.level i v) ⋙ IP.const

@[instance_reducible]
def corner (v : S) :
    Rise (Rise.stay _) (A.fins J a i v) (((A.X i).reel J v).head (a.level i v)) :=
  Rise.last (lower a i v) (fun k => by
    obtain ⟨n,h⟩ := (a.eventually_head i v k.unop).exists
    exact ⟨n,⟨(homOfLE h).op⟩⟩)
    (colimit.isColimit _)

@[instance_reducible]
def cargo : ℕ ⥤ IP C :=
  { ((ebb R).obj (A.heads a diagonal).tower) ⋙ read J i with
    obj n := (read J i).obj (((ebb R).obj (A.heads a diagonal).tower).obj n)
    map f := (read J i).map (((ebb R).obj (A.heads a diagonal).tower).map f) }

open scoped Classical

@[instance_reducible]
def dock : S ≃ Route.here S :=
  Equiv.ofBijective (fun v => ⟨Place.finite v,Finset.mem_image_of_mem _ v.property⟩)
    ⟨fun _ _ e => Subtype.ext (Place.finite.inj (congrArg Subtype.val e)),
      by rintro ⟨w,hw⟩; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw; exact ⟨⟨_,hv⟩,rfl⟩⟩

@[instance_reducible]
def slices (n : ℕ) : Parts (fun v => (A.fins J a i v).obj n) ((A.cargo J a i).obj n) :=
  let Y := ((A.X i).sea (diagonal n)).gainSlices (Route.here S) (a.p i) ((a.loose n).p i)
  let t : Parts Y (RCat.sigma Y) :=
    ⟨RCat.σι _, RCat.σπ _, RCat.σι_σπ _, RCat.σι_σπ_ne _, ⟨_,RCat.sigma_total _⟩⟩
  Rise.twist
    (fun v => (mist J).mapIso (asIso ((A.X i).bendBand (diagonal n) v
      ((a.loose n).level i v) (a.level i v))))
    ((t.reindex dock).map (flash J))

@[instance_reducible]
def seas : ℕ ⥤ IP C :=
  { ((ebb R).obj (A.free a diagonal)) ⋙ read J i with
    obj n := (read J i).obj (((ebb R).obj (A.free a diagonal)).obj n)
    map f := (read J i).map (((ebb R).obj (A.free a diagonal)).map f) }

@[instance_reducible]
def unload : A.seas J a i ⟶ A.cargo J a i :=
  (post (read J i)).map ((ebb R).map (A.heads a diagonal).π)

instance epi_unload (n) : Epi ((A.unload J a i).app n) :=
  (((A.heads a diagonal).split n).some.map (Billed.mist R ⋙ read J i)).ses.epi

@[reassoc]
lemma unload_slice (n) (v : S) :
    (A.unload J a i).app n ≫ (A.slices J a i n).π v =
      (A.X i).piece J (diagonal n) ((a.loose n).p i) v (a.level i v) le_rfl := by
  let π := RCat.σπ (((A.X i).sea (diagonal n)).gainSlices
    (Route.here S) (a.p i) ((a.loose n).p i)) (dock v)
  let b := (A.X i).bendBand (diagonal n) v ((a.loose n).level i v) (a.level i v)
  change (flash J).map (((A.X i).sea (diagonal n)).readGains arch_mem
    (Route.increase (a.step n) i)) ≫ (flash J).map π ≫ (mist J).map b = _
  rw [← Functor.map_comp_assoc, Atlantic.readGains_σπ, piece, lip, (mist J).map_comp]
  rfl

lemma slices_step {n m} (f : n ⟶ m) (v : S) :
    (A.cargo J a i).map f ≫ (A.slices J a i m).π v =
      (A.slices J a i n).π v ≫ (A.fins J a i v).map f := by
  rw [← cancel_epi ((A.unload J a i).app n), ← NatTrans.naturality_assoc,
    unload_slice,unload_slice_assoc]
  refine ((A.X i).raise_piece J (diagonal.monotone f.le)
    (.of_le (a.mono f.le i)) (a.level i v) le_rfl).trans ?_
  exact ((A.X i).piece_tr J le_rfl (neg_le_neg (a.mono f.le i _)) le_rfl).symm

@[instance_reducible]
def crest : Rise (read J i) ((ebb R).obj (A.heads a diagonal).tower) ((A.X i).heads J S (a.p i)) :=
  .ofIdentity <| Rise.gather (L:=A.cargo J a i)
    (A.slices J a i) (A.corner J a i) (Rise.finalParts _) (A.slices_step J a i)

@[reassoc]
lemma crest_π (n) (v : S) :
    (A.crest J a i).ι n ≫ biproduct.π _ v =
      (A.slices J a i n).π v ≫
        ((A.X i).reel J v).headι ((a.loose n).level i v) (a.level i v) :=
  Rise.gather_π (L:=A.cargo J a i)
    (A.slices J a i) (A.corner J a i) (Rise.finalParts _) (A.slices_step J a i) n v

omit [J.Additive] in
@[reassoc]
lemma coast_fixed (n) :
    (A.coast J a i).ι n ≫ (A.X i).fixedTo J (a.supp i) =
      (read J i).map (((ebb R).map (A.entry a diagonal)).app n) ≫ (A.ocean J a i).ι n :=
  ((A.X i).fixedι_to J (diagonal n) (a.supp i)).trans
    ((A.X i).raise_ι J le_rfl (.of_le (a.step n i)) (a.supp i) ((a.loose n).supp i)).symm

@[reassoc]
lemma ocean_skim (n) :
    (A.ocean J a i).ι n ≫ (A.X i).skim J S (a.p i) =
      (A.unload J a i).app n ≫ (A.crest J a i).ι n :=
  biproduct.hom_ext _ _ fun v => by
    rw [assoc,skim_π,assoc,crest_π]
    exact ((A.X i).ι_merLocal_head J (diagonal n) ((a.loose n).supp i) le_rfl _).trans
      (A.unload_slice_assoc J a i n v (((A.X i).reel J v).headι
        ((a.loose n).level i v) (a.level i v))).symm

theorem row :
    Splits ((A.X i).fixedTo J (a.supp i)) ((A.X i).skim J S (a.p i)) :=
  riseSplit (A.coast J a i) (A.ocean J a i) (A.crest J a i)
    (diagonal_mist A a).some _ _ (A.coast_fixed J a i) (A.ocean_skim J a i)

end Voyage
end BSD.P4.Headers

/-! ## Pass coefficient exactness through realization -/

namespace BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide SharedCat P2 Rec Scribe Shore Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Voyage Towers

variable {R : Realization} {A B D : Voyage R}
variable {C : Type*} [Category* C] [Abelian C] (J : Fog R ⥤ C)
variable {S : Finset Nat.Primes}

namespace Manifest
variable (g : Manifest A B) (i : ℤ)

lemma inland (T : Set Nat.Primes) : (g.f i).In T := fun _ _ => by
  simpa using ((g.pay i 0 0).spends _)

@[instance_reducible]
def waters (S : Finset Nat.Primes) : (A.X i).mer J S ⟶ (B.X i).mer J S :=
  (Restrict.waters J S).map (g.inland i S).restrict

@[reassoc]
lemma passage (a : Route S) (n) :
    (A.ocean J a i).ι n ≫ g.waters J i S =
      (read J i).map (((ebb R).map (g.free a)).app n) ≫ (B.ocean J a i).ι n :=
  (g.inland i S).ι_merMap J (g.pay i (diagonal n) ((a.loose n).p i))
    ((a.loose n).supp i) ((a.loose n).supp i)

variable [J.Additive] (a : Route S)

@[instance_reducible]
def tops : (A.X i).heads J S (a.p i) ⟶ (B.X i).heads J S (a.p i) :=
  topMap (Restrict.ranges J S) (g.inland i S).restrict
    (fun v => ((g.pay i 0 (a.p i)).spends v).reel J)

@[reassoc]
lemma skim :
    (A.X i).skim J S (a.p i) ≫ g.tops J i a = g.waters J i S ≫ (B.X i).skim J S (a.p i) := by
  unfold Shore.skim tops waters
  rw [assoc, ← map_clip, (Restrict.toBank J S).naturality_assoc]

omit [Abelian C] [J.Additive] in
@[reassoc]
lemma unload (n) :
    (A.unload J a i).app n ≫ (read J i).map (((ebb R).map (g.head a)).app n) =
      (read J i).map (((ebb R).map (g.free a)).app n) ≫ (B.unload J a i).app n := by
  have h := congrArg (Billed.mist R ⋙ read J i).map (NatTrans.congr_app (g.principal a) n)
  simp only [NatTrans.comp_app,Functor.map_comp] at h
  exact h

lemma receipt (n) :
    (A.crest J a i).ι n ≫ g.tops J i a =
      (read J i).map (((ebb R).map (g.head a)).app n) ≫ (B.crest J a i).ι n := by
  rw [← cancel_epi ((A.unload J a i).app n), ← ocean_skim_assoc, skim, passage_assoc,
    ocean_skim]
  exact (g.unload_assoc J i a n ((B.crest J a i).ι n)).symm

end Manifest

namespace Steady
variable {f : Manifest A B} {g : Manifest B D}
variable (h : Steady f g)
variable [J.Additive]
include h

lemma tops (a : Route S) (i : ℤ) : Splits (f.tops J i a) (g.tops J i a) :=
  riseSplit (A.crest J a i) (B.crest J a i) (D.crest J a i)
    (h.head a).some _ _ (f.receipt J i a) (g.receipt J i a)

lemma waters (S : Finset Nat.Primes) (i : ℤ) :
    Splits (f.waters J i S) (g.waters J i S) :=
  let a : Route S := .fixed .zero
  riseSplit (A.ocean J a i) (B.ocean J a i) (D.ocean J a i)
    (u:=(ebb R).map (f.free a)) (v:=(ebb R).map (g.free a))
    ((h.free a).some.map (post (Billed.mist R))) _ _ (f.passage J i a) (g.passage J i a)

lemma mirror (T : Set Nat.Primes) (i : ℤ) :
    Splits ((Restrict.mirror J T).map (f.inland i T).restrict)
      ((Restrict.mirror J T).map (g.inland i T).restrict) :=
  ⟨h.bank.some.map (Billed.eval i ⋙ mist J)⟩

end Steady
end BSD.P4.Headers

end OAI.NumberTheory.BirchSwinnertonDyer
