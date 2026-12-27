module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BandArch

/-! # Finite galleries in the archive -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Depth P2 P3.Vol Log Wide Shore

variable {R : Realization} {X Y : Shore R} {f : X ⟶ Y}
    {p : Nat.Primes} {i j k l : ℤ} {q r : ℝ}

/-- Rational gallery, defeq to the integral fixed-cutoff gallery.
The bands in it are syntactically realizations of rational bands. -/
abbrev ratGallery (X : Shore R) (q : ℝ) (p : Nat.Primes) :
    Gallery (litL (X.sea q) (.finite p)) where
  B i j := R.W.bandArch.obj ((X.bandAt q p).B i j)
  __ := litGallery (X.sea q) (.finite p)

lemma ratGallery_eq (X : Shore R) (q p) :
    ratGallery X q p = litGallery (X.sea q) (.finite p) := rfl

lemma ratGallery_flush (X : Shore R) (q p) : (ratGallery X q p).Flush :=
  litGallery_flush (X.sea q) (.finite p)

abbrev archGallery (X : Shore R) := ratGallery X 0

-- Integral representative, rationalized.
abbrev climbMap (m : X.sea q ⟶ Y.sea r) (p : Nat.Primes) :
    X.bandAt q p ⟶ Y.bandAt r p :=
  (floorMap m p).push (rat R) (X.can p q) (Y.can p r)

lemma climbMap_allows {m : X.sea q ⟶ Y.sea r} {i k : ℝ}
    (h : (floorMap m p).Allows i k) : (climbMap m p).Allows i k :=
  h.push ..

lemma climbMap_reads {m : X.sea q ⟶ Y.sea r}
    (lo : (floorMap m p).Allows i k) (hi : (floorMap m p).Allows j l) :
    Gallery.Reads (ratGallery X q p) (ratGallery Y r p) (litLMap (.finite p) m)
      (i := i) (j := j) (k := k) (l := l)
      (R.W.bandArch.map ((climbMap m p).app (climbMap_allows lo) (climbMap_allows hi))) := by
  have e : (climbMap m p).app (climbMap_allows lo) (climbMap_allows hi) =
      (rat R).map ((floorMap m p).app lo hi) :=
    Band.Hom.push_app _ _ _ _ lo hi
  rw [e]
  exact litLMap_reads (finite_ne_arch _) lo hi

lemma climb_reads (X : Shore R) (p) (h : q ≤ r) (i j : ℤ) :
    Gallery.Reads (ratGallery X q p) (ratGallery X r p) (riseL X (.finite p) h)
      (i := i) (j := j) (k := i) (l := j)
      (R.W.bandArch.map ((X.climb p h).app ((X.climb_strict p h).fits.refl i)
        ((X.climb_strict p h).fits.refl j))) :=
  climbMap_reads (Hom.Allows.atRep (.id le_rfl) (Hom.Rep.rise X h))
    (Hom.Allows.atRep (.id le_rfl) (Hom.Rep.rise X h))

section
variable {C : Type*} [Category* C] [Preadditive C]
    {X Y Z : C} {G : Gallery X} {H : Gallery Y} {K : Gallery Z}
    {u : X ⟶ Y} {a : G.B i j ⟶ H.B k l}

lemma cancel_reads (v : Y ⟶ Z) [IsIso v] {b : H.B k l ⟶ K.B k l}
    (hv : H.Reads K v b) (hb : IsIso b)
    (hs : ∀ i, K.Sends H (inv v) i i)
    (h : G.Reads K (u ≫ v) (a ≫ b)) :
    G.Reads H u a := by
  have e := h.comp (hv.inv (hs k) (hs l))
  simpa only [Category.assoc,IsIso.hom_inv_id,Category.comp_id] using e

end

lemma band_climb {m : X.sea 0 ⟶ Y.sea r} (h : f.Rep m) (hr : 0 ≤ r) (p) :
    f.band p ≫ Y.climb p hr = climbMap m p := by
  rw [← Y.slide_of_le p hr,h.band]
  unfold Shore.read Shore.readBand
  rw [slide_refl,Category.id_comp,Category.assoc,slide_slide,slide_refl,Category.comp_id]

lemma inv_rise_sends (x : Good X) (p) (hr : 0 ≤ r) :
    letI := x.isoL _ hr (.finite p)
    ∀ i, (ratGallery X r p).Sends (archGallery X p) (inv (riseL X (.finite p) hr)) i i :=
  ((ratGallery_flush X r p).nondec_iff (ratGallery_flush X 0 p)).mp
    (x.inverse r hr _ (finite_ne_arch _))

private lemma move_app
    {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D]
    {A B E : Band C} {u : A ⟶ B} {v : B ⟶ E} {w : A ⟶ E}
    {a b c d : ℝ} (F : C ⥤ D) (h : u ≫ v = w)
    (m : w.Allows a c) (n : w.Allows b d)
    (s : u.Allows a c) (t : u.Allows b d) (x : v.Allows c c) (y : v.Allows d d) :
    F.map (u.app s t) ≫ F.map (v.app x y) = F.map (w.app m n) := by
  subst w
  rw [← F.map_comp, Band.Hom.app_app]

theorem archL_reads (y : Good Y) (lo : f.Allows p i k) (hi : f.Allows p j l) :
    Gallery.Reads (archGallery X p) (archGallery Y p) (archLMap (.finite p) f)
      (i := i) (j := j) (k := k) (l := l)
      (R.W.bandArch.map ((f.band p).app lo hi)) := by
  obtain ⟨r,hr,m,h⟩ := f.reaches_nonneg 0
  have := y.isoL r hr (.finite p)
  refine cancel_reads _ (climb_reads Y p hr k l) ?_ (inv_rise_sends y p hr) ?_
  · have := (Y.climb_strict p hr).app k l
    infer_instance
  · rw [archL_rule' _ y hr h,
      move_app _ (band_climb h hr p)
        (climbMap_allows (lo.atRep h)) (climbMap_allows (hi.atRep h))]
    exact climbMap_reads (lo.atRep h) (hi.atRep h)

lemma archL_sends (lo : f.Allows p i k) :
    (archGallery X p).Sends (archGallery Y p) (archLMap (.finite p) f) i k := by
  by_cases y : Good Y
  · exact (archL_reads y lo lo).lower
  · rw [archL_bad _ y]; exact .zero

lemma archL_allows (lo : f.Allows p i k) :
    (archLMap (.finite p) f).mat.Allows i k :=
  ((ratGallery_flush X 0 p).sends_iff (ratGallery_flush Y 0 p)).mp (archL_sends lo)

lemma archL_nondec (h : ∀ i : ℤ, f.Allows p i i) :
    (archLMap (.finite p) f).mat.Nondec :=
  ((ratGallery_flush X 0 p).nondec_iff (ratGallery_flush Y 0 p)).mpr
    (fun i => archL_sends (h i))

end BSD.P4.OpenPort

/-! ## Reading prefixes on tails -/

namespace BSD.P4.Gallery
open _root_.CategoryTheory CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {X Y Z U V W : C}

/-- Splitting of a tail idempotent. -/
structure Region (G : Gallery X) (i : ℤ) (U : C) where
  incl : U ⟶ X
  proj : X ⟶ U
  incl_proj : incl ≫ proj = 𝟙 _
  proj_incl : proj ≫ incl = G.tail i

namespace Region

attribute [reassoc] incl_proj proj_incl

variable {G : Gallery X} {H : Gallery Y} {K : Gallery Z}
    {i j k l m : ℤ}
    (A : G.Region i U) (B : H.Region k V) (D : K.Region m W)
    {f : X ⟶ Y}

instance : Mono A.incl :=
  ⟨fun u v e => by
    simpa only [Category.assoc,A.incl_proj,Category.comp_id] using congrArg (· ≫ A.proj) e⟩

@[reassoc]
lemma incl_tail : A.incl ≫ G.tail i = A.incl := by
  rw [← A.proj_incl,A.incl_proj_assoc]

def read (j) : U ⟶ G.B i j := A.incl ≫ G.read i j
def write (j) : G.B i j ⟶ U := G.write i j ≫ A.proj

@[reassoc]
lemma write_read (j) : A.write j ≫ A.read j = 𝟙 _ := by
  rw [write,read,Category.assoc,A.proj_incl_assoc,G.tail_read,G.write_read]

@[reassoc]
lemma square {u : U ⟶ V} (e : u ≫ B.incl = A.incl ≫ f)
    {b : G.B i j ⟶ H.B k l} (h : G.Reads H f b) :
    u ≫ B.read l = A.read j ≫ b := by
  rw [read,read,← Category.assoc,e,Category.assoc,h.post A.incl_tail,Category.assoc]

/-- Restrict to the tail image. -/
def lift (f : X ⟶ Y) : U ⟶ V :=
  A.incl ≫ f ≫ B.proj

@[reassoc]
lemma lift_incl (h : G.Sends H f i k) :
    A.lift B f ≫ B.incl = A.incl ≫ f := by
  rw [lift,Category.assoc,Category.assoc,B.proj_incl,h.post A.incl_tail]

lemma lift_id : A.lift A (𝟙 X) = 𝟙 U := by rw [lift,Category.id_comp,A.incl_proj]

lemma lift_add (f g : X ⟶ Y) :
    A.lift B (f+g) = A.lift B f + A.lift B g := by
  simp only [lift,Preadditive.add_comp,Preadditive.comp_add]

@[reassoc]
lemma lift_comp (h : G.Sends H f i k) (g : Y ⟶ Z) :
    A.lift B f ≫ B.lift D g = A.lift D (f ≫ g) := by
  change A.lift B f ≫ B.incl ≫ g ≫ D.proj = _
  rw [A.lift_incl_assoc B h,lift,Category.assoc]

abbrev map {C' : Type*} [Category* C'] [Preadditive C'] (F : C ⥤ C') [F.Additive] :
    (G.map F).Region i (F.obj U) where
  incl := F.map A.incl
  proj := F.map A.proj
  incl_proj := by rw [← F.map_comp,A.incl_proj,F.map_id]
  proj_incl := by rw [← F.map_comp,A.proj_incl]; rfl

end Region
end BSD.P4.Gallery

namespace BSD.Depth.Mat
open _root_.CategoryTheory CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] {X U : DSeq C}

lemma Marks.pull {i : Mat U X} {p : Mat X U} {m : Mat X X}
    {q : ℤ → Prop} (h : m.Marks (fun x => q (X.d x))) (hi : i.LevelId)
    (e : i.comp p = Mat.id U) :
    (i.comp (m.comp p)).Marks (fun x => q (U.d x)) where
  yes y x hx := by
    rw [← e,comp_apply,comp_apply]
    apply tsum_congr
    intro z
    rcases hi z x with t | ⟨d,_⟩
    · simp [t]
    · rw [h.left_yes p y (show q (X.d z) by exact d ▸ hx)]
  no y x hx := by
    rw [comp_apply]
    refine (tsum_congr ?_).trans tsum_zero
    intro z
    rcases hi z x with t | ⟨d,_⟩
    · simp [t]
    · rw [h.left_no p y (show ¬q (X.d z) by exact d ▸ hx)]
      simp

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] in
lemma Marks.diag {q : X.ι → Prop} [DecidablePred q] {m : Mat X X} (h : m.Marks q) :
    m = Mat.diag (fun x => if q x then 𝟙 _ else 0) := by
  ext y x
  by_cases e : q x
  · rw [h.yes _ e]
    by_cases t : y = x
    · subst y; rw [id_self,diag_self,_root_.ite_eq_left e]
    · rw [id_ne t,diag_ne _ t]
  · rw [h.no _ e]
    by_cases t : y = x
    · subst y; rw [diag_self,_root_.ite_eq_right e]
    · rw [diag_ne _ t]

end BSD.Depth.Mat

namespace BSD.P4.Gallery.Region
open _root_.CategoryTheory CategoryTheory Depth

variable {C O : Type*} [Category* C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {S : MatSystem C O} [S.Law] {X U : S.Cat} {G : Gallery X} {i : ℤ}

lemma marks (A : G.Region i U) (h : G.Flush) (hi : A.incl.mat.LevelId) (j) :
    (A.read j ≫ A.write j).mat.Marks (fun x => i ≤ U.d x ∧ U.d x < j) := by
  rw [read,write,Category.assoc,← Category.assoc (G.read i j)]
  exact Mat.Marks.pull (q := fun n => i ≤ n ∧ n < j) (h.read_write i j) hi
    (congrArg MatSystem.Hom.mat A.incl_proj)

lemma prefix_eq (A : G.Region 0 U) (h : G.Flush) (hi : A.incl.mat.LevelId)
    (hu : U.seq.Nonneg) (n : ℕ) :
    (A.read (n+1) ≫ A.write (n+1)).mat =
      Mat.diag (fun i => if (U.d i).natAbs ≤ n then 𝟙 _ else 0) := by
  apply Mat.Marks.diag
  apply (A.marks h hi _).congr
  intro x
  have : 0 ≤ U.d x := hu x
  omega

end BSD.P4.Gallery.Region

/-! ## Archive tails -/

namespace BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Depth P2 P3.Vol Log Wide Shore

variable {R : Realization} {X Y Z : Shore R} {f : X ⟶ Y}

abbrev archK (X : Shore R) (p : Nat.Primes) (i : ℤ) :=
  litTail (X.sea 0) (.finite p) i

lemma archK_nonneg (X : Shore R) (p) : (archK X p 0).seq.Nonneg :=
  litTail_depth _ _ 0

abbrev archRegion (X : Shore R) (p : Nat.Primes) (i : ℤ) :
    (archGallery X p).Region i (archK X p i) where
  incl := tailIn _ _ _
  proj := tailOut _ _ _
  incl_proj := tailIn_out ..
  proj_incl := tailOut_in ..

lemma archRegion_incl (X : Shore R) (p i) :
    (archRegion X p i).incl.mat.LevelId :=
  tailIn_level _ _ _

lemma archRegion_proj (X : Shore R) (p i) :
    (archRegion X p i).proj.mat.LevelId :=
  tailOut_level _ _ _

variable (p : Nat.Primes) (i k : ℤ)

def archKMap (f : X ⟶ Y) : archK X p i ⟶ archK Y p k :=
  (archRegion X p i).lift (archRegion Y p k) (archLMap (.finite p) f)

lemma archKMap_add (f g : X ⟶ Y) :
    archKMap p i k (f+g) = archKMap p i k f + archKMap p i k g := by
  unfold archKMap
  rw [archLMap_add,Gallery.Region.lift_add]

def archKAdd : (X ⟶ Y) →+ (archK X p i ⟶ archK Y p k) :=
  AddMonoidHom.mk' _ (archKMap_add p i k)

@[simp] lemma archKMap_zero : archKMap p i k (0 : X ⟶ Y) = 0 := map_zero (archKAdd p i k ..)

@[simp] lemma archKMap_neg (f : X ⟶ Y) : archKMap p i k (-f) = -archKMap p i k f :=
  map_neg (archKAdd ..) _

lemma archKMap_sub (f g : X ⟶ Y) : archKMap p i k (f-g) = archKMap p i k f - archKMap p i k g :=
  map_sub (archKAdd ..) ..

lemma archKMap_sum {I : Type*} (t : Finset I) (f : I → (X ⟶ Y)) :
    archKMap p i k (∑ a ∈ t, f a) = ∑ a ∈ t, archKMap p i k (f a) :=
  map_sum (archKAdd ..) ..

lemma archKMap_id (x : Good X) : archKMap p i i (𝟙 X) = 𝟙 _ := by
  rw [archKMap,archLMap_id _ x,Gallery.Region.lift_id]

variable {p i k}

@[reassoc]
lemma archKMap_incl (h : f.Allows p i k) :
    archKMap p i k f ≫ (archRegion Y p k).incl =
    (archRegion X p i).incl ≫ archLMap (.finite p) f :=
  Gallery.Region.lift_incl _ _ (archL_sends h)

@[reassoc]
lemma archKMap_comp (y : Good Y) (h : f.Allows p i k) (l) (g : Y ⟶ Z) :
    archKMap p i l (f ≫ g) = archKMap p i k f ≫ archKMap p k l g := by
  unfold archKMap
  rw [archLMap_comp _ y,Gallery.Region.lift_comp _ _ _ (archL_sends h)]

end BSD.P4.OpenPort

end OAI.NumberTheory.BirchSwinnertonDyer
