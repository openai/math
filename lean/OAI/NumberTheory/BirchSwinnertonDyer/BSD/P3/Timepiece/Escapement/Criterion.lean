module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry.Read


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat
open QSlot RefinesPole
open scoped Cut

variable {I : Type} [Fintype I] [LinearOrder I]
variable {P : Type} [AddCommGroup P] [Lattice P]
  [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P]
  [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {D E : Twist I P Seam}

-- uniform frame and geometry assumptions

section
variable {s : Score I P} {S R : I → Set (Place ℚ)} {i : I} {h : Hand I}
open Filter

structure Stock (s : Score I P) (D : T) (S : I → Set (Place ℚ)) : Prop where
  key : s.Key D
  prime : ∀ {i v}, v ∈ S i → s.Prime v
  fresh : ∀ {i v}, v ∈ S i → Bright v (D.pole i)
  unique : ∀ {i j v}, v ∈ S i → v ∈ S j → i = j

namespace Stock

omit [Fintype I] [LinearOrder I] in
lemma clear [Fintype I] [LinearOrder I] {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    [PoleSite P] {D : Twist I P Seam} {s : Score I P} {S : I → Set (Place ℚ)} {h : Hand I}
    (a : Stock s D S) (f : Full S s.marks h) : s.Clear D h :=
  ⟨f.nd, f.all, a.key,
    fun m => a.prime (f.loc _ _ m), fun m => a.fresh (f.loc _ _ m),
    by
      rintro i j v w m n ne rfl
      exact ne (a.unique (f.loc _ _ m) (f.loc _ _ n))⟩

omit [Fintype I] [LinearOrder I] in
private lemma often [Fintype I] [LinearOrder I] {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    [PoleSite P] (s : Score I P) : ∀ᶠ v in cofinite, s.Prime v := by
  filter_upwards [eventually_cofinite_ne s.p, eventually_cofinite_ne arch, Bright.cofinite s.r]
    with v a b c using ⟨a, b, c⟩

lemma both (d : s.Key D) (e : s.Key E) :
    ∃ S, Stock s D S ∧ Stock s E S ∧ ∀ i, (S i).Infinite := by
  let : Infinite (Place ℚ) :=
    Infinite.of_injective (fun q : Nat.Primes => Place.finite (ratPlace q))
      (fun _ _ h => Place.finite.inj h)
  let H := {v | s.Prime v ∧ (∀ i, Bright v (D.pole i)) ∧ ∀ i, Bright v (E.pole i)}
  have o : H.Infinite :=
    Set.infinite_iff_frequently_cofinite.mpr
      ((often s).and ((eventually_all.mpr fun _ => Bright.cofinite _).and
        (eventually_all.mpr fun _ => Bright.cofinite _))).frequently
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (I × ℕ)
  let b := (⟨f, hf⟩ : _ ↪ ℕ).trans (o.natEmbedding H)
  let S i := Set.range fun n => (b (i, n)).val
  have sub (i) : S i ⊆ H := by rintro _ ⟨n, rfl⟩; exact (b _).property
  have u {i j v} : v ∈ S i → v ∈ S j → i = j := by
    rintro ⟨m, rfl⟩ ⟨n, h⟩
    exact congrArg Prod.fst (b.injective (Subtype.ext h.symm))
  exact ⟨S, ⟨d, fun x => (sub _ x).1, fun x => (sub _ x).2.1 _, u⟩,
    ⟨e, fun x => (sub _ x).1, fun x => (sub _ x).2.2 _, u⟩,
    fun _ => Set.infinite_range_of_injective fun _ _ h =>
      congrArg Prod.snd (b.injective (Subtype.ext h))⟩

omit [Fintype I] [LinearOrder I] in
lemma adjust [Fintype I] [LinearOrder I] {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    [PoleSite P] {D : Twist I P Seam} {s : Score I P} {S : I → Set (Place ℚ)} {h : Hand I}
    (a : Stock s D S) (inf : ∀ i, (S i).Infinite) (f : s.Clear D h) :
    ∃ R, Stock s D R ∧ Full R s.marks h ∧ ∀ i, (S i ∩ R i).Infinite := by
  let U := h.map Prod.snd
  have mem {i v} (m : (i, v) ∈ h) : v ∈ U := List.mem_map_of_mem m
  refine ⟨fun i => {v | v ∈ S i ∧ v ∉ U ∨ (i, v) ∈ h}, ?_,
    ⟨⟨f.nd, fun _ _ m => .inr m⟩, f.all⟩, ?_⟩
  · refine ⟨a.key, fun x => x.elim (fun m => a.prime m.1) (fun m => f.prime m),
      fun x => x.elim (fun m => a.fresh m.1) (fun m => f.fresh m), ?_⟩
    rintro i j v (m | m) (n | n)
    · exact a.unique m.1 n.1
    · exact (m.2 (mem n)).elim
    · exact (n.2 (mem m)).elim
    · exact of_not_not fun e => f.separate m n e rfl
  · exact fun i => ((inf i).sdiff U.finite_toSet).mono (fun _ x => ⟨x.1, .inl x⟩)

omit [Fintype I] [LinearOrder I] in
lemma sub [Fintype I] [LinearOrder I] {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    [PoleSite P] {D : Twist I P Seam} {s : Score I P} {S R : I → Set (Place ℚ)}
    (a : Stock s D S) (h : ∀ i, R i ⊆ S i) : Stock s D R :=
  ⟨a.key, fun x => a.prime (h _ x), fun x => a.fresh (h _ x),
    fun x y => a.unique (h _ x) (h _ y)⟩

omit [Fintype I] [LinearOrder I] in
lemma vary [Fintype I] [LinearOrder I] {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    [PoleSite P] {D : Twist I P Seam} {s : Score I P} {S : I → Set (Place ℚ)} {i : I}
    (a : Stock s D S) (live : i ∉ s.marks)
    {w} (n : ∀ v, s.Prime v → v ≠ w) (x : ℝ) :
    Stock s (D + Twist.unary i (ordinary P (x • Pole.atBase w))) S where
  key j m := by
    have ne : j ≠ i := by rintro rfl; exact live m
    simpa [ne] using a.key j m
  prime := a.prime
  fresh {j _} m := by
    by_cases e : j = i
    · simpa [e] using (a.fresh m).add (Bright.fill (n _ (a.prime m)) x)
    · simpa [e] using a.fresh m
  unique := a.unique

end Stock

omit [Fintype I] [LinearOrder I] in
lemma Full.up [Fintype I] [LinearOrder I] {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    [PoleSite P] {s : Score I P} {S R : I → Set (Place ℚ)} {h : Hand I}
    (f : Full R s.marks h) (e : ∀ i, R i ⊆ S i) : Full S s.marks h :=
  ⟨⟨f.nd, fun i v x => e _ (f.loc i v x)⟩, f.all⟩

namespace Voice

variable (r : Voice s)

private lemma detect_on (A : Grid.Deck X) (a : Stock s D S)
    (inf : ∀ i, (S i).Infinite) {M : C} {x y : M ⟶ r.obj X D}
    (e : ∀ h (f : Full S s.marks h),
      x ≫ r.recordTo A (a.clear f) = y ≫ r.recordTo A (a.clear f)) :
    x = y := by
  refine r.rack.hear_full A inf (b := s.b) s.pos fun h f => ?_
  change _ ≫ r.record X D h = _ ≫ r.record X D h
  rw [← cancel_mono (r.ear A (a.clear f)).hom, Category.assoc, Category.assoc]
  exact e h f

/-- Detection by all gate configurations. -/
lemma detect (A : Grid.Deck X) (d : s.Key D) {M : C} {x y : M ⟶ r.obj X D}
    (e : ∀ h (f : s.Clear D h), x ≫ r.recordTo A f = y ≫ r.recordTo A f) :
    x = y := by
  obtain ⟨_, a, -, inf⟩ := Stock.both d d
  exact r.detect_on A a inf fun _ _ => e _ _

variable (A : Tuned X)

section
variable (c : Fits S s.marks h) (hi : Hole (axes s.marks h) i)

def line : Line X i (S i) s.b {D // Stock s D S} (r.W X) where
  vs := axes s.marks h
  ps := r.page h
  rack := r.ready c.nd
  hole := hi
  d u := r.d u.val
  ear u v := r.ear A.deck (u.2.clear (c.fill hi v))
  coax {u u'} l v := r.move_ear A.deck
    (u.2.clear (c.fill hi v)) (u'.2.clear (c.fill hi v)) (r.le.mp l)

lemma line_width (u) : (r.line A c hi).width u = u.val.width i :=
  r.width _ _ hi.live

lemma line_varied {w} (n : ∀ v, s.Prime v → v ≠ w) :
    (r.line A c hi).Varied w := by
  intro u x _
  refine ⟨⟨_, u.2.vary hi.live n x⟩, ?_⟩
  change r.d (u.val + _) = r.d u.val + _
  rw [← sub_eq_iff_eq_add', r.diff, add_sub_cancel_left]

end

variable {Y : Sh I (Twist I P Seam) C}
variable (t : Voice s) (B : Tuned Y) (f : r.W X ⟶ t.W Y)

def Matches : Prop :=
  ∀ g, r.play A g ≫ f = f ≫ t.play B g

variable {r A t B f} (m : r.Matches A t B f)
include m

lemma line_case (a : Stock s D S) (inf : ∀ i, (S i).Infinite)
    (c : Fits S s.marks h) (hi : Hole (axes s.marks h) i) :
    ∃ z : r.box X D h ⟶ t.box Y D h,
      ∀ v, z ≫ t.ring B (a.clear (c.fill hi v)) = r.ring A (a.clear (c.fill hi v)) ≫ f := by
  refine Line.extend (r.line A c hi) (t.line B c hi) A B (inf i) s.pos
    (r.line_varied A c hi fun _ h => h.finite)
    (r.line_varied A c hi fun _ h => h.other) s.finite
    (by intro; rw [line_width, line_width]) ?_ f ?_ ⟨D, a⟩
  · intro u v p
    change r.d u.val + _ = r.d v.val → t.d u.val + _ = t.d v.val
    rw [← eq_sub_iff_add_eq', ← eq_sub_iff_add_eq', r.diff, t.diff]
    exact id
  · intro u l v w
    exact m ⟨h, i, hi, u.val, (r.line_width A c hi u).symm.trans l, v, w,
      u.2.clear (c.fill hi v), u.2.clear (c.fill hi w)⟩

private lemma fixed (a : Stock s D S) (inf : ∀ i, (S i).Infinite) :
    ∃ z : r.obj X D ⟶ t.obj Y D,
      ∀ h (c : Full S s.marks h), z ≫ t.recordTo B.deck (a.clear c) =
        r.recordTo A.deck (a.clear c) ≫ f := by
  let x h (c : Full S s.marks h) : r.obj X D ⟶ t.box Y D h :=
    r.recordTo A.deck (a.clear c) ≫ f ≫ (t.ear B.deck (a.clear c)).inv
  have atx h c : x h c ≫ (t.ear B.deck (a.clear c)).hom =
      r.recordTo A.deck (a.clear c) ≫ f := by simp [x]
  suffices ∃ z : r.obj X D ⟶ t.obj Y D, ∀ h c, z ≫ t.record Y D h = x h c by
    obtain ⟨z, e⟩ := this
    exact ⟨z, fun h c => by rw [recordTo, ← Category.assoc, e h c, atx _ c]⟩
  refine t.rack.chorus B.deck inf (b := s.b) s.pos x ?_ ?_
  · intro h k l c g
    rw [← cancel_mono (t.ear B.deck (a.clear g)).hom, Category.assoc,
      t.post_ear B.deck (a.clear c) _ l, atx _ c, atx _ g]
    congr 1
    rw [recordTo, recordTo, ← r.post_ear A.deck _ (a.clear g) l]
    simp only [record, post, flow_assoc]
  · intro h c i hi
    obtain ⟨z, e⟩ := line_case m a inf c hi
    refine ⟨r.record X D h ≫ z, fun v => ?_⟩
    change (_ ≫ z) ≫ t.strike Y D h i v = _
    rw [← cancel_mono (t.ear B.deck (a.clear (c.fill hi v))).hom,
      atx _ (c.fill hi v), Category.assoc, Category.assoc]
    change _ ≫ z ≫ t.ring B _ = _
    rw [e v, ring, recordTo]
    simp only [Category.assoc, record, strike, post, flow_assoc]

namespace Matches

theorem lifts (d : s.Key D) :
    ∃ z : r.obj X D ⟶ t.obj Y D,
      ∀ h (c : s.Clear D h), z ≫ t.recordTo B.deck c = r.recordTo A.deck c ≫ f := by
  obtain ⟨S, a, -, inf⟩ := Stock.both d d
  obtain ⟨z, e⟩ := fixed m a inf
  refine ⟨z, fun h c => ?_⟩
  obtain ⟨R, b, g, i⟩ := a.adjust inf c
  obtain ⟨w, n⟩ := fixed m b (fun j => (i j).mono Set.inter_subset_right)
  have l (j) : S j ∩ R j ⊆ S j := Set.inter_subset_left
  have eq : z = w := t.detect_on B.deck (a.sub l) i fun _ c =>
    (e _ (c.up l)).trans (n _ (c.up fun _ => Set.inter_subset_right)).symm
  rw [eq]
  exact n _ g

/-- Extension to all sections. -/
def lift (d : s.Key D) : r.obj X D ⟶ t.obj Y D :=
  (m.lifts d).choose

@[reassoc]
lemma lift_recordTo (c : s.Clear D h) :
    m.lift c.key ≫ t.recordTo B.deck c = r.recordTo A.deck c ≫ f :=
  (m.lifts c.key).choose_spec h c

lemma lift_base : m.lift s.key_base = f := by
  refine t.detect B.deck s.key_base fun h c => ?_
  rw [m.lift_recordTo c, t.recordTo_base, r.recordTo_base,
    Category.id_comp, Category.comp_id]

@[reassoc]
lemma natural (d : s.Key D) (e : s.Key E) (l : D ≤ E) :
    r.shift X l ≫ m.lift e = m.lift d ≫ t.shift Y l := by
  obtain ⟨_, a, b, inf⟩ := Stock.both d e
  refine t.detect_on B.deck b inf fun h c => ?_
  rw [Category.assoc, Category.assoc, m.lift_recordTo (b.clear c),
    t.shift_recordTo B.deck (a.clear c) _ l, m.lift_recordTo (a.clear c),
    r.shift_recordTo_assoc A.deck (a.clear c) _ l]

end Matches
end Voice

end


section
variable {C' : Type*} [Category* C'] [Abelian C']
  [HasColimitsOfShape (Cut ℝ) C'] [HasExactColimitsOfShape (Cut ℝ) C']

/-- Naturality for restriction. -/
structure Echo (F : C ⥤ C') (X : Sh I T C) (Y : Sh I T C') where
  app : (x : Folio T) → (F.obj (x.val X) ⟶ x.val Y)
  nat : ∀ {x y : Folio T} (l : x ≤ y),
    F.map (Folio.restrict X l) ≫ app y = app x ≫ Folio.restrict Y l

namespace Echo
variable {Y : Sh I (Twist I P Seam) C'} {F : C ⥤ C'}
variable (e : Echo F X Y) {s : Score I P} (r : Voice s) {h : Hand I}

abbrev base (D) : F.obj (r.obj X D) ⟶ r.obj Y D := e.app _
abbrev box (D h) : F.obj (r.box X D h) ⟶ r.box Y D h := e.app _

section
variable (A : Grid.Deck X) (B : Grid.Deck Y)

omit [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] in
@[reassoc]
lemma climb [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {D : Twist I P Seam} {C' : Type*} [Category* C']
    [Abelian C'] [HasColimitsOfShape (Cut ℝ) C'] [HasExactColimitsOfShape (Cut ℝ) C']
    {Y : Sh I (Twist I P Seam) C'} {F : C ⥤ C'} (e : Echo F X Y) {s : Score I P}
    (r : Voice s) (l : s.base ≤ D) (h) :
    F.map (r.climb X h l) ≫ e.box r D h =
      e.base r s.base ≫ r.climb Y h l :=
  e.nat _

@[reassoc]
lemma ear (c : s.Clear D h) :
    F.map (r.ear A c).hom ≫ e.base r s.base =
      e.box r D h ≫ (r.ear B c).hom := by
  have := r.climb_iso B (c.peak c.base) (below_r ..)
  rw [← cancel_mono (r.climb Y h (below_r D s.base)), Category.assoc, Category.assoc,
    r.ear_peak, ← e.climb, ← Functor.map_comp_assoc, r.ear_peak]
  unfold Voice.move turn
  exact e.nat _

lemma recordTo (c : s.Clear D h) :
    F.map (r.recordTo A c) ≫ e.base r s.base =
      e.base r D ≫ r.recordTo B c := by
  rw [Voice.recordTo, Voice.recordTo, Functor.map_comp, Category.assoc,
    e.ear r A B, ← Category.assoc, ← Category.assoc]
  congr 1
  unfold Voice.record post
  exact e.nat _

end

variable (A : Tuned X) (B : Tuned Y)

@[reassoc]
lemma ring {i v} (c : s.Clear D ((i, v) :: h)) :
    F.map (r.ring A c) ≫ e.base r s.base =
      e.box r D h ≫ r.ring B c := by
  rw [Voice.ring, Voice.ring, Functor.map_comp, Category.assoc,
    e.ear r A.deck B.deck, ← Category.assoc, ← Category.assoc]
  congr 1
  unfold Voice.strike post
  exact e.nat _

lemma play (t : s.Test) :
    F.map (r.play A t) ≫ e.base r s.base =
      e.base r s.base ≫ r.play B t := by
  have := r.ring_iso A t.left t.hole t.width
  rw [← cancel_epi (F.map (r.ring A t.left)), e.ring_assoc r A B,
    r.ring_play, ← Functor.map_comp_assoc, r.ring_play, e.ring r A B]

end Echo
end

def Echo.ofMap (f : End X) : Echo (𝟭 C) X X where
  app x := x.map f.coeHom
  nat _ := Folio.Sends.res_nat _ _ f.coeHom

namespace Concert

variable (c : Concert P)

def score (I : Type) : Score I P where
  toConcert := c
  marks := []
  single := by simp
  passive := by simp

abbrev plain (I : Type) [Fintype I] [LinearOrder I] : Voice (c.score I) where
  ps := []
  rack := ⟨.nil, .nil⟩
  bounded := fun _ h => (List.not_mem_nil h).elim
  d := id
  diff := fun _ _ => rfl
  seam := rfl
  width := fun _ _ _ => rfl

abbrev Test (I : Type) := (c.score I).Test

abbrev base : T := Twist.base c.r

omit [Fintype I] [LinearOrder I] in
lemma key [Fintype I] [LinearOrder I] {P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    [PoleSite P] (c : Concert P) (D : Twist I P Seam) : (c.score I).Key D :=
  fun _ h => (List.not_mem_nil h).elim

abbrev W (X : Sh I T C) := (Γ X).obj c.base

def play (A : Tuned X) (t : c.Test I) : End (c.W X) :=
  (c.plain I).play A t

abbrev restrict (f : End X) : End (c.W X) :=
  (Γmap f.coeHom).app c.base

omit [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P] in
lemma through [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P] {C : Type*}
    [Category* C] [Abelian C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I (Twist I P Seam) C} (c : Concert P)
    (f : End X) (D : T) :
    (Echo.ofMap f).base (c.plain I) D = (Γmap f.coeHom).app D := by
  change (Γmap (QSlot.map [] _)).app D = _
  have e : 𝟙 X ≫ QSlot.map [] f.coeHom = f.coeHom ≫ 𝟙 X := π_map [] f.coeHom
  erw [Category.id_comp, Category.comp_id] at e
  exact congrArg (fun g : X ⟶ X => (Γmap g).app D) e

lemma injective (A : Grid.Deck X) : Function.Injective (c.restrict (X := X)) := by
  intro f g h
  have e : (Echo.ofMap f).base (c.plain I) (c.score I).base =
      (Echo.ofMap g).base (c.plain I) (c.score I).base :=
    (c.through f _).trans (h.trans (c.through g _).symm)
  have sh := A.2.choose_spec
  change f.coeHom = g.coeHom
  apply sh.ext sh
  ext D
  refine (c.through f D).symm.trans (Eq.trans ?_ (c.through g D))
  refine (c.plain I).detect A (c.key D) fun h k => ?_
  rw [← (Echo.ofMap f).recordTo _ A A, ← (Echo.ofMap g).recordTo _ A A]
  rw [e]

theorem commutes (A : Tuned X) (f : End X) (t : c.Test I) :
    Commute (c.restrict f) (c.play A t) := by
  have e := (Echo.ofMap f).play (c.plain I) A A t
  rw [c.through] at e
  exact e

theorem criterion (A : Tuned X) (θ : End (c.W X)) :
    (∀ t, Commute θ (c.play A t)) ↔ ∃ f : End X, c.restrict f = θ := by
  constructor
  · intro e
    have m : (c.plain I).Matches A (c.plain I) A θ := fun t => e t
    let η : Γ X ⟶ Γ X :=
      { app := fun D => m.lift (c.key D)
        naturality := fun D E u => by
          have h := m.natural (c.key D) (c.key E) (leOfHom u)
          rw [Voice.shift, turn_eq] at h
          exact h }
    have sh := A.deck.2.choose_spec
    obtain ⟨f, h⟩ := (sh.Γmap_bijective sh.toIsWeak).2 η
    refine ⟨f, ?_⟩
    change (Γmap f).app c.base = _
    rw [h]
    exact m.lift_base
  · rintro ⟨f, rfl⟩
    exact c.commutes A f

end Concert

/-- The gate argument: uniqueness from passive. This convenient form doesn't
require specifying the prime for tests. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.single_detect (deck : Grid.Deck X)
    (η : End X) (r : P) (hr : 0 < mass r)
    (z : (Γmap η.coeHom).app (Twist.base r) = 0) : η = 0 := by
  let c : Concert P := ⟨r, hr, .finite (ratPlace default), nofun⟩
  apply c.injective deck
  change _ = (Γmap (0 : X ⟶ X)).app c.base
  rw [Γmap_zero]
  exact z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
