module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Aperture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Patch

/-!
# Covering by finite windows

Helpers for reducing statements and arrow constructions to windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d : Stage}


theorem eq_curried {S T C : Type*} [Preorder S] [Preorder T] [Category* C]
    {V W : S ⥤ Net T C} (e : ∀ {s t} (h : s ≤ t) {x y} (u : x ≤ y),
      Same (step (V.go h) u) (step (W.go h) u)) : V = W := by
  have g (s) : V.obj s = W.obj s :=
    Same.functor_eq (fun u => by simpa only [Functor.go_refl,step_id] using e (le_refl s) u)
  exact Same.functor_eq (fun h => .of_stepped (g _) (g _) (e h))

namespace Stage

abbrev Point (A : Type*) := Twist A Pole Seam

variable {D E : Point A} {k : I ↪ A}

theorem exists_frame {S : Set A} (h : S.Finite) :
    ∃ n, ∃ k : Fin n ↪ A, Set.range k = S :=
  ⟨_,BoundedCard.emb h.cast_ncard_eq.symm⟩

theorem present {I : Type} [Finite I] {d : Stage} {D : Point A} {k : I ↪ A}
    (g : (d.page A r).Good D) (l : D.live r ⊆ Set.range k) :
    ∃ s : d.Row I, ∃ x, D = winKey r k s.val x :=
  ⟨⟨_,(good_iff.mp g).2.restrict k⟩,(D.restrict k).pole,(Twist.inflate_restrict _ _ l).symm⟩

theorem winKey_le {I : Type} [Finite I] {k : I ↪ A}
    {s t : SeamTuple I Seam} {x y}
    (h : winKey r k s x ≤ winKey r k t y) : s ≤ t ∧ x ≤ y := by
  have h' := Twist.restrict_mono k h
  simp only [winKey,Twist.restrict_inflate] at h'
  exact ⟨h'.2,h'.1⟩

theorem winKey_eq {s t : SeamTuple I Seam} {x y}
    (h : winKey r k s x = winKey r k t y) : s = t ∧ x = y :=
  ⟨le_antisymm (winKey_le h.le).1 (winKey_le h.ge).1,
    le_antisymm (winKey_le h.le).2 (winKey_le h.ge).2⟩

theorem present_one (g : (d.page A r).Good D) :
    ∃ n, ∃ k : Fin n ↪ A, ∃ s : d.Row (Fin n), ∃ x,
      D = winKey r k s.val x ∧ Set.range k = D.live r := by
  obtain ⟨n,k,h⟩ := exists_frame (good_iff.mp g).1
  obtain ⟨s,x,e⟩ := present g h.ge
  exact ⟨n,k,s,x,e,h⟩

theorem present_two (g : (d.page A r).Good D) (g' : (d.page A r).Good E) :
    ∃ n, ∃ k : Fin n ↪ A, ∃ s t : d.Row (Fin n), ∃ x y,
      D = winKey r k s.val x ∧ E = winKey r k t.val y ∧
      Set.range k = D.live r ∪ E.live r := by
  obtain ⟨n,k,h⟩ := exists_frame ((good_iff.mp g).1.union (good_iff.mp g').1)
  obtain ⟨s,x,e⟩ := present g (Set.subset_union_left.trans h.ge)
  obtain ⟨t,y,e'⟩ := present g' (Set.subset_union_right.trans h.ge)
  exact ⟨n,k,s,t,x,y,e,e',h⟩

theorem frame_le {I J : Type} [Finite I] [Finite J] {k : I ↪ A}
    {j : J ↪ A} (h : Set.range k ⊆ Set.range j) :
    ∃ e : I ↪ J, e.trans j = k := by
  choose e he using fun i => h (Set.mem_range_self (f := k) i)
  exact ⟨⟨e,fun x y g => k.injective (by rw [← he,← he,g])⟩, DFunLike.ext _ _ he⟩

theorem frame_join (k : I ↪ A) (j : J ↪ A) :
    ∃ n, ∃ a : Fin n ↪ A, ∃ e : I ↪ Fin n, ∃ f : J ↪ Fin n, e.trans a = k ∧ f.trans a = j := by
  obtain ⟨n,a,h⟩ := exists_frame ((Set.finite_range k).union (Set.finite_range j))
  obtain ⟨e,l⟩ := frame_le (Set.subset_union_left.trans h.ge)
  obtain ⟨f,r⟩ := frame_le (Set.subset_union_right.trans h.ge)
  exact ⟨n,a,e,f,l,r⟩

end Stage

namespace Stage
open Filter

variable {D E : ι → Point A} {k : ι → I ↪ A}

structure Hard (d : Stage) (r : Pole) (b : Budget ι) (D : ι → Point A) : Prop where
  loc : LocalFam r b.u D
  ok (i : ι) : d.Ok (D i).seam

theorem hard_iff :
    (d.page A r).Fam b D ↔ ∀ᶠ c in b.relax, Hard d r c D := by
  rw [fam_iff]
  constructor
  · rintro ⟨h,k⟩
    exact Eventually.mono h (fun _ l => ⟨l,k⟩)
  · exact fun h => ⟨h.mono (fun _ v => v.loc), h.exists.choose_spec.ok⟩

theorem Hard.fam (h : Hard d r b D) : (d.page A r).Fam b D :=
  fam_iff.mpr ⟨h.loc.soft,h.ok⟩

theorem Hard.present (h : Hard d r b D) (l : ∀ i, (D i).live r ⊆ Set.range (k i)) :
    ∃ s : d.RowV I b, ∃ x, D = keyV r k s x := by
  let T := h.loc.cut k
  exact ⟨⟨T.seam, ok_ctrl.mpr fun i => (h.ok i).restrict (k i)⟩,T.pole,
    funext fun i => (h.loc.inflate_cut k l i).symm⟩

theorem Hard.present_one (h : Hard d r b D) :
    ∃ n, ∃ k : ι → Fin n ↪ A, ∃ s : d.RowV (Fin n) b, ∃ x,
      D = keyV r k s x := by
  obtain ⟨n,k,l⟩ := BoundedCard.window h.loc.bound
  exact ⟨n,k,h.present l⟩

theorem keyV_hard (r : Pole) (k : ι → I ↪ A) (s : d.RowV I b) (x) :
    Hard d r b (keyV r k s x) where
  loc := (Twist.local_eval r ⟨x,s.val⟩).inflate k
  ok _ := (good_iff.mp ((d.keyFits r k s x).good _)).2

theorem keyV_le {s t : d.RowV I b} {x y} (h : keyV r k s x ≤ keyV r k t y) :
    s ≤ t ∧ x ≤ y :=
  ⟨fun i j a => (winKey_le (h a)).1 i j,fun i a => (winKey_le (h a)).2 i⟩

theorem Hard.comp (h : Hard d r b D) {κ : Type} (g : κ → ι) :
    Hard d r (b.comp g) (D ∘ g) :=
  ⟨h.loc.reindex g (Bound.Lin.refl _),fun _ => h.ok _⟩

theorem mono_patch {S : ι → Subring R} {X Y : VP L b S} {f : ∀ i, X.raw i ⟶ Y.raw i}
    {s : ι → Set A} (hs : BoundedCard s)
    (h : ∀ {κ : Type} (g : κ → ι) {n} (k : κ → Fin n ↪ A),
      (∀ j, Set.range (k j) = s (g j)) →
      VP.LiftWith ((VP.reindex g).obj X) ((VP.reindex g).obj Y) (fun i => f (g i)) IsSplitMono) :
    VP.LiftWith X Y f IsSplitMono := by
  have t₁ : ∃ a : X ⟶ Y, ∀ i, a.raw i = f i := by
    apply VP.exists_hom_window (fun i a => a = f i) hs
    intro κ g n k e
    obtain ⟨a,w,_⟩ := h g k e; exact ⟨a,w⟩
  have t₂ : ∃ p : Y ⟶ X, ∀ i, f i ≫ p.raw i = 𝟙 _ := by
    apply VP.exists_hom_window (fun i p => f i ≫ p = 𝟙 _) hs
    intro κ g n k e
    obtain ⟨a,w,⟨⟨⟨p,h⟩⟩⟩⟩ := h g k e
    refine ⟨p,fun i => ?_⟩
    have t := congrArg (fun f => f.raw i) h
    simp only [VP.Hom.raw_comp,w,VP.Hom.raw_id] at t; exact t
  obtain ⟨a,w⟩ := t₁
  obtain ⟨p,z⟩ := t₂
  refine ⟨a,w,⟨⟨⟨p,?_⟩⟩⟩⟩
  apply VP.Hom.ext; intro i
  simp only [VP.Hom.raw_comp,w,VP.Hom.raw_id,z]

abbrev Supply (d : Stage) (r : Pole) (L : Plot R) (M : Support A R) :=
  VPBundle (d.page A r).toScope (Twist.live r) L M

variable (X : d.Supply r L M)
variable (f : ∀ {D E : Point A} (dD : (d.page A r).Good D) (dE : (d.page A r).Good E),
  D ≤ E → (X.raw dD ⟶ X.raw dE))

def CanLift {Ω : ι → Set A} (dD : (d.page A r).Fits b Ω D) (dE : (d.page A r).Fits b Ω E)
    (h : D ≤ E) : Prop :=
  VP.LiftWith (X.obj dD) (X.obj dE) (fun i => f _ _ (h i)) IsSplitMono

def LiftLaw : Prop :=
  ∀ {ι : Type} {b : Budget ι} {Ω D E} (dD : (d.page A r).Fits b Ω D)
    (dE : (d.page A r).Fits b Ω E) (h : D ≤ E), CanLift X @f dD dE h

theorem CanLift.transfer {b' : Budget ι} {Ω Ω' : ι → Set A}
    {dD : (d.page A r).Fits b Ω D} {dE : (d.page A r).Fits b Ω E}
    {dD' : (d.page A r).Fits b' Ω' D} {dE' : (d.page A r).Fits b' Ω' E} {h : D ≤ E}
    (q : CanLift X @f dD dE h) (w : b.Le b') (l : ∀ i, Ω i ⊆ Ω' i) :
    CanLift X @f dD' dE' h := by
  obtain ⟨g,e,m⟩ := q
  let g' := (VP.pull id w (fun i => M.mono (l i))).map g
  have : IsSplitMono g' := by unfold g'; infer_instance
  exact ⟨g',e,this⟩

/-- To show increases lift to split monos, suffice VP windows. -/
theorem liftLaw
    (g : ∀ {I ι : Type} [Finite I] {b : Budget ι} (k : ι → I ↪ A) {s t : d.RowV I b}
      (h : s ≤ t) {x y} (u : x ≤ y),
      CanLift X @f (d.keyFits r k s x) (d.keyFits r k t y) (keyV_mono k h u)) :
    LiftLaw X @f := by
  have localized {I ι : Type} [Finite I] {b : Budget ι} (k : ι → I ↪ A)
      {Ω D E} (dD : (d.page A r).Fits b Ω D) (dE : (d.page A r).Fits b Ω E)
      (hD : Hard d r b D) (hE : Hard d r b E)
      (w : ∀ i, Set.range (k i) = (D i).live r ∪ (E i).live r)
      (h : D ≤ E) : CanLift X @f dD dE h := by
    obtain ⟨s,x,rfl⟩ := hD.present (fun i => Set.subset_union_left.trans (w i).ge)
    obtain ⟨t,y,rfl⟩ := hE.present (fun i => Set.subset_union_right.trans (w i).ge)
    exact CanLift.transfer X @f (g k (keyV_le h).1 (keyV_le h).2) (Budget.Le.refl _)
      (fun i => (w i).le.trans (Set.union_subset (dD.span i) (dE.span i)))
  intro ι b Ω D E dD dE h
  obtain ⟨c,⟨cb,_⟩,hD,hE⟩ := (b.relax_equiv.and
    ((hard_iff.mp dD.fam).and (hard_iff.mp dE.fam))).exists
  refine CanLift.transfer X @f (dD := ⟨hD.fam,dD.span⟩) (dE := ⟨hE.fam,dE.span⟩) ?_
    cb (fun _ => le_rfl)
  apply mono_patch (BoundedCard.union hD.loc.bound hE.loc.bound)
  intro κ q n k w
  exact localized k ⟨(hD.comp q).fam, fun _ => dD.span _⟩ ⟨(hE.comp q).fam,fun _ => dE.span _⟩
    (hD.comp q) (hE.comp q) w (fun i => h _)

end Stage

namespace Stage

def rowExpand (e : I ↪ J) (s : d.Row I) : d.Row J := ⟨_,s.property.extend e⟩

theorem rowExpand_mono {I J : Type} [Finite I] [Finite J] {d : Stage}
    (e : I ↪ J) : Monotone (rowExpand (d := d) e) :=
  fun _ _ h => SeamTuple.extend_mono e h

/-- Data to glue a scalar core with given objects. -/
structure Local (X : d.Supply r L M) where
  win {I : Type} [Finite I] (k : I ↪ A) : d.Row I ⥤ Net (I → Pole) (Raw R)
  obj {I : Type} [Finite I] (k : I ↪ A) (s) (x) :
    ((win k).obj s).obj x = X.raw (d.keyGood r k s x)
  expand {I J : Type} [Finite I] [Finite J] (e : I ↪ J) (k : J ↪ A)
    {s t} (h : s ≤ t) {x y} (u : x ≤ y) :
    Same (step ((win (e.trans k)).go h) u)
      (step ((win k).go (rowExpand_mono e h)) (puts_mono e (fun _ => r) u))
  vp {I ι : Type} [Finite I] (b : Budget ι) (k : ι → I ↪ A) :
    d.RowV I b ⥤ Net (I → Ctrl b.u Pole) (VP L b (fun i => M (Set.range (k i))))
  obj_vp {I ι : Type} [Finite I] (b : Budget ι) (k : ι → I ↪ A) (s) (x) :
    ((vp b k).obj s).obj x = X.obj (d.keyFits r k s x)
  split {I ι : Type} [Finite I] (b : Budget ι) (k : ι → I ↪ A)
    {s t} (h : s ≤ t) {x y} (u : x ≤ y) :
    IsSplitMono (step ((vp b k).go h) u)
  eval {I ι : Type} [Finite I] (b : Budget ι) (k : ι → I ↪ A)
    {s t} (h : s ≤ t) {x y} (u : x ≤ y) (j : ι) :
    Same ((step ((vp b k).go h) u).raw j)
      (step ((win (k j)).go (rowAt_mono j h))
        (show atPole j x ≤ atPole j y from fun i => u i j))


theorem vp_mono {S : ι → Subring R} {X Y X' Y' : VP L b S}
    (x : X = X') (y : Y = Y') {f : ∀ i, X.raw i ⟶ Y.raw i} {g : X' ⟶ Y'}
    (m : IsSplitMono g) (e : ∀ i, Same (f i) (g.raw i)) :
    VP.LiftWith X Y f IsSplitMono := by
  subst x; subst y
  exact ⟨g,fun i => (e i).symm.eq, m⟩

theorem same_vp {S : ι → Subring R} {X Y X' Y' : VP L b S}
    (x : X = X') (y : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : ∀ i, Same (f.raw i) (g.raw i)) : Same f g := by
  subst x; subst y
  exact .of_eq (VP.Hom.ext fun i => (e i).eq)

namespace Local

variable {X : d.Supply r L M} (U : Local X)
variable {D E : Point A}

theorem congr (k : I ↪ A) (j : J ↪ A)
    {s t} (h : s ≤ t) {x y} (u : x ≤ y) {s' t'} (h' : s' ≤ t') {x' y'} (u' : x' ≤ y')
    (src : winKey r k s.val x = winKey r j s'.val x')
    (tgt : winKey r k t.val y = winKey r j t'.val y') :
    Same (step ((U.win k).go h) u) (step ((U.win j).go h') u') := by
  have aux {J : Type} [Finite J] (z : J ↪ A)
      {s t} (h : s ≤ t) {x y} (u : x ≤ y) {s' t'} (h' : s' ≤ t') {x' y'} (u' : x' ≤ y')
      (src : winKey r z s.val x = winKey r z s'.val x')
      (tgt : winKey r z t.val y = winKey r z t'.val y') :
      Same (step ((U.win z).go h) u) (step ((U.win z).go h') u') := by
    obtain ⟨a,rfl⟩ := winKey_eq src; obtain ⟨b,rfl⟩ := winKey_eq tgt
    obtain rfl := Subtype.ext a; obtain rfl := Subtype.ext b; rfl
  obtain ⟨n,z,e,f,rfl,rfl⟩ := frame_join k j
  refine (U.expand e z h u).trans (Same.trans ?_ (U.expand f z h' u').symm)
  exact aux z _ _ _ _ (by simpa only [rowExpand,winKey_trans]) (by simpa only [rowExpand,winKey_trans])

theorem exists_map (g : (d.page A r).Good D) (g' : (d.page A r).Good E) (l : D ≤ E) :
    ∃ f : X.raw g ⟶ X.raw g', ∀ {I : Type} [Finite I] (k : I ↪ A)
      {s t} (h : s ≤ t) {x y} (u : x ≤ y),
      D = winKey r k s.val x → E = winKey r k t.val y → Same f (step ((U.win k).go h) u) := by
  obtain ⟨n,k,s,t,x,y,rfl,rfl,_⟩ := present_two g g'
  have h : s ≤ t := (winKey_le l).1
  have u : x ≤ y := (winKey_le l).2
  refine ⟨_,fun j _ _ h' _ _ u' e e' =>
    (Same.strip _ (U.obj k s x).symm (U.obj k t y)).trans (U.congr k j h u h' u' e e')⟩

def arrow (g : (d.page A r).Good D) (g' : (d.page A r).Good E) (l : D ≤ E) :
    X.raw g ⟶ X.raw g' := (U.exists_map g g' l).choose

theorem arrow_win (k : I ↪ A) {s t} (h : s ≤ t) {x y} (u : x ≤ y) :
    Same (U.arrow (d.keyGood r k s x) (d.keyGood r k t y) (winKey_mono k h u))
      (step ((U.win k).go h) u) :=
  (U.exists_map _ _ (winKey_mono k h u)).choose_spec k h u rfl rfl

theorem arrow_id (g : (d.page A r).Good D) : U.arrow g g le_rfl = 𝟙 _ := by
  obtain ⟨n,k,s,x,rfl,_⟩ := present_one g
  have h := U.arrow_win k (le_refl s) (le_refl x)
  rw [Functor.go_refl,step_id,Functor.go_refl] at h
  exact (h.trans (.id (U.obj k s x))).eq

theorem arrow_comp {F : Point A}
    (a : (d.page A r).Good D) (b : (d.page A r).Good E) (c : (d.page A r).Good F)
    (p : D ≤ E) (q : E ≤ F) :
    U.arrow a b p ≫ U.arrow b c q = U.arrow a c (p.trans q) := by
  obtain ⟨n,k,l⟩ := exists_frame ((good_iff.mp a).1.union ((good_iff.mp b).1.union (good_iff.mp c).1))
  obtain ⟨s,x,rfl⟩ := present a (Set.subset_union_left.trans l.ge)
  obtain ⟨t,y,rfl⟩ := present b (Set.subset_union_left.trans (Set.subset_union_right.trans l.ge))
  obtain ⟨w,z,rfl⟩ := present c (Set.subset_union_right.trans (Set.subset_union_right.trans l.ge))
  have ps : s ≤ t := (winKey_le p).1; have qs : t ≤ w := (winKey_le q).1
  have h := (U.arrow_win k ps (winKey_le p).2).comp (U.arrow_win k qs (winKey_le q).2)
  rw [← step_comp,Functor.go_go] at h
  exact (h.trans (U.arrow_win k (ps.trans qs) (winKey_le (p.trans q)).2).symm).eq

@[instance_reducible]
def core : ScalarCore (d.page A r) L M where
  toVPBundle := X
  rawMap := U.arrow
  rawMap_id := U.arrow_id
  rawMap_comp := U.arrow_comp
  lift_map := by
    apply liftLaw
    intro I ι _ b k s t h x y u
    apply vp_mono (U.obj_vp b k s x).symm (U.obj_vp b k t y).symm (U.split b k h u)
    intro i
    exact (U.arrow_win (k i) (rowAt_mono i h)
      (show atPole i x ≤ atPole i y from fun j => u j i)).trans (U.eval b k h u i).symm

theorem core_raw (k : I ↪ A) : rawWin d U.core k = U.win k := by
  apply eq_curried; intro s t h x y u; rw [step_rawWin]; exact U.arrow_win k h u

theorem core_vp (b : Budget ι) (k : ι → I ↪ A) : vpWin d U.core b k = U.vp b k := by
  apply eq_curried; intro s t h x y u; rw [step_vpWin]
  apply same_vp (U.obj_vp b k s x).symm (U.obj_vp b k t y).symm
  intro i
  rw [ScalarCore.raw_map]
  exact (U.arrow_win (k i) (rowAt_mono i h)
    (show atPole i x ≤ atPole i y from fun j => u j i)).trans (U.eval b k h u i).symm

end Local
end Stage
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
