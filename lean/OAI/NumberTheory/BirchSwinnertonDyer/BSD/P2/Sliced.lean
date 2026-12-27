module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveEdge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre

/-!
# Slices of a larger field

Thus we can for example allow additional leg marks; the costed guard rules
for ordinary edges still apply because the corresponding moves apply even
in the presence of further slot cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {C : Type*} [Category* C] [Abelian C]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Through each twist there is a slice which is a frame, with fixed guards.
The margins can depend on the slice. -/
def Sliced (k : Twist I P S →+o T) (G : Rules (Twist I P S)) (R : ChDiagram T C) : Prop :=
  SliceCover k (fun f => ∃ lo hi, IsFrame lo hi G (f.functor ⋙ R))

theorem IsFrame.sliced {lo hi : I → W} {G : Rules (Twist I P S)}
    {R : ChDiagram (Twist I P S) C} (h : IsFrame lo hi G R) :
    Sliced (OrderAddMonoidHom.id _) G R :=
  fun d => ⟨TMap.id _, d, rfl, rfl, lo, hi, h⟩

/-- Enough guard rules for pole transfer, on seams of type E. -/
def Pays (G : Rules (Twist I P S)) (E : Cut S → Prop) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃s⦄, E s → ∀ w : Cut W,
    ∃ p₁ p₂ g₁ g₂ : Cut P,
      G (seamCut i j s) (unaryCut i p₁) (unaryCut j g₁) ∧
      G (seamCut i j s) (unaryCut i p₂) (unaryCut j g₂) ∧
      apart g₁.val g₂.val ∧ w.val ≤ mass p₁.val ∧ w.val ≤ mass p₂.val

lemma Pays.mono {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {G G' : Rules (Twist I P S)} {E E' : Cut S → Prop}
    (h : Pays G E) (hg : ∀ ⦃a b g⦄, G a b g → G' a b g) (he : ∀ ⦃s⦄, E' s → E s) :
    Pays G' E' := by
  intro i j hn s hs w
  obtain ⟨_,_,_,_,p,q,a⟩ := h hn (he hs) w
  exact ⟨_,_,_,_,hg p,hg q,a⟩

lemma Pays.empty {I P S : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    {G : Rules (Twist I P S)} : Pays G (fun _ => False) :=
  by intro _ _ _ _ h; contradiction

namespace Sliced

def Mark (k : Twist I P S →+o T) (i : I) (x : Cut T) : Prop :=
  ∃ p, x = cutMap k (unaryCut i p)

def Edge (k : Twist I P S →+o T) (E : Cut S → Prop) (i j : I) (x : Cut T) : Prop :=
  ∃ s, E s ∧ x = cutMap k (seamCut i j s)

variable {k : Twist I P S →+o T} {R : ChDiagram T C} {G : Rules (Twist I P S)}
variable {i j : I} {a b g : Cut (Twist I P S)}
variable (h : Sliced k G R)
include h

lemma guarded (t : G a b g) :
    Guarded R [cutMap k a,cutMap k b] (cutMap k g) :=
  SliceCover.guarded (ps := [a,b]) h (by rintro f ⟨_,_,hh⟩; exact hh.guarded t)

lemma cr (i : I) {p q : Cut P} (ha : apart p.val q.val) :
    SlotAcyclic R [cutMap k (unaryCut i p),cutMap k (unaryCut i q)] :=
  SliceCover.slotAcyclic (ps := [_,_]) h (by rintro f ⟨_,_,hh⟩; exact hh.cr i ha)

variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S]

lemma sound (A : Atlas P) : ((A.rays I S).image k).Sound R :=
  SliceCover.sound h (by rintro f ⟨_,_,hh⟩; exact hh.sound A)

omit [IsDirectedOrder W] [SeamSite S] in
lemma eventual [IsDirectedOrder W] [SeamSite S] :
    EventualInertia (k.comp Twist.rectangleHom) R where
  lower d := by
    obtain ⟨f,x,rfl,rfl,_,_,hh⟩ := h d
    obtain ⟨b,hb⟩ := hh.toInertia.eventual.lower x
    refine ⟨b, fun p U l => ?_⟩
    have hl : (R.obj (f (x - Twist.rectangleHom p))).IsGE U.ncard := hb p U l
    rw [f.sub] at hl
    exact hl
  upper d := by
    obtain ⟨f,x,rfl,rfl,_,_,hh⟩ := h d
    obtain ⟨b,hb⟩ := hh.toInertia.eventual.upper x
    refine ⟨b, fun p U l => ?_⟩
    have hl : (R.obj (f (x + Twist.rectangleHom p))).IsLE _ := hb p U l
    rw [f.add] at hl
    exact hl

variable [PoleSite P]

lemma clean_cut (a : Cut (Twist I P S)) :
    Clean R [cutMap k a] :=
  SliceCover.clean (ps := [a]) h (by rintro f ⟨_,_,hh⟩; exact hh.clean_cut a)

lemma clean_guard (t : G a b g) :
    Clean R [cutMap k a,cutMap k b] :=
  SliceCover.clean (ps := [a,b]) h (by rintro f ⟨_,_,hh⟩; exact hh.clean_guard t)

lemma clean_contact (t : Contact a b) :
    Clean R [cutMap k a,cutMap k b] := by
  apply SliceCover.clean (ps := [a,b]) h
  rintro f ⟨_,_,hh⟩
  exact .pair hh.toInertia.ge (hh.clean_cut _).nonneg (hh.clean_cut _).nonneg (hh.contact t).ge

lemma edge {p₁ p₂ g₁ g₂ : Cut P} {w : W}
    (h₁ : G a (unaryCut i p₁) (unaryCut j g₁))
    (h₂ : G a (unaryCut i p₂) (unaryCut j g₂))
    (ha : apart g₁.val g₂.val) (hl : w ≤ mass p₁.val) (hr : w ≤ mass p₂.val) :
    Move (k.comp Twist.rectangleHom) R [cutMap k a]
      (unitVec i w - unitVec j (mass g₁.val + mass g₂.val)) :=
  .edge (h.sound (Classical.choice PoleSite.atlas_exists)) (h.clean_cut a)
    ((h.guarded h₁).perm (.swap ..))
    ((h.guarded h₂).perm (.swap ..))
    (h.cr j ha) hl hr

omit [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S] [PoleSite P] in
lemma mark [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S]
    [PoleSite P]
    (i : I) (p : Cut P) :
    Move.Free (k.comp Twist.rectangleHom) R [cutMap k (unaryCut i p)] i := by
  apply Move.Free.of_marks
  intro d
  obtain ⟨q,hq,ha,e⟩ := PoleSite.fresh p.2 d.2
  exact ⟨⟨q,hq⟩,(h.cr i (q := ⟨q,hq⟩) ha).subperm (List.Perm.swap ..).subperm,e.ge⟩

lemma free_guard {ps} (hc : Clean R ps) {p : Cut P}
    (hg : IsGuard R ps (cutMap k (unaryCut i p))) :
    Move.Free (k.comp Twist.rectangleHom) R ps i := by
  apply Move.Free.of_marks
  intro d
  obtain ⟨q,hq,ha,e⟩ := PoleSite.fresh p.2 d.2
  have hs := h.sound (Classical.choice PoleSite.atlas_exists)
  exact ⟨⟨q,hq⟩,hs.acyclic_of_guard hc hg (h.cr i (q := ⟨q,hq⟩) ha),e.ge⟩

lemma allows {E : Cut S → Prop} (pay : Pays G E) :
    Allows (k.comp Twist.rectangleHom) R (Mark k) (Edge k E) where
  mark := by
    rintro i _ ⟨p,rfl⟩
    exact (h.mark i p).gain
  edge := by
    rintro i j _ n ⟨s,hs,rfl⟩ d
    obtain ⟨w,l,hw⟩ := exists_ge_ge d 0
    obtain ⟨_,_,_,_,p,q,ha,hl,hr⟩ := pay n hs ⟨w,hw⟩
    refine ⟨_,h.edge (w := w) p q ha hl hr,?_,fun k hk => ?_⟩
    · simpa [n]
    · rw [Pi.sub_apply,unitVec_ne hk, sub_zero]
      unfold unitVec
      split <;> simp [hw]

end Sliced

lemma poleCut_comp_rectangle {I P S : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (k : Twist I P S →+o T) (i : I) (p : Cut P) :
    poleCut (k.comp Twist.rectangleHom) i p = cutMap k (unaryCut i p) :=
  rfl

variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S] [PoleSite P]

variable {lo hi : I → W} {R : ChDiagram (Twist I P S) C}
variable {G : Rules (Twist I P S)} {a b : Cut (Twist I P S)} {i j : I}
variable {ps : List (Cut (Twist I P S))} {E : Cut S → Prop}

namespace IsFrame

variable (h : IsFrame lo hi G R)
include h

lemma move_edge {p₁ p₂ g₁ g₂ : Cut P} {w : W}
    (h₁ : G a (unaryCut i p₁) (unaryCut j g₁))
    (h₂ : G a (unaryCut i p₂) (unaryCut j g₂))
    (ha : apart g₁.val g₂.val) (hl : w ≤ mass p₁.val) (hr : w ≤ mass p₂.val) :
    Move Twist.rectangleHom R [a]
      (unitVec i w - unitVec j (mass g₁.val + mass g₂.val)) :=
  h.sliced.edge h₁ h₂ ha hl hr

lemma free_mark (i : I) (p : Cut P) :
    Move.Free Twist.rectangleHom R [unaryCut i p] i :=
  h.sliced.mark i p

lemma free_guard (hc : Clean R ps) {p : Cut P}
    (hg : IsGuard R ps (unaryCut i p)) :
    Move.Free Twist.rectangleHom R ps i :=
  h.sliced.free_guard hc hg

lemma free_rule {p : Cut P} (t : G a b (unaryCut i p)) :
    Move.Free Twist.rectangleHom R [a,b] i :=
  h.free_guard (h.clean_guard t) (h.guard t)

lemma allows (pay : Pays G E) :
    Allows Twist.rectangleHom R Twist.MarkPred (Twist.EdgePred E) :=
  h.sliced.allows pay

omit h [IsDirectedOrder W] [SeamSite S] [PoleSite P] in
lemma eventual [IsDirectedOrder W] [SeamSite S] [PoleSite P]
    {lo hi : I → W} {R : ChDiagram (Twist I P S) C}
    {G : Rules (Twist I P S)} (h : IsFrame lo hi G R) :
    EventualInertia Twist.rectangleHom R :=
  h.toInertia.eventual

/-- The forest bound. Use `h.eventual.lower_rooted_free (h.allows pay)`
and `upper_rooted_free` for the root thresholds. -/
lemma forest (pay : Pays G E) (f : Twist.EdgeForest E ps) :
    Expected R ps :=
  ⟨h.eventual.forest_nonneg (h.allows pay) f,
    h.eventual.forest_le (h.allows pay) f⟩

lemma forest_clean (pay : Pays G E) (f : Twist.EdgeForest E ps) : Clean R ps :=
  h.eventual.forest_clean (h.allows pay) f

/-- Bound by free axes, e.g. marks or guards. -/
lemma expected_of_free (V : Set I) (hc : V.ncard = ps.length)
    (hf : ∀ i ∈ V, Move.Free Twist.rectangleHom R ps i) :
    Expected R ps := by
  classical
  have g (b : I → W) : ∃ δ, Move Twist.rectangleHom R ps δ ∧ ∀ i ∈ V, b i ≤ δ i := by
    refine ⟨V.indicator b,.of_free (fun i => ?_),fun i hi => by simp [hi]⟩
    by_cases hi : i ∈ V
    · exact .inr (hf _ hi)
    · exact .inl (by simp [hi])
  constructor <;> intro d
  · simpa [hc] using h.eventual.lower_of_gain ps V g d
  · simpa [hc] using h.eventual.upper_of_gain ps V g d

/-- The three-cut spectator argument. -/
lemma spectator (hc : Clean R [a,b]) (n : i ≠ j) {p q : Cut P}
    (gi : IsGuard R [a,b] (unaryCut i p)) (gj : IsGuard R [a,b] (unaryCut j q))
    {k : I} (ni : k ≠ i) (nj : k ≠ j) (s : Cut P) :
    Expected R [unaryCut k s, a,b] := by
  apply h.expected_of_free {k,i,j}
  · simp [ni,nj,n]
  · rintro _ (rfl|rfl|rfl)
    · exact (h.free_mark _ s).mem List.mem_cons_self
    · exact (h.free_guard hc gi).subperm (List.sublist_cons_self ..).subperm
    · exact (h.free_guard hc gj).subperm (List.sublist_cons_self ..).subperm

end IsFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
