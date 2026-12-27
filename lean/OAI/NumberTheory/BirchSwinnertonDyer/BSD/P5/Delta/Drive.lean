module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Impressions

/-!
# Crystalline action

Between any two placements on a scene, test arrow acting on
crystalline coordinates by a given endomorphism
(`drive`) or by Frobenius to the power of a simple function of
the phase times (`turn`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P3.Stars _root_.MeasureTheory MeasureTheory

variable {s : Setting} {X Y Z : Scene s} {q : Motif}

lemma Blank.give_self (A : Blank X q) : A.give A = 𝟙 _ := by
  rw [give, A.res_self, s.peek_id]

@[reassoc]
lemma Scene.Inc.give (m : X.Inc Y) (n : Y.Inc Z)
    (A : Blank X q) (B : Blank Y q) (C : Blank Z q) :
    A.give B ≫ B.give C = A.give C := by
  rw [← s.peek_comp,m.comp n]

namespace Setting

abbrev Power (s : Setting) := SimpleFunc s.k.Sky ℤ

/-- Constant exponent. -/
abbrev hold (s : Setting) : ℤ → s.Power := SimpleFunc.const _

/-- Exponent for a move from i to o. -/
def via (s : Setting) (i : ℝ) : s.Power :=
  ⟨s.k.offset i,fun n => s.k.measurable_offset i (measurableSet_singleton n),
    ((Set.finite_singleton 1).insert 0).subset (by rintro _ ⟨r,rfl⟩; exact s.k.offset_eq i r)⟩

lemma via_apply (s : Setting) (i r) : s.via i r = s.k.offset i r := rfl

lemma via_o (s : Setting) : s.via s.k.o = 0 :=
  SimpleFunc.ext fun r => s.k.offset_o r

open Classical

/-- Exponent on matches of a short edge. -/
def wind (s : Setting) (i j : ℝ) (w : Window) : s.Power :=
  if g : s.Small w then
    ∑ h ∈ g.finite.choose, SimpleFunc.piecewise _
      (Setting.on_match (s:=s)
        (show i ∈ ({i,j} : Finset ℝ) by simp) (by simp : j ∈ _) w h).meas
      (s.hold h) 0
  else 0

variable {i j : ℝ} {w : Window} {I : Finset ℝ}

private lemma wind_eq (g : s.Small w) (r) :
    s.wind i j w r = ∑ h ∈ g.finite.choose, if s.Match i j w r h then h else 0 := by
  let ev : s.Power →+ ℤ := ⟨⟨fun p => p r,rfl⟩, fun _ _ => rfl⟩
  change ev (s.wind i j w) = _
  rw [wind,dite_eq_left g,map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [ev, SimpleFunc.piecewise_apply, hold]

lemma wind_match (g : s.Small w) {r h} (m : s.Match i j w r h) :
    s.wind i j w r = h := by
  rw [wind_eq g, Finset.sum_eq_single_of_mem h (g.finite.choose_spec m), ite_eq_left m]
  exact fun _ _ ne => ite_eq_right fun n => ne (g.unique n m)

lemma match_wind (g : s.Small w) (e : X.Edge i j w) {r} (h : r ∈ X.fair) :
    s.Match i j w r (s.wind i j w r) := by
  obtain ⟨_,m⟩ := h e
  rwa [wind_match g m]

/-- Depends only on these coordinates. -/
def Uses (s : Setting) (I : Finset ℝ) (p : s.Power) : Prop :=
  ∀ ⦃x y⦄, Set.EqOn x y I → p x = p y

namespace Uses

variable {p p' : s.Power}

lemma hold (a) : s.Uses I (s.hold a) := fun _ _ _ => rfl
lemma add (h : s.Uses I p) (h' : s.Uses I p') : s.Uses I (p + p') :=
  fun _ _ e => congrArg₂ (· + ·) (h e) (h' e)
lemma neg (h : s.Uses I p) : s.Uses I (-p) :=
  fun _ _ e => congrArg Neg.neg (h e)

lemma wind (hi : i ∈ I) (hj : j ∈ I) (w) : s.Uses I (s.wind i j w) := by
  intro r t e
  by_cases g : s.Small w
  · rw [wind_eq g,wind_eq g]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact if_congr ((Setting.on_match hi hj w n).iff (fun _ m => e m)) rfl rfl
  · rw [Setting.wind,dite_eq_right g]; rfl

lemma via (hi : i ∈ I) (ho : s.k.o ∈ I) : s.Uses I (s.via i) :=
  fun _ _ e => s.k.offset_congr (e ho) (e hi)

lemma on {p : s.Power} (h : s.Uses I p) (n) :
    s.k.On I (p ⁻¹' {n}) :=
  ⟨p.measurableSet_fiber n, by
    intro x y e
    have : p x = p y := h (fun _ i => e _ i)
    simp [this]⟩

end Uses
end Setting

variable {i j k c d e : ℝ} {w : Window}

namespace Blank
variable (A : Blank X (.lead i c)) (B : Blank X (.lead j d)) (C : Blank X (.lead k e))

abbrev drive (f : s.Endo) : A.metal ⟶ B.metal :=
  (X.stripe.post A).move (X.stripe.post B) f

lemma col_ext (D : Blank X .stripe) {Q : s.E} {f g : A.metal ⟶ Q}
    (h : ∀ v, D.col A v ≫ f = D.col A v ≫ g) : f = g :=
  (D.post A).ext h

@[reassoc]
lemma col_drive (D : Blank X .stripe) (f v) :
    D.col A v ≫ A.drive B f = D.col B (f v) := by
  have a := (Scene.Inc.refl X).col D X.stripe A A v
  have b := (Scene.Inc.refl X).col D X.stripe B B (f v)
  rw [give_self,Category.comp_id] at a b
  rw [a,b,Category.assoc]
  exact congrArg (D.give _ ≫ ·) (Post.col_move ..)

@[reassoc]
lemma drive_drive (f g) : A.drive B f ≫ B.drive C g = A.drive C (g*f) :=
  Post.move_move ..

lemma drive_one : A.drive A 1 = 𝟙 _ :=
  Post.move_one ..

lemma drive_rain (f) : A.rain.Twine B.rain (A.drive B f) := by
  intro U u
  apply A.col_ext X.stripe
  intro v
  rw [← (X.stripe.col_rain A v).comm_assoc u,col_drive,
    col_drive_assoc,(X.stripe.col_rain B _).comm u]

lemma drive_mask (f) : A.mask.Twine B.mask (A.drive B f) :=
  (A.drive_rain B f).push _

def turn (p : s.Power) : A.metal ⟶ B.metal :=
  ∑ n ∈ p.range, A.drive B (s.spin n) ≫ B.mask.cut (p ⁻¹' {n})

lemma turn_rain (p) : A.rain.Twine B.rain (A.turn B p) := by
  intro U u
  rw [turn,Preadditive.sum_comp,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(A.drive_rain B _).comm_assoc u, Category.assoc, mask, MCut.push_cut,
    B.rain.commute u (s.readable (p.measurableSet_fiber n))]

lemma turn_mask (p) : A.mask.Twine B.mask (A.turn B p) :=
  (A.turn_rain B p).push _

@[reassoc]
lemma turn_piece (p : s.Power) {U} (u : MeasurableSet U) {h}
    (m : ∀ r ∈ X.fair, r ∈ U → p r = h) :
    A.turn B p ≫ B.mask.cut U = A.drive B (s.spin h) ≫ B.mask.cut U := by
  by_cases e : h ∈ p.range
  · rw [turn,Preadditive.sum_comp,Finset.sum_eq_single_of_mem h e,Category.assoc,
      B.mask.commute (p.measurableSet_fiber h) u,B.supported.imp u (p.measurableSet_fiber h) m]
    intro n _ ne
    rw [Category.assoc, ← B.mask.inter (p.measurableSet_fiber n) u,
      B.supported.zero ((p.measurableSet_fiber n).inter u),Limits.comp_zero]
    rintro r a ⟨h,t⟩
    exact ne ((show p r = n from h).symm.trans (m r a t))
  · rw [B.supported.zero u, Limits.comp_zero, Limits.comp_zero]
    exact fun r a t => e (m r a t ▸ p.mem_range_self r)

lemma check_power (A : Blank X q) (p : s.Power) {Q : s.E} {f g : Q ⟶ A.metal}
    (h : ∀ n, f ≫ A.mask.cut (p ⁻¹' {n}) = g ≫ A.mask.cut (p ⁻¹' {n})) :
    f = g := by
  have u : (⋃ n ∈ p.range, p ⁻¹' {n}) = Set.univ :=
    Set.eq_univ_of_forall fun r => Set.mem_iUnion₂.mpr ⟨p r,p.mem_range_self r,rfl⟩
  rw [← Category.comp_id f, ← Category.comp_id g, ← A.mask.univ, ← u,
    A.mask.biUnion (fun n _ => p.measurableSet_fiber n),
    Preadditive.comp_sum,Preadditive.comp_sum]
  · exact Finset.sum_congr rfl fun n _ => h n
  · exact fun _ _ _ _ ne => Set.disjoint_left.mpr fun _ x y => ne (Eq.trans (Eq.symm x) y)

@[reassoc]
lemma turn_congr {p p' : s.Power} {U} (u : MeasurableSet U)
    (m : ∀ r ∈ X.fair, r ∈ U → p r = p' r) :
    A.turn B p ≫ B.mask.cut U = A.turn B p' ≫ B.mask.cut U := by
  apply B.check_power p
  intro n
  have z := p.measurableSet_fiber n
  rw [Category.assoc, Category.assoc, ← B.mask.inter u z,
    turn_piece _ _ _ (u.inter z) (h:=n) (fun _ _ h => h.2),
    turn_piece _ _ _ (u.inter z) (h:=n) (fun r a h => (m r a h.1).symm.trans h.2)]

lemma turn_hold (h) : A.turn B (s.hold h) = A.drive B (s.spin h) := by
  simpa using A.turn_piece B (s.hold h) .univ (h:=h) (fun _ _ _ => rfl)

@[reassoc]
lemma turn_turn (p p') : A.turn B p ≫ B.turn C p' = A.turn C (p + p') := by
  refine C.check_power p fun n => C.check_power p' fun m => ?_
  rw [Category.assoc,Category.assoc (A.turn C _),
    ← C.mask.inter (p.measurableSet_fiber n) (p'.measurableSet_fiber m),Category.assoc]
  have u := (p.measurableSet_fiber n).inter (p'.measurableSet_fiber m)
  rw [turn_piece _ _ _ u (h:=m) (fun _ _ h => h.2),
    ← (B.drive_mask C _).comm u,
    turn_piece_assoc _ _ _ u (h:=n) (fun _ _ h => h.1),
    (B.drive_mask C _).comm u,drive_drive_assoc,
    turn_piece _ _ _ u (h:=n+m), s.spin_add]
  exact fun _ _ h => congrArg₂ (· + ·) h.1 h.2

lemma turn_zero : A.turn B 0 = A.drive B 1 := by
  rw [show (0:s.Power) = s.hold 0 from rfl, turn_hold, s.spin_zero]

lemma turn_self : A.turn A 0 = 𝟙 _ := by rw [turn_zero,drive_one]

def swivel (p : s.Power) : A.metal ≅ B.metal where
  hom := A.turn B p
  inv := B.turn A (-p)
  hom_inv_id := by rw [turn_turn, add_neg_cancel, turn_self]
  inv_hom_id := by rw [turn_turn, neg_add_cancel, turn_self]

instance (p) : IsIso (A.turn B p) :=
  (A.swivel B p).isIso_hom

abbrev op (a : s.J) : A.metal ⟶ A.metal :=
  A.drive A (s.ψ a)

@[reassoc]
lemma op_turn (a p) : A.op a ≫ A.turn B p = A.turn B p ≫ B.op a := by
  rw [turn,Preadditive.comp_sum,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [drive_drive_assoc,Category.assoc,(B.drive_mask B (s.ψ a)).comm (p.measurableSet_fiber n),
    drive_drive_assoc,s.spin_comm]

lemma drive_give (A' : Blank X (.lead i c)) :
    A.drive A' 1 = A.give A' := by
  refine A.col_ext X.stripe fun v => ?_
  rw [col_drive,(Scene.Inc.refl X).col X.stripe X.stripe,give_self,Category.id_comp]
  rfl

/-- Test equality postcomposing into a blank on edge windings. -/
lemma check_edge (A : Blank X q) (e : X.Edge i j w) (g : s.Small w)
    {Q : s.E} {f k : Q ⟶ A.metal}
    (h : ∀ n, f ≫ A.mask.cut {r | s.Match i j w r n} =
      k ≫ A.mask.cut {r | s.Match i j w r n}) :
    f = k := by
  refine A.check_power (s.wind i j w) fun n => ?_
  rw [A.supported.congr ((s.wind i j w).measurableSet_fiber n)
    (Setting.on_match e.left e.right w n).meas, h]
  exact fun r a => ⟨fun (t : s.wind i j w r = n) => t ▸ Setting.match_wind g e a,
    fun m => Setting.wind_match g m⟩

end Blank

namespace Scene.Inc

variable (m : X.Inc Y)
  (A : Blank X (.lead i c)) (B : Blank X (.lead j d))
  (A' : Blank Y (.lead i c)) (B' : Blank Y (.lead j d))

include m

@[reassoc]
lemma drive (f) :
    A.drive B f ≫ B.give B' = A.give A' ≫ A'.drive B' f := by
  refine A.col_ext X.stripe fun v => ?_
  rw [Blank.col_drive_assoc, m.col X.stripe Y.stripe,
    m.col_assoc X.stripe Y.stripe, Blank.col_drive]

private lemma turn_aux (p : s.Power)
    (h : ∀ n, B.mask.cut (p ⁻¹' {n}) ≫ B.give B' =
      B.give B' ≫ B'.mask.cut (p ⁻¹' {n})) :
    A.turn B p ≫ B.give B' = A.give A' ≫ A'.turn B' p := by
  rw [Blank.turn,Blank.turn,Preadditive.sum_comp,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Category.assoc,h,m.drive_assoc A B A' B']

@[reassoc]
lemma turn {p} (h : s.Uses X.face p) :
    A.turn B p ≫ B.give B' = A.give A' ≫ A'.turn B' p :=
  m.turn_aux _ _ _ _ _ (fun n => m.mask _ _ (h.on n))

@[reassoc]
lemma turn_any (p) (h : X.face = Y.face) :
    A.turn B p ≫ B.give B' = A.give A' ≫ A'.turn B' p :=
  m.turn_aux _ _ _ _ _ (fun n => m.mask_twine _ _ h (p.measurableSet_fiber n))

end Scene.Inc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
