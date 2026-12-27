module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Token
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ExactTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound
namespace BSD.P4
open Wide


namespace Calm
open Wide.Residual P2

variable {R : Realization} {I : Type} {q : ℝ}

section

variable {X Y Z : Calm R} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma free (q : ℝ) (hf : Fits f 0) : (f.app q).Fits 1 :=
  Fee.shift_zero ▸ hf q

abbrev pureSection (hf : Fits f 0) {a}
    (x : (X.X q).High a) (y : (Y.X q).High a) :=
  (f.app q).onE x y ((free q hf).refl a)

/-- Splittings on all common high sections. -/
structure Spar (f : X ⟶ Y) (g : Y ⟶ Z) where
  first : Fits f 0
  second : Fits g 0
  split {t a} (x : (X.X t).High a) (y : (Y.X t).High a) (z : (Z.X t).High a) :
    Splitting (pureSection first x y) (pureSection second y z)

def Spar.ses (s : Spar f g) (q) : ESES (f.app q) (g.app q) where
  first := free q s.first
  second := free q s.second
  ceil := max (X.X q).ceil (max (Y.X q).ceil (Z.X q).ceil)
  x := le_max_left ..
  y := le_max_of_le_right (le_max_left ..)
  z := le_max_of_le_right (le_max_right ..)
  split ha := s.split (max_le_iff.mp ha).1 ((max_le_iff.mp ((max_le_iff.mp ha).2))).1
    ((max_le_iff.mp ((max_le_iff.mp ha).2))).2

end

section

variable [Finite I] {X Y Z : I → Calm R} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

lemma fleet_high {a} (x : ((fleet X).X q).High a) (i) : ((X i).X q).High a :=
  le_of_ciSup x i

lemma pureSection_diag (hf : ∀ i, Fits (f i) 0) {a}
    (x : ((fleet X).X q).High a) (y : ((fleet Y).X q).High a) :
    pureSection (fits_diag f hf) x y = (Shore.pack R).diag
      (fun i => pureSection (hf i) (fleet_high x i) (fleet_high y i)) := by
  rw [pureSection, Wide.Hom.congr_onE (diag_app f q), sum.diag_onE]

def Spar.fleet (s : ∀ i, Spar (f i) (g i)) : Spar (diag f) (diag g) where
  first := fits_diag _ fun i => (s i).first
  second := fits_diag _ fun i => (s i).second
  split x y z := (Splitting.diag (Shore.pack R) (fun i =>
    (s i).split (fleet_high x i) (fleet_high y i) (fleet_high z i))).withPair
      (pureSection_diag (fun i => (s i).first) x y)
      (pureSection_diag (fun i => (s i).second) y z)

end

namespace Reef

section

variable {X Y : Calm R}

/-- A strict coefficient arrow r → t, in the rolled rows. -/
structure Tether (r : Reef X) (t : Reef Y) where
  f : X ⟶ Y
  fits : Fits f 0
  g : r.complex ⟶ t.complex
  square : r.roll.Square t.roll f g
  comm : r.J false ≫ f = f ≫ t.J false

namespace Tether
variable {r : Reef X} {t : Reef Y} (l : Tether r t)

abbrev map := r.map t l.f

lemma strict : Fits l.map 0 := r.fits_map t l.comm l.fits

variable (e : Fits l.g 0) {a : Pole (Place ℚ)}
    (x : (X.X q).High a) (y : (Y.X q).High a)

lemma square_E : ((r.row q).E x).Square ((t.row q).E y)
    (pureSection l.fits x y)
    (pureSection e ((r.row q).high x) ((t.row q).high y)) := by
  constructor <;> dsimp only [Row.E, pureSection] <;>
    rw [Wide.Hom.onE_onE, Wide.Hom.onE_onE] <;> apply Wide.Hom.congr_onE
  · exact congrArg (fun m => Hom.app m q) l.square.x
  · exact congrArg (fun m => Hom.app m q) l.square.y
  · exact congrArg (fun m => Hom.app m q) l.square.d

lemma desc :
    pureSection l.strict ((r.ceil q).le.trans x) ((t.ceil q).le.trans y) =
      ((r.ship q).aug x).desc ((t.ship q).aug y)
        (pureSection e ((r.row q).high x) ((t.row q).high y)) := by
  have h := l.square_E e x y
  rw [Roll.Aug.desc, h.x_assoc, Roll.xy_assoc]
  refine (((r.ship q).aug x).sp_assoc _).symm.trans (congrArg (_ ≫ ·) ?_)
  dsimp only [pureSection]
  rw [Wide.Hom.onE_onE, Wide.Hom.onE_onE]
  exact Wide.Hom.congr_onE (congrArg (fun m => Hom.app m q) (r.give_map t l.comm)) ..

end Tether

end
end Reef

namespace Spar

section

variable {X Y Z : Calm R} {r : Reef X} {t : Reef Y} {v : Reef Z}
  (l : Reef.Tether r t) (m : Reef.Tether t v)

def reef (s : Spar l.g m.g) : Spar l.map m.map where
  first := l.strict
  second := m.strict
  split {q _} xr yt zv :=
    have x := (r.ceil q).ge.trans xr
    have y := (t.ceil q).ge.trans yt
    have z := (v.ceil q).ge.trans zv
    (((r.ship q).aug x).split ((t.ship q).aug y) ((v.ship q).aug z)
      (m.square_E s.second y z) (s.split _ _ _) (l.square_E s.first x y).d).withPair
      (l.desc s.first x y) (m.desc s.second y z)

end

/-- Estimate at a given scale, including forward coefficient arrows. -/
structure Test (u : I → ℝ) {X Y Z : I → Calm R}
    {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (s : ∀ i, Spar (f i) (g i)) : Prop where
  first : Good u f 0
  second : Good u g 0
  split {q a} (mq : Poly u q) (ma : SmallPole Place.sizeR u a)
    (x : ∀ i, ((X i).X (q i)).High (a i))
    (y : ∀ i, ((Y i).X (q i)).High (a i))
    (z : ∀ i, ((Z i).X (q i)).High (a i)) :
    Splitting.Tame R.W.tameA u (fun i => (s i).split (x i) (y i) (z i))

namespace Test

variable {u : I → ℝ} {X Y Z : I → Calm R}

lemma ses {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    {s : ∀ i, Spar (f i) (g i)} (h : Test u s)
    {q} (mq : Poly u q) :
    ESES.Test R.W.tameA Place.sizeR u (fun i => (s i).ses (q i)) where
  ceil := (h.first.source.frame mq).obj.here.ceil.max
    ((h.second.source.frame mq).obj.here.ceil.max (h.second.target.frame mq).obj.here.ceil)
  split ma _ := h.split mq ma _ _ _

lemma reef {r : ∀ i, Reef (X i)} {t : ∀ i, Reef (Y i)} {v : ∀ i, Reef (Z i)}
    (hr : Reef.Tame u r) (ht : Reef.Tame u t) (hv : Reef.Tame u v)
    (l : ∀ i, Reef.Tether (r i) (t i)) (m : ∀ i, Reef.Tether (t i) (v i))
    (hl : Good u (fun i => (l i).f) 0) (hm : Good u (fun i => (m i).f) 0)
    {s : ∀ i, Spar (l i).g (m i).g} (h : Test u s) :
    Test u (fun i => (s i).reef (l i) (m i)) where
  first := hr.map ht hl (fun i => (l i).comm)
  second := ht.map hv hm (fun i => (m i).comm)
  split {q _} mq ma xr yt zv := by
    have x i := ((r i).ceil _).ge.trans (xr i)
    have y i := ((t i).ceil _).ge.trans (yt i)
    have z i := ((v i).ceil _).ge.trans (zv i)
    have p := ((hr.ship mq).aug ma x).split ((ht.ship mq).aug ma y) ((hv.ship mq).aug ma z)
      (h.split mq ma _ _ _) ((h.second.steady.app mq).here.onE ma ma _ _ _)
      (fun i => (m i).square_E (s i).second (y i) (z i))
      (fun i => ((l i).square_E (s i).first (x i) (y i)).d)
    exact ⟨p.r,p.s⟩

lemma fleet {J : I → Type} [∀ i, Finite (J i)]
    {X Y Z : ∀ i, J i → Calm R}
    {f : ∀ i j, X i j ⟶ Y i j} {g : ∀ i j, Y i j ⟶ Z i j}
    (hc : Moderate u fun i => Nat.card (J i)) {s : ∀ i j, Spar (f i j) (g i j)}
    (h : Test (fun p : Sigma J => u p.1) (fun p => s p.1 p.2)) :
    Test u (fun i => .fleet (s i)) where
  first := good_diag hc (.zero ..) h.first
  second := good_diag hc (.zero ..) h.second
  split mq ma x y z := by
    replace mq := mq.comp (fun p : Sigma J => p.1)
    replace ma := ma.comp (fun p : Sigma J => p.1)
    have xx (p : Sigma J) := fleet_high (x p.1) p.2
    have yy (p : Sigma J) := fleet_high (y p.1) p.2
    have zz (p : Sigma J) := fleet_high (z p.1) p.2
    have tx := (h.first.source.frame mq).obj.here.E ma xx
    have ty := (h.second.source.frame mq).obj.here.E ma yy
    have tz := (h.second.target.frame mq).obj.here.E ma zz
    have hr := h.split mq ma xx yy zz
    exact ⟨TameSys.Packs.diag hc ty tx hr.r, TameSys.Packs.diag hc tz ty hr.s⟩

end Test
end Spar
end Calm


open Category Preadditive Rope

variable {X Y Z : Primary} {I : Type} {u v : I → ℝ}

section

variable (C : Context) (f : X ⟶ Y) (g : Y ⟶ Z)

def Context.spar (h : Coeff.Designated f.hom g.hom) (a : C.Coast) :
    Calm.Spar (C.cCoeff f a) (C.cCoeff g a) where
  first := C.fits_cCoeff f a
  second := C.fits_cCoeff g a
  split {q} := Ribbon.primary_split (C.rock_valid a) h q

variable {C}

lemma Slice.Test.Control.spar (h : Coeff.Designated f.hom g.hom)
    (s : Sounder u v) {a : I → C.Coast} (ha : Slice.Test.Control u v a) :
    Calm.Spar.Test u (fun i => C.spar f g h (a i)) where
  first := ha.cCoeff s f
  second := ha.cCoeff s g
  split mq ma x y z := by
    obtain ⟨_,p,k,l,m,n⟩ := ((boost_poly u).and
      ((boost_lin u).and (s.slow.boost.and (mq.boost.and ma.boost)))).exists
    have e := (ha.rock_ctrl k.poly l).primary_split_tame h m n x y z
    exact ⟨e.r.mono p,e.s.mono p⟩

end

variable (B : Basin) (f : X ⟶ Y) (g : Y ⟶ Z)

namespace Basin

variable (h : Coeff.Designated f.hom g.hom) (D : Design)

abbrev woolCoeff (A : Petal) (x : A.Bud) : B.wool D X A x ⟶ B.wool D Y A x :=
  B.cCoeff f _

def luffCoeff (A : Petal) : B.luff D X A ⟶ B.luff D Y A :=
  Calm.diag (B.woolCoeff f D A)

@[reassoc]
lemma insert_wool {A} {x y : A.Bud} {i} (e : x.a.Add y.a i) :
    B.insertLeaf D X e ≫ B.woolCoeff f D A y =
      B.woolCoeff f D A x ≫ B.insertLeaf D Y e :=
  B.cArr_coeff f _ _

lemma wind_coeff (A) :
    B.wind D X A ≫ B.luffCoeff f D A =
      B.luffCoeff f D A ≫ B.wind D Y A := by
  simp [wind, gust, luffCoeff, comp_sum, sum_comp,
    Calm.ι_diag, Calm.diag_π_assoc, insert_wool_assoc]

@[instance_reducible] def tether {n} (i : Center n) :
    Calm.Reef.Tether (B.reef D X i) (B.reef D Y i) where
  f := B.spurCoeff D f 0 i
  fits := B.fits_cCoeff f _
  g := B.luffCoeff f D (.cell n i)
  square := ⟨Calm.ι_diag (B.woolCoeff f D (.cell n i)) (Petal.cell n i).crown,
    (Calm.diag_π (B.woolCoeff f D (.cell n i)) (Petal.cell n i).crown).symm,
    B.wind_coeff f D _⟩
  comm := B.reef_coeff D f i false

include h

def luffSpar (A) :
    Calm.Spar (B.luffCoeff f D A) (B.luffCoeff g D A) :=
  .fleet (f := B.woolCoeff f D A) (g := B.woolCoeff g D A)
    (fun _ => B.spar f g h _)

def quaySpar {n} (i : Center n) :
    Calm.Spar (B.quayCoeff D f i) (B.quayCoeff D g i) :=
  .reef (B.tether f D i) (B.tether g D i) (B.luffSpar f g h D _)

def hubSpar (n) :
    Calm.Spar (B.hubCoeff D f n) (B.hubCoeff D g n) :=
  .fleet (B.quaySpar f g h D)

end Basin

namespace LaneRig

variable (h : Coeff.Designated f.hom g.hom)
  {D : I → Design} {n : I → ℤ} (r : LaneRig u v D n)

include r

lemma luffSpar {A} (ha : Petal.Small u A) :
    Calm.Spar.Test u (fun i => B.luffSpar f g h (D i) (A i)) := by
  have t := r.comp (fun p : Σ i, (A i).Bud => p.1)
  apply Calm.Spar.Test.fleet (s := fun i (x : (A i).Bud) => B.spar f g h (B.dot (D i) x.a)) ha.card
  exact (t.dot B ((ha.reindex (fun p : Σ i, (A i).Bud => p.1)).bud fun p => p.2)).spar f g h t.toSounder

lemma quaySpar (x : ∀ i, Center (n i)) :
    Calm.Spar.Test u (fun i => B.quaySpar f g h (D i) (x i)) :=
  .reef (r.reef B X x) (r.reef B Y x) (r.reef B Z x)
    (fun i => B.tether f (D i) (x i)) (fun i => B.tether g (D i) (x i))
    (r.tier.spurCoeff B f x) (r.tier.spurCoeff B g x)
    (r.luffSpar B f g h (r.small x))

lemma hubSpar :
    Calm.Spar.Test u (fun i => B.hubSpar f g h (D i) (n i)) :=
  .fleet r.tier.card ((r.comp (fun p : Σ i, Center (n i) => p.1)).quaySpar B f g h (fun p => p.2))

omit h in
lemma enlarge {w} (p : Poly w u) : ∃ d, LaneRig w d D n := by
  obtain ⟨d,m,l,k⟩ := ((boost_poly w).and
    ((boost_lin w).and (r.slow.mono p).boost)).exists
  exact ⟨d, ⟨m,l.expLin⟩, r.design.mono k, r.lane.mono p⟩

end LaneRig

end BSD.P4

namespace BSD.P4
open Wide

open Category Limits Preadditive Rope Ribbon

variable {I : Type} {u v : I → ℝ}

namespace Context
variable {X Y Z : Primary}

variable (C : Context) (a : C.Coast)

/-- Arbitrary lattice matrix over this center. -/
def ink (X Y : Primary) (m : Matrix Y.obj.ι X.obj.ι ℤ) :
    (C.buoy X a).port.B ⟶ (C.buoy Y a).port.B :=
  (paint C ((C.rock a).betti X.obj) ((C.rock a).betti Y.obj) m).localMap (.infinite ())

variable (X Y Z)

lemma ink_add (m n) :
    C.ink a X Y (m+n) = C.ink a X Y m + C.ink a X Y n :=
  congrArg (Wide.Hom.localMap · (.infinite ())) <|
    (paints_betti (C.rock_valid a) _ _ m).paint_add (paints_betti (C.rock_valid a) _ _ n)

lemma ink_one :
    C.ink a X X 1 = 𝟙 _ := by
  rw [ink, paint_one (show ((C.rock a).betti X.obj).Valid C from (C.rock_valid a).tag _)]
  rfl

lemma ink_comp (m n) :
    C.ink a X Y m ≫ C.ink a Y Z n = C.ink a X Z (n*m) :=
  congrArg (Wide.Hom.localMap · (.infinite ())) <|
    (paints_betti (C.rock_valid a) _ _ m).comp (paints_betti (C.rock_valid a) _ _ n)

lemma ink_strict (m) : (C.ink a X Y m).Fits 1 :=
  (paints_betti (C.rock_valid a) _ _ m).fits _

abbrev blank (X : Primary) (a : C.Coast) := (C.rock a).betti X.obj

lemma link_blanks (b : C.Coast) (d : a ≤ b) (e : a.center = b.center) :
    Writes (res C (C.blank X a) (C.blank X b))
      (color (C.blank X a) (C.blank X b) (1 : Matrix X.obj.ι X.obj.ι ℤ)) := by
  have q := betti_link (C.rock_valid a) (C.rock_valid b) (C.rock_star d) (C.rock_base) X.obj
  have i : identity (C.blank X a) (C.blank X b) = (1 : Matrix X.obj.ι X.obj.ι ℤ) :=
    identity_self (C.blank X a)
  rw [color_eq_signal, ← i]
  · exact q.writes
  · exact e
  · exact .one _

lemma paint_comp {A B D : Ribbon} {f : A.wide C ⟶ B.wide C} {g : B.wide C ⟶ D.wide C}
    {x : A.Msg B} {y : B.Msg D} (h : Writes f (color A B x)) (k : Writes g (color B D y))
    (z : A.Msg D) (e : y * x = z) :
    f ≫ g = paint C A D z := by
  apply Writes.eq_paint
  rw [← e,color_mul A B D]
  exact h.comp k

lemma cArr_ink (b : C.Coast) (d : a ≤ b) (e : a.center = b.center) (m) :
    (C.cArr X d e).betti ≫ C.ink b X Y m =
      C.ink a X Y m ≫ (C.cArr Y d e).betti := by
  have p c := (paints_betti (C.rock_valid c) X.obj Y.obj m).writes
  rw [ink, ink, cArr, cArr, Valid.steer_betti, Valid.steer_betti,
    ← Wide.Hom.localMap_comp, ← Wide.Hom.localMap_comp]
  exact congrArg (Wide.Hom.localMap · (.infinite ()))
    ((C.paint_comp (C.link_blanks X a b d e) (p b) m (Matrix.mul_one m)).trans
      (C.paint_comp (p a) (C.link_blanks Y a b d e) m (Matrix.one_mul m)).symm)

variable {X Y}

lemma cCoeff_ink (f : X ⟶ Y) :
    (C.cCoeff f a).betti = C.ink a X Y f.hom.matrix := by
  refine ((C.rock_valid a).coeff_betti f).trans ?_
  rw [ink, paint_eq_arrow]
  · rfl
  · exact X.obj.kTrivial_template.isEquivariant Y.obj.kTrivial_template f.hom.isEquivariant.conj

end Context

lemma Slice.Test.Control.ink
    {C : Context} {a : I → C.Coast} (ha : Slice.Test.Control u v a)
    (s : Sounder u v) (X Y : Primary) (m) :
    Band.MapTame C.tame u (fun i => C.ink (a i) X Y m) := by
  obtain ⟨_,p,q,r⟩ := s.boost
  have ht : MapTame C.tame Place.sizeR u (fun i =>
      paint C ((C.rock (a i)).betti X.obj) ((C.rock (a i)).betti Y.obj) m) :=
    ((ha.rock_ctrl q r).unary_paint_tame
      (.kTrivial (A := .template X.obj) (B := .template Y.obj)
        X.obj.kTrivial_template Y.obj.kTrivial_template 0 0 m)).mono p
  exact ht.localMap (v := fun _ => .infinite ()) (.const ..)

variable (B : Basin)

namespace Basin

variable (D : Design) (n : ℤ)
variable (X Y : Primary)

def streak (i : Center n) (m : Matrix Y.obj.ι X.obj.ι ℤ) :
    (B.hub D X n).port.B ⟶ (B.hub D Y n).port.B :=
  (B.haul D X i true).betti ≫ B.ink (B.dot D (.cell n i)) X Y m ≫ (B.give D Y i).betti

def hue (m : Matrix Y.obj.ι X.obj.ι ℤ) :
    (B.hub D X n).port.B ⟶ (B.hub D Y n).port.B :=
  ∑ i, B.streak D n X Y i m

lemma hue_add (m m') : B.hue D n X Y (m+m') = B.hue D n X Y m + B.hue D n X Y m' := by
  simp [hue, streak, Context.ink_add, add_comp, comp_add, Finset.sum_add_distrib]

lemma hue_one : B.hue D n X X 1 = 𝟙 _ := by
  simp only [hue, streak, id_comp, Calm.id_betti, Context.ink_one, ← Calm.comp_betti, ← Calm.sum_betti, haul_total]

lemma betti_haul (i : Center n) : (B.haul D X i true).betti.Fits 1 := by
  simpa [Design.bill] using (B.fits_haul D X (i : Center n) true).betti

lemma betti_give (i : Center n) : (B.give D X i).betti.Fits 1 := by
  simpa using (B.fits_give D X i).betti

lemma streak_strict (i m) : (B.streak D n X Y i m).Fits 1 :=
  (B.betti_haul D n X i).comp ((B.ink_strict X Y (B.dot D (.cell n i)) m).comp (B.betti_give D n Y i))

lemma hue_strict (m) : (B.hue D n X Y m).Fits 1 :=
  Band.Hom.Fits.sum _ _ (fun i => B.streak_strict D n X Y i m)

@[reassoc]
lemma insert_ink {a b : Petal} {i} (e : a.Add b i) (m) :
    (B.insertLeaf D X e).betti ≫ B.ink (B.dot D b) X Y m =
      B.ink (B.dot D a) X Y m ≫ (B.insertLeaf D Y e).betti :=
  B.cArr_ink X Y _ _ _ _ _

lemma give_hue (i : Center n) (m) :
    (B.give D X i).betti ≫ B.hue D n X Y m =
      B.ink (B.dot D (.cell n i)) X Y m ≫ (B.give D Y i).betti := by
  rw [hue, comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [streak, ← assoc, ← Calm.comp_betti, give_haul]
    have e : (B.weight D X (Design.pay true) (.cell n i)).betti =
        ((B.wheel D X (Design.pay true)).map (Calm.betti B.R)).weight (.cell n i) :=
      (B.wheel D X (Design.pay true)).map_weight (Calm.betti B.R) _
    rw [e]
    apply Wheel.weight_post
    intro j hj
    change (B.insertLeaf D X (Petal.add hj)).betti ≫ _ = _
    rw [insert_ink_assoc, ← Calm.comp_betti, insert_give, Calm.zero_betti, comp_zero]
  · intro j _ ne
    rw [streak, ← assoc, ← Calm.comp_betti, give_haul_ne _ _ _ _ ne.symm, Calm.zero_betti, zero_comp]

lemma hue_comp (Z : Primary) (m p) :
    B.hue D n X Y m ≫ B.hue D n Y Z p =
      B.hue D n X Z (p*m) := by
  rw [hue, sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [streak, streak, assoc, assoc, give_hue, ← assoc (Context.ink ..), Context.ink_comp]

variable {X Y}

lemma spurCoeff_ink (f : X ⟶ Y) (i : Center n) :
    (B.spurCoeff D f 0 i).betti =
      B.ink (B.dot D (.cell n i)) X Y f.hom.matrix :=
  B.cCoeff_ink _ _
lemma hue_of_coeff (f : X ⟶ Y) :
    B.hue D n X Y f.hom.matrix = (B.hubCoeff D f n).betti := by
  rw [hue]
  calc
    _ = ∑ i : Center n,
        (B.haul D X i true).betti ≫ (B.give D X i).betti ≫ (B.hubCoeff D f n).betti :=
      Finset.sum_congr rfl fun i _ => by
        rw [streak, ← spurCoeff_ink, ← Calm.comp_betti (B.give ..), give_coeff, Calm.comp_betti]
    _ = _ := by
      simp only [← assoc, ← sum_comp, ← Calm.comp_betti (B.haul ..)]
      rw [← Calm.sum_betti, haul_total, Calm.id_betti, id_comp]

def brush {Z} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Coeff.Designated f.hom g.hom) :
    Splitting (B.hubCoeff D f n).betti (B.hubCoeff D g n).betti where
  r := B.hue D n Y X h.split.some.r
  s := B.hue D n Z Y h.split.some.s
  zero := by
    have e : f ≫ g = 0 := ObjectProperty.hom_ext _ h.zero
    rw [← Calm.comp_betti, ← hubCoeff_comp, e, show B.hubCoeff D (0 : X ⟶ Z) n = 0
      from (B.hubs D n).map_zero X Z, Calm.zero_betti]
  i_r := by rw [← hue_of_coeff, hue_comp, h.split.some.ri, hue_one]
  s_p := by rw [← hue_of_coeff, hue_comp, h.split.some.ps, hue_one]
  total := by
    rw [← hue_of_coeff, ← hue_of_coeff, hue_comp, hue_comp, ← hue_add, h.split.some.id, hue_one]

end Basin

namespace LaneRig
variable {D : I → Design} {n : I → ℤ}
  (r : LaneRig u v D n) (X Y : Primary) (m : Matrix Y.obj.ι X.obj.ι ℤ)
include r

lemma streak (x : ∀ i, Center (n i)) :
    Band.MapTame B.R.W.tameA u (fun i => B.streak (D i) (n i) X Y (x i) m) :=
  let t := r.haul B X x true
  let s := r.give B Y x
  have k := (r.tier.land B x).ink r.toSounder X Y m
  have a i := B.betti_haul (D i) (n i) X (x i)
  have b i := B.betti_give (D i) (n i) Y (x i)
  have c i := B.ink_strict X Y (B.dot (D i) (.cell _ (x i))) m
  t.betti.comp (k.comp s.betti t.target.basis s.target.basis (.one _) (.one _) c b)
    t.source.basis s.target.basis (.one _) (.one _) a (fun i => (c i).comp (b i))

lemma hue : Band.MapTame B.R.W.tameA u (fun i => B.hue (D i) (n i) X Y m) :=
  .sum (r.hub_tame B X).basis (r.hub_tame B Y).basis
    (by simpa [Nat.card_eq_fintype_card] using r.tier.card)
    ((r.comp (fun p : Σ i, Center (n i) => p.1)).streak B X Y m (fun p => p.2))
    (.one _) (fun i x => B.streak_strict (D i) (n i) X Y x m)

end LaneRig
end BSD.P4

public section
namespace BSD.P4
open Wide
variable {X Y Z : Primary} {I : Type} {u v : I → ℝ}
variable (B : Basin) (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Vertical coefficient SES on a lane, at any cutoff. -/
def Basin.hubSES (h : Coeff.Designated f.hom g.hom) (D : Design) (n : ℤ) (q : ℝ) :
    ESES ((B.hubCoeff D f n).app q) ((B.hubCoeff D g n).app q) :=
  (B.hubSpar f g h D n).ses q

theorem Basin.hubSES_ceil (h : Coeff.Designated f.hom g.hom) (D : Design) (n : ℤ) (q : ℝ) :
    (B.hubSES f g h D n q).ceil = max ((B.hub D X n).X q).ceil
      (max ((B.hub D Y n).X q).ceil ((B.hub D Z n).X q).ceil) := Eq.refl _

theorem LaneRig.hubSES (h : Coeff.Designated f.hom g.hom)
    {D : I → Design} {n : I → ℤ} (r : LaneRig u v D n) {q} (mq : Poly u q) :
    ESES.Tame B.R.W.tameA Place.sizeR u (fun i => B.hubSES f g h (D i) (n i) (q i)) := by
  intro _ _ e p
  obtain ⟨_,t⟩ := (r.comp e).enlarge p
  exact (t.hubSpar B f g h).ses ((mq.comp e).mono p)


/-- Coefficient splitting in the Betti bands. -/
def Basin.hubBetti (h : Coeff.Designated f.hom g.hom) (D : Design) (n : ℤ) :
    Splitting (B.hubCoeff D f n).betti (B.hubCoeff D g n).betti :=
  B.brush D n f g h

theorem Basin.hubBetti_strict (h : Coeff.Designated f.hom g.hom) (D : Design) (n : ℤ) :
    (B.hubBetti f g h D n).r.Fits 1 ∧ (B.hubBetti f g h D n).s.Fits 1 :=
  ⟨B.hue_strict D n Y X _,B.hue_strict D n Z Y _⟩

theorem LaneRig.hubBetti (h : Coeff.Designated f.hom g.hom)
    {D : I → Design} {n : I → ℤ} (r : LaneRig u v D n) :
    Band.MapTame B.R.W.tameA u (fun i => (B.hubBetti f g h (D i) (n i)).r) ∧
    Band.MapTame B.R.W.tameA u (fun i => (B.hubBetti f g h (D i) (n i)).s) :=
  ⟨r.hue B Y X _,r.hue B Z Y _⟩

end BSD.P4

end
end OAI.NumberTheory.BirchSwinnertonDyer
