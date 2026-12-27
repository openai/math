module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Develop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Plaque
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fixative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UVSwitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Verifying the axioms for the prescribed pigment

The square axiom follows from the paid square on any two layouts.
Starting at depth zero allows nominal gain. Given the second
band interval, let the first be long enough: this purchases
both the second endpoint payment and the restriction condition
required to fly. Then `Fax.Msg.glide_sq` handles the matrix computation;
over the rationals, cancel the common positive denominator.
-/

/-!
## Taking a photograph along a switch from depth zero

Switch at a place starting at zero (or, more generally, at low cap `a`).
Charge is paid by the second starting cap; assume second ends paid too,
and old root pin killed on the second marker. Then the band motion is
represented at the second marker by an ordinary sensor switch payload
(with no denominator — cf. [UVSwitch](UVSwitch.lean)).
Relax the Sat degree to the gain in actual twists, and
prepend restriction from the first
marker: that's our glide arrow.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory

attribute [local irreducible] Γ Γmap
attribute [local instance_reducible] QSlot Matrix.map Matrix.of Equiv.refl

variable {C : Context} {W : WX C} {p q : W.Pose}
    {X Y : W.α → Ribbon}
    (x : p.Lays X) (y : q.Lays Y)

/-- Slot on the Y-marker, X word. -/
abbrev amid (_x : p.Lays X) (y : q.Lays Y) (v : W.Plc) (t) :=
  W.limb (p.word X) (y.frost v t)

include x in
lemma amid_slot (v t) :
    W.station.Slot (y.frost v t) (p.word X) :=
  y.spokes_mark x.valid_word ..

abbrev descendMid {v t u}
    (r : W.station.Restr (x.frost v t) (y.frost v u)) :
    x.sysR v t ⟶ x.amid y v u :=
  QSlot.res _ _ _ ((x.amid_slot y ..).restr r)

variable (v : W.Plc) (a b : W.Cap) (k l k' l' : W.Depth)

/-- Easy range for a switch formula (low cap paid; no pin backlog). -/
structure Flight : Prop where
  sw (i) : (X i).Switch (Y i)
  left : v.get a = -k
  right : v.get b = -k'
  low : a ≤ 0
  high (i) : (X i).charge (Y i) ≤ b i
  stop : W.DepthPay (fun i => Ration.switch (X i) (Y i)) v l l'
  restr : W.station.Restr (x.frost v (l-k)) (y.frost v (l'-k'))

namespace Flight

variable {x y v a b k l k' l'}
variable (h : x.Flight y v a b k l k' l')
include h

lemma pay : W.Pays (fun i => Ration.switch (X i) (Y i)) a b :=
  fun i w => (P3.Stars.Aster.buys_zero _ _ w).mono (h.low i w)
    (sub_nonneg.mpr (h.high i w))

lemma pays : x.charge y ≤ x.gain y a b := by
  have ha : x.top a ≤ y.twist :=
    (x.top_mono h.low).trans ((x.top_zero).le.trans
      ((x.twist_le_iff y.toSample).mpr (fun i => (h.sw i).base)))
  have hb : x.ticket y ≤ b := fun i =>
    (x.ticket_eq_charge i y (h.sw i).star).le.trans (h.high i)
  exact le_sub_iff_add_le'.mpr (add_le_add ha ((W.pole_le ..).mpr hb))

/-- Payload fully at second marker. -/
def cruise :
    Sat (x.amid y v (l'-k')) (y.sysR v (l'-k')) (x.gain y a b) :=
  (W.realize (y.frost v (l'-k')) (x.charge y) (p.go q X Y)).relax h.pays

/-- Marked formula. -/
abbrev glide : Sat (x.sysR v (l-k)) (y.sysR v (l'-k')) (x.gain y a b) :=
  h.cruise.prepend (x.descendMid y h.restr)

abbrev cabin : x.cabinR v a (l-k) ⟶ y.cabinR v b (l'-k') :=
  h.glide.Γ.app _ _ (x.gain_exact y ..)

variable [Nonempty W.α]

lemma shows (s : W.Probe) :
    W.station.Shows (x := p.word X) (y := q.word Y) (ps := y.frost v (l'-k'))
      s (y.press v (l'-k') s).Fits h.cruise ((p.go q X Y s.i).testMat s.p s.n) :=
  ((x.go_has_mark y v h.sw _).shows s
    (x.go_prints y v _ s (h.sw s.i).star)).relax h.pays

lemma onR :
    x.OnR y v l l' h.left h.right
      (fun i => (Ribbon.res C (X i) (Y i)).localMap (v i)) h.cabin := by
  obtain ⟨hs, e⟩ := x.goSat_mark y v h.sw h.restr
  have r := (x.sail_go y h.sw).onR_of_le h.pay h.left h.right h.stop
    (le_sub_iff_add_le'.mp h.pays) hs
  refine r.congr (fun _ => rfl) ?_
  have e' : h.glide = ((x.goSat y (fun i => (h.sw i).star)).snip
      (W.pin p.root v (l-k)) (W.pin q.root v (l'-k'))).relax h.pays := by
    refine Eq.trans ?_ (congrArg (fun f => f.relax h.pays) e.symm)
    rfl
  unfold cabin
  rw [e',Sat.Γ_relax,Sat.relax_app]

lemma photo (i : W.α) :
    let n := (Ribbon.res C (X i) (Y i)).toQ.localMap (v i)
    ∃ (s : n.Allows (k i) (k' i)) (t : n.Allows (l i) (l' i)),
      x.photo y v l l' h.left h.right i h.cabin = n.app s t :=
  x.photo_motion y v l l' h.left h.right i _
    (fun i => Ribbon.res C (X i) (Y i)) h.onR

end Flight
end BSD.P4.WX.Pose.Lays

end

/-!
## Travelling with a finite column

In two layouts, each carrying a packet of horizontal pigment at
a common denominator, we travel via a paid switch in the flight range.
The square of glide arrows with the two daub descents is commutative.
Reduced by marker restriction to a square on the second marker,
this is checked at powers of one away prime. There, all four operations
are readable together on that marker by the press accuracy rule:
keyed at the old pin, new pin, and switch gate. Thus the comparison is
the matrix identity saying that the second column is the first column
left-multiplied by change of color.
-/

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory
namespace BSD.SharedCat.Sat.Sq
open QSlot Limits

open P2 in
lemma sectionSq
    {I T C : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] {F G F' G' : Sh I T C} {d e : T}
    {f : Sat F G d} {g : Sat F' G' d} {u : Sat F F' e} {v : Sat G G' e}
    (h : Sq f g u v) : Sq f.Γ g.Γ u.Γ v.Γ :=
  h.map (sections ..)

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
    [Preadditive C] [HasCokernels C]
variable {F G F' G' : T ⥤ C} {ps qs : List (Cut T)} {d e : T}

/-- To compare across a restriction, work on the second slot. -/
lemma of_descend {f : Sat (QSlot F ps) (QSlot G ps) d} {g : Sat F' G' d}
    {u : Sat (QSlot F qs) F' e} {v : Sat (QSlot G qs) G' e}
    (r : Restr F ps qs) (s : Restr G ps qs) (h : Sq (f.descend r s) g u v) :
    Sq f g (u.prepend (res _ _ _ r)) (v.prepend (res _ _ _ s)) := by
  apply of_app
  intro x
  rw [prepend_app, ← res_descend_assoc f r s, h.app, prepend_app, Category.assoc]

end BSD.SharedCat.Sat.Sq

namespace BSD.P4.Fax.Msg

open P2 SharedCat WX

attribute [local irreducible] Γ Γmap
attribute [local instance_reducible] QSlot Matrix.map Matrix.of Equiv.refl

variable (m : Msg) {C : Context} {W : WX C} (r s : W.Pose)
    (X Y : Ribbon) (c c' : ℝ)

private abbrev fieldS (X : Ribbon) {α : Type} (_ : α) := X.tag 1
private abbrev fieldP (m : Msg) (X : Ribbon) (c : ℝ) {α : Type} (_ : α) := X.prim m.A c

variable (t : W.Probe) (g : W.I → GQ)

private lemma phase_s :
    (r.go s (fieldS X) (fieldS Y) t.i).mat t.p g = 1 := by
  rw [Pose.go, Spoke.mat_go]
  change Matrix.castInt _ (Ribbon.align .one .one) * 1 = _
  rw [Ribbon.align_self,Matrix.castInt_one,Matrix.one_mul]

private lemma phase_p :
    (r.go s (m.fieldP X c) (m.fieldP Y c') t.i).mat t.p g =
      m.A.obj.act t.p (g s.root / g r.root) := by
  rw [Pose.go, Spoke.mat_go]
  change Matrix.castInt _ (Ribbon.align m.A.obj.ι m.A.obj.ι) * _ = _
  rw [Ribbon.align_self,Matrix.castInt_one,Matrix.one_mul]
  rfl

private lemma phase (σ σ' : Cut ℝ) (d : ℕ) :
    (r.go s (m.fieldP X c) (m.fieldP Y c') t.i).testMat t.p t.n g *
        m.lattice W r.root σ c d t g =
      m.lattice W s.root σ' c' d t g *
        (r.go s (fieldS X) (fieldS Y) t.i).testMat t.p t.n g := by
  let ρ := PadicInt.toZModPow (p := t.p) t.n
  change ((r.go s (m.fieldP X c) (m.fieldP Y c') t.i).mat t.p g).map ρ *
        (m.column t.p d (g r.root)).map ρ =
      (m.column t.p d (g s.root)).map ρ *
        ((r.go s (fieldS X) (fieldS Y) t.i).mat t.p g).map ρ
  rw [phase_p, phase_s, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.mul_one, column_trans]

variable {r s X Y c c' m}
    {x : r.Lays (fun _ => X.tag 1)}
    {x' : r.Lays (fun _ => X.prim m.A c)}
    {y : s.Lays (fun _ => Y.tag 1)}
    {y' : s.Lays (fun _ => Y.prim m.A c')}
    {a b : W.Cap} {k l k' l' : ℝ}
    (u : x.Flight y (W.snow m.p) a b (W.layer k) (W.layer l) (W.layer k') (W.layer l'))
    (v : x'.Flight y' (W.snow m.p) a b (W.layer k) (W.layer l) (W.layer k') (W.layer l'))
    [Subsingleton W.α] [Nonempty W.α] {d : ℕ}
    (D : m.Drop W r.root k l c d)
    (D' : m.Drop W s.root k' l' c' d)

private abbrev below :
    Sat (x.amid y (W.snow m.p) (W.layer l'-W.layer k'))
      (x'.amid y' (W.snow m.p) (W.layer l'-W.layer k')) 0 :=
  let f : m.Flake W r.root c (m.ps k l x) := D.slot x x'
  f.descend ((x.amid_slot y ..).restr u.restr)
    ((x'.amid_slot y' ..).restr v.restr)

private lemma cruise_sq : Sat.Sq (below u v D) (D'.slot y y') u.cruise v.cruise := by
  let μ := W.layer l'-W.layer k'
  let w := W.snow m.p
  have e₁ := (D.plaque x x').descend (x.amid_slot y w μ) (x'.amid_slot y' w μ) u.restr
  have e₂ := D'.plaque y y'
  apply Station.ext_shows_hits e₁.src e₂.tgt (m.hits W)
  intro t et
  have h : w t.i ≠ .finite (ratPlace t.p) := by simpa [w,WX.snow] using et.symm
  let z := y.press w μ t
  have h₁ := e₁.shows t et z.Fits (x.pin_prints y w μ t (u.sw t.i).star _)
  have h₂ := e₂.shows t et z.Fits (y.pin_prints y w μ t le_rfl _)
  have a₁ := h₁.comp (v.shows t)
  have a₂ := (u.shows t).comp h₂
  exact a₁.compared (a₂.relax (add_comm ..).le) (y.press_accurate w μ t h)
    fun g _ => phase m r s X Y c c' t g _ _ _

/-- Paid square on markers, at Sat level. -/
lemma glide_sq :
    Sat.Sq (D.slot x x') (D'.slot y y') u.glide v.glide := by
  let f : m.Flake W r.root c (m.ps k l x) := D.slot x x'
  have e := Sat.Sq.of_descend
    ((x.amid_slot y ..).restr u.restr)
    ((x'.amid_slot y' ..).restr v.restr)
    (f := f) (u := u.cruise) (v := v.cruise) (cruise_sq u v D D')
  exact e

lemma cabin_sq :
    D.onSlot x x' a ≫ v.cabin = u.cabin ≫ D'.onSlot y y' b := by
  exact (glide_sq u v D D').sectionSq.app
    (x := x.top a) (a := x'.top a) (b := y.top b) (y := y'.top b)
    (x.same_top x' a) (x'.gain_exact y' a b)
    (x.gain_exact y a b) (y.same_top y' b)

include u v in
lemma dab_sq (i : W.α) :
    let n := Ribbon.goFlake C m.p (X.tag 1) (Y.tag 1)
    let p := Ribbon.goFlake C m.p (X.prim m.A c) (Y.prim m.A c')
    ∃ (a : n.Allows k k') (b : p.Allows k k')
      (e : n.Allows l l') (f : p.Allows l l'),
      D.dab x x' i ≫ p.app b f = n.app a e ≫ D'.dab y y' i := by
  obtain ⟨s,t,hu⟩ := u.photo i
  obtain ⟨s',t',hv⟩ := v.photo i
  refine ⟨s,s',t,t',?_⟩
  have e := congrArg
    (x.photo y' (W.snow m.p) (W.layer l) (W.layer l') u.left u.right i)
    (cabin_sq u v D D')
  rw [Pose.Lays.photo_comp _ x' _ _ _ _ _ _ u.left,
      Pose.Lays.photo_comp _ y _ _ _ _ _ _ u.right,
      D.photo, D'.photo, hu, hv] at e
  exact e

end BSD.P4.Fax.Msg

end

/-! ## Completing the construction -/

noncomputable section

namespace BSD.P4

open Filter _root_.CategoryTheory CategoryTheory WX Ribbon

variable {C : Context} {W : WX C} {r s : W.Pose} {X Y : Ribbon}

private lemma pays (r : Ration) (v) (l) :
    ∀ᶠ k in atTop, r.depth v k l := by
  obtain ⟨a,h⟩ := (r.fee v).low (-l)
  exact (eventually_ge_atTop (-a)).mono fun _ h' =>
    r.mono (r.spec _ _) (neg_le.mp h') h


private lemma flies [Nonempty W.α] (x : r.Lays (fun _ => X)) (y : s.Lays (fun _ => Y))
    (w : X.Switch Y) (p : Nat.Primes) {b : W.Cap} {k : ℝ}
    (hb : (W.snow p).get b = -(W.layer k))
    (hi : ∀ i, X.charge Y ≤ b i) (l : ℝ) :
    ∀ᶠ t in atTop, x.Flight y (W.snow p) 0 b (W.layer 0) (W.layer t) (W.layer k) (W.layer l) := by
  filter_upwards [pays (.switch X Y) (.finite p) l,
    pays (.switch (X.tag 1) (Y.tag 1)) (.finite p) (l-k)] with t h h'
  refine ⟨fun _ => w, ?_, hb, le_rfl, hi, fun _ => h, x.slate_restr y _ (fun _ => w.star) ?_⟩
  · change 0 = -(0 : W.Depth)
    rw [neg_zero]
  intro i
  change X.star.Buys Y.star (.finite p) (-(t - 0)) (-(l-k))
  change X.star.Buys Y.star (.finite p) (-t) (-(l-k) - 0) at h'
  simpa using h'

private lemma altitude (x : r.Lays (fun _ => X)) (y : s.Lays (fun _ => Y))
    (w : X.Switch Y) (p : Nat.Primes) {k : ℝ} (h : X.charge Y (.finite p) ≤ -k) :
    ∃ b, (W.snow p).get b = -(W.layer k) ∧ (∀ i, X.charge Y ≤ b i) ∧ 0 ≤ b := by
  let v := W.snow p
  let a := x.ticket y
  have hg : v.get a ≤ -(W.layer k) := fun i =>
    (congrArg (fun t => t (.finite p)) (x.ticket_eq_charge i y w.star)).le.trans h
  have he : a ≤ v.set a (-(W.layer k)) :=
    (v.set_get a).ge.trans (v.set_mono le_rfl hg)
  exact ⟨_,v.get_set ..,fun i => (x.ticket_eq_charge i y w.star).ge.trans (he i),
    (x.ticket_nonneg y).trans he⟩

private lemma cancelDab
    {A : Type*} [Category* A] [Preadditive A] [Linear ℚ A] {X Y X' Y' : A}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {u : X ⟶ X'} {v : Y ⟶ Y'} {d : ℕ} (hd : 0 < d)
    (h : (d • f) ≫ v = u ≫ (d • g)) :
    f ≫ v = u ≫ g := by
  rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact smul_right_injective _ (by positivity : (d : ℚ) ≠ 0) h

namespace Fax.Msg

variable (m : Msg) {c c' k : ℝ}
    (w : (X.prim m.A c).Switch (Y.prim m.A c'))
    (hk : (X.prim m.A c).charge (Y.prim m.A c') (.finite m.p) ≤ -k)

include w hk

private lemma hue_square_layout [Nonempty W.α] [Subsingleton W.α]
    (x : r.Lays (fun _ => X)) (y : s.Lays (fun _ => Y)) :
    Wide.Band.Bleach.Square (m.hue C X c) (m.hue C Y c')
      (goFlake C m.p _ _) (goFlake C m.p _ _) k := by
  intro l
  have x' : r.Lays (fun _ => X.prim m.A c) := x.prim W.b.light_finite _ (.const ..)
  have y' : s.Lays (fun _ => Y.prim m.A c') := y.prim W.b.light_finite _ (.const ..)
  obtain ⟨b,hb,hi,e⟩ := altitude x' y' w m.p hk
  filter_upwards [flies x' y' w m.p hb hi l,
    flies x.scalar y.scalar (.scalar w.star w.base) m.p hb e l] with t v u
  obtain ⟨d,hd,⟨D⟩,⟨D'⟩⟩ :=
    clears_pos ((m.drops W r.root 0 t c).and (m.drops W s.root k l c'))
  let i : W.α := Classical.ofNonempty
  obtain ⟨a,b,e,f,g⟩ := dab_sq u v D D' i
  rw [m.hue_spec C X c _ _ x.scalar x' D i,
      m.hue_spec C Y c' _ _ y.scalar y' D' i] at g
  exact ⟨a,b,e,f,cancelDab hd g⟩

private lemma hue_square (hx : X.Valid C) (hy : Y.Valid C) :
    Wide.Band.Bleach.Square (m.hue C X c) (m.hue C Y c')
      (goFlake C m.p _ _) (goFlake C m.p _ _) k := by
  obtain ⟨V,i,t⟩ := (hx.block.union hy.block).exists_cover
  have : Nonempty V.α := ⟨i⟩
  have := t.one
  obtain ⟨_,x⟩ := (t.mono Set.subset_union_left).lays hx
  obtain ⟨_,y⟩ := (t.mono Set.subset_union_right).lays hy
  exact m.hue_square_layout w hk x y

end Fax.Msg
namespace Marking

public theorem bright_pigment {Y} (B : Marking Y) (C : Context) (p : Nat.Primes) :
    Bright (B.pigment C p) where
  over := B.pigment_over p
  projects := B.pigment_projects p
  square hx hy _ _ s d w _ hk :=
    (B.msg p).hue_square (.primary s d w _) hk hx hy

end Marking
end BSD.P4

end
end OAI.NumberTheory.BirchSwinnertonDyer
