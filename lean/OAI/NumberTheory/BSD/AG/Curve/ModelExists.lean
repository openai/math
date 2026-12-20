module
public import OAI.NumberTheory.BSD.AG.Curve.Model

/-!
# Construction of an internal model

First we build the space of weighted triples; then we show
for *any* such model satisfying the coordinate description,
the theta line exists. This discharges the ThetaAPI gap
(depending on CoordAPI).
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {E : Geo} {A : Type} [CommRing A] {R : LR}

namespace Raw

structure Triple (E : Geo) (R : LR) where
  z : R
  x : R
  y : R
  coord : IsCoord E z x y

theorem ext {p q : Triple E R} :
    p.z = q.z → p.x = q.x → p.y = q.y → p = q := by
  cases p; cases q
  rintro rfl rfl rfl
  rfl

theorem eq {p q : Triple E R}
    (h : Rescale p.z p.x p.y q.z q.x q.y) : p = q :=
  let ⟨hz,hx,hy⟩ := p.coord.eq q.coord h
  ext hz hx hy

def framed (p : Family (Triple E) A) : Prop :=
  Framed (fun R i => (p R i).z) (fun R i => (p R i).x) (fun R i => (p R i).y)

def plot (p : Family (Triple E) A) : Prop :=
  Around A (fun f => framed (p.res f))

theorem through (v : Triple E R) :
    ∃! p : Family (Triple E) R, plot p ∧ p R (.id _) = v := by
  have ex (S : LR) (f : R →+* S) :
      ∃ w : Triple E S, Rescale (f v.z) (f v.x) (f v.y) w.z w.x w.y := by
    obtain ⟨a,b,c,h,g⟩ := (v.coord.raw.map f).exists_coord
    exact ⟨⟨a,b,c,h⟩,g⟩
  choose p hp using ex
  refine ⟨p, ⟨Around.of_all ?_, eq (hp R (.id _)).symm⟩, ?_⟩
  · exact fun _ _ f => ⟨f v.z, f v.x, f v.y, fun S i => hp S (i.comp f)⟩
  · rintro q ⟨hq,rfl⟩
    have fr : framed q := Around.local_id hq
    funext S f
    exact eq ((Framed.rescale fr f).symm.trans (hp S f))

def space (E : Geo) : Space where
  pt := Triple E
  plot := plot
  plot_res h f := Around.res h f
  locality h := Around.join h
  through_point := through

theorem exists_space (E : Geo) :
    ∃ (S : Space) (z x y : Val S), CoordSpec E S z x y :=
  ⟨space E, .ofFun Triple.z, .ofFun Triple.x, .ofFun Triple.y,
    Triple.coord, fun h => ⟨⟨_,_,_,h⟩,rfl,rfl,rfl⟩, ext, fun _ => Iff.rfl⟩

end Raw

namespace Gauges

open Filter Topology

variable {S : Space} {z x y : Val S}

/-- A convenient test family: with a chosen framing. -/
structure Scaled (z x y : Val S)
    (p : Family S A) (u : Family (fun R => R) A) : Prop where
  unit : ∀ R i, IsUnit (u R i)
  rz : Rep (fun R i => u R i ^ 1 * z (p R i))
  rx : Rep (fun R i => u R i ^ 2 * x (p R i))
  ry : Rep (fun R i => u R i ^ 3 * y (p R i))

theorem scaled (H : CoordSpec E S z x y) {p : Family S A} (hp : S.plot p) :
    Around A (fun f => ∃ u, Scaled z x y (p.res f) u) :=
  ((H.plot p).mp hp).mono (by
    rintro B _ f ⟨a,b,c,h⟩
    choose u hu hz hx hy using h
    exact ⟨u, hu, ⟨a,fun R i => by dsimp only at hz ⊢; rw [pow_one, ← hz]⟩,
      ⟨b,fun R i => (hx R i).symm⟩, ⟨c,fun R i => (hy R i).symm⟩⟩)

/-- Regularity of given weight on U:
if coordinates are regular after rescaling on a test family
then this also is. -/
def Weight (z x y : Val S) (U : Open S) (n : ℕ) (s : Val S) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] {p : Family S A} {u},
    Scaled z x y p u → (∀ R i, (⟨R,p R i⟩ : Point S) ∈ U) →
    Rep (fun R i => u R i ^ n * s (p R i))

namespace Weight

variable {U V : Open S} {m n : ℕ} {s t g : Val S}

theorem wz : Weight z x y U 1 z := by
  intro A _ p u h _
  exact h.rz

theorem wx : Weight z x y U 2 x := by
  intro A _ p u h _
  exact h.rx

theorem wy : Weight z x y U 3 y := by
  intro A _ p u h _
  exact h.ry

theorem shrink (hs : Weight z x y U n s) (h : V ≤ U) : Weight z x y V n s := by
  intro A _ p u hp hV
  exact hs hp (fun R i => h (hV R i))

theorem congr (hs : Weight z x y U n s)
    (h : ∀ q : Point S, q ∈ U → s q.x = t q.x) : Weight z x y U n t := by
  intro A _ p u hp hU
  obtain ⟨a,ha⟩ := hs hp hU
  refine ⟨a,fun R i => ?_⟩
  dsimp only at ha ⊢
  rw [← ha, h ⟨R,p R i⟩ (hU R i)]

theorem neg (hs : Weight z x y U n s) : Weight z x y U n (-s) := by
  intro A _ p u hp hU
  obtain ⟨a,ha⟩ := hs hp hU
  exact ⟨-a,fun R i => by dsimp only at ha ⊢; rw [map_neg, Val.neg_apply, mul_neg, ha]⟩

theorem pow (hs : Weight z x y U 1 s) (n : ℕ) : Weight z x y U n (s^n) := by
  intro A _ p u hp hU
  obtain ⟨a,ha⟩ := hs hp hU
  exact ⟨a^n,fun R i => by dsimp only at ha ⊢; rw [map_pow, Val.pow_apply, ← mul_pow, ← ha, pow_one]⟩

theorem divide (hs : Weight z x y U m s) (ht : Weight z x y U (m+n) t)
    (hu : ∀ q : Point S, q ∈ U → IsUnit (s q.x))
    (h : ∀ q : Point S, q ∈ U → s q.x * g q.x = t q.x) : Weight z x y U n g := by
  intro A _ p u hp hU
  obtain ⟨a,ha⟩ := hs hp hU
  obtain ⟨b,hb⟩ := ht hp hU
  have hua : IsUnit a := isUnit_of_lr fun R i => by
    rw [← ha]
    exact ((hp.unit R i).pow m).mul (hu _ (hU R i))
  obtain ⟨c,hc⟩ := hua.dvd (a := b)
  refine ⟨c,fun R i => (hua.map i).mul_left_cancel ?_⟩
  dsimp only at ha hb ⊢
  rw [← map_mul, ← hc, ← ha, ← hb, mul_mul_mul_comm, ← pow_add]
  exact congrArg _ (h _ (hU R i))

theorem regAt (hs : Weight z x y U 0 s) (H : CoordSpec E S z x y)
    {q : Point S} (hq : q ∈ U) : RegAt q s := by
  refine ⟨U,hq,?_⟩
  intro A _ p hp
  refine Rep.locality ((scaled H (U.incl.plot hp)).mono ?_)
  rintro B _ f ⟨u,hu⟩
  have := hs hu (fun R i => (p.res f R i).property)
  simp only [pow_zero, one_mul] at this
  exact this

theorem transition {a : (Val S)ˣ}
    (ha : Weight z x y U n a.val) (ht : Weight z x y V n t)
    (H : CoordSpec E S z x y) {q : Point S} (hq : q ∈ U) (hq' : q ∈ V) :
    RegAt q ((a⁻¹).val * t) := by
  refine regAt (U := U ⊓ V) ?_ H ⟨hq,hq'⟩
  exact (ha.shrink inf_le_left).divide (ht.shrink inf_le_right)
    (fun p _ => a.isUnit.map (Val.eval p.x))
    (fun p _ => by rw [← Val.mul_apply, ← mul_assoc, Units.mul_inv, one_mul])

theorem isOpen (hs : Weight z x y ⊤ n s)
    (H : CoordSpec E S z x y) :
    IsOpen {q : Point S | IsUnit (s q.x)} := by
  rw [isOpen_point_iff]
  rintro A _ f ⟨R,i⟩ hi
  obtain ⟨d,hd,u,hu⟩ := (scaled H f.isPlot).exists_away R i
  obtain ⟨a,ha⟩ := hs hu (fun _ _ => trivial)
  obtain ⟨⟨b,c⟩,e⟩ := IsLocalization.surj (Submonoid.powers d) a
  change a * away d c = away d b at e
  have criterion (T : LR) (j : A →+* T) (hj : IsUnit (j d)) :
      IsUnit (j b) ↔ IsUnit (s (f (R := T) j)) := by
    obtain ⟨k,rfl⟩ := factor_away hj
    rw [RingHom.comp_apply, ← e, map_mul, ← ha]
    have hc : IsUnit (k (away d c)) := (IsLocalization.map_units _ c).map k
    rw [hc.mul_right_iff]
    exact ((hu.unit T k).pow n).mul_left_iff
  refine ⟨d*b, by rw [map_mul]; exact hd.mul ((criterion R i hd).mpr hi), ?_⟩
  intro q hq
  rw [map_mul, IsUnit.mul_iff] at hq
  exact (criterion q.R q.x hq.1).mp hq.2

end Weight

theorem gauge (H : CoordSpec E S z x y) (p : Point S) :
    ∃ (U : Open S) (a : (Val S)ˣ), p ∈ U ∧ Weight z x y U 1 a.val ∧
      ∀ q : Point S, (IsUnit (z q.x) ↔ IsUnit (z p.x)) → a.val q.x = 1 := by
  classical
  by_cases hp : IsUnit (z p.x)
  · exact ⟨⟨_,Weight.wz.isOpen H⟩, 1, hp,
      Weight.wz.congr (fun q hq => (H.coord q.x).unit hq), fun _ _ => rfl⟩
  let U : Open S := ⟨_, (Weight.wx.isOpen H).inter (Weight.wy.isOpen H)⟩
  have mem (q : Point S) (h : ¬IsUnit (z q.x)) : q ∈ U :=
    ⟨((H.coord q.x).nonunit h).1, (H.coord q.x).raw.isUnit_y h⟩
  have exists_ratio (R : LR) (q : S R) :
      ∃ a : Rˣ, (⟨R,q⟩ : Point S) ∈ U → x q * a.val = -y q := by
    by_cases h : (⟨R,q⟩ : Point S) ∈ U
    · have hx : IsUnit (x q) := h.1
      have hy : IsUnit (y q) := h.2
      obtain ⟨b,hb⟩ := hx.dvd (a := -y q)
      have hunit : IsUnit b := isUnit_of_mul_isUnit_right (hb ▸ hy.neg)
      exact ⟨hunit.unit, fun _ => hb.symm⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose a ha using exists_ratio
  let f : (Val S)ˣ :=
    ⟨.ofFun (fun q => (a _ q).val), .ofFun (fun q => ((a _ q)⁻¹).val),
     Val.ext _ _ (fun q => (a _ q).mul_inv), Val.ext _ _ (fun q => (a _ q).inv_mul)⟩
  refine ⟨U,f,mem p hp,?_,?_⟩
  · exact Weight.wx.divide Weight.wy.neg (fun _ h => h.1) (fun q h => ha _ q.x h)
  · intro q h
    have hq := mt h.mp hp
    obtain ⟨hx,hy⟩ := (H.coord q.x).nonunit hq
    refine hx.mul_left_cancel ((ha _ q.x (mem q hq)).trans ?_)
    rw [hy, neg_neg, mul_one]

theorem theta (H : CoordSpec E S z x y) : ∃ L : Line S, ThetaSpec L z x y := by
  choose U f hU hf hf' using gauge H
  let L : Line S :=
    ⟨f, fun p => mem_of_superset ((U p).2.mem_nhds (hU p)) (fun q hq =>
      ⟨(hf q).transition (hf p) H (hU q) hq, (hf p).transition (hf q) H hq (hU q)⟩)⟩
  have pull {T : Space} (g : Hom T S)
      (h : ∀ p q : Point T, IsUnit (z (g q.x)) ↔ IsUnit (z (g p.x))) :
      L.pull g = 0 :=
    Line.ext fun p => Units.ext (Val.ext _ _ (fun {R} t =>
      hf' (g.point p) (g.point ⟨R,t⟩) (h p ⟨R,t⟩)))
  have sect {n : ℕ} {s : Val S} (hs : Weight z x y ⊤ n s) : (n • L).Section s := by
    intro p
    rw [Line.RegAt, Line.nsmul_frame]
    exact Weight.transition ((hf p).pow n) hs H (hU p) trivial
  exact ⟨L, fun g h => pull g (fun _ _ => iff_of_true (h _) (h _)),
    fun g h => pull g (fun _ _ => iff_of_false (h _) (h _)),
    by simpa using sect Weight.wz, sect Weight.wx, sect Weight.wy⟩

end Gauges

public theorem thetaAPI [CoordAPI] : ThetaAPI :=
  thetaAPI_of_exists (fun E => Gauges.theta (CoordAPI.spec E))

public theorem nonempty_model (E : Geo) : Nonempty (Model E) := by
  obtain ⟨S,z,x,y,H⟩ := Raw.exists_space E
  obtain ⟨L,hL⟩ := Gauges.theta H
  choose o ho using fun R : LR => H.surj (IsCoord.zero E R)
  exact ⟨⟨S,z,x,y,H,o,fun R => (ho R).1,L,hL⟩⟩

end OAI.NumberTheory.BSD.AG.Curve
