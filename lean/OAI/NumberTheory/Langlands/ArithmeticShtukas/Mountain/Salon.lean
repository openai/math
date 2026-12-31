module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.DG.Pre

/-!
# Carousel panels

Abstract the meter swings as a collection of kites (incl. satellite choices).
Their lines may use independently chosen rods. Taking a vertex on a line
realizes any desired static X choice up to exact coupon isomorphism;
thus line crossings already give the static S part of gift motion,
even for scans where one factors through bulk.

A `Crane` to an expanded workspace records at a station that the T
choices agree after expansion, and lift to the larger workspace in the
square sense. Thus one can afford to transfer across steps with only one
explicit matched T-choice per appointment, and even that square only
after expansion. Likewise across samples one can rely on an exact retake
square for just one choice, by inserting an identity step beforehand.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Cache _root_.CategoryTheory DG

section

/-- Moving the evaluated vertex along an isomorphism. -/
lemma vertex_change {C D : DGCat.{0}} {x y : C.Obj} (i : x ≅ y) :
    Nonempty ((vert D (K := C.bar) x).enh ≅ (vert D (K := C.bar) y).enh) := by
  let v : Enh C ((C ⇉ D) ⇉ D) := (swapDiag ..).obj (Strict.id (C ⇉ D)).enh
  have f (x : C.Obj) : v.ob x = (vert D (K := C.bar) x).enh := by
    rw [← vert_obj]
    unfold v
    rw [← Strict.comp_obj, vert_swap, ← Strict.enh_comp, ← Strict.comp_enh,
        Strict.comp_id]
  rw [← f, ← f]
  exact ⟨v.h.mapIso i⟩

variable {M α β : Type} {U : Test α} {V : Test β} {X Y : DGCat.{0}}

/-- Coupons along S are isomorphic on equal-label, equal-rank tickets. -/
lemma SAt_iso (k : Rack M X Y U V) (h : U.Ranked) {a b : U.Packet}
    (l : U.label a = U.label b) (r : U.rank a = U.rank b) :
    Nonempty (k.SAt a ≅ k.SAt b) :=
  (vertex_change (h.iso l r).some).map k.S.postChange

variable {X' Y' J J' : DGCat.{0}}

abbrev cut (a : Nick M X Y) (j : Y ⟶ J) : Nick M X J :=
  a.post j.rep

lemma square_cut
    {a : Nick M X Y} {a' : Nick M X' Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (s : a.Square a' f g)
    (j : Y ⟶ J) (j' : Y' ⟶ J') {k : J ⟶ J'}
    (e : j ≫ k = g ≫ j') :
    (cut a j).Square (cut a' j') f k := by
  refine ⟨(a.postComp _ _).symm ≪≫ ?_⟩
  rw [e]
  exact a.postComp _ _ ≪≫ Nick.postIso s.some _ ≪≫ (eqToIso (a'.pre_post ..)).symm

lemma square_iso {a b : Nick M X Y} {a' b' : Nick M X' Y'} (h : Nonempty (b ≅ a))
    (h' : Nonempty (b' ≅ a'))
    {f : X ⟶ X'} {g : Y ⟶ Y'} (s : a.Square a' f g) :
    b.Square b' f g :=
  ⟨Nick.postIso h.some _ ≪≫ s.some ≪≫ Nick.preIso h'.some.symm _⟩

lemma cut_vertex (k : Rack M X Y U V) {K : Shape} (p : Diag K U.T)
    (j : K.Obj) (x : U.Packet) (e : U.gen.obj x ≅ p.ob j) :
    Nonempty (k.SAt x ≅ cut (k.SOn p) (vert Y j).arr) := by
  have a : (vert Y j).comp (p.pre Y) = vert Y (K := U.T.bar) (p.ob j) :=
    p.barMap.vert_pull Y j
  have c : k.S.post ((vert Y j).comp (p.pre Y)).enh =
      (k.SOn p).post (vert Y j).enh := by
    rw [Strict.comp_enh, Nick.post_comp]
    rfl
  rw [a] at c
  exact ⟨k.S.postChange (vertex_change e).some ≪≫ eqToIso c ≪≫
    (k.SOn p).postChange (DMap.mkRepIso _).symm⟩

open Sweep Probe ArithmeticGeometry.Langlands.Slot

variable {C : DGCat.{0}} {D : Dial}

/-- Every static X choice at an axis tick is recovered from
the chosen family response there. -/
lemma axis_cut [RoofLaw] (k : Rack M X Y U V) (h : U.Ranked)
    (t : Tuner D U C) {d} (p : t.Rod d) {x} {a}
    (r : t.Tuned a x) :
    Nonempty (k.SAt a ≅ cut (k.SOn p.arm) (vert Y (Probe.corner (one d) (pt x))).arr) :=
  cut_vertex k _ _ _ (by
    rw [p.arm_ob]
    exact (h.iso (r.2.trans (t.tuned p x).2.symm) (r.1.trans (t.tuned p x).1.symm)).some)

end

namespace Gift

open Filter

variable {I M : Type} {U : UFrame I} {P : Shape}
variable {C D : DGCat.{0}} {c d : I → DGCat.{0}} [∀ i, Stable (c i)] [∀ i, Stable (d i)]

/-- Sample crossing payload with diagrammatic target. -/
def Panel (K : BUP U c) (L : BUP U d) (f : C ⟶ K.cat) (g : D ⟶ L.cat)
    (r : Nick M C (P ⤇ D)) (s : ∀ i, Set (Nick M (c i) (P ⤇ d i))) : Prop :=
  ∃ a, ∃ p : Nick M K.pre (P ⤇ L.pre), r.Square a f (g.diag P) ∧
    p.Square a (.mk K.q) ((DMap.mk L.q).diag P) ∧
    ∀ᶠ i in U.f, ∃ b ∈ s i, p.Square b (K.eval i).arr ((L.eval i).arr.diag P)

variable {K : BUP U c} {L : BUP U d} {f : C ⟶ K.cat} {g : D ⟶ L.cat}
variable {r : Nick M C D} {s : ∀ i, Set (Nick M (c i) (d i))}
variable {r' : Nick M C (P ⤇ D)} {s' : ∀ i, Set (Nick M (c i) (P ⤇ d i))}

lemma Sample.mono (h : Sample K L f g r s)
    {t : ∀ i, Set (Nick M (c i) (d i))} (m : ∀ᶠ i in U.f, s i ⊆ t i) :
    Sample K L f g r t := by
  obtain ⟨a, p, l, b, w⟩ := h
  exact ⟨a, p, l, b, (w.and m).mono fun _ ⟨⟨_, h, g⟩, e⟩ => ⟨_, e h, g⟩⟩

lemma Panel.mono (h : Panel K L f g r' s')
    {t : ∀ i, Set (Nick M (c i) (P ⤇ d i))} (m : ∀ᶠ i in U.f, s' i ⊆ t i) :
    Panel K L f g r' t := by
  obtain ⟨a, p, l, b, w⟩ := h
  exact ⟨a, p, l, b, (w.and m).mono fun _ ⟨⟨_, h, g⟩, e⟩ => ⟨_, e h, g⟩⟩

lemma Panel.sample (h : Panel K L f g r' s')
    (j : P.Obj) (v : Nonempty (r ≅ cut r' (vert D j).arr))
    (u : ∀ᶠ i in U.f, ∀ x ∈ s' i, ∃ y ∈ s i, Nonempty (y ≅ cut x (vert (d i) j).arr)) :
    Sample K L f g r s := by
  obtain ⟨a, p, l, b, w⟩ := h
  refine ⟨cut a (vert _ j).arr, cut p (vert _ j).arr,
    square_iso v ⟨Iso.refl _⟩ (square_cut l _ _ (DMap.diag_vert ..).symm),
    square_cut b _ _ (DMap.diag_vert ..).symm,
    (w.and u).mono ?_⟩
  rintro i ⟨⟨x, h, g⟩, e⟩
  obtain ⟨y, m, o⟩ := e x h
  exact ⟨y, m, square_iso ⟨Iso.refl _⟩ o (square_cut g _ _ (DMap.diag_vert ..).symm)⟩

end Gift

open Sweep Probe Filter Topology

/-- A bank of swings (indexed for different satellite choices). -/
structure Carousel (M : Type) (X Y : Dial) where
  rate : ℝ
  ι : Type
  Valid : ι → Prop
  High : ℚ → Prop
  kite : ι → Kite M X Y

namespace Carousel

variable {M : Type} {X Y X' Y' : Dial} (a : Carousel M X Y)

structure Ready (d : ℕ) : Prop where
  pos : 0 < a.rate
  kite {l} : a.Valid l → (a.kite l).Ready d

def gift : Gift M X Y where
  rate := a.rate
  T y := {c | a.High y ∧ ∃ l, a.Valid l ∧
    ∃ q, (a.kite l).y.Tuned q y ∧ c = (a.kite l).rack.T q}
  S x := {c | ∃ l, a.Valid l ∧
    ∃ q, (a.kite l).x.Tuned q x ∧ c = (a.kite l).rack.SAt q}

variable [RoofLaw]

def Flies [PricingAPI] (d : ℕ) (τ : Task M) (m : Meter) : Prop :=
  ∀ ⦃l⦄, a.Valid l → (a.kite l).Flies d m τ.label τ.a a.rate

def lines (d : ℕ) : Set (Nick M X.C (axle d Y.C)) :=
  {c | ∃ l, a.Valid l ∧ ∃ p, c = (a.kite l).line p}

/-- Coherence between satellites via some matched dynamic lines. -/
def Plain (d : ℕ) : Prop :=
  ∀ ⦃l l'⦄, a.Valid l → a.Valid l' →
    ∃ (p : (a.kite l).x.Rod d) (p' : (a.kite l').x.Rod d),
      Nonempty ((a.kite l).line p ≅ (a.kite l').line p')

variable {Z Z' : DGCat.{0}}

/-- A rail links *some* dynamic line and, at each appointment, *some*
static T-ticket (the latter after dilation). Going from low crossings to
matching all old gifts, the crane construction can thus be separately verified
at each end. Rails are open to reversal where the arrows are isos. -/
structure Rail (b : Carousel M X' Y') (d : ℕ)
    (e : X.C ⟶ Z) (e' : X'.C ⟶ Z')
    (fx : X.C ⟶ X'.C) (fy : Y.C ⟶ Y'.C) (fz : Z ⟶ Z') : Prop where
  high : a.High = b.High
  S : ∃ c ∈ a.lines d, ∃ c' ∈ b.lines d,
    c.Square c' fx (pipe d fy)
  T {z} : a.High z → ∃ c ∈ a.gift.T z, ∃ c' ∈ b.gift.T z,
    (cut c e).Square (cut c' e') fx fz

variable {I : Type} {U : UFrame I} {x y : I → Dial}

/-- Match dynamic lines and static T-moves across samples. -/
structure Panels (b : ∀ i, Carousel M (x i) (y i)) (d : ℕ)
    (K : BUP U (fun i => (x i).C)) (L : BUP U (fun i => (y i).C))
    (fx : X.C ⟶ K.cat) (fy : Y.C ⟶ L.cat) : Prop where
  S : ∃ c ∈ a.lines d, Gift.Panel K L fx fy c (fun i => (b i).lines d)
  T {z} : a.High z → ∃ c ∈ a.gift.T z, Gift.Sample K K fx fx c (fun i => (b i).gift.T z)

variable {a} {d : ℕ}

open ArithmeticGeometry.Langlands.Slot
abbrev vertex (d : ℕ) (x : ℚ) : (axleK d).Obj := Probe.corner (one d) (pt x)

lemma Ready.static {l : a.ι} (r : a.Ready d) (v : a.Valid l)
    {q z} (t : (a.kite l).x.Tuned q z) (p : (a.kite l).x.Rod d) :
    Nonempty ((a.kite l).rack.SAt q ≅ cut ((a.kite l).line p)
      (vert Y.C (vertex d z)).arr) :=
  let ⟨_, e⟩ := (r.kite v).x.rich
  axis_cut _ e.toRanked _ p t

lemma Ready.choice (r : a.Ready d) (z : ℚ) :
    ∀ c ∈ a.lines d, ∃ s ∈ a.gift.S z,
      Nonempty (s ≅ cut c (vert Y.C (vertex d z)).arr) := by
  rintro _ ⟨l, v, p, rfl⟩
  have t := (a.kite l).x.tuned p z
  exact ⟨_, ⟨l, v, _, t, rfl⟩, r.static v t p⟩

lemma Ready.uniqueS (r : a.Ready d) (p : a.Plain d) {z}
    {c c'} (h : c ∈ a.gift.S z) (h' : c' ∈ a.gift.S z) : Nonempty (c ≅ c') := by
  obtain ⟨l, v, q, t, rfl⟩ := h
  obtain ⟨l', v', q', t', rfl⟩ := h'
  obtain ⟨w, w', ⟨i⟩⟩ := p v v'
  exact ⟨(r.static v t w).some ≪≫ Nick.postIso i _ ≪≫ (r.static v' t' w').some.symm⟩

lemma Ready.anyS (r : a.Ready d) (p : a.Plain d) {z}
    {c} (h : c ∈ a.gift.S z) {w} (m : w ∈ a.lines d) :
    Nonempty (c ≅ cut w (vert Y.C (vertex d z)).arr) :=
  let ⟨_, h', e⟩ := r.choice z w m
  ⟨(r.uniqueS p h h').some ≪≫ e.some⟩

lemma Rail.symm {b : Carousel M X' Y'} {e : X.C ⟶ Z} {e' : X'.C ⟶ Z'}
    {fx fy fz} (m : a.Rail b d e e' fx fy fz)
    [IsIso fx] [IsIso fy] [IsIso fz] :
    b.Rail a d e' e (inv fx) (inv fy) (inv fz) where
  high := m.high.symm
  S := by
    obtain ⟨c, h, v, g, q⟩ := m.S
    rw [show pipe d (inv fy) = inv (pipe d fy) from DMap.diag_inv ..]
    exact ⟨v, g, c, h, q.symm⟩
  T h := by
    rw [← m.high] at h
    obtain ⟨c, u, v, g, q⟩ := m.T h
    exact ⟨v, g, c, u, q.symm⟩

end Carousel

section

variable {M : Type} {X X' Z Z' : DGCat.{0}} {e : X ⟶ Z} {e' : X' ⟶ Z'}
variable {f : X ⟶ X'} {g : Z ⟶ Z'}

lemma through_cut (s : e ≫ g = f ≫ e') {r : Nick M X X} {t : Nick M X' Z'} :
    (cut r e).Square t f g ↔ r.Square t f (f ≫ e') := by
  rw [← s]
  exact ⟨Nonempty.map fun h => r.postComp e g ≪≫ h,
    Nonempty.map fun h => (r.postComp e g).symm ≪≫ h⟩

lemma apex_cut (s : e ≫ g = f ≫ e')
    {r : Nick M X X} {u : Nick M X' X'} {z : Nick M Z' Z'}
    (k : (cut r e).Square (cut u e') f g)
    (h : u.Square z e' e') :
    r.Square z (f ≫ e') (f ≫ e') :=
  ⟨((through_cut s).mp k).some ≪≫ Nick.preIso h.some _ ≪≫ (z.preComp e' f).symm⟩

end

variable {M : Type} {X Y X' Y' Z Z' : Dial}

namespace Gift

/-- A dilating workspace where T choices agree and extend. -/
structure Crane (a : Gift M X Y) (e : X.C ⟶ Z.C) : Prop where
  shows : X.Shows Z e 1
  iso {y c v} : c ∈ a.T y → v ∈ a.T y → Nonempty (cut c e ≅ cut v e)
  lift {y c} : c ∈ a.T y → ∃ z, c.Square z e e

lemma Crane.apex {a : Gift M X Y} {e : X.C ⟶ Z.C}
    (k : a.Crane e) {y c v} (h : c ∈ a.T y) (h' : v ∈ a.T y) :
    ∃ z, c.Square z e e ∧ v.Square z e e := by
  obtain ⟨z, q⟩ := k.lift h'
  exact ⟨z, ⟨(k.iso h h').some ≪≫ q.some⟩, q⟩

end Gift

lemma Carousel.Rail.step [RoofLaw] {a : Carousel M X Y} {b : Carousel M X' Y'}
    {e : X.C ⟶ Z.C} {e' : X'.C ⟶ Z'.C} {fx fy fz} {d}
    (m : a.Rail b d e e' fx fy fz)
    (r : a.Ready d) (r' : b.Ready d) (p : a.Plain d)
    (s : e ≫ fz = fx ≫ e')
    (k : a.gift.Crane e) (k' : b.gift.Crane e')
    (t : a.rate = b.rate)
    (dx : X.Shows X' fx 1) (dy : Y.Shows Y' fy 1) :
    a.gift.Step b.gift fx fy e' where
  rate := t
  pos := r.pos
  showX := dx
  showY := dy
  showZ := k'.shows
  S {x _} h := by
    obtain ⟨w, mw, z, mz, q⟩ := m.S
    obtain ⟨c, v, i⟩ := r'.choice x z mz
    exact ⟨c, v, square_iso (r.anyS p h mw) i
      (square_cut q _ _ (DMap.diag_vert ..).symm)⟩
  T h := by
    obtain ⟨w, mw, v, mv, q⟩ := m.T h.1
    obtain ⟨z, u⟩ := k'.lift mv
    exact ⟨v, mv, z, apex_cut s (square_iso (k.iso h mw) ⟨Iso.refl _⟩ q) u, u⟩

variable {I : Type} {U : UFrame I} {x y : I → Dial}

namespace Gift

/-- Sample endpoint with a preliminary identity step (changing the T
choices to prepare the exact crossing). -/
def Jump (a : Gift M X Y) (b : ∀ i, Gift M (x i) (y i))
    (K : BUP U (fun i => (x i).C)) (L : BUP U (fun i => (y i).C))
    (fx : X.C ⟶ K.cat) (fy : Y.C ⟶ L.cat) (e : X.C ⟶ Z.C) : Prop :=
  ∃ v : Gift M X Y, a.Step v (𝟙 X.C) (𝟙 Y.C) e ∧ v.Scan b K L fx fy

end Gift

variable {K : BUP U (fun i => (x i).C)} {L : BUP U (fun i => (y i).C)}
variable {fx : X.C ⟶ K.cat} {fy : Y.C ⟶ L.cat} {e : X.C ⟶ Z.C}

lemma Carousel.Panels.jump [RoofLaw]
    {a : Carousel M X Y} {b : ∀ i, Carousel M (x i) (y i)} {d}
    (m : a.Panels b d K L fx fy)
    (r : a.Ready d) (r' : ∀ᶠ i in U.f, (b i).Ready d)
    (p : a.Plain d) (k : a.gift.Crane e)
    (t : Tendsto (fun i => (b i).rate) U.f (𝓝 a.rate))
    (sx : Gift.ScanDial X x K fx) (sy : Gift.ScanDial Y y L fy) :
    a.gift.Jump (fun i => (b i).gift) K L fx fy e := by
  refine ⟨{a.gift with
    T := fun z => {c ∈ a.gift.T z | Gift.Sample K K fx fx c (fun i => (b i).gift.T z)}},
    ⟨rfl, r.pos, fun _ => DMap.Shows.refl _, fun _ => DMap.Shows.refl _, k.shows,
      fun h => ⟨_, h, Nick.square_id.mpr ⟨Iso.refl _⟩⟩, ?_⟩,
    ⟨t, r.pos, sx, sy, ?_, fun h => h.2⟩⟩
  · intro z c h
    obtain ⟨v, l, q⟩ := m.T h.1
    refine ⟨v, ⟨l, q⟩, ?_⟩
    rw [Category.id_comp]
    exact k.apex h l
  · intro z c h
    obtain ⟨w, l, q⟩ := m.S
    exact q.sample _ (r.anyS p h l) (r'.mono fun _ s => s.choice z)

lemma Returns.jump {C : DGCat.{0}} {j : K.cat ⟶ C} {d : Set (Task M)}
    {a : Parcel M X Y} {b : ∀ i, Parcel M (x i) (y i)}
    (s : ∀ t ∈ d, (a t).Jump (fun i => b i t) K L fx fy e)
    (h : Z.C ⟶ C) (sq : fx ≫ j = e ≫ h) :
    Returns d b K L j a fx fy := by
  have v (t) : ∃ u : Gift M X Y, t ∈ d →
      (a t).Step u (𝟙 _) (𝟙 _) e ∧ u.Scan (fun i => b i t) K L fx fy := by
    by_cases p : t ∈ d
    · obtain ⟨_, q⟩ := s t p
      exact ⟨_, fun _ => q⟩
    · exact ⟨a t, fun l => False.elim (p l)⟩
  choose u good using v
  rw [← Category.id_comp fx, ← Category.id_comp fy]
  exact .step _ _ _ _ sq (fun t p => (good t p).1) (.scan (fun t p => (good t p).2))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
