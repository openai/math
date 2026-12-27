module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Counted

/-!
# Strict selection of supported tame maps on ribbons

Using diagonal selection on ribbon scores and any extra "volume" score.
Maintains any specified property. This will let us pick universal
gauges and splittings prior to all subsequent proofs of tameness on
various strata: once a qualitative candidate (satisfying the property)
exists, our selector has that property; once we can lift with tame cost
on score-controlled sequences in a family, our selector is tame there.

See `select`, `spec`, `spec_cheap`. `Cheap` tracks (actual matrix) ordinary
tameness and support simultaneously.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Ribbon.Studio

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {C : Context} {I J : Type} {u : I → ℝ} {s : I → Set ℝ}

variable {X Y Z : I → Raw C.R.A}

/-- A supported, tame family of arrows. -/
structure Cheap (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    {X Y : I → Raw C.R.A} (f : ∀ i, X i ⟶ Y i) : Prop where
  over : ∀ i, (f i).over (C.inBlock (s i))
  tame : C.tame.GoodMap u f

namespace Cheap

variable {f g : ∀ i, X i ⟶ Y i}

lemma reindex (hf : Cheap C u s f) (r : J → I) :
    Cheap C (fun j => u (r j)) (fun j => s (r j)) (fun j => f (r j)) :=
  ⟨fun _ => hf.over _, hf.tame.reindex r⟩

lemma mono (hf : Cheap C u s f) {v : I → ℝ} (e : Poly v u) : Cheap C v s f :=
  ⟨hf.over,hf.tame.mono e⟩

lemma widen (hf : Cheap C u s f) {t : I → Set ℝ} (e : ∀ i, s i ⊆ t i) : Cheap C u t f :=
  ⟨fun i a b => C.inBlock_mono (e i) (hf.over i a b), hf.tame⟩

lemma congr (hf : Cheap C u s f) (h : ∀ i, f i = g i) : Cheap C u s g :=
  funext h ▸ hf

lemma add (hf : Cheap C u s f) (hg : Cheap C u s g) :
    Cheap C u s (fun i => f i + g i) :=
  ⟨fun i => (hf.over i).add (hg.over i), hf.tame.add hg.tame⟩

lemma neg (hf : Cheap C u s f) : Cheap C u s (fun i => -f i) :=
  ⟨fun i => (hf.over i).neg, hf.tame.neg⟩

lemma sub (hf : Cheap C u s f) (hg : Cheap C u s g) :
    Cheap C u s (fun i => f i - g i) :=
  ⟨fun i => (hf.over i).sub (hg.over i), hf.tame.sub hg.tame⟩

lemma zero : Cheap C u s (fun i => (0 : X i ⟶ Y i)) :=
  ⟨fun _ => .zero,.zero⟩

lemma id (ho : ∀ i, (X i).over (C.inBlock (s i))) (h : C.tame.GoodObj u X) :
    Cheap C u s (fun i => 𝟙 (X i)) :=
  ⟨fun i => (ho i).id,h.id⟩

lemma comp {g : ∀ i, Y i ⟶ Z i} (hf : Cheap C u s f) (hg : Cheap C u s g) :
    Cheap C u s (fun i => f i ≫ g i) :=
  ⟨fun i => (hf.over i).comp (hg.over i), hf.tame.comp hg.tame⟩

end Cheap

variable {K : Type*}

/-- Actual matrix tameness on raw maps is counted, including the exemption
for oversized shape where the map is zero. -/
private theorem counted {x y : K → Raw C.R.A} (f : ∀ k, x k ⟶ y k) :
    Counted (fun u k => C.tame.GoodMap u (fun i => f (k i))) :=
  ((C.R.W.counted_plotA.good (fun k => (f k).matrix)).restrict (fun k => f k ≠ 0)).congr
    fun _ _ => ⟨fun h => ⟨fun r hr => h.comp (fun j => ⟨r j, hr j⟩)⟩,
      fun h => (Raw.onSupport h).good _ Subtype.property⟩

end BSD.P4.Ribbon.Studio
end


public noncomputable section
namespace BSD.P4.Ribbon.Studio
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory
variable {C : Context}

/-- Beat sheet. -/
private structure Request (C : Context) where
  r : Ribbon
  volume : ℝ
  x : Raw C.R.A
  y : Raw C.R.A
  P : (x ⟶ y) → Prop

private def score : Rating (Request C) := fun n k =>
  max |k.r.score C n| |ell k.volume|

private def Answer (k : Request C) :=
  {f : k.x ⟶ k.y // f.over (C.inBlock (k.r.axes C)) ∧ k.P f}

private def test : DepRequirement (Answer (C:=C)) :=
  fun u _ f => C.tame.GoodMap u (fun i => (f i).val)

private lemma counted_test : DepCounted (test (C:=C)) :=
  counted (C:=C) (x:=fun k : Sigma (Answer (C:=C)) => k.1.x)
    (y:=fun k => k.1.y) (fun k => k.2.val)

open Classical in
private def reply (k : Request C) : k.x ⟶ k.y :=
  if h : Nonempty (Answer k) then (score.select test k h).val else 0


private lemma reply_spec (k : Request C) (h : Nonempty (Answer k)) :
    (reply k).over (C.inBlock (k.r.axes C)) ∧ k.P (reply k) := by
  rw [reply,dite_eq_left h]
  exact (score.select test k h).property

variable {I : Type} {u : I → ℝ}

private lemma reply_cost {k : I → Request C}
    (hr : Ctrl C u (fun i => (k i).r))
    (hm : Moderate u (fun i => (k i).volume))
    (hne : ∀ i, Nonempty (Answer (k i)))
    (lift : ∀ (r : ℕ → I) (v : ℕ → ℝ), Ctrl C v (fun j => (k (r j)).r) →
      ExpLin v (fun j => (k (r j)).volume) →
      ∃ f, test v (k ∘ r) f) :
    C.tame.GoodMap u (fun i => reply (k i)) := by
  simp only [reply,dite_eq_left (hne _)]
  exact score.select_spec test counted_test (fun n => (hr.score n).abs.max hm.ell.abs)
    (fun r v h => lift r v ((hr.comp r).of_score (fun n => (h n).of_le'
      (fun _ => le_max_left ..))) ((h 0).of_le' (fun _ => le_max_right ..))) hne


/-- Choose once for all. The choice does not see the budget or stratum. -/
def select (C : Context) (r : Ribbon) (volume : ℝ) {x y : Raw C.R.A}
    (P : (x ⟶ y) → Prop) : x ⟶ y :=
  reply (C:=C) ⟨r,volume,x,y,P⟩

lemma spec {r : Ribbon} {x y : Raw C.R.A} {P : (x ⟶ y) → Prop}
    (h : ∃ f : x ⟶ y, f.over (C.inBlock (r.axes C)) ∧ P f) (volume : ℝ) :
    (select C r volume P).over (C.inBlock (r.axes C)) ∧ P (select C r volume P) :=
  reply_spec (C:=C) ⟨r,volume,x,y,P⟩ ⟨⟨_,h.choose_spec⟩⟩

theorem spec_cheap {r : I → Ribbon} {m : I → ℝ} {X Y : I → Raw C.R.A}
    {P : ∀ i, (X i ⟶ Y i) → Prop} (hr : Ctrl C u r) (hm : Moderate u m)
    (lift : ∀ (j : ℕ → I) (v : ℕ → ℝ), Ctrl C v (r ∘ j) → ExpLin v (m ∘ j) →
      ∃ f, Cheap C v (fun n => (r (j n)).axes C) f ∧ ∀ n, P (j n) (f n)) :
    Cheap C u (fun i => (r i).axes C) (fun i => select C (r i) (m i) (P i)) := by
  let k (i : I) : Request C := ⟨r i,m i,X i,Y i,P i⟩
  have hne (i) : Nonempty (Answer (k i)) := by
    obtain ⟨f,h,g⟩ := lift (fun _ => i) _ (hr.comp (fun _ => i)) (.const ..)
    exact ⟨⟨f 0, h.over 0, g 0⟩⟩
  refine ⟨fun i => (reply_spec (k i) (hne i)).1, reply_cost (k:=k) hr hm hne ?_⟩
  intro j v c e
  obtain ⟨f,h,g⟩ := lift j v c e
  exact ⟨fun i => ⟨f i,h.over i,g i⟩,h.tame⟩

end BSD.P4.Ribbon.Studio

namespace BSD.P4.Ribbon.Studio

open _root_.CategoryTheory CategoryTheory Log

variable {R : Type*} [Ring R] {X Y Z : Raw R} {f : X ⟶ Y} {p : Y ⟶ Y} {S : Subring R}

/-- A projection onto the image of a split monomorphism. -/
@[expose] def Projection (f : X ⟶ Y) (p : Y ⟶ Y) : Prop :=
  ∃ g, f ≫ g = 𝟙 X ∧ g ≫ f = p

lemma Projection.onto (h : Projection f p) : f ≫ p = f := by
  obtain ⟨g,e,rfl⟩ := h
  rw [← Category.assoc,e,Category.id_comp]

lemma Projection.idem (h : Projection f p) : p ≫ p = p := by
  obtain ⟨g,e,rfl⟩ := h
  rw [Category.assoc,← Category.assoc f,e,Category.id_comp]

lemma Projection.pre {a : Z ⟶ X} {b : X ⟶ Z}
    (h : Projection f p) (e : a ≫ b = 𝟙 _) (d : b ≫ a = 𝟙 _) :
    Projection (a ≫ f) p := by
  obtain ⟨g,k,rfl⟩ := h
  exact ⟨g ≫ b, by rw [Category.assoc,← Category.assoc f,k,Category.id_comp,e],
    by rw [Category.assoc,← Category.assoc b,d,Category.id_comp]⟩


lemma projection_pre {a : Z ⟶ X} {b : X ⟶ Z}
    (e : a ≫ b = 𝟙 _) (d : b ≫ a = 𝟙 _) :
    Projection (a ≫ f) = Projection f := by
  funext p
  exact propext ⟨fun h => by simpa [← Category.assoc,d] using h.pre d e,
    fun h => h.pre e d⟩

lemma Projection.exists_over (h : Projection f p) (hp : p.over S)
    (hex : ∃ g, f ≫ g = 𝟙 _ ∧ g.over S) :
    ∃ g, f ≫ g = 𝟙 X ∧ g ≫ f = p ∧ g.over S := by
  obtain ⟨g,e,rfl⟩ := h
  obtain ⟨r,d,hr⟩ := hex
  exact ⟨g,e,rfl, by simpa only [Category.assoc,d,Category.comp_id] using hp.comp hr⟩

/-- Source gauge has been set by encoding the image in target shape. -/
structure Emboss (S : Subring R) (f : X ⟶ Y) (p : Y ⟶ Y) : Prop where
  support : p.over S
  shape : Y.shape = X.shape
  read : HEq p.matrix f.matrix
  proj : HEq p.matrix X.proj
  exists_retract : ∃ g, g.over S ∧ f ≫ g = 𝟙 _ ∧ g ≫ f = p ∧ HEq p.matrix g.matrix


theorem Projection.encode (h : Projection f p) (hp : p.over S)
    (hf : f.over S) (hex : ∃ g, f ≫ g = 𝟙 _ ∧ g.over S) :
    ∃ d : Gauge X, d.Over S ∧ Emboss S (d.inv ≫ f) p := by
  have m (A B : Raw R) {u v : A ⟶ B} (e : u=v) := congrArg Proj.Hom.matrix e
  have φ := m X Y h.onto
  have i := m Y Y h.idem
  obtain ⟨g,e,k,hg⟩ := h.exists_over hp hex
  have ψ := m Y X (show p ≫ g = g by rw [← k,Category.assoc,e,Category.comp_id])
  let Z := Raw.mk Y.shape p.matrix i
  let a : X ⟶ Z := Raw.hom f.matrix f.right_matrix φ
  let b : Z ⟶ X := Raw.hom g.matrix ψ g.left_matrix
  have ab : a ≫ b = 𝟙 _ := Proj.Hom.ext_matrix (m X X e)
  have ba : b ≫ a = 𝟙 _ := Proj.Hom.ext_matrix (m Y Y k)
  refine ⟨⟨Z,a,b⟩, ⟨⟨ab,ba⟩,hf,hg⟩,
    ⟨hp,rfl,heq_of_eq (m Y Y k.symm),HEq.rfl,?_⟩⟩
  refine ⟨g ≫ a,hg.comp hf,?_,?_,heq_of_eq (m Y Y k.symm)⟩
  · change (b ≫ f) ≫ _ = _
    rw [Category.assoc,← Category.assoc f,e,Category.id_comp,ba]
  · change _ ≫ b ≫ f = _
    rw [Category.assoc,← Category.assoc a,ab,Category.id_comp,k]


namespace Emboss

variable (h : Emboss S f p)

/-- Retraction with the same matrix in these gauges. -/
def back (h : Emboss S f p) : Y ⟶ X := h.exists_retract.choose

lemma over : h.back.over S := h.exists_retract.choose_spec.1

@[reassoc] lemma left : f ≫ h.back = 𝟙 _ := h.exists_retract.choose_spec.2.1

lemma back_matrix : HEq p.matrix h.back.matrix := h.exists_retract.choose_spec.2.2.2

variable {C : Context} {I : Type} {u : I → ℝ}
  {x y : I → Raw C.R.A} {s : I → Set ℝ} {read : ∀ i, x i ⟶ y i} {q : ∀ i, y i ⟶ y i}

private lemma by_heq {m n m' n' : I → Log.Shape}
    {M : CMat R m n} {N : CMat R m' n'} {L : Plot R} {b : Budget I}
    (h : L.Good b M) (h₁ : ∀ i, m i = m' i) (h₂ : ∀ i, n i = n' i)
    (e : ∀ i, HEq (M i) (N i)) : L.Good b N := by
  obtain rfl := funext h₁
  obtain rfl := funext h₂
  exact h.congr (fun i => eq_of_heq (e i))


theorem strict (h : ∀ i, Emboss (C.inBlock (s i)) (read i) (q i))
    (hy : C.tame.GoodObj u y) (hq : C.tame.GoodMap u q) :
    C.tame.GoodObj u x ∧ C.tame.GoodMap u read ∧ C.tame.GoodMap u (fun i => (h i).back) :=
  have g := (Raw.goodMap_iff hy hy).mp hq
  have e := fun i => (h i).shape
  ⟨by_heq g e e (fun i => (h i).proj),
    Raw.goodMap (by_heq g (fun _ => rfl) e (fun i => (h i).read)),
    Raw.goodMap (by_heq g e (fun _ => rfl) (fun i => (h i).back_matrix))⟩

end Emboss


section

variable (C : Context) (r : Ribbon) (m : ℝ)
    {A B : Raw C.R.A} (x : A ⟶ B)

/-- Strict projector selected on the target. -/
abbrev projector := select C r m (Projection x)

open Classical in
/-- Select gauges for splitting this projector. -/
def encode : Gauge A :=
  if h : ∃ d : Gauge A, d.Over (C.inBlock (r.axes C)) ∧
      Emboss (C.inBlock (r.axes C)) (d.inv ≫ x) (projector C r m x) then h.choose
  else Gauge.id _

lemma encode_spec
    (hx : x.over (C.inBlock (r.axes C)))
    (hex : ∃ y, x ≫ y = 𝟙 _ ∧ y.over (C.inBlock (r.axes C))) :
    (encode C r m x).Over (C.inBlock (r.axes C)) ∧
    Emboss (C.inBlock (r.axes C)) ((encode C r m x).inv ≫ x) (projector C r m x) := by
  let ⟨y,e,g⟩ := hex
  obtain ⟨ho,h⟩ := spec (r:=r) (P:=Projection x) ⟨_,g.comp hx,y,e,rfl⟩ m
  have u := h.encode ho hx hex
  rw [encode,dite_eq_left u]
  exact u.choose_spec


lemma encode_over (hx : A.over (C.inBlock (r.axes C))) :
    (encode C r m x).Over (C.inBlock (r.axes C)) := by
  unfold encode; split
  · rename_i h
    exact h.choose_spec.1
  exact Gauge.over_id hx

/-- Transport to the final gauge and a new expression for its read. -/
theorem encode_after
    (hx : x.over (C.inBlock (r.axes C)))
    (hex : ∃ y, x ≫ y = 𝟙 _ ∧ y.over (C.inBlock (r.axes C)))
    {g : Gauge A} (hg : g = encode C r m x) {B'} (e : B = B')
    {y : g.raw ⟶ B'} (h : g.hom ≫ y = x ≫ eqToHom e) :
    Emboss (C.inBlock (r.axes C)) y (projector C r m y) := by
  cases e
  simp only [eqToHom_refl, Category.comp_id] at h
  have k := encode_spec C r m x hx hex
  rw [← hg] at k
  obtain ⟨o,t⟩ := k
  rw [show y = g.inv ≫ x by rw [← h,o.inv_hom_assoc], projector,
    projection_pre o.inv_hom o.hom_inv]
  exact t

end

end BSD.P4.Ribbon.Studio

end


/-!
# Cross-readout

Cost criterion reducing gauges and frames to a single type of test.
From any rising bump read (short or long) to any read, ask for a map of
the form:

1. undo the bump read by lifting (if the lower pole is high)
   or decoding (if it is low), then
2. make the second read.

The criterion asks for support and tameness *just of that composite*;
we can thus establish it without knowing the cost of sections. Together
with band-object tameness this will give full frame tameness when a
detecting read is in our chosen gauge: the selector will be used to pick
cross-readouts, and in particular its self readout (projector) on that
detecting read is what we use to set the gauge. See below for criterion details
and frame construction.

Here:
* `Clip` for either band, `Stop` for the bump read (with clip).
* `Eligible` for being short/long; `Ticket` tags both reads.
* `draw` selects a cross-readout.
* `desk`: a default detecting read.
* `Online`: supported and default read in our gauge. Gives splittings here.
-/

@[expose] public noncomputable section

namespace BSD.P4.Ribbon.Studio

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

abbrev Site := Place ℚ
abbrev Height := Wide.Pole Site
abbrev Reels (C : Context) := Wide Site (Raw C.R.A)

@[ext]
structure Clip where
  v : Site
  k : ℝ
  l : ℝ

@[ext]
structure Stop where
  v : Site
  a : Height
  b : Height

variable {C : Context} {I : Type} {u : I → ℝ}

abbrev Free (u : I → ℝ) (v : I → Site) :=
  Moderate u (fun i => (v i).sizeR)
abbrev Safe (u : I → ℝ) (a : I → Height) :=
  Wide.SmallPole Place.sizeR u a

abbrev Light (u : I → ℝ) (v : I → Site) :=
  ExpLin u (fun i => (v i).sizeR)
abbrev Thin (u : I → ℝ) (a : I → Height) := Wide.PoleCtrl u a

namespace Clip

variable (c : Clip)

abbrev B (X : Reels C) : Raw C.R.A := (X.band c.v).B c.k c.l
abbrev Fits (a : Height) := c.k ≤ -a c.v
abbrev read {X : Reels C} {a} (ha : X.High a) (h : c.Fits a) :
    X.E a ⟶ c.B X :=
  X.read c.v c.l ha h

def size : ℝ := max |c.v.sizeR| (max |c.k| |c.l|)

structure Small (u : I → ℝ) (c : I → Clip) : Prop where
  v : Free u (fun i => (c i).v)
  k : Moderate u (fun i => (c i).k)
  l : Moderate u (fun i => (c i).l)

structure Cool (u : I → ℝ) (c : I → Clip) : Prop where
  v : Light u (fun i => (c i).v)
  k : ExpLin u (fun i => (c i).k)
  l : ExpLin u (fun i => (c i).l)

variable {x : I → Clip}

lemma Cool.small (h : Cool u x) : Small u x :=
  ⟨h.v.moderate,h.k.moderate,h.l.moderate⟩

lemma Cool.comp {J} (h : Cool u x) (r : J → I) : Cool (u ∘ r) (x ∘ r) :=
  ⟨h.v.comp _, h.k.comp _, h.l.comp _⟩

lemma Small.comp {J} (h : Small u x) (r : J → I) : Small (u ∘ r) (x ∘ r) :=
  ⟨h.v.comp _, h.k.comp _, h.l.comp _⟩

lemma Small.size (h : Small u x) : Moderate u (fun i => (x i).size) :=
  h.v.abs.max (h.k.abs.max h.l.abs)

lemma cool_of_size (h : ExpLin u (fun i => (x i).size)) : Cool u x :=
  ⟨h.of_le' (fun _ => le_max_left ..),
    h.of_le' (fun _ => le_max_of_le_right (le_max_left ..)),
    h.of_le' (fun _ => le_max_of_le_right (le_max_right ..))⟩

lemma Small.boost (h : Small u x) : ∀ᶠ w in boost u, Cool w x :=
  h.size.boost.mono (fun _ => cool_of_size)

end Clip

namespace Stop

variable (c : Stop)
abbrev Bump := Wide.Bump c.v c.a c.b
abbrev clip : Clip := ⟨c.v,-c.b c.v,-c.a c.v⟩
abbrev B (X : Reels C) := c.clip.B X
abbrev read {X : Reels C} (h : X.High c.b) := c.clip.read h le_rfl

def size : ℝ := max |c.v.sizeR| (max |Wide.height Place.sizeR c.a| |Wide.height Place.sizeR c.b|)

structure Small (u : I → ℝ) (c : I → Stop) : Prop where
  v : Free u (fun i => (c i).v)
  a : Safe u (fun i => (c i).a)
  b : Safe u (fun i => (c i).b)

structure Cool (u : I → ℝ) (c : I → Stop) : Prop where
  v : Light u (fun i => (c i).v)
  a : Thin u (fun i => (c i).a)
  b : Thin u (fun i => (c i).b)

variable {x : I → Stop}

lemma Cool.small (h : Cool u x) : Small u x :=
  ⟨h.v.moderate,h.a.smallPole,h.b.smallPole⟩

lemma Cool.comp {J} (h : Cool u x) (r : J → I) : Cool (u ∘ r) (x ∘ r) :=
  ⟨h.v.comp _, h.a.comp _, h.b.comp _⟩

lemma Small.comp {J} (h : Small u x) (r : J → I) : Small (u ∘ r) (x ∘ r) :=
  ⟨h.v.comp _, h.a.comp _, h.b.comp _⟩

lemma Small.size (h : Small u x) : Moderate u (fun i => (x i).size) :=
  h.v.abs.max (h.a.moderate.abs.max h.b.moderate.abs)

lemma cool_of_size (h : ExpLin u (fun i => (x i).size)) : Cool u x :=
  ⟨h.of_le' (fun _ => le_max_left ..),
    h.of_le' (fun _ => le_max_of_le_right (le_max_left ..)),
    h.of_le' (fun _ => le_max_of_le_right (le_max_right ..))⟩

lemma Small.boost (h : Small u x) : ∀ᶠ w in boost u, Cool w x :=
  h.size.boost.mono (fun _ => cool_of_size)

lemma Cool.clip (h : Cool u x) : Clip.Cool u (fun i => (x i).clip) :=
  ⟨h.v, (h.b.eval _).neg, (h.a.eval _).neg⟩

lemma Small.clip (h : Small u x) : Clip.Small u (fun i => (x i).clip) :=
  ⟨h.v, (h.b.eval _).neg, (h.a.eval _).neg⟩

end Stop

inductive Span
  | short
  | long

/-- Legal bump. -/
structure Eligible (X : Reels C) (s : Stop) (d : Span) : Prop where
  bump : s.Bump
  high : X.High s.b
  start : match d with
  | .short => X.High s.a
  | .long => X.Low s.a

/-- Legal cross-ticket. -/
structure Ticket (X : Reels C) (s : Stop) (d : Span) (c : Clip) : Prop
    extends Eligible X s d where
  fits : c.Fits s.b

def Span.Undo (d : Span) {D : Type*} [Category* D] {A B : D}
    (f : A ⟶ B) (g : B ⟶ A) : Prop :=
  match d with
  | .short => g ≫ f = 𝟙 _
  | .long => f ≫ g = 𝟙 _

abbrev vol (s : Stop) (c : Clip) := max |s.size| |c.size|

section
variable {X : Reels C} {s : Stop} {d : Span} {c : Clip}

def Cross (t : Ticket X s d c) (k : s.B X ⟶ c.B X) : Prop :=
  ∃ g, d.Undo (s.read t.high) g ∧ g ≫ c.read t.high t.fits = k

abbrev draw (r : Ribbon) (t : Ticket X s d c) :=
  select C r (vol s c) (Cross t)

/-- Standard detecting clip at this place. -/
abbrev aisle (X : Reels C) (v : Site) (b : Height) : Stop :=
  ⟨v, b.update v (min ((X.floor - Wide.deg b) + b v) (b v)), b⟩

abbrev desk (X : Reels C) := aisle X (.infinite ())

lemma aisle_eligible (v : Site) {b} (hb : X.High b) :
    Eligible X (aisle X v b) .long := by
  refine ⟨Wide.Bump.of_update (min_le_right ..),hb,?_⟩
  dsimp [Wide.Data.Low,aisle]
  rw [Wide.deg_update, ← le_sub_iff_add_le', sub_le_iff_le_add]
  exact min_le_left ..

lemma aisle_small {Y : I → Reels C} (fl : Moderate u (fun i => (Y i).floor))
    {v : I → Site} {b : I → Height} (hv : Free u v) (hb : Safe u b) :
    Stop.Small u (fun i => aisle (Y i) (v i) (b i)) :=
  ⟨hv, hb.update hv (((fl.sub hb.degree).add (hb.eval v)).min (hb.eval v)), hb⟩

lemma desk_small {Y : I → Reels C} (fl : Moderate u (fun i => (Y i).floor))
    {b : I → Height} (hb : Safe u b) :
    Stop.Small u (fun i => desk (Y i) (b i)) :=
  aisle_small fl (.const ..) hb

abbrev desk_ticket {b} (hb : X.High b) :
    Ticket X (desk X b) .long (desk X b).clip :=
  ⟨aisle_eligible _ hb,le_rfl⟩

/-- Correctly prepared for this ribbon. -/
structure Online (r : Ribbon) (X : Reels C) : Prop where
  split : ∃ F : X.Frame, F.Over (C.inBlock (r.axes C))
  stamp {b} (hb : X.High b) :
    Emboss (C.inBlock (r.axes C)) ((desk X b).read hb)
      (draw r (desk_ticket hb))

namespace Online

variable {r : Ribbon} (h : Online r X)

lemma over (h : Online r X) : X.Over (C.inBlock (r.axes C)) :=
  h.split.choose_spec.obj

include h in
theorem drawn (t : Ticket X s d c) :
    (draw r t).over (C.inBlock (r.axes C)) ∧ Cross t (draw r t) := by
  obtain ⟨F,hF⟩ := h.split
  have hc := h.over.read _ c.l t.high t.fits
  apply spec
  cases d with
  | short =>
    let m := F.bump t.start t.bump
    exact ⟨_,(hF.bump t.start t.bump).s.comp hc, m.s,m.s_p,rfl⟩
  | long =>
    let m := F.detect t.start t.high t.bump
    exact ⟨_,(hF.detect t.start t.high t.bump).comp hc, m.retraction,m.id,rfl⟩

/-- Undo based on crossing to default read. -/
@[no_expose] def undo (e : Eligible X s d) : s.B X ⟶ X.E s.b :=
  draw r (c := (desk X s.b).clip) ⟨e,le_rfl⟩ ≫ (h.stamp e.high).back

lemma undo_over (e : Eligible X s d) : (h.undo e).over (C.inBlock (r.axes C)) :=
  (h.drawn _).1.comp (h.stamp e.high).over

lemma undone (e : Eligible X s d) : d.Undo (s.read e.high) (h.undo e) := by
  obtain ⟨g,hg,k⟩ := (h.drawn (c := (desk X s.b).clip) ⟨e,le_rfl⟩).2
  rwa [undo,← k, Category.assoc, (h.stamp e.high).left, Category.comp_id]

include h in
lemma via {a} (ha : X.High a) (hc : c.Fits a) :
    (desk X a).read ha ≫ draw r ⟨aisle_eligible _ ha,hc⟩ = c.read ha hc := by
  obtain ⟨g,hg,k⟩ := (h.drawn (s:=desk X a) ⟨aisle_eligible _ ha,hc⟩).2
  change (desk X a).read ha ≫ g = 𝟙 _ at hg
  rw [← k, ← Category.assoc, hg, Category.id_comp]

end Online

end

abbrev Stage (C : Context) (r : I → Ribbon) := fun i => (r i).axes C

/-- The qualitative tests to be lifted, requiring exponentially linear
geometry only. -/
structure Funded (r : I → Ribbon) (u : I → ℝ) (X : I → Reels C) : Prop where
  band {c} : Clip.Cool u c → C.tame.GoodObj u (fun i => (c i).B (X i))
  cross {s c} {d : Span} : Stop.Cool u s → Clip.Cool u c →
    ∀ t : ∀ i, Ticket (X i) (s i) d (c i),
      ∃ k, Cheap C u (Stage C r) k ∧ ∀ i, Cross (t i) (k i)

/-- Selected splittings have passed all tests (internally, here). -/
structure Pass (r : I → Ribbon) (u : I → ℝ) (X : I → Reels C) : Prop where
  online : ∀ i, Online (r i) (X i)
  ceil : Moderate u (fun i => (X i).ceil)
  floor : Moderate u (fun i => (X i).floor)
  band {c} : Clip.Small u c → C.tame.GoodObj u (fun i => (c i).B (X i))
  ticket {s c} {d : Span} : Stop.Small u s → Clip.Small u c →
    ∀ t : ∀ i, Ticket (X i) (s i) d (c i),
      C.tame.GoodMap u (fun i => draw (r i) (t i))

section

variable {Y : I → Reels C} {r : I → Ribbon}

lemma Pass.of_funded (onl : ∀ i, Online (r i) (Y i))
    (ce : Moderate u (fun i => (Y i).ceil))
    (fl : Moderate u (fun i => (Y i).floor))
    {v : I → ℝ} (h : Ctrl C v r) (p : Poly u v)
    (oracle : ∀ {J} (a : J → I) (w : J → ℝ), Ctrl C w (r ∘ a) →
      Funded (r ∘ a) w (Y ∘ a)) :
    Pass r u Y := by
  refine ⟨onl,ce,fl,?_,?_⟩
  · intro c hc
    obtain ⟨w,hw,lv,wc⟩ := ((boost_poly u).and (p.boost.and hc.boost)).exists
    exact ((oracle id w (h.mono lv)).band wc).mono hw
  · intro s c d hs hc t
    let m := fun i => vol (s i) (c i)
    have hm : Moderate u m := hs.size.abs.max hc.size.abs
    obtain ⟨w,hw,lv,lu⟩ := ((boost_poly u).and (p.boost.and (boost_lin u))).exists
    refine (spec_cheap (h.mono lv) (hm.mono lu.poly) ?_).tame.mono hw
    intro j z hj hm
    exact (oracle j z hj).cross (s:=s ∘ j) (c:=c ∘ j)
      (Stop.cool_of_size (hm.of_le' (fun _ => le_max_left ..)))
      (Clip.cool_of_size (hm.of_le' (fun _ => le_max_right ..))) (fun i => t _)

namespace Pass

variable {a b : I → Height} {s : I → Stop} {c : I → Clip} {d : Span}

lemma default_strict (p : Pass r u Y) (ma : Safe u a) (ha : ∀ i, (Y i).High (a i)) :
    C.tame.GoodObj u (fun i => (Y i).E (a i)) ∧
    C.tame.GoodMap u (fun i => (desk (Y i) (a i)).read (ha i)) ∧
    C.tame.GoodMap u (fun i => ((p.online i).stamp (ha i)).back) :=
  have m := desk_small p.floor ma
  Emboss.strict (fun i => (p.online i).stamp (ha i))
    (p.band m.clip) (p.ticket m m.clip (fun i => desk_ticket (ha i)))

lemma E (p : Pass r u Y) (ma : Safe u a) (ha : ∀ i, (Y i).High (a i)) :
    C.tame.GoodObj u (fun i => (Y i).E (a i)) :=
  (p.default_strict ma ha).1

lemma read (p : Pass r u Y) (ma : Safe u a) (mc : Clip.Small u c)
    (ha : ∀ i, (Y i).High (a i)) (hc : ∀ i, (c i).Fits (a i)) :
    C.tame.GoodMap u (fun i => (c i).read (ha i) (hc i)) :=
  ((p.default_strict ma ha).2.1.comp (p.ticket (desk_small p.floor ma) mc
    (fun i => ⟨aisle_eligible _ (ha i),hc i⟩))).congr (fun i =>
      (p.online i).via (ha i) (hc i))

lemma undo (p : Pass r u Y) (ms : Stop.Small u s) (e : ∀ i, Eligible (Y i) (s i) d) :
    C.tame.GoodMap u (fun i => (p.online i).undo (e i)) :=
  (p.ticket ms (desk_small p.floor ms.b).clip
    (fun i => ⟨e i,le_rfl⟩)).comp (p.default_strict ms.b (fun i => (e i).high)).2.2

lemma inc (p : Pass r u Y) (ma : Safe u a) (mb : Safe u b)
    (ha : ∀ i, (Y i).High (a i)) (ab : ∀ i, a i ≤ b i) :
    C.tame.GoodMap u (fun i => (Y i).inc (ha i) (ab i)) := by
  let d i := desk (Y i) (b i)
  have hb (i) := (ha i).mono (ab i)
  have e (i) : (d i).clip.Fits (a i) := neg_le_neg (ab i _)
  refine ((p.read ma (desk_small p.floor mb).clip ha e).comp
    (p.default_strict mb hb).2.2).congr ?_
  intro i
  have eq : (Y i).inc (ha i) (ab i) ≫ (d i).read (hb i) = (d i).clip.read (ha i) (e i) :=
    (Y i).inc_read ..
  rw [← eq,Category.assoc,Emboss.left,Category.comp_id]

end Pass
end
end BSD.P4.Ribbon.Studio
end


/-!
# Frame compilation

The short and long undo maps now constructed supply all the splittings:

* For retraction onto the low term of a high-high bump sequence,
  detect at a spare place.
* For band concatenation, lift the shorter band, then read out the longer.
  To retract from the longer band onto the suffix, similarly lift,
  apply bump retraction then read.

Thus no further noncanonical choices, and this preserves support and
actual-map tameness.
-/

public noncomputable section

namespace BSD.P4.Ribbon.Studio

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context}

section

variable {D : Type*} [Category* D] [Preadditive D]

open Preadditive

/-- Produce splitting of bottom row by descending one for top row.
Right column identity, middle column split. -/
private def lowerSplit
    {A B A' B' Z : D} {f : A ⟶ B} {g : B ⟶ Z} {i : A' ⟶ B'} {p : B' ⟶ Z}
    (ses : Wide.SES i p) (s : Wide.Splitting f g)
    (a : A ⟶ A') (b : B ⟶ B') (c : B' ⟶ B) (h : c ≫ b = 𝟙 _)
    (ha : a ≫ i = f ≫ b) (hb : b ≫ p = g) : Wide.Splitting i p :=
  have k : c ≫ g = p := by rw [← hb,← Category.assoc,h,Category.id_comp]
  have t : (c ≫ s.r ≫ a) ≫ i + p ≫ s.s ≫ b = 𝟙 _ := by
    rw [Category.assoc,Category.assoc,ha]
    rw [← k, Category.assoc, ← comp_add,s.out,h]
  { r := c ≫ s.r ≫ a
    s := s.s ≫ b
    zero := ses.zero
    s_p := by rw [Category.assoc,hb,s.s_p]
    total := t
    i_r := by
      have := i ≫= t
      rw [comp_add,ses.zero_assoc,Limits.zero_comp,add_zero,Category.comp_id] at this
      have := ses.mono
      rwa [← cancel_mono i, Category.assoc, Category.id_comp] }

end

section

variable {I : Type} {u : I → ℝ}

private def rail (X : Reels C) (v : Site) (m k : ℝ) : Height :=
  (Finsupp.single v.spare (X.ceil + m)).update v (-k)

private lemma depth (X : Reels C) (v m k) : k = -rail X v m k v := by
  rw [rail,Wide.update_self_apply,neg_neg]

private lemma rise (X : Reels C) {k m} (v) (e : k ≤ m) : X.High (rail X v m k) := by
  unfold Wide.Data.High rail
  rw [Wide.deg_update,Wide.deg_single,Finsupp.single_eq_of_ne v.spare_ne.symm]
  linarith

private lemma hop (X : Reels C) {k l} (v m) (e : k ≤ l) :
    Wide.Bump v (rail X v m l) (rail X v m k) :=
  .updates _ _ (neg_le_neg e)

private lemma spare (v : I → Site) : Free u (fun i => (v i).spare) :=
  (Moderate.const _ 3).of_le' (fun i => by
    change |((v i).spare.size : ℝ)| ≤ 3
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (v i).size_spare)

private lemma rail_safe {X : I → Reels C} {v : I → Site} {m k : I → ℝ}
    (ce : Moderate u (fun i => (X i).ceil)) (hv : Free u v)
    (hm : Moderate u m) (hk : Moderate u k) :
    Safe u (fun i => rail (X i) (v i) (m i) (k i)) :=
  (Wide.SmallPole.single (spare _) (ce.add hm)).update hv hk.neg

end

namespace Online

variable {X : Reels C} {r : Ribbon} (o : Online r X)
  {a b : Height} {v : Site} {k l m : ℝ}

private lemma aside (bump : Wide.Bump v a b) :
    (aisle X v.spare a).clip.Fits b :=
  neg_le_neg (bump.away v.spare_ne).ge

private def pair (ha : X.High a) (e : Wide.Bump v a b) :
    Wide.Splitting (X.inc ha e.le) (X.read v (-a v) (ha.mono e.le) le_rfl) :=
  let z : Eligible X ⟨v,a,b⟩ .short := ⟨e,ha.mono e.le,ha⟩
  let d := aisle X v.spare a
  let h := aisle_eligible v.spare ha
  Wide.Splitting.adjust (d.clip.read (ha.mono e.le) (aside e) ≫ o.undo h)
    (o.undo z)
    (by rw [← Category.assoc]; erw [X.inc_read]; exact o.undone h)
    (o.undone z)
    (X.exact.bump ha e).zero (X.exact.bump ha e).kernel

private def pair' (ha : X.High a) (e : Wide.Bump v a b)
    (h : k = -b v) (h' : l = -a v) :
    Wide.Splitting (X.inc ha e.le) (X.read v l (ha.mono e.le) h.le) := by
  subst k l
  exact o.pair ha e

private abbrev pairRail (v : Site) (h : k ≤ l) (hl : l ≤ m) :=
  o.pair' (rise X v hl) (hop X v m h)
    (depth ..) (depth ..)

private abbrev readRail (X : Reels C) (v : Site) (h : k ≤ m) :=
  X.read v m (rise X v h) (depth ..).le

private def concat (v : Site) (h : k ≤ l) (hl : l ≤ m) :
    Wide.Splitting ((X.band v).tr h le_rfl) ((X.band v).tr le_rfl hl) :=
  lowerSplit ((X.band v).concat h hl) (o.pairRail v h hl)
    (readRail X v hl) (readRail X v (h.trans hl))
    (o.pairRail v (h.trans hl) le_rfl).s
    (o.pairRail v (h.trans hl) le_rfl).s_p
    ((X.read_tr ..).trans (X.inc_read ..).symm)
    (X.read_tr ..)

/-- The assembled frame. -/
def frame : X.Frame where
  localBasis v := ⟨o.concat v⟩
  bump := o.pair
  detect {v a b} ha hb hab :=
    let z : Eligible X ⟨v,a,b⟩ .long := ⟨hab,hb,ha⟩
    ⟨o.undo z,o.undone z⟩

private lemma pair_over (ha : X.High a) (e : Wide.Bump v a b) :
    (o.pair ha e).Over (C.inBlock (r.axes C)) :=
  have hb := ha.mono e.le
  have z : Eligible X ⟨v,a,b⟩ .short := ⟨e,hb,ha⟩
  ⟨((o.over.E hb).id.sub
      ((o.over.read _ _ _ _).comp (o.undo_over z))).comp
      ((o.over.read _ _ _ _).comp (o.undo_over (aisle_eligible v.spare ha))),
    o.undo_over z⟩

private lemma pair'_over (ha : X.High a) (e : Wide.Bump v a b)
    (h : k = -b v) (h' : l = -a v) :
    (o.pair' ha e h h').Over (C.inBlock (r.axes C)) := by
  subst k l
  exact o.pair_over ha e

private lemma concat_over (v : Site) (h : k ≤ l) (hl : l ≤ m) :
    (o.concat v h hl).Over (C.inBlock (r.axes C)) :=
  ⟨(o.pair'_over ..).s.comp ((o.pair'_over ..).r.comp (o.over.read _ _ _ _)),
    (o.pair'_over ..).s.comp (o.over.read _ _ _ _)⟩

theorem frame_over : o.frame.Over (C.inBlock (r.axes C)) :=
  ⟨o.over, fun v => ⟨o.over.band v,o.concat_over v⟩,
    o.pair_over, fun {v a b} x y z => o.undo_over (s:=⟨v,a,b⟩) (d:=.long) ⟨z,y,x⟩⟩

end Online

namespace Pass

variable {I : Type} {u : I → ℝ} {X : I → Reels C} {r : I → Ribbon}
  (p : Pass r u X) {v : I → Site} {a b : I → Height} {k l m : I → ℝ}

private lemma pair (mv : Free u v) (ma : Safe u a) (mb : Safe u b)
    (ha : ∀ i, (X i).High (a i)) (e : ∀ i, Wide.Bump (v i) (a i) (b i)) :
    Wide.Splitting.Tame C.tame u (fun i => (p.online i).pair (ha i) (e i)) :=
  let s i : Stop := ⟨v i,a i,b i⟩
  have ms : Stop.Small u s := ⟨mv,ma,mb⟩
  have md := aisle_small p.floor (spare v) ma
  have hb (i) := (ha i).mono (e i).le
  have z := p.undo ms (d:=.short) (fun i => ⟨e i,hb i,ha i⟩)
  ⟨((p.E mb hb).id.sub ((p.read mb ms.clip hb (fun _ => le_rfl)).comp z)).comp
      ((p.read mb md.clip hb (fun i => Online.aside (e i))).comp
        (p.undo md (fun i => aisle_eligible _ (ha i)))),
    z⟩

private lemma pair' (mv : Free u v) (ma : Safe u a) (mb : Safe u b)
    (ha : ∀ i, (X i).High (a i)) (e : ∀ i, Wide.Bump (v i) (a i) (b i))
    (h : ∀ i, k i = -b i (v i)) (h' : ∀ i, l i = -a i (v i)) :
    Wide.Splitting.Tame C.tame u (fun i => (p.online i).pair' (ha i) (e i) (h i) (h' i)) := by
  obtain rfl := funext h
  obtain rfl := funext h'
  exact p.pair mv ma mb ha e

private lemma pairRail (mv : Free u v)
    (mk : Moderate u k) (ml : Moderate u l) (mm : Moderate u m)
    (h : ∀ i, k i ≤ l i) (hl : ∀ i, l i ≤ m i) :
    Wide.Splitting.Tame C.tame u (fun i => (p.online i).pairRail (v i) (h i) (hl i)) :=
  p.pair' mv (rail_safe p.ceil mv mm ml) (rail_safe p.ceil mv mm mk) _ _ _ _

include p in
private lemma readRail (mv : Free u v) (mk : Moderate u k) (mm : Moderate u m)
    (h : ∀ i, k i ≤ m i) :
    C.tame.GoodMap u (fun i => Online.readRail (X i) (v i) (h i)) :=
  p.read (c:=fun i => ⟨v i,k i,m i⟩)
    (rail_safe p.ceil mv mm mk) ⟨mv,mk,mm⟩ _ _

private lemma concat (mv : Free u v)
    (mk : Moderate u k) (ml : Moderate u l) (mm : Moderate u m)
    (h : ∀ i, k i ≤ l i) (hl : ∀ i, l i ≤ m i) :
    Wide.Splitting.Tame C.tame u (fun i => (p.online i).concat (v i) (h i) (hl i)) :=
  have p₁ := p.pairRail mv mk ml mm h hl
  have hm (i) := (h i).trans (hl i)
  ⟨(p.pairRail mv mk mm mm hm (fun _ => le_rfl)).s.comp
      (p₁.r.comp (p.readRail mv ml mm hl)),
    p₁.s.comp (p.readRail mv mk mm hm)⟩

include p in
private lemma tr_positive (mv : Free u v)
    (mk : Moderate u k) (ml : Moderate u l) {k' l'}
    (mk' : Moderate u k') (ml' : Moderate u l')
    (hk : ∀ i, k' i ≤ k i) (hl : ∀ i, l' i ≤ l i)
    (h : ∀ i, k i ≤ l i) :
    C.tame.GoodMap u (fun i => ((X i).band (v i)).tr (hk i) (hl i)) := by
  have a := (p.pairRail mv mk ml ml h (fun _ => le_rfl)).s
  have b := p.read (c:=fun i => ⟨v i,k' i,l' i⟩) (rail_safe p.ceil mv ml mk)
    ⟨mv,mk',ml'⟩ (fun i => rise _ _ (h i))
    (fun i => (hk i).trans (depth ..).le)
  refine (a.comp b).congr ?_
  intro i
  dsimp only [Clip.read]
  rw [← (X i).read_tr _ _ (depth ..).le (hk i) (hl i),← Category.assoc,
    Wide.Splitting.s_p,Category.id_comp]

include p in
lemma tr (mv : Free u v)
    (mk : Moderate u k) (ml : Moderate u l) {k' l'}
    (mk' : Moderate u k') (ml' : Moderate u l')
    (hk : ∀ i, k' i ≤ k i) (hl : ∀ i, l' i ≤ l i) :
    C.tame.GoodMap u (fun i => ((X i).band (v i)).tr (hk i) (hl i)) := by
  apply TameSys.GoodMap.glue (fun i => k i ≤ l i)
  · let J := {i // k i ≤ l i}
    let P (n : J → ℝ) :=
      ∀ h : ∀ i : J, l' i ≤ n i,
        C.tame.GoodMap (fun i : J => u i) (fun i => ((X i).band (v i)).tr (hk i) (h i))
    have : P (fun i => max (k i) (l i)) :=
      fun _ => (p.tr_positive mv mk (mk.max ml) mk' ml' hk
        (fun i => (hl i).trans (le_max_right ..))
        (fun _ => le_max_left ..)).reindex Subtype.val
    rw [funext (fun i : J => max_eq_right i.property)] at this
    exact this _
  exact TameSys.GoodMap.zero.congr (fun i =>
    ((X _).band _ |>.empty (le_of_not_ge i.property)).eq_of_src ..)

include p in
theorem band_test (mv : Free u v) :
    Wide.Band.Test C.tame u (fun i => (X i).band (v i)) where
  B {k l} mk ml := p.band (c:=fun i => ⟨v i,k i,l i⟩) ⟨mv,mk,ml⟩
  tr mk ml := p.tr mv mk ml

include p in
theorem test : Wide.Test C.tame Place.sizeR u X where
  ceil := p.ceil
  floor := p.floor
  E := p.E
  band := p.band_test
  inc := p.inc
  read {v _ k l} mv ma mk ml :=
    p.read (c:=fun i => ⟨v i,k i,l i⟩) ma ⟨mv,mk,ml⟩

theorem test_frame : Wide.Frame.Test C.tame Place.sizeR u (fun i => (p.online i).frame) where
  obj := p.test
  band mv := ⟨p.band_test mv,p.concat mv⟩
  bump := p.pair
  detect {v a b} mv ma mb x y z :=
    p.undo (s:=fun i => ⟨v i,a i,b i⟩) ⟨mv,ma,mb⟩ (d:=.long) (fun i => ⟨z i,y i,x i⟩)

end Pass


/-! Totalization and fallback. The choice is made before proving the
systems are online. -/

open Classical in
def compile (r : Ribbon) (X : Reels C) (hs : X.IsSplit) : X.Frame :=
  if o : Online r X then o.frame
  else if h : ∃ F : X.Frame, F.Over (C.inBlock (r.axes C)) then h.choose
  else hs.basis

lemma compile_online {r : Ribbon} {X : Reels C} (h : Online r X) (hs) :
    compile r X hs = h.frame := by rw [compile,dite_eq_left h]

lemma compile_over {r : Ribbon} {X : Reels C}
    (h : ∃ F : X.Frame, F.Over (C.inBlock (r.axes C))) (hs) :
    (compile r X hs).Over (C.inBlock (r.axes C)) := by
  unfold compile
  split
  · exact Online.frame_over _
  exact h.choose_spec

end BSD.P4.Ribbon.Studio

end
end OAI.NumberTheory.BirchSwinnertonDyer
