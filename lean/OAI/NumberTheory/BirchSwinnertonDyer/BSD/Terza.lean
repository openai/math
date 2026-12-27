module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Trill.Trill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SoftVac
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Byte

/-!
# Spectator extension on positive glints

Over a pure grow. The stack on stellar slots carries the top
corners along their seals, and the pins via port by `Exterior`.
The depth-floor correction then gives this also with coefficients
at observed grid samples.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Dawn P6 Epoch

namespace P4.Dawn.Glint

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    [Finite K] [LinearOrder K]
    {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    {μ : BiAdd P Q R} {τ : TMap₂ T U V}
    {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
    {s : Stack μ.day τ X Y Z}
    {t u v} {x x' : P} {y y' : Q} {z z' : R} {g : Glint Z v z}
    {e : μ.obj x y ⟶ z} {j : z ≅ z'}


lemma OverLeft.post {a : Seal X t x} {b : Glint Y u y}
    (h : OverLeft s a b g e) {i : y ≅ y'} {f}
    (sq : e ≫ j.hom = μ.map (𝟙 _) i.hom ≫ f) :
    OverLeft s a (b.post i) (g.post j) f := by
  refine ⟨h.projects, ?_⟩
  unfold Glint.post
  dsimp only
  rw [← Category.assoc,h.square,Category.assoc,sq,← Category.assoc,
    ← BiAdd.map_comp,Category.comp_id]

lemma OverRight.post {a : Glint X t x} {b : Seal Y u y}
    (h : OverRight s a b g e) {i : x ≅ x'} {f}
    (sq : e ≫ j.hom = μ.map i.hom (𝟙 _) ≫ f) :
    OverRight s (a.post i) b (g.post j) f := by
  refine ⟨h.projects, ?_⟩
  unfold Glint.post
  dsimp only
  rw [← Category.assoc,h.square,Category.assoc,sq,← Category.assoc,
    ← BiAdd.map_comp,Category.comp_id]

end P4.Dawn.Glint

namespace P6.Jazz.Terza

open Motion Exterior

variable {e : Epoch} {s t z : Finset ℝ} {q : ℝ → ℝ} {p : Motion.Place → End e.R.W.arch}
  (g : e.Grows s Docking.plate q z Docking.plate q p)
  (D : SplitZone s t z) (A : Short s)


lemma byte : Byte Grid.u (g.pull Prod.fst) D A :=
  ⟨Bgt.orb_plasma.reindex Grid.can,Bgt.orb_plasma.reindex Grid.can⟩

abbrev small : PCat (e.region s).stage := (e.plasma g.source q).obj A
abbrev large : PCat (e.region z).stage := (e.plasma g.zone q).obj (g.lift A)
abbrev pad := g.adds Motion.Place.cost D

lemma advance : Forward (e.port Bgt.orb_plasma Bgt.orb_plasma g A).hom :=
  e.port_forward ..

@[instance_reducible]
def right := Trill.right (pad g D) (X := small g A) (Z := large g A) (advance g A)

@[instance_reducible]
def left := Trill.left (pad g D) (X := small g A) (Z := large g A) (advance g A)


variable {T : Snake.Theme} (E : Era e T q)
  {h : Rise Grid.u}
  (x : (byte g D A).X.Gate E.deep h) (z' : (byte g D A).Z.Gate E.deep h)
  {ps qs u v w}
  (hp : ps = (byte g D A).X.ps) (hq : qs = (byte g D A).Z.ps)
  (hu : u = (byte g D A).X.hat E.deep h ∅)
  (hv : v = (byte g D A).Z.hat E.deep h ∅)
  (hw : w = Grid.mark (byte g D A).ht)

attribute [local irreducible] LegTwist.instPartialOrder

@[instance_reducible]
def lowIso : (byte g D A).X.hem Grid.spend E.deep ≅ Grid.upper _ (small g A) :=
  let i := asIso (E.front _ (small g A))
  i

@[instance_reducible]
def highIso : (byte g D A).Z.hem Grid.spend E.deep ≅ Grid.upper _ (large g A) :=
  let i := asIso (E.front _ (large g A))
  i


section

variable (r : D.Stitch g.zone Grid.u
    ⟨(byte g D A).X.w,ps⟩ (Grid.unit (byte g D A).ht) ⟨(byte g D A).Z.w,qs⟩)
  (pair : ∀ i a c, HEq (r.pair i (a,c)) a)

include pair

set_option maxHeartbeats 50000 in
private lemma uncorrected_r :
    Glint.OverRight ((Grid.rail.pair g.zone D).stack r)
      ((byte g D A).X.shine Grid.spend x hp hu)
      (Grid.faceAir (byte g D A).ht hw)
      ((byte g D A).Z.shine Grid.spend z' hq hv)
      (((byte g D A).unitPM Grid.spend E.deep).hom ≫ (byte g D A).cutPM Grid.spend E.deep) := by
  subst hp hq hu hv hw
  refine ⟨⟨(byte g D A).hat ..,(byte g D A).hat .., fun i => (byte g D A).hat ..⟩, ?_⟩
  exact (byte g D A).softBadge_pin x z' Grid.spend r pair


lemma over_right :
    Glint.OverRight ((Grid.rail.pair g.zone D).stack r)
      (((byte g D A).X.shine Grid.spend x hp hu).post (lowIso g D A E))
      (Grid.faceAir (byte g D A).ht hw)
      (((byte g D A).Z.shine Grid.spend z' hq hv).post (highIso g D A E))
      (right g D A) := by
  refine (uncorrected_r g D A E x z' hp hq hu hv hw r pair).post ?_
  have s := Trill.stripR (pad g D) (X := small g A) (Z := large g A) E.deep (advance g A)
    E.deep_cut
  exact s

end



section

variable (r : D.symm.Stitch g.zone Grid.u (Grid.unit (byte g D A).ht)
    ⟨(byte g D A).X.w,ps⟩ ⟨(byte g D A).Z.w,qs⟩)
  (pair : ∀ i a c, HEq (r.pair i (a,c)) c)

include pair

set_option maxHeartbeats 50000 in
private lemma uncorrected_l :
    Glint.OverLeft ((Grid.rail.pair g.zone D.symm).stack r)
      (Grid.faceAir (byte g D A).ht hw)
      ((byte g D A).X.shine Grid.spend x hp hu)
      ((byte g D A).Z.shine Grid.spend z' hq hv)
      (((byte g D A).softBraid Grid.rail _ _).hom ≫
        ((byte g D A).unitPM Grid.spend E.deep).hom ≫ (byte g D A).cutPM Grid.spend E.deep) := by
  subst hp hq hu hv hw
  refine ⟨⟨(byte g D A).hat_swap ..,(byte g D A).hat_swap ..,
    fun i => (byte g D A).hat_swap ..⟩, ?_⟩
  exact (byte g D A).softBadgeLeft_pin x z' Grid.spend r pair

lemma over_left :
    Glint.OverLeft ((Grid.rail.pair g.zone D.symm).stack r)
      (Grid.faceAir (byte g D A).ht hw)
      (((byte g D A).X.shine Grid.spend x hp hu).post (lowIso g D A E))
      (((byte g D A).Z.shine Grid.spend z' hq hv).post (highIso g D A E))
      (left g D A) := by
  refine (uncorrected_l g D A E x z' hp hq hu hv hw r pair).post ?_
  have s := Trill.stripL (pad g D) (X := small g A) (Z := large g A) E.deep (advance g A)
    E.deep_cut
  exact s

end



end P6.Jazz.Terza
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
