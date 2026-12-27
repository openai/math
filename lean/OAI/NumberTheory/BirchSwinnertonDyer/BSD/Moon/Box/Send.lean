module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rectify

/-!
# Čech 1-cocycles

For a cover given by one map, `Tie` specifies a section on each
pair of lifts, naturally in the test scheme. The coboundary takes
the section on the first lift minus the section on the second.
`Tie.primitive` splits cocycles by first choosing lifts at geometric
points and then applying a rectifier.
-/

/-!
## Čech 1-cocycles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate
variable {X Y Z W : Land}

/--
A Čech 1-cocycle with values in A on an étale cover f of X.
Presented as a natural section for each pair of arrows over X.
No degree constraint.
-/
structure Tie (A : Box X) (f : Y ⟶ X) where
  ap {Z : Land} (g : Z ⟶ X) (a b : Z ⟶ Y) (ha : a ≫ f = g) (hb : b ≫ f = g) : (pull g A).sec
  res {Z : Land} (g : Z ⟶ X) (a b : Z ⟶ Y) (ha hb) {W : Land} (k : W ⟶ Z) :
    (pull g A).res k (ap g a b ha hb) =
      ap (k ≫ g) (k ≫ a) (k ≫ b) (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb])
  three {Z : Land} (g : Z ⟶ X) (a b c : Z ⟶ Y) (ha hb hc) :
    ap g a b ha hb + ap g b c hb hc = ap g a c ha hc

variable {A B : Box X} {f : Y ⟶ X}

namespace Tie

@[ext]
lemma ext {t u : A.Tie f} (h : ∀ {Z} (g : Z ⟶ X) (a b : Z ⟶ Y) ha hb,
    t.ap g a b ha hb = u.ap g a b ha hb) : t = u := by
  cases t; cases u; congr; funext; exact h _ _ _ _ _

instance : Zero (A.Tie f) := ⟨{
  ap := fun _ _ _ _ _ => 0
  res := by intros; apply map_zero
  three := by intros; apply add_zero }⟩

instance : Add (A.Tie f) := ⟨fun t u => {
  ap := fun _ _ _ ha hb => t.ap _ _ _ ha hb + u.ap _ _ _ ha hb
  res := by intros; rw [map_add, t.res, u.res]
  three := by intros; rw [add_add_add_comm, t.three, u.three] }⟩

instance : Neg (A.Tie f) := ⟨fun t => {
  ap := fun _ _ _ ha hb => -t.ap _ _ _ ha hb
  res := by intros; rw [map_neg, t.res]
  three := by intros; rw [← neg_add, t.three] }⟩

@[simp]
lemma zero_ap (g : Z ⟶ X) a b ha hb : (0 : A.Tie f).ap g a b ha hb = 0 := rfl

@[simp]
lemma add_ap (t u : A.Tie f) (g : Z ⟶ X) a b ha hb :
    (t + u).ap g a b ha hb = t.ap g a b ha hb + u.ap g a b ha hb := rfl

@[simp]
lemma neg_ap (t : A.Tie f) (g : Z ⟶ X) a b ha hb :
    (-t).ap g a b ha hb = - t.ap g a b ha hb := rfl

instance : AddCommGroup (A.Tie f) where
  add_assoc := by intros; apply ext; simp [add_assoc]
  zero_add := by intros; apply ext; simp
  add_zero := by intros; apply ext; simp
  add_comm := by intros; apply ext; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by intros; apply ext; simp

@[simp]
lemma sub_ap (t u : A.Tie f) (g : Z ⟶ X) a b ha hb :
    (t - u).ap g a b ha hb = t.ap g a b ha hb - u.ap g a b ha hb := by
  simp [sub_eq_add_neg]

lemma restrict_ap (t : A.Tie f) (g : Z ⟶ X) a b ha hb
    (r : W ⟶ X) (k : W ⟶ Z) (e : k ≫ g = r) :
    A.restrict k e (t.ap g a b ha hb) =
      t.ap r (k ≫ a) (k ≫ b) (by rw [Category.assoc, ha, e]) (by rw [Category.assoc, hb, e]) := by
  cases e; exact t.res g a b ha hb k

end Tie

lemma res_restrict {g : Z ⟶ X} (a : Z ⟶ Y) (ha : a ≫ f = g) (k : W ⟶ Z) (s) :
    (pull g A).res k (A.restrict a ha s) = A.restrict (g := k ≫ g) (k ≫ a)
      (by rw [Category.assoc, ha]) s := by cases ha; rfl

namespace Tie

/-- Čech coboundaries. Sign convention: first minus second. -/
def δ (A : Box X) (f : Y ⟶ X) : (pull f A).sec →+ A.Tie f where
  toFun s := {
    ap := fun _ a b ha hb => A.restrict a ha s - A.restrict b hb s
    res := by intros; rw [map_sub, res_restrict, res_restrict]
    three := by intros; apply sub_add_sub_cancel
  }
  map_zero' := by apply ext; simp
  map_add' := by intros; apply ext; simp [add_sub_add_comm]

lemma δ_ap (s : (pull f A).sec) (g : Z ⟶ X) a b ha hb :
    (δ A f s).ap g a b ha hb = A.restrict a ha s - A.restrict b hb s := rfl

lemma δ_res (s : A.sec) : δ A f (A.res f s) = 0 := by
  apply ext; simp [δ_ap, restrict_res]

lemma ext_et (hf : Et f) {t u : A.Tie f}
    (h : ∀ {Z} (g : Z ⟶ X), Et g → ∀ (a b : Z ⟶ Y) ha hb,
      t.ap g a b ha hb = u.ap g a b ha hb) : t = u := by
  obtain ⟨P,p,q,bp⟩ := hf.ft.pb f
  refine ext (fun {Z} g a b ha hb => ?_)
  obtain ⟨k,rfl,rfl⟩ := bp.exists_lift a b (ha.trans hb.symm)
  have e : k ≫ q ≫ f = g := by rw [← Category.assoc,hb]
  rw [← t.restrict_ap _ p q bp.w rfl _ k e,
    ← u.restrict_ap _ p q bp.w rfl _ k e, h _ ((hf.bc bp).comp hf)]

lemma exact_res_delta (hf : Et f) (hs : Function.Surjective f)
    {s : (pull f A).sec} (e : δ A f s = 0) : ∃ t, A.res f t = s := by
  apply A.sec_descent hf hs s
  intro Z g a b ha hb
  exact sub_eq_zero.mp (show (δ A f s).ap _ _ _ ha hb = 0 by rw [e]; rfl)

/-- Split a Čech cocycle by a loose family.
Pointwise: choose one lift over every geometric point and evaluate
the cocycle relative to that reference. -/
lemma loose (t : A.Tie f) (hs : Function.Surjective f) :
    ∃ s : A.Loose f, ∀ {Z} (g : Z ⟶ X) (a b : Z ⟶ Y) ha hb,
      A.slide a ha s - A.slide b hb s = (t.ap g a b ha hb : A.Loose g) := by
  choose p hp using lifts_point hs
  let s : A.Loose f := fun y =>
    t.ap (f y).asArrow y.asArrow _ rfl (hp (f y)) (center y.color)
  have e {Z} (g : Z ⟶ X) (a : Z ⟶ Y) (ha : a ≫ f = g) (z) :
      A.slide a ha s z =
        t.ap (z.asArrow ≫ g) (z.asArrow ≫ a) _
          (by rw [Category.assoc, ha]) (hp (g z)) (center z.color) := by
    cases ha; rfl
  refine ⟨s, fun {Z} g a b ha hb => ?_⟩
  funext z
  rw [Pi.sub_apply, e g, e g]
  let c := center z.color
  apply sub_eq_iff_eq_add.mpr
  have h := t.three (z.asArrow ≫ g) (z.asArrow ≫ a) (z.asArrow ≫ b) _
    (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb]) (hp (g z))
  rw [← t.res _ _ _ ha hb] at h
  exact DFunLike.congr_fun h.symm c

def Degree (t : A.Tie f) (i : ℤ) : Prop :=
  ∀ {Z} (g : Z ⟶ X) a b ha hb, (pull g A).sec.Deg i (t.ap g a b ha hb)

/-- Čech acyclicity from rectification. -/
theorem primitive (t : A.Tie f) {i} (r : A.Rectifier i) (d : t.Degree i)
    (hf : Et f) (hs : Function.Surjective f) :
    ∃ s, (pull f A).sec.Deg i s ∧ δ A f s = t := by
  obtain ⟨s,e⟩ := t.loose hs
  refine ⟨_,r.deg f hf s,ext_et hf ?_⟩
  intro Z g hg a b ha hb
  rw [δ_ap, r.restrict_run _ _ hg, r.restrict_run _ _ hg, ← map_sub, e g, r.apply_sec]
  exact d g a b ha hb

end Tie
end Box
end BSD.Moon

/-!
## Operations on Čech cocycles
-/

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate
variable {X Y Z W : Land} {A B C : Box X} {f : Y ⟶ X}

namespace RawMap

/-- Apply a raw map on sections over a probe. -/
def send (u : A.raw B) (f : Y ⟶ X) : (pull f A).sec →+ (pull f B).sec where
  toFun s := ⟨fun y => u (f y) (s y), u.gl s.glPull⟩
  map_zero' := sec.ext fun y => map_zero (u (f y))
  map_add' _ _ := sec.ext fun y => map_add (u (f y)) _ _

@[simp]
lemma send_apply (u : A.raw B) (s : (pull f A).sec) (y) : u.send f s y = u (f y) (s y) := rfl

lemma send_restrict (u : A.raw B) {g : Z ⟶ X} (k : Z ⟶ Y) (h : k ≫ f = g) (s) :
    u.send g (A.restrict k h s) = B.restrict k h (u.send f s) := by cases h; rfl

variable {u : A.raw B}

lemma Closed.send_deg (h : u.Closed 0) {i} {s : (pull f A).sec} (ds : (pull f A).sec.Deg i s) :
    (pull f B).sec.Deg i (u.send f s) :=
  sec.deg_iff.mpr fun y => (h.hom _).deg₀ (sec.deg_iff.mp ds y)

lemma Closed.d_send (h : u.Closed 0) (s : (pull f A).sec) :
    (pull f B).sec.d (u.send f s) = u.send f ((pull f A).sec.d s) :=
  sec.ext fun _ => (h.hom _).d_apply₀ _

lemma Monic.send_inj (h : u.Monic) (f : Y ⟶ X) :
    Function.Injective (u.send f) :=
  fun _ _ e => sec.ext fun y => h _ (DFunLike.congr_fun e y)

end RawMap

namespace Tie

/-- Apply a raw map to a cocycle. -/
def map (u : A.raw B) : A.Tie f →+ B.Tie f where
  toFun t := {
    ap := fun _ _ _ ha hb => u.send _ (t.ap _ _ _ ha hb)
    res := by
      intros; rw [← t.res]; rfl
    three := by intros; rw [← map_add,t.three]
  }
  map_zero' := by apply ext; simp
  map_add' := by intros; apply ext; simp

lemma map_ap (u : A.raw B) (t : A.Tie f) (g : Z ⟶ X) a b ha hb :
    (map u t).ap g a b ha hb = u.send g (t.ap g a b ha hb) := rfl

lemma map_map (v : B.raw C) (u : A.raw B) (t : A.Tie f) :
    map v (map u t) = map (v.comp u) t := rfl

lemma map_δ (u : A.raw B) (s : (pull f A).sec) :
    map u (δ A f s) = δ B f (u.send f s) := by
  apply ext; simp [map_ap,δ_ap,RawMap.send_restrict]

lemma injective_map {u : A.raw B} (h : u.Monic) :
    Function.Injective (map (f := f) u) :=
  fun _ _ e => ext fun g a b ha hb => h.send_inj g (congrArg (·.ap g a b ha hb) e)

lemma lift_of_monic {u : A.raw B} (m : u.Monic) (t : B.Tie f)
    (h : ∀ {Z} (g : Z ⟶ X) a b ha hb, ∃ s, u.send g s = t.ap g a b ha hb) :
    ∃ r, map u r = t := by
  choose s e using @h
  refine ⟨⟨@s,?_,?_⟩,ext (@e)⟩
  · intro Z g a b ha hb W k
    apply m.send_inj (k ≫ g)
    change (pull g B).res k (u.send g _) = _
    rw [e,e,t.res]
  · intro Z g a b c ha hb hc
    apply m.send_inj g
    rw [map_add,e,e,e,t.three]

end Tie

variable {X' Y' : Land} {g : Y' ⟶ X'} {k : Y' ⟶ Y} {l : X' ⟶ X}

lemma restrict_pull {p : Z ⟶ X'} (a : Z ⟶ Y') (ha : a ≫ g = p)
    (s : (pull g (pull l A)).sec) :
    (pull l A).restrict a ha s = A.restrict (f := g ≫ l) (g := p ≫ l)
      a (by rw [← Category.assoc, ha]) s := by cases ha; rfl

namespace Tie

lemma after {p : Z ⟶ X'} {a : Z ⟶ Y'} (w : k ≫ f = g ≫ l) (ha : a ≫ g = p) :
    (a ≫ k) ≫ f = p ≫ l := by rw [Category.assoc,w,← Category.assoc,ha]

/-- Pull a cocycle along a square of covers. -/
def base (w : k ≫ f = g ≫ l) (t : A.Tie f) : (pull l A).Tie g where
  ap _ _ _ ha hb := t.ap _ _ _ (after w ha) (after w hb)
  res _ _ _ ha hb _ m := t.res _ _ _ (after w ha) (after w hb) m
  three _ _ _ _ ha hb hc := t.three _ _ _ _ (after w ha) (after w hb) (after w hc)

lemma base_map (w : k ≫ f = g ≫ l) (u : A.raw B) (t : A.Tie f) :
    base w (map u t) = map (rp l u) (base w t) := rfl

lemma base_δ (w : k ≫ f = g ≫ l) (s : (pull f A).sec) :
    base w (δ A f s) = δ (pull l A) g (A.restrict k w s) := by
  apply ext
  intros
  rw [δ_ap, restrict_pull, restrict_pull, restrict_comp, restrict_comp]
  rfl

end Tie
end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
