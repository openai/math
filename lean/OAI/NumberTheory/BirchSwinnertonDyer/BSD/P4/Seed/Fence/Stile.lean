module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fence.Fence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Loads
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.Sections

/-!
# Crossing through the fence

Produce a tame arrow between wire rectangles. After increasing
to the big rectangle, it differs from the natural map by an
arrow through the smaller sections (subtract the seam). We only
ask for this difference assertion on sensors.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fence

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive SharedCat P2 P3 P3.Odd.Trip Log
open Odd.Trip.Couple

variable {I : Type} {r : Budget I} {R : Realization} [R.World]
  (p : Nat.Primes)

section Point
variable (R) (q : Odd.Trip.Couple)

abbrev sheet (s d b : ℝ) := q.web R (track p s d) (track p 0 b)

abbrev rise (s : ℝ) {d e b y} (i : d ≤ e) (j : b ≤ y) :
    sheet R p q s d b ⟶ sheet R p q s e y :=
  (q.K R).map ((q.wx R).go (track_mono p s i)) ((q.wy R).go (track_mono p 0 j))


/-- Difference test at a sensor. -/
def Pass {s d b h y} (g : sheet R p q s d b ⟶ sheet R p q s h y)
    (E : Seam) (t : q.Sight R p) : Prop :=
  ∃ c, ∃ (i : d ≤ c) (j : b ≤ y) (i' : h ≤ c),
    ∃ D W, ∃ (e : D = shape p (track p s c) (track p 0 y)) (w : W ≤ D),
      D = W + LegTwist.pair false true E ∧
      ∃ f, (t.δ.map (rise R p q s i j) -
            t.δ.map (g ≫ rise R p q s i' le_rfl)) ≫ (t.tube e).hom =
          f ≫ (Γ (t.S.X 1)).go w

end Point

section Incidence
variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

private lemma lift_sup {X Y Z P : C} [Projective P] {s : P ⟶ Z} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : imageSubobject s ≤ imageSubobject f ⊔ imageSubobject g) :
    ∃ a b, s = a ≫ f + b ≫ g := by
  let r := biprod.desc f g
  have le : imageSubobject s ≤ imageSubobject r := h.trans (sup_le
    (by simpa [r] using imageSubobject_comp_le biprod.inl r)
    (by simpa [r] using imageSubobject_comp_le biprod.inr r))
  obtain ⟨i,hi⟩ := Projective.factors (factorThruImageSubobject s ≫ Subobject.ofLE _ _ le)
    (factorThruImageSubobject r)
  have eq : i ≫ biprod.desc f g = s := by
    simpa [r] using congrArg (· ≫ (imageSubobject r).arrow) hi
  rw [biprod.desc_eq, comp_add, ← assoc, ← assoc] at eq
  exact ⟨_,_,eq.symm⟩


private lemma partition
    {T : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {r : ChDiagram T C} {F : T ⥤ C} (e : H0 r ≅ F) {E G Q}
    (guard : IsGuard r [E,Q] G)
    {d w m : T} (hw : w ≤ d) (x : w + G.val ≤ d)
    (z : IsZero ((r.obj (d-E.val-Q.val)).homology 1)) (em : d-Q.val = m) (hm : m ≤ d)
    [Projective (F.obj w)] :
    ∃ f g, F.map (homOfLE hw) = f ≫ F.map (backStep d E) + g ≫ F.map (homOfLE hm) := by
  subst m
  let a := e.inv.app w ≫ (H0 r).map (homOfLE hw)
  have le : imageSubobject a ≤ incImage (H0 r) d G := by
    let l := e.inv.app w ≫ (H0 r).map (homOfLE (le_sub_iff_add_le.mpr x))
    have eq : a = l ≫ (H0 r).map (backStep d G) := by
      unfold l
      rw [assoc,← Functor.map_comp]
      rfl
    simp only [eq,incImage_eq]
    exact imageSubobject_comp_le ..
  have le' := le.trans (guard.incidence d 0 z)
  rw [incImage_eq,incImage_eq] at le'
  obtain ⟨f,g,s⟩ := lift_sup le'
  have h := congrArg (· ≫ e.hom.app d) s
  unfold a at h
  simp only [add_comp,assoc] at h
  erw [e.hom.naturality,e.hom.naturality,e.hom.naturality] at h
  erw [Iso.inv_hom_id_app_assoc,← assoc,← assoc] at h
  exact ⟨_,_,h⟩
end Incidence


namespace Yard
variable {q : I → Odd.Trip.Couple}

section Shoot
variable (s : Odd.Trip.Couple.Probe R r q) {D E W : OTb r Bool}

lemma shoot_add (f g : (Γ (Floor R r q)).obj D ⟶ (Γ (Floor R r q)).obj E) :
    shoot s (f + g) = shoot s f + shoot s g := by
  unfold shoot; rw [Functor.map_add, add_comp, comp_add]

lemma shoot_comp (f : (Γ (Floor R r q)).obj D ⟶ (Γ (Floor R r q)).obj E)
    (g : (Γ (Floor R r q)).obj E ⟶ (Γ (Floor R r q)).obj W) :
    shoot s (f ≫ g) = shoot s f ≫ shoot s g := by
  simp [shoot]

lemma shoot_go (h : D ≤ E) :
    shoot s ((Γ (Floor R r q)).map (homOfLE h)) =
      (Γ (s.sense.X 1)).go ((up s).monotone h) := by
  rw [shoot,s.scalarTest.naturality,Iso.inv_hom_id_assoc]
  rfl

omit [R.World] in
lemma wave_up (k : Yard r.u) :
    up s D = up s (D - k.wave.val) + LegTwist.pair false true (k.E.val s.i) := by
  have eq : (up s).lin k.wave.val = LegTwist.pair false true (k.E.val s.i) := by
    simp [up,Sonde.tw, wave, Fence.wave]; rfl
  rw [← eq, ← (up s).add, sub_add_cancel]
end Shoot


lemma wide {s d b : Ctrl r.u ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) :
    Wide (r := r) (box p s d b) (rail p s d) (rail p 0 b) :=
  ⟨rfl,by simpa,by simpa⟩

variable (r R q) (k : Yard r.u) {y : Ctrl r.u ℝ} (fits : k.Fits p y)
include fits

lemma split :
    let F := Γ (Floor R r q)
    ∃ f g, F.map (homOfLE (k.src_le p fits.le)) =
        f ≫ F.map (homOfLE (sub_le_self _ k.wave.2)) +
        g ≫ F.map (homOfLE (k.out_le p y)) := by
  obtain ⟨_,rule,x⟩ := fits.guard
  have frame := Plain.frame R r (blocks q)
  have proj : Projective ((Γ (Floor R r q)).obj (k.src p)) :=
    (loads R r q).proj (wide p k.hd k.hb)
  have := (frame.toInertia.inZero fits.wide).2
  exact partition (ΓzeroIso _) (frame.guard rule) _ x
    (CochainComplex.isZero_of_isLE _ 0 _) (k.sub_gap p y) _


omit fits in
private lemma diagram {C : Type*} [Category* C] [Preadditive C]
    {S S' O O' D D' A : C}
    {f : S' ⟶ A} {w : A ⟶ D'} {l : S' ⟶ O'}
    {a : S ⟶ D} {a' : S' ⟶ D'} {o : O ⟶ D} {o' : O' ⟶ D'}
    {s : S ⟶ S'} {z : O ⟶ O'} {d : D ⟶ D'} {g : S ⟶ O}
    (h : a' = f ≫ w + l ≫ o') (G : g ≫ z = s ≫ l)
    (x : a ≫ d = s ≫ a') (y : o ≫ d = z ≫ o') :
    (a - g ≫ o) ≫ d = (s ≫ f) ≫ w := by
  rw [sub_comp,assoc,x,y,← assoc g,G,assoc,h,comp_add,add_sub_cancel_right,assoc]

theorem stile :
    ∃ g : ∀ i, sheet R p (q i) (k.s i) (k.d i) (k.b i) ⟶
        sheet R p (q i) (k.s i) (k.h i) (y i),
      R.plot.Good r (fun i => (g i).raw.matrix) ∧
      ∀ i t, Pass R p (q i) (g i) (k.E.val i) t := by
  have hy := k.hb.trans fits.le
  have src := wide (r := r) (s := k.s) p k.hd k.hb
  have out := wide (r := r) (s := k.s) p k.hh hy
  have big := wide (r := r) (s := k.s) p (k.hd.trans k.d_big) hy
  obtain ⟨f,l,eq⟩ := k.split r R p q fits
  obtain ⟨g,ok,G⟩ := (loads R r q).pull src out l
  refine ⟨g,ok,fun i t => ?_⟩
  let s : Odd.Trip.Couple.Probe R r q := (i,p,t.n)
  let D := k.big p y
  let A := D - k.wave.val
  have w : A ≤ D := sub_le_self _ k.wave.2
  have a : k.src p ≤ D := k.src_le p fits.le
  have o : k.out p y ≤ D := k.out_le p y
  refine ⟨_,k.d_big i, fits.le i, k.h_big i,
    up s D, up s A, big.axis s, (up s).monotone w, k.wave_up s,
    (probeTube s src).hom ≫ shoot s f, ?_⟩
  have h := congrArg (shoot s) eq
  rw [shoot_add, shoot_comp, shoot_comp, shoot_go, shoot_go, shoot_go] at h

  rw [Functor.map_comp]
  exact diagram h (G s)
    (t.tube_go (src.axis s) (big.axis s) _ _ ((up s).monotone a))
    (t.tube_go (out.axis s) (big.axis s) _ _ ((up s).monotone o))

end Yard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fence
