module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UltraRing

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint

/-!
# Transfer of universal tests on points + projective coordinates

This lets us spread *exact* statements in local test rings (not
just fields). A counterexample at each stage assembles into a
point over a product of local rings. Take an ultralimit, yielding
a point over another local test ring, which is now a test at the
colimit stage. Quantifier-free tests, including validity of projective
coordinates, reflect.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter
open BSD.Common

namespace BSD.FullSha.Blackboard.Scan

open Ultra

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S] {n : ℕ}

lemma exists_coords [IsLocalRing R] (x : PS.Point (Fin n) R) : ∃ a, x.Coords a := by
  obtain ⟨_,h⟩ := x.exists_inChart
  exact ⟨_,h.coords⟩

lemma exists_coord_unit [IsLocalRing R] {x : PS.Point (Fin n) R} {a} (ha : x.Coords a) :
    ∃ j, IsUnit (a j) := by
  obtain ⟨j,h⟩ := x.exists_inChart
  exact ⟨_,(ha.inChart_iff j).mp h⟩

lemma coords_iff [IsLocalRing R] {x : PS.Point (Fin n) R} {a b}
    (ha : x.Coords a) :
    x.Coords b ↔ (∃ j, IsUnit (b j)) ∧ ∀ j k, a j * b k = a k * b j := by
  refine ⟨fun hb => ⟨exists_coord_unit hb,ha.cross hb⟩,?_⟩
  rintro ⟨⟨k,hk⟩,h⟩
  obtain ⟨j,hj⟩ := exists_coord_unit ha
  obtain ⟨c,hc⟩ := hj.dvd (a := b j)
  have he (t) : b t = c * a t := by
    apply hj.mul_left_cancel
    rw [h,hc]
    ring
  rw [he,IsUnit.mul_iff] at hk
  simpa [LineMod.Frame.coord_smul, ha.frame_coord, funext he] using!
    x.coords_frame (hk.1.unit⁻¹ • ha.frame)

variable {I : Type} (u : Ultrafilter I)
variable {A : I → Type} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]

abbrev eval := Pi.evalRingHom A

lemma pi_coords (x : PS.Point (Fin n) ((i : I) → A i)) : ∃ a, x.Coords a := by
  choose v hv using fun i => exists_coords (x.map (eval i))
  let a (j : Fin n) (i : I) := v i j
  have hs : Ideal.span (Set.range a) = ⊤ := by
    have aux (i) : ∃ w : Fin n → A i, ∑ j, w j * v i j = 1 := by
      obtain ⟨j,hj⟩ := exists_coord_unit (hv i)
      exact ⟨Pi.single j (Ring.inverse (v i j)), by
        rw [Finset.sum_eq_single j,Pi.single_eq_same,Ring.inverse_mul_cancel _ hj]
        · intro k _ hne; rw [Pi.single_eq_of_ne hne,zero_mul]
        · simp⟩
    choose w hw using aux
    rw [Ideal.eq_top_iff_one]
    have : ∑ j, (fun i => w i j) * a j = 1 := by
      funext i
      simpa [a] using hw i
    rw [← this]
    exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_,rfl⟩)
  use a
  have ha := PS.Point.coords_mkPts a hs
  have : x = PS.Point.mkPts a hs := PS.Point.eq_of_detection _ _ fun _ h =>
    funext fun i => h (eval i) ((hv i).unique (ha.map (eval i)))
  exact this.symm ▸ ha

lemma eventual_truth {p : I → Prop} {q : Prop} (h : q ↔ ∀ᶠ i in u, p i) :
    ∀ᶠ i in u, q ↔ p i := by
  by_cases hq : q
  · exact (h.mp hq).mono fun _ => iff_of_true hq
  · exact (Ultrafilter.eventually_not.mpr (mt h.mpr hq)).mono fun _ => iff_of_false hq

omit [∀ i, IsLocalRing (A i)] in
lemma reflect_eq (a b : (i : I) → A i) :
    ∀ᶠ i in u, Ultra.mk u A a = Ultra.mk u A b ↔ eval i a = eval i b :=
  eventual_truth u (mk_eq _)

omit [∀ i, IsLocalRing (A i)] in
lemma reflect_unit (a : (i : I) → A i) :
    ∀ᶠ i in u, IsUnit (Ultra.mk u A a) ↔ IsUnit (eval i a) :=
  eventual_truth u (mk_unit _)

lemma reflect_coords (x : PS.Point (Fin n) ((i : I) → A i)) (b : Fin n → (i : I) → A i) :
    ∀ᶠ i in u, (x.map (Ultra.mk u A)).Coords (fun j => Ultra.mk u A (b j)) ↔
      (x.map (eval i)).Coords (fun j => eval i (b j)) := by
  obtain ⟨a,ha⟩ := pi_coords x
  filter_upwards [eventually_all.mpr fun j => reflect_unit u (b j),
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      reflect_eq u (a j * b k) (a k * b j)] with i hu he
  simp only [map_mul] at he
  rw [coords_iff (ha.map _),coords_iff (ha.map _)]
  exact and_congr (exists_congr hu) (forall_congr' fun j => forall_congr' (he j))

lemma reflect_ps (x y : PS.Point (Fin n) ((i : I) → A i)) :
    ∀ᶠ i in u, x.map (Ultra.mk u A) = y.map (Ultra.mk u A) ↔
      x.map (eval i) = y.map (eval i) := by
  obtain ⟨a,ha⟩ := pi_coords x
  have aux {S : Type} [CommRing S] (f : ((i : I) → A i) →+* S) :
      x.map f = y.map f ↔ (y.map f).Coords (f ∘ a) :=
    ⟨fun h => h ▸ ha.map f,(ha.map f).unique⟩
  filter_upwards [reflect_coords u y a] with i h
  rwa [aux,aux]

variable {G : GS O}

/-- A test on a point and tuple in each algebra. -/
structure Test (G : GS O) (n : ℕ) where
  pass : ∀ {R : Type} [CommRing R] (f : O →+* R), G.pt f → (Fin n → R) → Prop

namespace Test

variable (P : Test G n)

def Valid (i : O →+* R) : Prop :=
  ∀ {S : Type} [CommRing S] [IsLocalRing S] (j : R →+* S) (x a),
    P.pass (j.comp i) x a

lemma valid_pass {i : O →+* R} (h : P.Valid i) [IsLocalRing S]
    (j : R →+* S) {f : O →+* S} (hj : j.comp i = f) (x a) :
    P.pass f x a := by
  subst f
  exact h j x a

def after {f : O →+* R} (x : G.pt f) (a) (g : R →+* S) :=
  P.pass (g.comp f) (G.map g rfl x) (g ∘ a)

def Stable : Prop :=
  ∀ {I : Type} (u : Ultrafilter I)
    {A : I → Type} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
    {f : O →+* ((i : I) → A i)}
    (x : G.pt f) (a),
    ∀ᶠ i in u, P.after x a (Ultra.mk u A) ↔ P.after x a (eval i)

structure Failure (i : O →+* R) where
  S : Type
  [ring : CommRing S]
  [loc : IsLocalRing S]
  j : R →+* S
  x : G.pt (j.comp i)
  a : Fin n → S
  fail : ¬ P.pass _ x a

attribute [instance] Failure.ring Failure.loc

lemma spread [QuasiCompact G.scheme.hom] (hp : P.Stable)
    [Preorder I] [IsDirectedOrder I] [Nonempty I] {D : RingNet I S}
    {φ : O →+* S} (b : D.Base φ) (h : P.Valid φ) :
    ∃ t, P.Valid (b.of t) := by
  by_contra! hn
  have hf (t) : Nonempty (P.Failure (b.of t)) := by
    specialize hn t
    unfold Valid at hn
    push Not at hn
    obtain ⟨S,_,_,j,x,a,hf⟩ := hn
    exact ⟨⟨S,j,x,a,hf⟩⟩
  let e t := (hf t).some
  let A t := (e t).S
  let f t := (e t).j.comp (b.of t)
  let a : Fin n → (i : I) → A i := fun j t => (e t).a j
  obtain ⟨x,hx⟩ := G.pi_surjective_local f (fun t => (e t).x)
  let u := Ultrafilter.of (atTop (α := I))
  obtain ⟨j,hj⟩ := b.exists_ultra (l := u) (Ultrafilter.of_le _) (fun t => (e t).j)
  obtain ⟨t,ht⟩ := (hp u x a).exists
  have hlim : P.after x a (Ultra.mk u A) := P.valid_pass h j hj _ _
  apply (e t).fail
  rw [← show G.map (eval t) rfl x = (e t).x from congrFun hx t]
  exact ht.mp hlim

end Test

variable (σ : G.space ⟶ PS O (Fin n))

open MvPolynomial

def duplication (d : Fin n → MvPolynomial (Fin n) O) : Test G n where
  pass f x a :=
    PS.Point.Coords (σ.app f x) a →
    PS.Point.Coords (σ.app f ((2 : ℕ) • x)) (fun k => eval₂ f a (d k))

lemma duplication_after (d) {f : O →+* R} (x : G.pt f) (a) (g : R →+* S) :
    (duplication σ d).after x a g ↔
    ((PS.Point.map (σ.app f x) g).Coords (g ∘ a) →
      (PS.Point.map (σ.app f ((2 : ℕ) • x)) g).Coords (g ∘ fun k => eval₂ f a (d k))) := by
  simp only [Test.after, duplication]
  rw [← map_nsmul]
  have e (y : G.pt f) : σ.app (g.comp f) (G.map g rfl y) = PS.Point.map (σ.app f y) g :=
    σ.naturality g rfl y
  rw [e,e,show g ∘ (fun k => eval₂ f a (d k)) = _ from
    funext (fun k => eval₂_comp_left g f a (d k))]

lemma duplication_stable (d) : (duplication σ d).Stable := by
  intro I u A _ _ f x a
  filter_upwards [reflect_coords u (σ.app f x) a,
    reflect_coords u (σ.app f ((2 : ℕ) • x)) (fun k => eval₂ f a (d k))] with i h h'
  rw [duplication_after,duplication_after]
  exact imp_congr h h'

variable {M : Sketch O n}

lemma eq_after_iff {f : O →+* R} (x y : M.G.pt f) (g : R →+* S) [IsLocalRing S] :
    M.G.map (g := g.comp f) g rfl x = M.G.map g rfl y ↔
      (M.ps x).map g = (M.ps y).map g := by
  rw [← M.ps_map _ rfl, ← M.ps_map _ rfl]
  exact (M.sep _).eq_iff.symm


variable {g r : ℕ}

def Cut (z : Option (Fin g) → R) (e : Fin r → Prop) : Prop :=
  (∃ t, IsUnit (z t)) ∧
  ((IsUnit (z none) ∧ ∀ t, z (some t) = 0) ↔ ∃ j, e j) ∧
  ∀ j k, e j → e k → j = k

lemma cut_iff {z : Option (Fin g) → R} {z' : Option (Fin g) → S} {e e' : Fin r → Prop}
    (hu : ∀ t, IsUnit (z t) ↔ IsUnit (z' t)) (hz : ∀ t, z t = 0 ↔ z' t = 0)
    (he : ∀ j, e j ↔ e' j) :
    Cut z e ↔ Cut z' e' := by
  simp only [Cut,hu,hz,he]

variable (W : Fin r → M.G.pt (RingHom.id O)) (c : Option (Fin g) → Fin n → O)

def pins : Test M.G n where
  pass f x a := M.Coords x a →
    Cut (fun t => (f ∘ c t) ⬝ᵥ a) (fun j => x = M.G.map f rfl (W j))

lemma pins_after {f : O →+* R} (x : M.G.pt f) (a) (h : R →+* S) [IsLocalRing S] :
    (pins W c).after x a h ↔
    (((M.ps x).map h).Coords (h ∘ a) →
      Cut (fun t => h ((f ∘ c t) ⬝ᵥ a))
        (fun j => (M.ps x).map h =
          (M.ps (M.G.map (g := f) f rfl (W j))).map h)) := by
  simp only [Test.after,pins,Sketch.Coords,M.ps_map h rfl x,h.map_dotProduct,
    ← eq_after_iff, GS.map_map]
  rfl

lemma pins_stable : (pins W c).Stable := by
  intro I u A _ _ f x a
  let y (j) := M.ps (M.G.map (g := f) f rfl (W j))
  let z (t) := (f ∘ c t) ⬝ᵥ a
  filter_upwards [reflect_coords u (M.ps x) a,
    eventually_all.mpr fun t => reflect_unit u (z t),
    eventually_all.mpr fun t => reflect_eq u (z t) 0,
    eventually_all.mpr fun j => reflect_ps u (M.ps x) (y j)] with i ha hu hz he
  simp only [map_zero] at hz
  rw [pins_after,pins_after]
  exact imp_congr ha (cut_iff hu hz he)

lemma bc_bc (f : O →+* R) (h : R →+* S) :
    (M.bc f).bc h = M.bc (h.comp f) := by
  simp only [Sketch.bc]
  congr 1
  exact funext fun _ => MvPolynomial.map_map _ _ _

def AllDim (M : Sketch O n) (g : ℕ) : Prop :=
  ∀ {F : Type} [Field F] (i : O →+* F), (M.G.bc i).dim = g

lemma AllDim.bc (h : AllDim M g) (f : O →+* R) : AllDim (M.bc f) g :=
  fun i => h (i.comp f)

lemma build_pins (dim : AllDim M g) (hr : 0 < r) {f : O →+* R}
    (hv : (pins W c).Valid f) :
    Nonempty ((M.bc f).Pins g) := by
  refine ⟨{
    dim := dim.bc f
    r := r
    pos := hr
    W := fun j => M.G.map f rfl (W j)
    f := fun t => f ∘ c t
    sep := ?_
    free := fun i x a ha => (hv i x a ha).1
    cut := ?_
  }⟩
  · intro S _ _ i j k h
    obtain ⟨a,ha⟩ := M.exists_coords (M.G.map (g := i.comp f) (i.comp f) rfl (W j))
    exact (hv i _ _ ha).2.2 _ _ rfl
      ((M.G.map_map f rfl i rfl (W j)).symm.trans (h.trans (M.G.map_map f rfl i rfl (W k))))
  · intro S _ _ i x a ha
    refine (hv i x a ha).2.1.trans (exists_congr fun j => ?_)
    exact iff_of_eq (congrArg (x = ·) (M.G.map_map f rfl i rfl (W j)).symm)

lemma valid_of (f : O →+* R) (h : R →+* S) {φ : O →+* S} (e : h.comp f = φ)
    (P : (M.bc φ).Pins g)
    (v : Fin P.r → M.G.pt f) (hv : ∀ j, M.G.map h e (v j) = P.W j)
    (d : Option (Fin g) → Fin n → R) (hd : ∀ t, h ∘ d t = P.f t) :
    (pins (M := M.bc f) v d).Valid h := by
  subst φ
  intro T _ _ i x a ha
  change Cut (fun t => (i ∘ (h ∘ d t)) ⬝ᵥ a)
    (fun j => x = M.G.map (g := i.comp (h.comp f)) (i.comp h) rfl (v j))
  have he (j) : M.G.map (g := i.comp (h.comp f)) (i.comp h) rfl (v j) =
      P.atPt i j := by
    exact (M.G.map_map h rfl i rfl (v j)).symm.trans (congrArg (M.G.map i rfl) (hv j))
  simp_rw [hd,he]
  exact ⟨P.free i x a ha, P.cut i x a ha, fun j k ej ek => P.sep i (ej.symm.trans ek)⟩

variable [Preorder I] [IsDirectedOrder I] [Nonempty I] {D : RingNet I S}
  {φ : O →+* S} (b : D.Base φ)

omit [IsDirectedOrder I] [Nonempty I] in
lemma eventually_descends (D : RingNet I S) (x : S) :
    ∀ᶠ t in atTop, ∃ y, D.ι t y = x := by
  obtain ⟨t,y,rfl⟩ := D.surj x
  exact (eventually_ge_atTop t).mono fun _ h => ⟨_,D.ι_map_apply h y⟩

lemma eventually_pt (x : M.G.pt φ) :
    ∀ᶠ t in atTop, ∃ y, M.G.map _ (b.ι_of t) y = x := by
  have : Smooth M.G.space.scheme.hom := inferInstanceAs (Smooth M.G.scheme.hom)
  obtain ⟨t,y,rfl⟩ := b.exists_pt (X := M.G.space) x
  filter_upwards [eventually_ge_atTop t] with u h
  use M.G.map _ (b.map_of h) y
  rw [GS.map_map]
  change _ = M.G.map _ (b.ι_of t) y
  exact GS.map_congr _ (D.ι_map h) y

lemma spread_pins (dim : AllDim M g) (P : (M.bc φ).Pins g) :
    ∃ t, Nonempty ((M.bc (b.of t)).Pins g) := by
  obtain ⟨t,hv,hd⟩ := ((eventually_all.mpr fun j => eventually_pt (M := M) b (P.W j)).and
    (eventually_all.mpr fun s => eventually_all.mpr fun k =>
      eventually_descends D (P.f s k))).exists
  choose v hv using hv
  choose d hd using hd
  have hg : (pins (M := M.bc (b.of t)) v d).Valid (D.ι t) := valid_of (b.of t) (D.ι t) (b.ι_of t) P v hv d (fun _ => funext (hd _))
  obtain ⟨u,hu⟩ := Test.spread _ (pins_stable _ _) (D.tailBase t) hg
  use u.val
  rw [← b.map_of u.le, ← bc_bc]
  exact build_pins _ _ (dim.bc (b.of t)) P.pos hu

end BSD.FullSha.Blackboard.Scan

end OAI.NumberTheory.BirchSwinnertonDyer
