module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.ChartGAGA
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC
import Mathlib.Tactic.Abel

/-!
# Changing from a probe to projective charts

Prove algebraization of a functorial discrepancy on pairs of lifts along an
affine source covering all affine points. Uses `ChartGAGA.Theorem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {T S : Type} [CommRing T] [CommRing S]
    {X Y : Scheme.{0}} {ι : Type}
variable {g : X ⟶ PSpace ι} {p : ℕ}


private lemma in_local [IsLocalRing T] (g : X ⟶ PSpace ι) (x : Sp T ⟶ X) :
    ∃ i, In g x i := by
  obtain ⟨i,h⟩ := PSpace.exists_mem_chart (g (x (IsLocalRing.closedPoint T)))
  exact ⟨i,fun t => (((IsLocalRing.specializes_closedPoint t).map x.continuous).map
    g.continuous).mem_open (PSpace.chart i).isOpen h⟩

lemma detect (g : X ⟶ PSpace ι) (x : Sp T ⟶ X) {a b : T}
    (h : ∀ {S : Type} [CommRing S] (φ : T →+* S) (i : ι),
      In g (Sp.map φ ≫ x) i → φ a = φ b) :
    a = b := by
  apply Module.eq_of_localization_maximal
    (fun (P : Ideal T) _ => Localization.AtPrime P)
    (fun _ _ => Algebra.linearMap T _)
  intro P _
  obtain ⟨i,hi⟩ := in_local g (Sp.map (algebraMap T (Localization.AtPrime P)) ≫ x)
  exact h _ i hi

open DaggerRing in
lemma detect_weak (g : X ⟶ PSpace ι) (x : Sp T ⟶ X) (t : WC p T) {a b : T}
    (h : ∀ {S : Type} [CommRing S], WC p S → ∀ (φ : T →+* S) (i : ι),
      In g (Sp.map φ ≫ x) i → φ a = φ b) :
    a = b := by
  have := t.hausdorff
  apply ModPower.ext p
  intro n
  apply detect g (Sp.map (ModPower.mk p n) ≫ x)
  intro S _ φ i hi
  have e := h (wc p S) ((unit p S).comp (φ.comp (ModPower.mk p n))) i (by
    rw [Sp.map_comp,Category.assoc,Sp.map_comp,Category.assoc]
    exact hi.comp _)
  have e' := congrArg (Weak.reduce p ⊥ n) e
  exact congrArg (ModPower.factor p (.id S) (ModPower.nil_of_hom φ)) e'

variable {test : Tests} {B : Type} [CommRing B]

lemma pre_post (x : Sp T ⟶ Sp B) (y : Sp S ⟶ Sp B) (φ : T →+* S)
    (e : Sp.map φ ≫ x = y) :
    φ.comp (Sp.pre x) = Sp.pre y :=
  (Function.LeftInverse.injective Sp.pre_map) (by rw [Sp.map_comp,Sp.map_pre,Sp.map_pre,e])

lemma In.pull (u : Y ⟶ X) {y : Sp T ⟶ Y} {i : ι} :
    In (u ≫ g) y i ↔ In g (y ≫ u) i := Iff.rfl

lemma In.change {u : Y ⟶ X} {y z : Sp T ⟶ Y} {i : ι}
    (h : In (u ≫ g) y i) (e : y ≫ u = z ≫ u) : In (u ≫ g) z i :=
  (In.pull _).mpr (by rw [← e]; exact h)

def Local.pull (b : Local g test) (u : Y ⟶ X) : Local (u ≫ g) test where
  val t y := b.val t (y ≫ u)
  nat φ e := b.nat φ (by rw [← Category.assoc,e])

def Cocycle.pull (c : Cocycle g test) (u : Y ⟶ X) : Cocycle (u ≫ g) test where
  val t y := c.val t (y ≫ u)
  nat φ e := c.nat φ (by rw [← Category.assoc,e])
  trans t y := c.trans t (y ≫ u)

structure Global (Y : Scheme.{0}) (test : Tests) where
  val {T : Type} [CommRing T] (t : test T) (y : Sp T ⟶ Y) : T
  nat {T S : Type} [CommRing T] [CommRing S] {t : test T} {d : test S}
    {y : Sp T ⟶ Y} {z : Sp S ⟶ Y} (φ : T →+* S) :
    Sp.map φ ≫ y = z → φ (val t y) = val d z

lemma Theorem.weak_glue [Finite ι] (H : Theorem)
    (fin : DagFinite p (DaggerRing p B))
    (g : Sp B ⟶ PSpace ι) (b : Local g (WC p)) (hb : b.Compatible) :
    ∃ s : Global (Sp B) (WC p),
      ∀ {T : Type} [CommRing T] (t : WC p T) (y : Sp T ⟶ Sp B) (i : ι) hi,
        s.val t y = b.val t y i hi := by
  let u := Sp.map (DaggerRing.unit p B)
  have closed : IsClosedImmersion (prod.lift (𝟙 _) (u ≫ g)) := by
    have : IsClosedImmersion (prod.lift (𝟙 _) (u ≫ g) ≫ prod.fst) := by
      rw [prod.lift_fst]; infer_instance
    exact IsClosedImmersion.of_comp _ prod.fst
  obtain ⟨a,ha,e⟩ := (H.projective fin _ _ closed).zero (b.pull u)
    (fun t x => hb t (x ≫ u))
  obtain ⟨r,hr⟩ := H.glue _ a ha
  refine ⟨⟨fun t y => t.lift (Sp.pre y) r,?_⟩,?_⟩
  · intro T S _ _ t d y z φ hy
    have eq : φ.comp (t.lift (Sp.pre y)) = d.lift (Sp.pre z) := by
      apply d.hom_ext
      intro x
      rw [RingHom.comp_apply,WC.lift_unit,WC.lift_unit]
      exact RingHom.congr_fun (pre_post y z φ hy) _
    exact RingHom.congr_fun eq _
  · intro T _ t y i hi
    let z := Sp.map (t.lift (Sp.pre y))
    have hz : z ≫ u = y := by
      rw [show z ≫ u = _ from (Sp.map_comp _ _).symm,WC.lift_comp_unit,Sp.map_pre]
    have hi' : In (u ≫ g) z i := (In.pull _).mpr (by rwa [hz])
    have h := (e t z i hi').trans (hr trivial z i hi')
    change b.val t (z ≫ u) i _ = Sp.pre (Sp.map _) r at h
    rw [Sp.pre_map] at h
    exact h.symm.trans (by congr)

structure Discrepancy (u : Y ⟶ X) (test : Tests) where
  val {T : Type} [CommRing T] (t : test T) (y z : Sp T ⟶ Y) (e : y ≫ u = z ≫ u) : T
  nat {T S : Type} [CommRing T] [CommRing S] {t : test T} {d : test S}
    {y z : Sp T ⟶ Y} {y' z' : Sp S ⟶ Y} {e e'} (φ : T →+* S) :
    Sp.map φ ≫ y = y' → Sp.map φ ≫ z = z' →
      φ (val t y z e) = val d y' z' e'
  trans {T : Type} [CommRing T] (t : test T) (x y z : Sp T ⟶ Y)
    (e : x ≫ u = y ≫ u) (f : y ≫ u = z ≫ u) :
    val t x z (e.trans f) = val t x y e + val t y z f

structure Sections (u : Y ⟶ X) (g : X ⟶ PSpace ι) where
  lift {T : Type} [CommRing T] (x : Sp T ⟶ X) (i : ι) (hi : In g x i) : Sp T ⟶ Y
  eq {T : Type} [CommRing T] (x : Sp T ⟶ X) (i : ι) hi : lift x i hi ≫ u = x
  nat {T S : Type} [CommRing T] [CommRing S]
    {x : Sp T ⟶ X} {x' : Sp S ⟶ X} {i : ι} {hi hi'} (φ : T →+* S) :
    Sp.map φ ≫ x = x' → Sp.map φ ≫ lift x i hi = lift x' i hi'

variable {u : Y ⟶ X}

def Sections.cocycle (s : Sections u g) (c : Discrepancy u test) : Cocycle g test where
  val t x i j hi hj := c.val t _ _ ((s.eq x j hj).trans (s.eq x i hi).symm)
  nat φ e := c.nat φ (s.nat φ e) (s.nat φ e)
  trans t _ _ _ _ _ _ _ :=
    (c.trans t _ _ _ _ _).trans (add_comm ..)

private lemma pair_map (φ : T →+* S) {y z : Sp T ⟶ Y} (e : y ≫ u = z ≫ u) :
    (Sp.map φ ≫ y) ≫ u = (Sp.map φ ≫ z) ≫ u := by rw [Category.assoc,e,Category.assoc]

structure Primitive (c : Discrepancy u test) (a : Cocycle g alg)
    (r : Local (u ≫ g) test) : Prop where
  shift {T : Type} [CommRing T] (t : test T) (y : Sp T ⟶ Y) (i j : ι)
    (hi : In (u ≫ g) y i) (hj : In (u ≫ g) y j) :
    a.val trivial (y ≫ u) i j hi hj = r.val t y j hj - r.val t y i hi
  value {T : Type} [CommRing T] (t : test T) (y z : Sp T ⟶ Y) (e : y ≫ u = z ≫ u)
    (i : ι) hi ki :
    c.val t y z e = r.val t z i ki - r.val t y i hi

lemma exists_primitive (h : Comparison p g) (s : Sections u g) (c : Discrepancy u (WC p)) :
    ∃ (a : Cocycle g alg) (r : Local (u ≫ g) (WC p)), Primitive c a r := by
  obtain ⟨a,b,hb⟩ := h.one (s.cocycle c)
  refine ⟨a,⟨fun t y i hi => c.val t _ y (s.eq (y ≫ u) i hi) - b.val t (y ≫ u) i hi,?_⟩,⟨?_,?_⟩⟩
  · intro T S _ _ t d x y i hi ki φ e
    have e' : Sp.map φ ≫ x ≫ u = y ≫ u := by rw [← Category.assoc,e]
    exact (map_sub ..).trans (congrArg₂ _ (c.nat _ (s.nat _ e') e) (b.nat _ e'))
  · intro T _ t y i j hi hj
    dsimp only
    have yi := s.eq (y ≫ u) i hi
    rw [eq_sub_iff_add_eq.mpr (hb t (y ≫ u) i j hi hj).symm]
    dsimp only [Sections.cocycle]
    rw [c.trans t _ _ y ((s.eq (y ≫ u) j hj).trans yi.symm) yi]
    abel
  · intro T _ t y z e i hi ki
    dsimp only
    rw [c.trans t _ _ z ((s.eq (z ≫ u) i ki).trans e.symm) e]
    have e' : c.val t _ y (s.eq (y ≫ u) i hi) = c.val t _ y ((s.eq (z ≫ u) i ki).trans e.symm) :=
      by congr
    have e'' : b.val t (y ≫ u) i hi = b.val t (z ≫ u) i ki := by congr
    rw [e',e'']
    abel

variable [Finite ι]

/-- Over the affine probe any algebraic cocycle admits a primitive.
This in turn defines an algebraic discrepancy, by local subtraction
(the differences glue, since the primitive has prescribed jump). -/
lemma realize (H : Theorem) (u : Sp B ⟶ X) (a : Cocycle g alg) :
    ∃ (d : Discrepancy u alg) (b : Local (u ≫ g) alg), Primitive d a b := by
  obtain ⟨b,hb⟩ := H.solve _ (a.pull u)
  have pair {T : Type} [CommRing T] (y z : Sp T ⟶ Sp B) (e : y ≫ u = z ≫ u) :
      ∃ c : T, ∀ {S : Type} [CommRing S] (φ : T →+* S) (y' z' : Sp S ⟶ Sp B),
        Sp.map φ ≫ y = y' → Sp.map φ ≫ z = z' →
        ∀ (i : ι) hi ki, φ c = b.val trivial z' i ki - b.val trivial y' i hi := by
    have eq {S : Type} [CommRing S] (x : Sp S ⟶ Sp T) :
        (x ≫ y) ≫ u = (x ≫ z) ≫ u := by rw [Category.assoc,e,Category.assoc]
    let l : Local (y ≫ u ≫ g) alg := {
      val _ x i hi := b.val trivial (x ≫ z) i (((In.pull _).mp hi).change (eq x)) -
        b.val trivial (x ≫ y) i hi
      nat φ h := (map_sub ..).trans (congrArg₂ _
        (b.nat _ (by rw [← Category.assoc,h])) (b.nat _ (by rw [← Category.assoc,h]))) }
    have hl : l.Compatible := by
      intro S _ _ x i j hi hj
      dsimp only [l]
      rw [sub_eq_sub_iff_sub_eq_sub]
      let zi := ((In.pull _).mp hi).change (eq x)
      let zj := ((In.pull _).mp hj).change (eq x)
      calc
        _ = (a.pull u).val trivial (x ≫ z) j i zj zi := (hb (x ≫ z) j i zj zi).symm
        _ = (a.pull u).val trivial (x ≫ y) j i hj hi := by
          dsimp only [Cocycle.pull]
          congr 1
          exact (eq x).symm
        _ = _ := hb (x ≫ y) j i hj hi
    obtain ⟨c,hc⟩ := H.glue _ l hl
    refine ⟨c,?_⟩
    rintro S _ φ _ _ rfl rfl i hi ki
    exact (congrArg (fun m : T →+* S => m c) (Sp.pre_map φ).symm).trans
      (hc trivial _ i hi).symm
  choose d hd using @pair
  have on {T : Type} [CommRing T] (y z : Sp T ⟶ Sp B) (e : y ≫ u = z ≫ u) (i : ι)
      (hi ki) : d y z e = b.val trivial z i ki - b.val trivial y i hi :=
    hd y z e (.id _) _ _ (by simp) (by simp) i hi ki
  refine ⟨⟨fun _ => d, ?_, ?_⟩, b, ⟨fun _ => hb, fun _ => on⟩⟩
  · intro T S _ _ _ _ y z y' z' e e' φ hy hz
    apply detect (u ≫ g) y'
    intro R _ ψ i hi
    have ki := hi.change (pair_map ψ e')
    refine (hd _ _ e (ψ.comp φ) _ _ ?_ ?_ i hi ki).trans
      (hd _ _ e' ψ _ _ rfl rfl i hi ki).symm
    · rw [Sp.map_comp,Category.assoc,hy]
    · rw [Sp.map_comp,Category.assoc,hz]
  · intro T _ _ x y z e f
    apply detect (u ≫ g) x
    intro S _ φ i hi
    have hy := hi.change (pair_map φ e)
    have hz := hy.change (pair_map φ f)
    rw [map_add,hd _ _ _ _ _ _ rfl rfl i hi hz,
      hd _ _ _ _ _ _ rfl rfl i hi hy, hd _ _ _ _ _ _ rfl rfl i hy hz]
    abel

lemma algebraize (H : Theorem) (h : Comparison p g)
    (fin : DagFinite p (DaggerRing p B))
    {u : Sp B ⟶ X} (s : Sections u g) (c : Discrepancy u (WC p)) :
    ∃ (d : Discrepancy u alg) (f : Global (Sp B) (WC p)),
      ∀ {T : Type} [CommRing T] (t : WC p T)
        (y z : Sp T ⟶ Sp B) (e : y ≫ u = z ≫ u),
        c.val t y z e = d.val trivial y z e + (f.val t z - f.val t y) := by
  obtain ⟨a,r,pr⟩ := exists_primitive h s c
  obtain ⟨d,b,pb⟩ := realize H u a
  let l : Local (u ≫ g) (WC p) := {
    val t y i hi := r.val t y i hi - b.val trivial y i hi
    nat φ e := (map_sub ..).trans (congrArg₂ _ (r.nat φ e) (b.nat φ e)) }
  have hl : l.Compatible := by
    intro T _ t y i j hi hj
    dsimp only [l]
    rw [sub_eq_sub_iff_sub_eq_sub,← pr.shift,← pb.shift]
  obtain ⟨f,hf⟩ := H.weak_glue fin _ l hl
  refine ⟨d,f,?_⟩
  intro T _ t y z e
  apply detect_weak (u ≫ g) y t
  intro S _ w φ i hi
  have e' := pair_map φ e
  have ki := hi.change e'
  rw [map_add,map_sub,c.nat (d := w) (e' := e') φ rfl rfl,
    d.nat (d := trivial) (e' := e') φ rfl rfl,
    f.nat (d := w) φ rfl, f.nat (d := w) φ rfl,
    hf _ _ _ ki,hf _ _ _ hi,
    pr.value _ _ _ _ _ hi ki,pb.value _ _ _ _ _ hi ki]
  dsimp only [l]
  abel

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
