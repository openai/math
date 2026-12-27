module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Transport.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tonic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stream
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Frozen.Fares

/-!
# Frost estimates

The arithmetic rectangle strong prices. We work in the models
(horizontal prototypes) via tethers. In particular, the price on
changes of model between pools extends:

* singleton steps to singleton plates (via crossings),
* to all plates when the widths are increased (via activation),
* to all plates (via spectator-fixed rises).

All three transfers are by priced split epis in the models
(`carry`); see `poolChange`. Thus the singleton step price +
construction of cells by reference pool imply all tether prices.
Now simply read off the arrow prices.

Also price nominal augmentation to seats.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tent
open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Seat Stem Transport P3.Stars

attribute [local instance_reducible] Aster.single

variable {C : Context} {ι : Type} {u : ι → ℝ}

section
variable {D E : Backdrop C} {P : Pool C} {p q : Packet} {Y : Primary}

abbrev restrictions (D E : Backdrop C) (p q : Packet) :
    (D.stalk p).Links (E.stalk q) :=
  fun j ↦ (payQ C).map ((D.baseFloor j p).res (E.baseFloor j q))

lemma via_fly (r : D ≤ E) (t : Contact Y.height p q)
    {h : Here C p.face} {h' : Here C q.face}
    {z : Free P (D.foot p.face)} {z' : Free P (E.foot q.face)} :
    via (D.tether Y h z) (fly r Y t) (E.tether Y h' z') =
      (D.stalk p).link (E.stalk q) P Y (restrictions D E p q) := by
  apply via_eq
  exact fly_tether r Y t h h' z z' _ (fun _ _ _ ↦ rfl)

end

variable {D E : ι → Backdrop C} {P Q : ι → Pool C}
variable {A B : ι → Plate} {x : ι → ℝ} {I : ι → Slab}

def Clear (D : ι → Backdrop C) (A : ι → Plate) (P : ι → Pool C) :=
  ∀ i, Free (P i) ((D i).foot (A i).face)

lemma exists_clear (D : ι → Backdrop C) (A : ι → Plate) :
    ∃ P, Clear D A P :=
  supply_free C (fun i ↦ ((D i).foot_finite (A i).face).countable)

lemma Clear.zone (z : Clear D A P) (a : Plate.Frozen C u A) (i) :
    FreshZone (P i) ((D i).foot (A i).face) :=
  ⟨(D i).foot_axes (a.here i), z i⟩

lemma Clear.down (z : Clear D B P) (l : ∀ i, A i ≤ B i) : Clear D A P :=
  fun i ↦ (z i).mono_right ((D i).foot_mono (l i).1)

lemma Clear.across (z : Clear D A P) (s : ∀ i, (D i).SameOff (E i) (A i).face) :
    Clear E A P :=
  fun i ↦ (s i).foot ▸ z i

variable (d : Frozen u D) (Y : Primary)

abbrev cord (a : Plate.Frozen C u A) (z : Clear D A P) (i : ι) :=
  (D i).tether Y (p := .cell (A i)) (a.here i) (z i)

include d

lemma rate_seat {a} (g : Seat.Frozen C u a) :
    Rate u (fun i ↦ (D i).seatStem (a i)) Y := by
  exact fun j _ _ ↦ d.fares.tab g j

lemma rate_cell (a : Plate.Frozen C u A) :
    Rate u (fun i ↦ (D i).stalk (.cell (A i))) Y :=
  rate_seat d Y a.seat

lemma rate_single (h : ∀ i, x i ∈ C.model.axes) (fin : (Set.range I).Finite) :
    Rate u (fun i ↦ (D i).stalk (.step (Aster.single (x i)) (I i))) Y := by
  exact fun j _ _ ↦ d.fares.step h fin j

omit d in
lemma sections {X X' : ι → QA C} {s : ι → Set ℝ} {f : ∀ i, X i ⟶ X' i}
    (k : Fare.Lift u s f) : Sections u s f := by
  obtain ⟨g,p,e,o⟩ := k
  exact ⟨g,p,o,e⟩

/-! ## Singleton step: direct test on a tether -/

section

variable (h : ∀ i, x i ∈ C.model.axes)
variable (z : ∀ i, Free (P i) ((D i).foot {x i}))

omit d in
include h in
lemma one_here (i) : Here C {x i} := by
  simpa [Here] using h i

abbrev singleCord (I : ι → Slab) (i : ι) :=
  (D i).tether Y (p := .step (Aster.single (x i)) (I i)) (one_here h i) (z i)

include h z in
lemma single_shot (I : Slab) :
    Funded u (fun i ↦ (D i).shot Y (Fare.single (x i) I) (P i)) := by
  have fin : (Set.range (fun _ : ι ↦ I)).Finite := Set.finite_range_const
  have hd i : Here C (Fare.single (x i) I).face := one_here h i
  exact fund_shot (rate_single d Y h fin)
    (fun i ↦ (D i).zone (hd i) (z i))
    (fun i ↦ (D i).alive (hd i)) _
    (fun i ↦ ((D i).hdr_anthem Y (hd i) (z i)).tight) (d.fares.hdr h Y I z)
    (fun j _ l ↦ (d.fares.lower h fin l).1)
    (fun j _ l ↦ sections (d.fares.lower h fin l).2)

lemma single_test (I : Slab) :
    ∃ a : Caps, (∀ i, ((D i).wide Y (Aster.single (x i)) I.lo).High a) ∧
      ∃ hr : ∀ i, ((D i).wide Y (Aster.single (x i)) I.hi).High a,
        Funded u (fun i ↦
          (D i).see Y (Aster.single (x i)) I I.hi (hr i) ≫
          (singleCord Y h z (fun _ ↦ I) i).hom) := by
  obtain ⟨a,k,l,r,f,g,p,q,m,n⟩ := d.fares.direct h Y I
  have w : Funded u f := ⟨Crisp.hard p,g,Crisp.hard q,n⟩
  refine ⟨a,l,r,(w.comp (single_shot d Y h z I)).congr ?_⟩
  intro i
  let s : Scene := Aster.single (x i)
  let b := Packet.step s I
  have hs : Here C b.face := one_here h i
  have e : f i ≫ (D i).preheat Y b a = (D i).baton Y s I I.hi a := m i
  change f i ≫ (D i).shot Y b (P i) = _
  rw [← marker_tether _ _ hs (z i), ← preheat_nozzle _ _ _ k, Category.assoc,
    ← Category.assoc (f i), e]
  exact baton_nozzle_assoc _ _ _ I _ (r i) _

lemma single_paid_fixed (I : Slab) :
    Paid u (singleCord Y h z (fun _ ↦ I)) := by
  have c := d.chill_single h
  obtain ⟨a,l,r,g⟩ := single_test d Y h z I
  exact ⟨c.test Y I (.const ..) l r g.price,
    g.test ((c.see Y I _ (.const ..) r).congr (fun i ↦ by
      rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]))⟩

lemma single_paid (fin : (Set.range I).Finite) : Paid u (singleCord Y h z I) := by
  apply Paid.locally
  have := fin.to_subtype
  refine (Locally.cases (Set.rangeFactorization I)).mono ?_
  rintro κ _ f ⟨b,g⟩
  have e : I ∘ f = fun _ ↦ b.val :=
    funext fun j ↦ congrArg Subtype.val (g j)
  change Paid _ (singleCord Y (D := D ∘ f) (P := P ∘ f)
    (fun j ↦ h (f j)) (fun j ↦ z (f j)) (I ∘ f))
  rw [e]
  exact single_paid_fixed (d.reindex f) Y _ _ _

end

/-! ## Singleton crossing in models -/

omit d

def One (A : ι → Plate) (x : ι → ℝ) : Prop :=
  ∀ i, (A i).face = {x i}

lemma One.mem (w : One A x) (i) : x i ∈ (A i).face := by simp [w i]

lemma One.axes (w : One A x) (a : Plate.Frozen C u A) (i) : x i ∈ C.model.axes :=
  a.here i (w.mem i)

lemma One.clear (w : One A x) (z : Clear D A P) (i) :
    Free (P i) ((D i).foot {x i}) :=
  w i ▸ z i

abbrev stepCord (a : Plate.Frozen C u A) (w : One A x) (z : Clear D A P) :=
  singleCord Y (w.axes a) (w.clear z) (fun i ↦ (A i).slab (x i))

include d

lemma paid_step (a : Plate.Frozen C u A) (w : One A x) (z : Clear D A P) :
    Paid u (stepCord Y a w z) :=
  single_paid d Y _ _ (a.slab w.mem)

lemma fund_show (a : Plate.Frozen C u A) (w : One A x) (z : Clear D A P) :
    Funded u (fun i ↦ via (stepCord Y a w z i)
      ((D i).showCell Y (thick_single_of (w i))) (cord Y a z i)) := by
  have t := rate_single d Y (w.axes a) (a.slab w.mem)
  have r := rate_cell d Y a
  let b i := Packet.step (Aster.single (x i)) ((A i).slab (x i))
  let c i := Packet.cell (A i)
  refine ⟨?_,(fun i ↦ via (cord Y a z i) ((D i).skim Y (gen_single_of (w i)))
    (stepCord Y a w z i)), ?_,fun i ↦ via_cancel _ _ ((D i).skim_show ..)⟩
  · refine (price_link P t r (fun i ↦ restrictions _ _ (b i) (c i)) ?_).congr
      (fun i ↦ (via_fly _ _).symm)
    exact fun j _ _ ↦ (d.fares.flip a w j).2
  · refine (price_link P r t (fun i ↦ restrictions _ _ (c i) (b i)) ?_).congr
      (fun i ↦ (via_fly _ _).symm)
    exact fun j _ _ ↦ (d.fares.flip a w j).1

/-! ## Plate operations in models -/

lemma dial_price {a b} (g : Seat.Frozen C u a) (h : Seat.Frozen C u b)
    (l : ∀ i, a i ≤ b i) (j) :
    Crisp u (fun i ↦ (D i).dial (a i) j (D i) (b i) j) := by
  exact d.fares.dial g h l le_rfl

lemma ascent_price {a b} (g : Seat.Frozen C u a) (h : Seat.Frozen C u b)
    (P : ι → Pool C) (l : ∀ i, a i ≤ b i) :
    Price u (fun i ↦ (D i).ascent (P i) Y (a i) (b i)) :=
  price_link P (rate_seat d Y g) (rate_seat d Y h) _ (fun j _ _ ↦ dial_price d g h l j)

lemma fund_act (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)
    (l : ∀ i, A i ≤ B i) (p : ∀ i, (D i).PaidFresh Y.height (A i) (B i)) (z : Clear D B P) :
    Funded u (fun i ↦ via (cord Y a (z.down l) i) ((D i).act Y (l i)) (cord Y b z i)) := by
  obtain ⟨R,f,t⟩ := supply_extra (z.zone b) (fun i ↦ (D i).foot_finite _)
  refine (fund_link (rate_cell d Y a) (rate_cell d Y b) t ?_ ?_
    (fun i ↦ restrictions _ _ _ _)
    (fun j _ _ ↦ dial_price d a.seat b.seat l j) ?_).congr
      (fun i ↦ (via_fly _ _).symm)
  · exact fun i ↦ ((D i).alive (p := .cell (A i)) (a.here i)).mono
      (((D i).foot_mono (l i).1).trans Set.subset_union_left)
  · exact fun i ↦ ((D i).alive (p := .cell (B i)) (b.here i)).mono Set.subset_union_left
  · exact fun _ _ l' ↦ sections (d.fares.act a b l (fun i ↦ (p i).weaken l') R f)

section
variable (e : Frozen u E) (a : Plate.Frozen C u A)
variable (r : ∀ i, D i ≤ E i) (s : ∀ i, (D i).SameOff (E i) (A i).face)
variable (z : Clear D A P)
include e

lemma fund_rise :
    Funded u (fun i ↦ via (cord Y a z i)
      (rise (r i) Y (.cell (A i))) (cord Y a (z.across s) i)) := by
  refine (fund_link (rate_cell d Y a) (rate_cell e Y a) (z.zone a)
    (fun i ↦ (D i).alive (p := .cell (A i)) (a.here i))
    (fun i ↦ ((E i).alive (p := .cell (A i)) (a.here i)).mono (s i).foot.ge)
    (fun i ↦ restrictions _ _ _ _) ?_ ?_).congr
      (fun i ↦ (via_fly _ _).symm)
  · exact fun j _ _ ↦ (d.fares.rise a e r s j).1
  · intro j _ _
    have t := sections (d.fares.rise a e r s j).2
    rw [funext (fun i ↦ (s i).foot)]
    exact t

lemma fund_inv :
    Funded u (fun i ↦ via (cord Y a (z.across s) i)
      (riseIso (r i) Y (.cell (A i)) (s i)).inv (cord Y a z i)) :=
  (fund_rise d Y e a r s z).reverse
    (fun i ↦ via_cancel _ _ (riseIso (r i) Y (.cell (A i)) (s i)).hom_inv_id)

end

/-! ## Price the changes of model -/

lemma poolChange (b : Plate.Frozen C u B) (p : Clear D B P) (q : Clear D B Q) :
    Change u (cord Y b p) (cord Y b q) := by
  obtain ⟨E,e,r,s,k⟩ := d.boost_paid b Y.height
  choose x hx using (fun i ↦ (B i).nonempty)
  let A i := Plate.single (x i) ((B i).slab (x i))
  have a : Plate.Frozen C u A :=
    .single u (fun i ↦ b.here i (hx i)) (b.slab hx)
  have l i : A i ≤ B i :=
    ⟨Finset.singleton_subset_iff.mpr (hx i),
      fun y hy ↦ by obtain rfl := Finset.mem_singleton.mp hy; exact le_rfl⟩
  have w : One A x := fun _ ↦ rfl

  have p' := p.across s
  have q' := q.across s
  have hs := (paid_step e Y a w (p'.down l)).change (paid_step e Y a w (q'.down l))
  have ha := carry hs (fund_show e Y a w _) (fund_show e Y a w _)
  have hb := carry ha (fund_act e Y a b l (fun i ↦ k i _) p')
    (fund_act e Y a b l (fun i ↦ k i _) q')
  exact carry hb (fund_inv d Y e b r s p) (fund_inv d Y e b r s q)

/-! ## Reference pool -/

omit d in
private lemma paidEq {X Z : ι → QA C} (g : (hard C).GoodObj u X) (e : ∀ i, X i = Z i) :
    Paid u (fun i ↦ eqToIso (e i)) := by
  have := funext e
  subst Z
  exact ⟨g.id,g.id⟩

lemma reference (a : Plate.Frozen C u A) :
    C.R.W.tameA.GoodObj u (fun i ↦ (D i).cellZ Y (A i)) ∧
      ∃ (P : ι → Pool C) (z : Clear D A P), Paid u (cord Y a z) := by
  let P i := (D i).reference (.cell (A i))
  have z : Clear D A P := fun i ↦ (D i).reference_free _
  have g : C.R.W.tameA.GoodObj u (fun i ↦ Splitter.ceramic (D i) Y (A i) (a.here i)) :=
    (rate_cell d Y a).reed P
  have g' := g.congr (fun i ↦ ((D i).evening Y (A i) (a.here i)).symm)
  refine ⟨g',P,z,?_⟩
  rw [show cord Y a z = fun i ↦ eqToIso ((D i).cell_evening Y (A i) (a.here i))
    from funext (fun i ↦ (D i).tether_cell Y (A i) (a.here i))]
  exact paidEq ((paysHard C).obj g') _

/-- Tether price for any choice of fresh pool at each plate. -/
lemma paid (a : Plate.Frozen C u A) (z : Clear D A P) :
    Paid u (cord Y a z) := by
  obtain ⟨Q,q,k⟩ := (reference d Y a).2
  exact k.of_change (poolChange d Y a q z)

/-! ## Plate prices -/

lemma act_price (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)
    (l : ∀ i, A i ≤ B i) :
    Price u (fun i ↦ (D i).act Y (l i)) := by
  obtain ⟨P,z⟩ := exists_clear D B
  exact lower (paid d Y a (z.down l)) (paid d Y b z)
    ((ascent_price d Y a.seat b.seat P l).congr (fun i ↦ (via_fly _ _).symm))

lemma act_funded (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)
    (l : ∀ i, A i ≤ B i) (p : ∀ i, (D i).PaidFresh Y.height (A i) (B i)) :
    Funded u (fun i ↦ (D i).act Y (l i)) := by
  obtain ⟨P,z⟩ := exists_clear D B
  exact lower_funded (paid d Y a (z.down l)) (paid d Y b z) (fund_act d Y a b l p z)

lemma rise_paid (e : Frozen u E) (a : Plate.Frozen C u A) (r : ∀ i, D i ≤ E i)
    (s : ∀ i, (D i).SameOff (E i) (A i).face) :
    Paid u (fun i ↦ riseIso (r i) Y (.cell (A i)) (s i)) := by
  obtain ⟨P,z⟩ := exists_clear D A
  have p := paid d Y a z
  have q := paid e Y a (z.across s)
  exact ⟨lower p q (fund_rise d Y e a r s z).price, lower q p (fund_inv d Y e a r s z).price⟩

lemma crossing (a : Plate.Frozen C u A) (x : ι → ℝ) (w : One A x) :
    Price u (fun i ↦ (D i).showCell Y (thick_single_of (w i))) ∧
    Price u (fun i ↦ (D i).skim Y (gen_single_of (w i))) := by
  obtain ⟨P,z⟩ := exists_clear D A
  have k := lower_funded (paid_step d Y a w z) (paid d Y a z) (fund_show d Y a w z)
  exact ⟨k.price, (k.reverse (fun i ↦ (D i).show_skim ..)).price⟩

/-! ## Nominal augmentation -/

omit d

lemma seat_cases (a : ι → Seat) :
    Locally (fun {κ} (f : κ → ι) ↦ a ∘ f = (fun _ ↦ blank) ∨ ∃ A, a ∘ f = placed ∘ A) := by
  have aux {b : Seat} : b ≠ blank → ∃ B, b = placed B := by
    cases b <;> simp
  refine (Locally.by_cases (fun i ↦ a i = blank)).mono ?_
  rintro κ _ f (h|h)
  · exact .inl (funext h)
  choose A e using (fun j ↦ aux (h j))
  exact .inr ⟨A,funext e⟩

variable {a b : ι → Seat}

lemma seat_objects (h : Seat.Frozen C u a) (P : Pool C) :
    C.R.W.tameA.GoodObj u (fun i ↦ (nominal C).seatZ Y (P.J Y) (a i)) := by
  apply TameSys.GoodObj.locally
  refine (seat_cases a).mono ?_
  rintro κ _ f r
  change C.R.W.tameA.GoodObj _ (fun j ↦ (nominal C).seatZ Y (P.J Y) ((a ∘ f) j))
  rcases r with e | ⟨A,e⟩
  · rw [e]
    exact (Pool.showsJ C Y).good.reindex (fun _ ↦ P) (.of_same_scale (.const ..) rfl)
  · have g := h.reindex f
    rw [e] at g ⊢
    exact (reference (.nominal _ C) Y (A := A) (.of_seat g)).1

lemma paid_seat (h : Seat.Frozen C u a) {R : Pool C}
    (o : ∀ i, (nominal C).Aloft R (a i)) :
    Paid u (fun i ↦ (Nominal.brace R Y).tether (o i)) := by
  apply Paid.locally
  refine (seat_cases a).mono ?_
  rintro κ _ f r
  suffices ∀ o : ∀ j, (nominal C).Aloft R ((a ∘ f) j),
    Paid (u ∘ f) (fun j ↦ (Nominal.brace R Y).tether (o j)) by exact this _
  rcases r with e | ⟨A,e⟩
  · rw [e]
    intro _
    change Paid _ (fun _ ↦ (Nominal.brace R Y).e)
    exact ⟨Crisp.hard (cold_good_const ..), Crisp.hard (cold_good_const ..)⟩
  · have g := h.reindex f
    rw [e] at g ⊢
    intro t
    exact paid (.nominal _ C) Y (A := A) (P := fun _ ↦ R) (.of_seat g) (fun j ↦ (t j).free)

variable (R S : Pool C)

lemma up (f : Seat.Frozen C u a) (g : Seat.Frozen C u b)
    (l : ∀ i, a i ≤ b i) (o : ∀ i, (nominal C).Aloft R (b i)) :
    Price u (fun i ↦ (truss R Y).up (l i)) := by
  rw [truss_eq]
  exact ((paid_seat Y f (fun i ↦ (o i).of_le (l i))).hom.comp
    ((ascent_price (.nominal _ C) Y f g (fun _ ↦ R) l).comp (paid_seat Y g o).inv)).congr
    (fun i ↦ ((Nominal.brace R Y).up_eq (l i) (o i)).symm)

lemma undo (f : Seat.Frozen C u a) (fin : (Set.range I).Finite)
    (t : ∀ i, Drop (x i) (I i) (b i) (a i))
    (s : ∀ i, (nominal C).Span R S (x i) (I i) (a i)) :
    Price u (fun i ↦ (truss R Y).undo S (x i) (I i) (b i) (a i)) := by
  rw [truss_eq]
  have g := f.drop t
  have k : Price u (fun i ↦ (nominal C).descent R Y S (x i) (I i) (b i) (a i)) := by
    apply price_link (fun _ ↦ R) (rate_seat (.nominal _ C) Y f) (rate_seat (.nominal _ C) Y g)
    exact fun j hj _ ↦ (Frozen.nominal u C).fare_reset f t fin s hj
  exact ((paid_seat Y f (fun i ↦ (s i).toAloft)).hom.comp
    (k.comp (paid_seat Y g (fun i ↦ (s i).toAloft.of_le (t i).le)).inv)).congr
    (fun i ↦ ((Nominal.brace R Y).undo_eq (t i) (s i)).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tent
