module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatchSignal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.DisplayEta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LampEta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Finite motion and displayed matrices on slots

On bright slots testing against integral matrices suffices.
The etching identity shows how motion reads after étale
clearance; the clearance remains detecting on the bright
slot. Thus for operators displaying identical matrices we
get the horizontal square there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Across

open SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C D : Type*} [Category* C] [Category* D]
  {X Y U V : T ⥤ C} {F : C ⥤ D}
  {s : Type*} {a b : T}

lemma detects_relax {u : s → Sat X Y a} (le : a ≤ b)
    (h : Detects F (fun i => (u i).relax le)) : Detects F u := by
  intro d Z f g eq
  refine h d f g (fun i => ?_)
  rw [Sat.relax_app, ← (u i).post le_rfl (homOfLE (by gcongr)),
    F.map_comp, ← Category.assoc, eq, Category.assoc]

section
variable [Abelian C] [Abelian D] [F.Additive]

lemma detects_of_back [PreservesFiniteLimits F] [Fintype s]
    (η : s → Sat X Y a) (ξ : s → Sat Y X b)
    (hcost : 0 ≤ a+b) (hreg : QSlot.Reg X ⟨a+b, hcost⟩)
    (he : ∑ i, (η i).comp (ξ i) = (Sat.id X).relax hcost) :
    Detects F η := by
  intro d K f g h
  have : Mono (((Sat.id X).relax hcost).app d _ le_rfl) := hreg.mono_map _ le_rfl
  rw [← cancel_mono (F.map (((Sat.id X).relax hcost).app d _ le_rfl)),
    ← he, Sat.sum_app, F.map_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Sat.comp_app',F.map_comp, ← Category.assoc, h, Category.assoc]

open QSlot

lemma detects_slot_back [PreservesFiniteLimits F] [Fintype s]
    (η : s → Sat X Y a) (ξ : s → Sat Y X b)
    (hcost : 0 ≤ a+b) {ps} (hreg : QSlot.Reg (QSlot X ps) ⟨a+b, hcost⟩)
    (he : ∑ i, (η i).comp (ξ i) = (Sat.id X).relax hcost) :
    Detects F (fun i => (η i).qslot ps) := by
  refine detects_of_back _ (fun i => (ξ i).qslot ps) hcost hreg ?_
  simpa only [Sat.sum_qslot, Sat.comp_qslot, Sat.relax_qslot, Sat.id_qslot] using
    congrArg (Sat.qslot · ps) he

lemma TracksSat.qslot [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {r : T → T → Prop} {m : Across.One F X Y r} {n : Across.One F U V r}
    {f : Sat X U a} {g : Sat Y V b} (h : m.TracksSat n f g) (ps qs) :
    (m.qslot ps qs).TracksSat (n.qslot ps qs) (f.qslot ps) (g.qslot qs) := by
  intro d e d' e' hd he x y
  rw [← cancel_epi (F.map ((π X ps).app d)),π_qslot_assoc,
    ← F.map_comp, Sat.π_qslot, F.map_comp, ← Category.assoc,
    h hd.top he.top x y, Category.assoc, ← π_qslot,
    ← F.map_comp_assoc, ← Sat.π_qslot, F.map_comp_assoc]

end

/-- Equation after fixing a clearance range and mapping to target category. -/
def Table [Preadditive D] {X Y Z : D} {s t : Type} [Fintype s]
    (f : X ⟶ Y) (u : s → (X ⟶ Z)) (v : t → (Y ⟶ Z))
    (A : Matrix t s ℤ) : Prop :=
  ∀ j, f ≫ v j = ∑ i, A j i • u i

lemma table_square [Preadditive D]
    {X X' Y Y' Z Z' : D} {s t s' t' : BSD.Shape}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {u : s → (X ⟶ Z)} {v : t → (Y ⟶ Z)}
    {u' : s' → (X' ⟶ Z')} {v' : t' → (Y' ⟶ Z')}
    {A : Matrix t s ℤ} {B : Matrix t' s' ℤ}
    {m : X ⟶ X'} {n : Y ⟶ Y'}
    (k : Z ⟶ Z') (e : s = s') (e' : t = t')
    (hf : Table f u v A) (hg : Table g u' v' B) (mat : HEq A B)
    (U : ∀ i, m ≫ u' (cast (congrArg Shape.Carrier e) i) = u i ≫ k)
    (V : ∀ j, n ≫ v' (cast (congrArg Shape.Carrier e') j) = v j ≫ k) :
    ∀ j, (f ≫ n) ≫ v' j = (m ≫ g) ≫ v' j := by
  subst s' t'
  cases eq_of_heq mat
  simp only [cast_eq] at U V
  intro j
  rw [Category.assoc,V,← Category.assoc,hf,Category.assoc m,hg,
    Preadditive.sum_comp,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul,U]

end BSD.P4.Across

namespace BSD.P3.Mask.Test

open P2 P4 SharedCat Patch LegTwist _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} (S : Sense R p I)
  (lit : Ready A S)


open Across


variable (U) in
omit [Finite I] [LinearOrder I] in
lemma gauges_fin : PreservesFiniteLimits (gauges U S) := ⟨fun _ _ _ => inferInstance⟩

variable (U) in
omit [Finite I] [LinearOrder I] in
lemma gauges_finc : PreservesFiniteColimits (gauges U S) := ⟨fun _ _ _ => inferInstance⟩

attribute [local instance] gauges_fin gauges_finc

abbrev skySlot (ps : List (Cut (STw p I))) (x : Wrd I)
    {k} (h : (S.basis x).Clears k) (i : x.ι) :=
  ((S.eta x).etch (canopy_buffer S) h i).qslot ps

lemma sky_eq (ps) (x : Wrd I) {k} (h : (S.basis x).Clears k) (i : x.ι) :
    skySlot S ps x h i = (S.η x ps k h i).relax ((canopy_buffer S).cost _) :=
  Sat.relax_qslot ..

variable {ps qs : List (Cut (STw p I))}
  {x x' y y' : Wrd I} {k : I → ℕ}


private lemma sky_relax {l : I → ℕ} (hx : (S.basis x).Clears k)
    (le : k ≤ l) (z : (canopy S).cost k ≤ S.net.cost l) :
    (fun i => (skySlot S ps x hx i).relax (show ((canopy S).cost k).val ≤ _ from z)) =
      S.η x ps l (hx.mono le) := by
  funext i
  rw [sky_eq,← S.relax_η _ _ _ _ _ _ le]
  exact Sat.relax_relax _ _ _

variable (U) in
private lemma sky_detect_raw (bright : S.Bright ps) (hx : (S.basis x).Clears k) :
    Detects (gauges U S) (S.η x ps k hx) := by
  obtain ⟨v,hv⟩ := (S.basis x)⁻¹.clear
  exact detects_slot_back ((S.eta x).out k hx) ((S.eta x).back v hv)
    (add_nonneg (S.net.cost k).prop (S.net.cost v).prop)
    (bright x _ ((S.fog_cost k).add (S.fog_cost v)))
    ((S.eta x).out_back ..)

variable (U) in
lemma sky_detect (bright : S.Bright ps) (hx : (S.basis x).Clears k) :
    Detects (gauges U S) (skySlot S ps x hx) := by
  obtain ⟨l,le,lower⟩ := (canopy_buffer S).absorb k
  apply detects_relax (b := (S.net.cost l).val) lower.cost
  rw [sky_relax S _ le lower.cost]
  exact sky_detect_raw U S bright _

variable {d e d' e' a b : STw p I}

variable (U) in
abbrev sky_rows (ps) {x : Wrd I} (hx : (S.basis x).Clears k)
    (h : d ≤ d') (i : x.ι) :=
  (gauges U S).map ((skySlot S ps x hx i).app d (d' + (canopy S).cost k)
    (add_le_add_left h _))

variable (U) in
lemma sky_table (bright : S.Bright ps) (hx : (S.basis x).Clears k)
    (hu : (S.basis x').Clears k)
    {f : Sat (S.slot x ps) (S.slot x' ps) a}
    {A : Matrix x'.ι x.ι ℤ}
    (display : S.Display f (A.map (Int.castRingHom _)))
    (h : d ≤ d') (hd : d + a ≤ d') :
    Table ((gauges U S).map (f.app d d' hd))
      (sky_rows U S ps hx h) (sky_rows U S ps hu (le_refl d')) A := by
  intro j
  let z := d' + (canopy S).cost k
  let c := (S.net.cost k).val
  have end1 : d' + c ≤ z := add_le_add_right (show c ≤ ((canopy S).cost k).val from (canopy_buffer S).cost k) d'
  have e₁ : a + c ≤ z - d := by
    rw [le_sub_iff_add_le', ← add_assoc]
    exact (add_le_add_left hd _).trans end1
  have e₂ : c ≤ z - d :=
    (le_sub_iff_add_le').mpr ((add_le_add_left h _).trans end1)
  have eq := congrArg (fun F => (gauges U S).map (Sat.app F d z (by simp)))
    (display.eq_relax bright hx hu e₁ e₂ j)
  simp only [Sat.relax_app, Sat.sum_app, Sat.zsmul_app, Functor.map_sum, Functor.map_zsmul] at eq
  rw [Sat.comp_app _ _ hd end1,Functor.map_comp] at eq
  simpa only [sky_rows, sky_eq,Sat.relax_app] using eq

abbrev FieldCorner := Corners (t.OMatch S)

abbrev reach (m : t.WMatch x y) (h : t.FieldCorner S ps qs d e) :=
  ((t.signal S lit m).qslot ps qs).app d e h

lemma sky_square (m : t.WMatch x y)
    (hx : (S.basis x).Clears k) (hy : (S.basis y).Clears k)
    (h : t.FieldCorner S ps qs d e)
    (top : t.FieldCorner S ps qs (d' + (canopy S).cost k) (e' + (canopy S).cost k))
    (hd : d ≤ d') (he : e ≤ e') (i : x.ι) :
    t.reach S lit m h ≫ sky_rows U S qs hy he (cast (congrArg Shape.Carrier m.ι) i) =
      sky_rows U S ps hx hd i ≫ ((t.sun S lit).qslot ps qs).app _ _ top :=
  (t.signal_etches S lit m k hx hy i).qslot ps qs h top _ _

variable {f : Sat (S.slot x ps) (S.slot x' ps) a}
    {g : Sat (S.slot y qs) (S.slot y' qs) b}

abbrev FieldSquare (m : t.WMatch x y) (m' : t.WMatch x' y')
    (f : Sat (S.slot x ps) (S.slot x' ps) a)
    (g : Sat (S.slot y qs) (S.slot y' qs) b)
    (h : t.FieldCorner S ps qs d e) (h' : t.FieldCorner S ps qs d' e')
    (hd : d + a ≤ d') (he : e + b ≤ e') :=
  (gauges U S).map (f.app d d' hd) ≫ t.reach S lit m' h' =
    t.reach S lit m h ≫ (gauges U S).map (g.app e e' he)

private lemma lifts {s t s' t' : BSD.Shape} {n : ℕ}
    {A : Matrix t s (ZMod n)} {B : Matrix t' s' (ZMod n)}
    (e : s = s') (e' : t = t') (h : HEq A B) :
    ∃ (X : Matrix t s ℤ) (Y : Matrix t' s' ℤ),
      HEq X Y ∧ A = X.map (Int.castRingHom _) ∧ B = Y.map (Int.castRingHom _) := by
  subst s' t'
  cases eq_of_heq h
  let X : Matrix t s ℤ := A.map ZMod.cast
  exact ⟨X,X,HEq.rfl,by ext; simp [X], by ext; simp [X]⟩

theorem display_square (bp : S.Bright ps) (bq : S.Bright qs)
    {M N} (df : S.Display f M) (dg : S.Display g N) (heq : HEq M N)
    (m : t.WMatch x y) (m' : t.WMatch x' y')
    (h : t.FieldCorner S ps qs d e) (h' : t.FieldCorner S ps qs d' e')
    (u : d ≤ d') (v : e ≤ e') (hd : d + a ≤ d') (he : e + b ≤ e') :
    t.FieldSquare S lit m m' f g h h' hd he := by
  obtain ⟨M,N,eQ,rfl,rfl⟩ := lifts m.ι m'.ι heq
  obtain ⟨k,hx,hx',hy,hy'⟩ : ∃ k, (S.basis x).Clears k ∧ (S.basis x').Clears k ∧
      (S.basis y).Clears k ∧ (S.basis y').Clears k := by
    obtain ⟨a,ha⟩ := (S.basis x).clear
    obtain ⟨b,hb⟩ := (S.basis x').clear
    obtain ⟨c,hc⟩ := (S.basis y).clear
    obtain ⟨z,hz⟩ := (S.basis y').clear
    refine ⟨(a ⊔ b) ⊔ (c ⊔ z),ha.mono ?_,hb.mono ?_,hc.mono ?_,hz.mono ?_⟩ <;>
      first | exact le_sup_of_le_left le_sup_left
            | exact le_sup_of_le_left le_sup_right
            | exact le_sup_of_le_right le_sup_left
            | exact le_sup_of_le_right le_sup_right
  have top : t.FieldCorner S ps qs (d' + (canopy S).cost k) (e' + (canopy S).cost k) :=
    h'.add (fun _ _ hz => (t.canopy_shift S).cost hz k)
  unfold FieldSquare
  refine sky_detect U S bq hy' _ _ _ ?_
  exact table_square _ m.ι m'.ι
    (sky_table U S bp hx hx' df u hd)
    (sky_table U S bq hy hy' dg v he) eQ
    (t.sky_square S lit m hx hy h top u v)
    (t.sky_square S lit m' hx' hy' h' top le_rfl le_rfl)

end BSD.P3.Mask.Test

end OAI.NumberTheory.BirchSwinnertonDyer
