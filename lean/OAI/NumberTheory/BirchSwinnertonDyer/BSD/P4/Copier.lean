module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Copier

Copying an urn by uniform matrices exhibiting a word as
a finite number of copies of another. The model is the
corresponding biproduct; sensor scans determined by projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Kiln
open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits Category

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

variable (ι) in
structure Copier (x y : C) where
  col : ι → (x ⟶ y)
  row : ι → (y ⟶ x)
  delta (i j) : col i ≫ row j = if i = j then 𝟙 x else 0
  total : ∑ i, row i ≫ col i = 𝟙 y

namespace Copier

variable {x y z : C} (p : Copier ι x y)

def map (F : C ⥤ D) [F.Additive] : Copier ι (F.obj x) (F.obj y) where
  col i := F.map (p.col i)
  row i := F.map (p.row i)
  delta i j := by rw [← F.map_comp, p.delta]; split <;> simp
  total := by simp only [F.map_id, ← F.map_comp, ← F.map_sum, p.total]

def bip (x : C) [HasFiniteBiproducts C] : Copier ι x (⨁ fun _ : ι => x) where
  col := biproduct.ι _
  row := biproduct.π _
  delta i j := by rw [biproduct.ι_π]; split <;> simp_all
  total := biproduct.total

include p

lemma detect {f g : z ⟶ y} (h : ∀ i, f ≫ p.row i = g ≫ p.row i) : f = g := by
  rw [← comp_id f, ← comp_id g, ← p.total, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← assoc, h, assoc]

lemma isZero : IsZero y ↔ (ι → IsZero x) := by
  constructor
  · intro h i
    rw [IsZero.iff_id_eq_zero, ← ite_eq_left (rfl : i = i) (t := 𝟙 x) (e := 0), ← p.delta,
      h.eq_of_src (p.row i) 0, comp_zero]
  · intro h
    exact (IsZero.iff_id_eq_zero y).mpr (p.detect (fun i => (h i).eq_of_tgt ..))

variable {x' y' : C} (q : Copier ι x' y')

def hom (f : x ⟶ x') : y ⟶ y' :=
  ∑ i, p.row i ≫ f ≫ q.col i

@[reassoc]
lemma col_hom (f : x ⟶ x') (j : ι) :
    p.col j ≫ p.hom q f = f ≫ q.col j := by
  rw [hom, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← assoc, p.delta, ite_eq_left rfl, id_comp]
  · exact fun i _ h => by rw [← assoc, p.delta, ite_eq_right (Ne.symm h), zero_comp]
  · simp

@[reassoc]
lemma hom_row (f : x ⟶ x') (j : ι) :
    p.hom q f ≫ q.row j = p.row j ≫ f := by
  rw [hom, Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [assoc, assoc, q.delta, ite_eq_left rfl, comp_id]
  · exact fun i _ h => by rw [assoc, assoc, q.delta, ite_eq_right h, comp_zero, comp_zero]
  · simp

def iso (e : x ≅ x') : y ≅ y' where
  hom := p.hom q e.hom
  inv := q.hom p e.inv
  hom_inv_id := p.detect fun i => by
    rw [assoc, hom_row, hom_row_assoc, e.hom_inv_id, comp_id, id_comp]
  inv_hom_id := q.detect fun i => by
    rw [assoc, hom_row, hom_row_assoc, e.inv_hom_id, comp_id, id_comp]

end Copier
end

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

namespace Copier
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {X X' : Sh I T C} {Y Y' : Sh J U D}
  (p : Copier ι X X') (q : Copier ι Y Y')

attribute [local instance] Abelian.hasFiniteBiproducts

include p in
omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma concentrated (d : T) : Concentrated X' d ↔ (ι → Concentrated X d) := by
  let H := globalComplex (C := C) T I ⋙ (evaluation _ _).obj d
  have iff (i : ℤ) : IsZero (((RΓ X').obj d).homology i) ↔
      (ι → IsZero (((RΓ X).obj d).homology i)) :=
    (p.map (H ⋙ HomologicalComplex.homologyFunctor _ _ i)).isZero
  simp only [Concentrated, inZero_iff, iff]
  exact ⟨fun h j i e => h i e j, fun h i e j => h j i e⟩

variable {F : C ⥤ D} [F.Additive] {τ : TMap T U}

/-- Copying relation of transactions. -/
structure Relation (s : Txn F τ X Y) (t : Txn F τ X' Y') : Prop where
  col (i) : s.NatRel t (p.col i) (q.col i)
  row (i) : t.NatRel s (p.row i) (q.row i)

lemma related (s : Txn F τ X Y) : ∃ t, p.Relation q s t := by
  let p' : Copier ι (Γ X ⋙ F) (Γ X' ⋙ F) :=
    p.map (sectionsFunctor I T C ⋙ (Functor.whiskeringRight _ _ _).obj F)
  let q' : Copier ι (τ.functor ⋙ Γ Y) (τ.functor ⋙ Γ Y') :=
    q.map (sectionsFunctor J U D ⋙ (Functor.whiskeringLeft _ _ _).obj τ.functor)
  let e := p'.iso q' s.iso
  refine ⟨⟨e.app, fun h => e.hom.naturality _, fun h =>
    (q.concentrated _).mpr (fun i => s.conc ((p.concentrated _).mp h i))⟩, ?_, ?_⟩
  · exact fun i d => NatTrans.congr_app (p'.col_hom q' s.iso.hom i) d
  · exact fun i d => NatTrans.congr_app (p'.hom_row q' s.iso.hom i).symm d

end

variable {P : Type*} [Category* P] [Preadditive P]

variable (P) in
def shift : (P ⥤+ P) ⥤ (Obj P ⥤ Obj P) where
  obj F := Obj.change F.obj
  map f := Obj.changeNat f.hom
  map_id _ := Obj.changeNat_id
  map_comp _ _ := Obj.changeNat_comp _ _

instance : (shift P).Additive where
  map_add := Obj.changeNat_add _ _

def atSh {C : Type*} [Category* C] (X : Sh I T C) :
    (C ⥤ C) ⥤ Sh I T C :=
  Functor.whiskeringRight (Chart I) _ _ ⋙
    Functor.whiskeringRight T _ _ ⋙
    (evaluation _ _).obj X

instance {C : Type*} [Category* C] [Preadditive C] (X : Sh I T C) :
    (atSh X).Additive := by unfold atSh; infer_instance

variable (P) in
def unit : P ⥤+ P := ⟨𝟭 P, inferInstanceAs (𝟭 P).Additive⟩

variable (ι P) in
lemma underlying [HasFiniteBiproducts P] :
    ∃ F : P ⥤+ P, Nonempty (Copier ι (𝟭 (Obj P)) (Obj.change F.obj)) := by
  obtain ⟨F, ⟨p⟩⟩ : ∃ F, Nonempty (Copier ι (unit P) F) := by
    have : HasFiniteProducts (P ⥤+ P) := ⟨by intro; infer_instance⟩
    have : HasFiniteBiproducts (P ⥤+ P) := .of_hasFiniteProducts
    exact ⟨_, ⟨bip _⟩⟩
  exact ⟨F, ⟨p.map (shift P)⟩⟩

omit [Finite I] [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] in
variable (ι) in
lemma sh [HasFiniteBiproducts P] (X : Sh I T (Obj P)) :
    ∃ F : P ⥤+ P, Nonempty (Copier ι X ((Sh.push (Obj.change F.obj)).obj X)) :=
  let ⟨F, ⟨p⟩⟩ := underlying ι P
  ⟨F, ⟨p.map (atSh X)⟩⟩

end Copier
end BSD.P4.Kiln

namespace BSD.P4.Kiln
open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits Log Short

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I] [LinearOrder I]

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {X X' : Sh I T C} {Y : Sh I T D} {F : C ⥤ D}
  (s : Txn F (.id T) X Y)

lemma noCut : s.Descends [] [] := by
  refine ⟨s, fun d => ?_⟩
  change F.map ((Γmap (𝟙 X)).app d) ≫ (s.app d).hom =
    (s.app d).hom ≫ (Γmap (𝟙 Y)).app d
  simp

lemma txn_nil : s.qslot (noCut s) = s := by
  apply Txn.ext
  intro d
  apply Iso.ext
  have h := s.qslot_π (noCut s) d
  change F.map ((Γmap (𝟙 X)).app d) ≫ _ = _ ≫ (Γmap (𝟙 Y)).app d at h
  simpa using! h

omit [AddCommGroup T] [IsOrderedAddMonoid T] [LinearOrder I] in
lemma Copier.pt [HasVectors C] (p : Copier ι X X') {x y : Pt X'} (e : x.deg = y.deg)
    (h : ∀ i, x.ap (p.row i) = y.ap (p.row i)) : x = y := by
  cases x with | mk d x =>
  cases y
  cases e
  exact Pt.mk_eq_mk.mpr ((p.map (sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj d)).detect
    (fun i => Pt.mk_eq_mk.mp (h i)))

end

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p I)

/-! ## Brush signals -/

variable {V : Set I} {x y : Wrd I}

omit [Finite I] [LinearOrder I] in
lemma silent_fee (f : Brush V x y) (p : Nat.Primes) :
    STw.ofTT p f.op.cost ≤ 0 := by simp [f.cost]

def signal (f : Brush V x y) (ps) : S.slot x ps ⟶ S.slot y ps :=
  ((f.op.eval S ps).relax (silent_fee f p)).nat

omit [Finite I] [LinearOrder I] in
lemma fits_all (f : Brush ∅ x y) (z : WZone I) : ∀ a ∈ f.op.keys, z.Fits a := by
  intro a ha
  rcases f.keys a ha with rfl|⟨_,hi,_⟩
  · simp
  · exact hi.elim

lemma signal_red (f : Brush ∅ x y) {n} (h : n ≤ S.n) (v : Pt (S.X x)) :
    ((S.red h x).pt v).ap (signal (S.withN n) f []) =
      (S.red h y).pt (v.ap (signal S f [])) := by
  symm
  refine Pt.eq_of_le ?_ rfl
  have t := S.pt_eval_red_le h (QSlot.regular_nil _) (noCut (S.red h x)) (noCut (S.red h y))
    (r := .glob) trivial (fun _ => .refl _ _) (fun _ => .refl _ _)
    (f.avail.ready _) (f.avail.ready _) (fits_all _ _) (fits_all _ _)
    (fun _ _ => rfl) (silent_fee f p) (silent_fee f p) le_rfl v
  rw [txn_nil, txn_nil] at t
  erw [signal, signal, Sat.ap_nat, Sat.ap_nat]
  exact t

/-! ## Copies at sensors -/

omit [Fintype ι] in
lemma speaks_sum {ps x y d} {K : WKey I → Prop}
    {f : ι → ((S.slot x ps).obj d ⟶ (S.slot y ps).obj d)}
    {M : ι → S.TestMat x y} (h : ∀ i, S.Speaks K (f i) (M i)) (s : Finset ι) :
    S.Speaks K (∑ i ∈ s, f i) (∑ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

abbrev BoardOne (x y : Wrd I) := Matrix y.ι x.ι ℤ

lemma quiet : S.ListensArch [] ∅ :=
  fun _ h => h.elim

def bare {M : BoardOne x y} (h : WW.Uniform x y M) : S.slot x [] ⟶ S.slot y [] :=
  signal S (.uniform ∅ M h) []

lemma speaks_bare {M : BoardOne x y} (h : WW.Uniform x y M) (d) :
    S.Speaks (WKey.InArch ∅) ((bare S h).app d) (fun _ => M.castInt _) := by
  let f := Brush.uniform ∅ M h
  have e : f.op.testMat p S.n = fun _ => M.castInt _ := by
    funext g
    change (M.castInt _).map (PadicInt.toZModPow _) = _
    ext
    simp [Matrix.castInt]
  rw [← e]
  exact (quiet S).speaks f d

variable (ι) in
structure Rack (x y : Wrd I) where
  col : ι → BoardOne x y
  row : ι → BoardOne y x
  cu (i) : WW.Uniform x y (col i)
  ru (i) : WW.Uniform y x (row i)
  delta (i j) : row j * col i = if i = j then 1 else 0
  total : ∑ i, col i * row i = 1

omit [Finite I] [LinearOrder I] [DecidableEq ι] in
lemma castInt_sum (A : Type*) [Ring A] (f : ι → BoardOne x y) :
    (∑ i, f i).castInt A = ∑ i, (f i).castInt A := by
  ext
  simp [Matrix.castInt, Matrix.sum_apply]

def Rack.picks (r : Rack ι x y) : Copier ι (S.slot x []) (S.slot y []) where
  col i := bare S (r.cu i)
  row i := bare S (r.ru i)
  delta i j := by
    refine NatTrans.ext (funext fun d => ?_)
    have h := (speaks_bare S (r.cu i) d).comp (speaks_bare S (r.ru j) d)
    split
    · exact h.eq .id (S.accurate_arch (quiet S)) (fun g _ => by
        rw [← Matrix.castInt_mul, r.delta, ite_eq_left ‹_›, Matrix.castInt_one]; rfl)
    · exact h.eq .zero (S.accurate_arch (quiet S)) (fun g _ => by
        rw [← Matrix.castInt_mul, r.delta, ite_eq_right ‹_›, Matrix.castInt_zero]; rfl)
  total := by
    refine NatTrans.ext (funext fun d => ?_)
    change ((evaluation _ _).obj d).map (∑ i, bare S (r.ru i) ≫ bare S (r.cu i)) = _
    rw [Functor.map_sum]
    exact (speaks_sum S (fun i => (speaks_bare S (r.ru i) d).comp (speaks_bare S (r.cu i) d))
      _).eq .id (S.accurate_arch (quiet S)) (fun g _ => by
        rw [Finset.sum_apply]
        simp only [← Matrix.castInt_mul]
        rw [← castInt_sum, r.total, Matrix.castInt_one]; rfl)

variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ I}
  {w v : α → Wrd I} {u : Urn R b B w} {t : Urn R b B v}

abbrev RackAll (ι : Type) [Fintype ι] [DecidableEq ι] (w v : α → Wrd I) :=
  ∀ i, Rack ι (w i) (v i)

variable {r : RackAll ι w v}

abbrev pick (r : RackAll ι w v) (s : Sonde R b B) :
    Copier ι (s.sense.X (w s.i)) (s.sense.X (v s.i)) :=
  (r s.i).picks s.sense

lemma pick_red (r : RackAll ι w v) (s : Sonde R b B) {n} (h : n ≤ s.n) (i) (x) :
    ((s.sense.red h (v s.i)).pt x).ap ((pick r (s.power n)).row i) =
      (s.sense.red h (w s.i)).pt (x.ap ((pick r s).row i)) :=
  signal_red s.sense (.uniform ∅ _ ((r s.i).ru i)) h x

/-! ## Copying urns -/

def Copy (u : Urn R b B w) (t : Urn R b B v) (r : RackAll ι w v) : Prop :=
  ∃ p : Copier ι u.X t.X, ∀ s, p.Relation (pick r s) (u.scan.test s) (t.scan.test s)

variable {X : Room R B (.ord b I)}

lemma red_pass (p : Copier ι u.X X)
    (K : Scan (.ord b I) X (fun s => s.sense.X (v s.i)))
    (e : ∀ s, p.Relation (pick r s) (u.scan.test s) (K.test s))
    (s : Sonde R b B) {n} (h : n ≤ s.n) :
    K.Red s h (s.sense.red h (v s.i)) := by
  refine ⟨fun x => (pick r (s.power n)).pt rfl (fun i => ?_)⟩
  rw [((e (s.power n)).row i).pt, pick_red, ((e s).row i).pt, (u.red s h).pt]

lemma on (r : RackAll ι w v) (p : Copier ι u.X X) (hx : IsPMat (Dial.ord b I).rays X)
    {m} (h : IsFrame m m FrameRule (RΓ X)) :
    ∃ t, Copy u t r ∧ t.Frame m := by
  choose test e using fun s => p.related (pick r s) (u.scan.test s)
  let K : Scan (.ord b I) X (fun s => s.sense.X (v s.i)) :=
    ⟨hx, fun s => s.sense.isPMat _, test⟩
  exact ⟨⟨X,K,⟨_,h⟩, fun s _ hs => red_pass p K e s hs⟩, ⟨p,e⟩, h⟩

lemma copy (r : RackAll ι w v) {m} (h : u.Frame m) :
    ∃ t, Copy u t r ∧ t.Frame m := by
  obtain ⟨F, ⟨p⟩⟩ := Copier.sh ι u.X
  exact on r p (u.scan.pm.change F.obj) (IsFrame.push _ h)

lemma Copy.pulls {β : Type} {f : β → α}
    {u' : Urn R (b.comp f) (fun i => B (f i)) (w ∘ f)}
    {t' : Urn R (b.comp f) (fun i => B (f i)) (v ∘ f)}
    (h : Copy u t r) (h' : Copy u' t' (fun i => r (f i)))
    (a : u.Pulls f .rfl u') : t.Pulls f .rfl t' := by
  obtain ⟨p,e⟩ := h
  obtain ⟨q,d⟩ := h'
  obtain ⟨g,A⟩ := a
  obtain ⟨k,l⟩ := p.related q g
  refine ⟨k, fun s x => (pick (fun i => r (f i)) s).pt rfl (fun i => ?_)⟩
  exact (((d s).row i).pt (k.pt x)).trans
    ((congrArg _ ((l.row i).pt x)).trans
      ((A s _).trans (((e _).row i).pt x).symm))

lemma paints (f : BrushAll ∅ w v) (g : u.X ⟶ t.X)
    (e : ∀ s, (u.scan.test s).NatRel (t.scan.test s) g (signal s.sense (f s.i) [])) :
    u.Paints t Panel.safe_nil f := by
  refine ⟨openOn_empty _ _ _, fun x => ?_⟩
  change (u.scan.rig x).Lift (t.scan.rig x) _
  exact ⟨(Γmap g).app x, (Rig.ap_eq_iff ..).mpr (funext fun s => e s x)⟩

lemma Copy.col (h : Copy u t r) (j) :
    u.Slip t Panel.safe_nil (fun i => (r i).col j) :=
  let ⟨p,e⟩ := h
  (paints (fun i => .uniform ∅ _ ((r i).cu j)) (p.col j) (fun s => (e s).col j)).shade

lemma Copy.row (h : Copy u t r) (j) :
    t.Slip u Panel.safe_nil (fun i => (r i).row j) :=
  let ⟨p,e⟩ := h
  (paints (fun i => .uniform ∅ _ ((r i).ru j)) (p.row j) (fun s => (e s).row j)).shade

end BSD.P4.Kiln

/-!
# Copying preserves purity

The copying coinduction uses a rack whose injections and projections are
uniform with controlled entries. Bleaching preserves these hypotheses,
and lifts on a copied urn are detected by composing with the injections.
Two instances: a weave, and copying the unit into a scalar of fixed size.
-/

namespace BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
  {b : Budget α} {B : α → AxBlock ℝ I}
  {w v : α → Wrd I}
  {k l : Letter → ℝ}
  {u : Urn R b B w} {t : Urn R b B v}

namespace Kiln
open Urn

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Finite I] [LinearOrder I] in section

def Rack.bleach {y z : Wrd I} (r : Rack ι y z) (x : I) (c : ℝ) :
    Rack ι (y.bleach x c) (z.bleach x c) where
  col := r.col
  row := r.row
  cu j := (r.cu j).bleach x c
  ru j := (r.ru j).bleach x c
  delta := r.delta
  total := r.total

abbrev RackAll.col (r : RackAll ι w v) (j : ι) : Board w v := fun i => (r i).col j
abbrev RackAll.row (r : RackAll ι w v) (j : ι) : Board v w := fun i => (r i).row j

/-- Controlled copying data. Permutation is automatic with a
nonempty index. -/
structure Tray (r : RackAll ι w v) : Prop where
  perm (i : α) : (w i).atoms.Perm (v i).atoms
  col (j) : BoxMat (r.col j)
  row (j) : BoxMat (r.row j)

variable {r : RackAll ι w v}

lemma Tray.pull (h : Tray r) {β} (f : β → α) :
    Tray (w := w ∘ f) (v := v ∘ f) (fun i => r (f i)) :=
  ⟨fun i => h.perm (f i), fun j => (h.col j).reindex f, fun j => (h.row j).reindex f⟩

abbrev RackAll.bleach (r : RackAll ι w v) (x : I) (c : α → ℝ) :
    RackAll ι (faded w x c) (faded v x c) := fun i => (r i).bleach x (c i)

lemma Tray.bleach (h : Tray r) (x c) : Tray (r.bleach x c) :=
  ⟨fun i => ((WW.Uniform.zero (h.perm i)).bleach x (c i)).perm, h.col, h.row⟩

lemma Rack.complete {y z : Wrd I} (r : Rack ι y z) (p : Nat.Primes) :
    ∑ j, (r.col j).castInt ℤ_[p] * (r.row j).castInt ℤ_[p] = 1 := by
  simp only [← Matrix.castInt_mul]
  rw [← castInt_sum, r.total, Matrix.castInt_one]

end

namespace Copy

variable {r : RackAll ι w v} {z} {a : Urn R b B z}
  (h : Copy u t r) {P : Panel b I}

include h

lemma onCol (hp : P.Safe) (j) : u.Slip t hp (r.col j) :=
  (((h.col j).paints (fun i => (r i).cu j)).on hp).shade

lemma onRow (hp : P.Safe) (j) : t.Slip u hp (r.row j) :=
  (((h.row j).paints (fun i => (r i).ru j)).on hp).shade

lemma ofCol {hp : P.Safe} {M : Ballot v z}
    (k : ∀ j, u.Shade a hp
      (fun i p g => M i p g * ((r i).col j).castInt _)) :
    t.Shade a hp M :=
  (Shade.sum (fun j => (k j).mul (h.onRow hp j))).congr (fun i p g => by
    simp only [Finset.sum_apply, Matrix.mul_assoc]
    erw [← Matrix.mul_sum, (r i).complete, Matrix.mul_one])

lemma ofRow {hp : P.Safe} {M : Ballot z v}
    (k : ∀ j, a.Shade u hp
      (fun i p g => ((r i).row j).castInt _ * M i p g)) :
    a.Shade t hp M :=
  (Shade.sum (fun j => Shade.mul (h.onCol hp j) (k j))).congr (fun i p g => by
    simp only [Finset.sum_apply, ← Matrix.mul_assoc]
    erw [← Matrix.sum_mul, (r i).complete, Matrix.one_mul])

lemma uniformOut (d : Tray r) (hv : WrdCtrl b.u v)
    (g : u.Uniform a) : t.Uniform a := by
  intro F e hb
  obtain ⟨_,bound⟩ := hv.card_le
  exact Slip.paints (h.ofCol (fun j =>
    (g.slip _ (fun i => (e i).mul ((r i).cu j)) (hb.mul (d.col j) bound)).congr
      (fun _ _ _ => Matrix.castInt_mul _ _ _))) e

lemma uniformIn (d : Tray r) (hv : WrdCtrl b.u v)
    (g : a.Uniform u) : a.Uniform t := by
  intro F e hb
  obtain ⟨_,bound⟩ := hv.card_le
  exact Slip.paints (h.ofRow (fun j =>
    (g.slip _ (fun i => ((r i).ru j).mul (e i)) ((d.row j).mul hb bound)).congr
      (fun _ _ _ => Matrix.castInt_mul _ _ _))) e

variable {x : I} {c : α → ℝ} {s : Cut (Ctrl b.u ℝ)}
  {u' : Urn R b B (faded w x c)} {t' : Urn R b B (faded v x c)}

lemma bleaches (g : u.Bleaches x c s u') (d : Copy u' t' (r.bleach x c)) :
    t.Bleaches x c s t' :=
  Tints.of_both
    (Paints.of_shade g.active (h.ofCol fun j =>
      (Shade.mul (d.onCol _ j) g.hom.shade).congr
        (fun i _ _ => ((r i).cu j).bleachMat _ _ _ _)))
    (Paints.of_shade g.active (d.ofCol fun j =>
      (Shade.mul (h.onCol _ j) g.inv.shade).congr
        (fun i _ _ => ((r i).cu j).bleachMat _ _ _ _)))

end Copy

variable (ι R I) in
def Copied (k : Letter → ℝ) : Urn.Pred R I :=
  fun _ b B v t => ∃ hv : WrdCtrl b.u v, t.Frame (hv.tab k) ∧
    ∃ (w : _ → Wrd I) (u : Urn R b B w) (r : RackAll ι w v), u.Pure k ∧ Tray r ∧ Copy u t r

variable {r : RackAll ι w v}

lemma exists_copied (hu : u.Pure k) (d : Tray r) (hv : WrdCtrl b.u v) :
    ∃ t, Copied R I ι k t ∧ Copy u t r := by
  obtain ⟨_,h,fr⟩ := copy r hu.frame
  rw [hu.ctrl.tab_perm k hv d.perm] at fr
  exact ⟨_, ⟨hv,fr,_,_,_,hu,d,h⟩, h⟩

lemma copied_post : (Copied R I ι k).Post k := by
  rintro _ _ _ _ _ ⟨hv,fr,_,_,_,hu,d,h⟩
  refine ⟨hv,fr,?_,?_,?_⟩
  · intro hs
    have g := hu.scalar (fun i => (d.perm i).length_eq.trans (hs i))
    exact ⟨h.uniformOut d hv g.1, h.uniformIn d hv g.2⟩
  · intro _ f
    obtain ⟨_,p,g⟩ := hu.pull f
    obtain ⟨_,q,m⟩ := exists_copied p (d.pull f) (hv.comp f)
    exact ⟨_,q,h.pulls m g⟩
  · intro x c hc hh s hs
    obtain ⟨_,p,g⟩ := hu.bleachHit x hc (fun i => (WW.hit_perm (d.perm i)).mpr (hh i)) hs
    obtain ⟨_,q,m⟩ := exists_copied p (d.bleach x c) (hv.erase _)
    exact ⟨_,q,h.bleaches g m⟩

lemma pure_copy (hu : u.Pure k) (d : Tray r) (hv : WrdCtrl b.u v) :
    ∃ t : Urn R b B v, t.Pure k :=
  let ⟨_,q,_⟩ := exists_copied hu d hv
  ⟨_, _, copied_post,q⟩

omit [Finite I] [LinearOrder I] in section

def thread {y z : Wrd I} (e : WW.Weave y z) : Rack Unit y z where
  col _ := e.mat
  row _ := e.symm.mat
  cu _ := e.uniform
  ru _ := e.symm.uniform
  delta := by rintro ⟨⟩ ⟨⟩; simp
  total := by simp

lemma tray_thread (e : ∀ i, WW.Weave (w i) (v i)) :
    Tray (fun i => thread (e i)) :=
  ⟨fun i => (e i).uniform.perm, fun _ => .weave _, fun _ => .weave (fun i => (e i).symm)⟩

open scoped _root_.Matrix

def towerCol {y : Wrd I} (e : y.ι ≃ ι) (j : ι) : BoardOne 1 y :=
  Matrix.of (fun a _ => if e a = j then 1 else 0)

def tower {y : Wrd I} (hy : y.length = 0) (e : y.ι ≃ ι) : Rack ι 1 y where
  col := towerCol e
  row j := (towerCol e j)ᵀ
  cu _ := WW.Uniform.scalar rfl hy _
  ru _ := WW.Uniform.scalar hy rfl _
  delta i j := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    split <;> simp_all [towerCol, eq_comm]
  total := by
    ext a b
    have : Unique (1 : Wrd I).ι := inferInstanceAs (Unique Unit)
    simp [towerCol, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

lemma tray_tower (hs : Cold v) (e : ∀ i, (v i).ι ≃ ι) :
    Tray (fun i => tower (hs i) (e i)) := by
  have m (j : ι) : BoxMat (fun i => towerCol (e i) j) := by
    refine ⟨1,fun i a k => ?_⟩
    simp only [towerCol, Matrix.of_apply]
    split <;> simp
  exact ⟨fun i => (WW.Uniform.scalar rfl (hs i) 0).perm, m, fun j => (m j).transpose⟩

end

lemma tower_pure (hs : Cold v) (hv : WrdCtrl b.u v) (e : ∀ i, (v i).ι ≃ ι) :
    ∃ t : Urn R b B v, t.Pure k :=
  pure_copy (Plain.pure R b B k) (tray_tower hs e) hv

end Kiln
open Kiln

namespace Urn.Pure

theorem exists_weave_impl (hu : u.Pure k) (hv : WrdCtrl b.u v)
    (e : ∀ i, WW.Weave (w i) (v i)) :
    ∃ t : Urn R b B v, t.Pure k :=
  pure_copy hu (tray_thread e) hv

theorem of_scalar_impl (R : Realization) [R.World] (B : α → AxBlock ℝ I)
    (k : Letter → ℝ) (hw : WrdCtrl b.u w) (hs : ∀ i, (w i).length = 0) :
    ∃ u : Urn R b B w, u.Pure k := by
  obtain ⟨N,h⟩ := hw.card_le
  refine of_cover R hw (fun n : Fin (N+1) => {i | Fintype.card (w i).ι = n.val})
    (fun i => ⟨⟨_, Nat.lt_succ_of_le (h i)⟩, rfl⟩) (fun n => ?_)
  exact tower_pure (ι := Fin n.val) (fun i => hs i) (hw.comp _)
    (fun i => Fintype.equivFinOfCardEq i.property)

end Urn.Pure
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
