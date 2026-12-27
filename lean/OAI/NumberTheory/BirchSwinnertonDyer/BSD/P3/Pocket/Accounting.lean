module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Fold
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Continuous
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pocket: charging and completing filtrations

Using both finite filtrations:

* Row: billing, in all three diagrams simultaneously X,Y,L
  (we also recover each row on each face in the depth limit by
  exact limits + detection, as in MS).
* State filtration at a stage on a given face: Euler accounting.
* Same state filtration along a tower on one face: recover that
  term by completeness of each relative row.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM Opposite

variable {C : Type*} [Category* C] [Abelian C]

/-- Limit property of the bottom object (index infinity). -/
abbrev FullTower (X : ℕ∞ᵒᵖ ⥤ C) : Prop :=
  Filled (fun i => X.obj (op i)) (fun h => X.map (homOfLE h).op)

namespace FullTower

variable {A X Y : ℕ∞ᵒᵖ ⥤ C}

private abbrev atN (n : ℕ) := op (n : ℕ∞)
private abbrev infPt := op (⊤ : ℕ∞)
private abbrev leg (n : ℕ) : infPt ⟶ atN n := (homOfLE le_top).op

/-- Termwise short exact sequence implies extension of limit systems.
We need no acyclicity or exact-limit hypothesis, since the sequence
at infinity itself is exact (including surjectivity on the right). -/
lemma extension {i : A ⟶ X} {p : X ⟶ Y} (e : IsSES i p)
    (hA : FullTower A) (hY : FullTower Y) : FullTower X := by
  have := e.mono
  have := e.epi
  constructor <;> intro x hx
  · have k : ap (p.app infPt) x = 0 := hY.detect _ fun n => by
      rw [← ap_comp, ← p.naturality, ap_comp, hx, map_zero]
    obtain ⟨z,hz⟩ := ((e.app _).el _).mp k
    have zh : z = 0 := hA.detect _ fun n => by
      rw [← ap_eq_zero (i.app (atN n)), ← ap_comp, i.naturality, ap_comp, hz, hx]
    rw [← hz, zh, map_zero]
  obtain ⟨y,hy⟩ := hY.fill (fun n => ap (p.app (atN n)) (x n)) fun m n h => by
    rw [← ap_comp, ← p.naturality, ap_comp, hx m n h]
  obtain ⟨r,hr⟩ := surjective_ap (p.app infPt) y
  choose d hd using fun n => ((e.app _).el (x n - ap (X.map (leg n)) r)).mp (by
    rw [map_sub,← ap_comp,p.naturality,ap_comp,hr,hy,sub_self])
  obtain ⟨z,hz⟩ := hA.fill d fun m n h => injective_ap (i.app (atN m)) (by
    rw [← ap_comp,i.naturality,ap_comp,hd,map_sub,hx m n h,hd,← ap_comp,← X.map_comp]; rfl)
  exact ⟨ap (i.app infPt) z + r, fun n => by
    rw [map_add,← ap_comp,← i.naturality,ap_comp,hz,hd,sub_add_cancel]⟩

lemma kernel {K : ℕ∞ → C} {d : ∀ {a b}, a ≤ b → (K b ⟶ K a)}
    (i : ∀ a, K a ⟶ X.obj (op a)) (q : ∀ a, X.obj (op a) ⟶ Y.obj (op a))
    (e : ∀ a, IsSES (i a) (q a))
    (comm : ∀ {a b} (h : a ≤ b), d h ≫ i a = i b ≫ X.map (homOfLE h).op)
    (nat : ∀ {a b} (h : a ≤ b),
      X.map (homOfLE h).op ≫ q a = q b ≫ Y.map (homOfLE h).op)
    (hX : FullTower X) (hY : FullTower Y) : Filled K d := by
  have mono a := (e a).mono
  constructor <;> intro x hx
  · rw [← ap_eq_zero (i _)]
    exact hX.detect _ fun n => by rw [← ap_comp,← comm,ap_comp,hx,map_zero]
  obtain ⟨y,hy⟩ := hX.fill (fun n => ap (i n) (x n)) fun m n h => by
    rw [← ap_comp, ← comm, ap_comp,hx m n h]
  have fac : ap (q ⊤) y = 0 := hY.detect _ fun n => by
    rw [← ap_comp, ← nat, ap_comp,hy,← ap_comp,(e _).zero,ap_zero]
  obtain ⟨z,hz⟩ := ((e _).el _).mp fac
  exact ⟨z, fun n => injective_ap (i _) (by rw [← ap_comp,comm,ap_comp,hz,hy])⟩

lemma zero (h : IsZero X) : FullTower X := by
  have z i := (FM.isZero_iff _).mp (X.isZero_iff.mp h i)
  exact ⟨fun _ _ => z ..,fun _ _ => ⟨0,fun _ => (map_zero _).trans (z ..).symm⟩⟩

lemma of_matches {K : ℕ∞ᵒᵖ → C} {g : ∀ {i j}, (i ⟶ j) → (K i ⟶ K j)}
    (matchK : Matches X (fun _ => True) K g)
    (full : Filled (fun i => K (op i)) (fun h => g (homOfLE h).op)) :
    FullTower X := by
  obtain ⟨e,he⟩ := matchK.2
  let a i := e i trivial
  have eq {i j} (f : i ⟶ j) : X.map f ≫ (a j).hom = (a i).hom ≫ g f := he ..
  constructor <;> intro x hx
  · rw [← ap_eq_zero (a _).hom]
    exact full.detect _ fun _ => by rw [← ap_comp,← eq,ap_comp,hx,map_zero]
  obtain ⟨y,hy⟩ := full.fill (fun n => ap (a _).hom (x n))
    fun m n h => by rw [← ap_comp, ← eq, ap_comp,hx m n h]
  exact ⟨ap (a _).inv y, fun n => injective_ap (a _).hom (by
    rw [← ap_comp,eq,ap_comp,ap_inv_hom,hy])⟩

/-- Surjective legs + detection. -/
lemma of_epi [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    [PreservesLimitsOfSize.{0,0} (embedding C)]
    (epis : ∀ n : ℕ, Epi (X.map (homOfLE (le_top (a := (n : ℕ∞)))).op))
    (sep : ∀ x : El (X.obj (op ⊤)),
      (∀ n : ℕ, ap (X.map (homOfLE (le_top (a := (n : ℕ∞)))).op) x = 0) → x = 0) :
    FullTower X := by
  refine ⟨sep,fun x hx => compact_solve (fun n => X.map (leg n)) x (fun s => ?_)⟩
  obtain ⟨n,hn⟩ := s.bddAbove
  have : Epi (X.map (leg n)) := epis _
  obtain ⟨y,hy⟩ := surjective_ap (X.map (leg n)) (x n)
  refine ⟨y,fun i hi => ?_⟩
  rw [← hx i n (hn hi),← hy,← ap_comp,← X.map_comp]
  rfl

end FullTower

namespace Layered

variable {κ : Type*} [DecidableEq κ] {s : Finset κ}

lemma full {D : ℕ∞ᵒᵖ ⥤ C} {spec : κ → _}
    (h : Layered spec s D)
    (piece : ∀ a ∈ s, ∀ F, spec a F → FullTower F) : FullTower D :=
  h (fun _ => FullTower) (fun _ => FullTower.zero)
    (fun a ha _ _ _ _ _ _ _ e rec sp => FullTower.extension e (piece a ha _ sp) rec)

variable [PartialLength C]

lemma account {I : Type*} [Category* I] {D : I ⥤ C} {spec : κ → _}
    (h : Layered spec s D)
    (i : I) (price : κ → ℝ)
    (piece : ∀ a ∈ s, ∀ F, spec a F → FinLen (F.obj i) ∧ flen (F.obj i) = price a) :
    FinLen (D.obj i) ∧ flen (D.obj i) = ∑ a ∈ s, price a := by
  refine h (fun t B => FinLen (B.obj i) ∧ flen (B.obj i) = ∑ a ∈ t, price a) ?_ ?_
  · intro Z z
    have z := Z.isZero_iff.mp z i
    exact ⟨.of_isZero z,by rw [flen_of_isZero z,Finset.sum_empty]⟩
  · intro a ha t na F B G u q e ih sp
    obtain ⟨fin,eq⟩ := piece a ha F sp
    have e := (e.app i).shortExact
    refine ⟨.X₂ e fin ih.1,?_⟩
    rw [Finset.sum_insert na, ← ih.2, ← eq]
    exact flen_shortExact e fin ih.1

lemma bill {V : Finset ℝ} {D : Faces V ⥤ C} {spec : κ → _}
    (h : Layered spec s D)
    (paid : Prop) (cost : κ → ℝ)
    (piece : ∀ a ∈ s, ∀ F, spec a F → Bill paid F (cost a)) :
    Bill paid D (∑ a ∈ s, cost a) := by
  refine h (fun t B => Bill paid B (∑ a ∈ t, cost a)) ?_ ?_
  · intro Z z
    rw [Finset.sum_empty]
    exact .zero z
  · intro a ha t na F B G u q e ih sp
    rw [Finset.sum_insert na]
    exact .extension e (piece a ha F sp) ih

end Layered

end BSD.P3.Pocket

/-!
## Pocket: filtrations of the row diagrams
-/

namespace BSD.P3.Pocket.Furnace.Ready
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
  {I P κ : Type*} [LinearOrder I] [Preorder P] [LinearOrder κ]
  {V : Finset ℝ} {E : Faces V ⥤ C}
  {S : Type*} [AddCommGroup S] [Module (R C) S]
  {k : Kit I P} {r : Rack I P κ}
  {F : Furnace E S k r} (h : F.Ready) {m : Finset ℝ}

section Bill

omit [Abelian C] [PartialLength C] in
private lemma square {D : Faces V ⥤ C} {live : Faces V → Prop} {K : Faces V → C}
    {g : ∀ {s t}, (s ⟶ t) → (K s ⟶ K t)}
    {r : Finset ℝ} (eq : ∀ s, live s ↔ r ⊆ s.val)
    (spec : Matches D live K g) (good : TwoFree r K g) : TwoFree r D.obj D.map := by
  obtain ⟨-,e,nat⟩ := spec
  intro i j hij s t u w rs hi hj ht hu hw a b c d
  have bc := good i j hij s t u w rs hi hj ht hu hw a b c d
  have ls := (eq s).mpr rs
  have lt := (eq t).mpr (rs.trans a.le)
  have lu := (eq u).mpr (rs.trans b.le)
  have lw := (eq w).mpr (rs.trans (a ≫ c).le)
  have pb : IsPullback (D.map a) (D.map b) (D.map c) (D.map d) :=
    bc.toIsPullback.of_iso' (e s ls) (e t lt) (e u lu) (e w lw)
      (nat a ..).symm (nat b ..).symm (nat c ..).symm (nat d ..).symm
  have po : IsPushout (D.map a) (D.map b) (D.map c) (D.map d) :=
    bc.toIsPushout.of_iso' (e s ls) (e t lt) (e u lu) (e w lw)
      (nat a ..).symm (nat b ..).symm (nat c ..).symm (nat d ..).symm
  exact { pb, po with }

/-- Billing cells, overlap and relative rows. -/
lemma bills (p : k.Stage m) (a) :
    (∀ o, Bill (k.paid m p) (h.row p a o) (r.price V m p a)) ∧
    Bill (k.paid m p) (h.L p a) (r.price V m p a) := by
  have gr := h.grades p a
  obtain ⟨y,l⟩ := Ribbon.paired (F.tape m p a) (F.labels m p a)
    gr.inner_subset (fun f => edge F m a f) (F.grow m p a)
    (h.tapes p a) (h.growth p a) (h.row p a) (h.row_ses p a)
    (h.view p a) (h.view_onto p a) (h.view_test p a) (h.view_acts p a) (h.view_trim p a)
  suffices ∀ {D T}, T ⊆ r.keys m p a →
      Layered (Ribbon.Spec (F.tape m p a) (F.grow m p a)) T D →
      Bill (k.paid m p) D (r.price V m p a) from
    ⟨fun o => this (h.labels_sub p a o) (y o), this Finset.sdiff_subset l⟩
  intro D T sub lay
  let cost := r.cost V m p a
  have nonneg (paid : k.paid m p) z (hz : z ∈ r.keys m p a) : 0 ≤ r.weight m p a z :=
    (flen_nonneg _).trans (gr.cost paid z hz
      ⟨_,gr.cores z hz,(gr.mandatory z hz).1⟩ (Finset.Subset.refl _)).2
  have nn (paid : k.paid m p) z (hz : z ∈ r.keys m p a) : 0 ≤ cost z := by
    unfold cost Rack.cost
    split
    · exact nonneg paid z hz
    · exact le_rfl
  have le (paid : k.paid m p) : ∑ z ∈ T, cost z ≤ r.price V m p a :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun z hz _ => nn paid z hz

  refine (lay.bill _ cost ?_).mono le
  intro z hz F' spec
  have hz := sub hz
  have live := gr.live z hz
  have pay' (paid : k.paid m p) s :
      FinLen (F'.obj s) ∧ flen (F'.obj s) ≤ r.weight m p a z := by
    by_cases ls : r.core m a z ⊆ s.val
    · obtain ⟨fin,le⟩ := gr.cost paid z hz s ls
      obtain ⟨e,-⟩ := spec.2
      let iso := e s ((live s).mpr ls)
      rw [flen_iso iso]
      exact ⟨fin.iso iso.symm,le⟩
    · have zero := spec.1 s (mt (live s).mp ls)
      rw [flen_of_isZero zero]
      exact ⟨.of_isZero zero,nonneg paid z hz⟩
  exact .piece F' _ _ (gr.mandatory z hz).1
    (fun s ls => spec.1 s (mt (live s).mp ls)) (square live spec (gr.two z hz))
    (fun hp s => (pay' hp s).1) (fun hp => nn hp z hz)
    (fun hp big s => by simpa [cost,Rack.cost,big] using (pay' hp s).2)

end Bill

section Depth

variable (g : k.Legal) (a : I) (s : Faces V)
open Opposite

omit [LinearOrder I] in
private lemma depth_mono {i j} (hij : i ≤ j) : g.depth i ≤ g.depth j :=
  g.depth_mono hij

private def depthRow (o : Bool) : ℕ∞ᵒᵖ ⥤ C where
  obj i := (h.row (g.depth i.unop) a o).obj s
  map f := (h.rowDrop (depth_mono g f.unop.le) a o).app s
  map_id i := by rw [rowDrop_self]; rfl
  map_comp f f' := congr(($(
    h.rowDrop_trans (depth_mono g f'.unop.le) (depth_mono g f.unop.le) a o)).app s)

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    [PreservesLimitsOfSize.{0,0} (embedding C)]

private lemma full_depthRow (o) : FullTower (depthRow h g a s o) := by
  refine FullTower.of_epi (fun _ => inferInstanceAs (Epi ((h.rowDrop (depth_mono g le_top) a o).app s))) ?_
  refine (h.view_onto (g.depth ⊤) a o s).forall.mpr fun x hx => ?_
  refine (h.view_zero ..).mpr ?_
  intro hs
  exact h.deep _ _ _ _ fun n =>
    (h.view_zero (g.depth n) ..).mp ((h.view_drop (depth_mono g le_top) a o s x).symm.trans (hx n)) hs

/-- Completeness for the relative row at a face. -/
lemma filled_L :
    Filled (fun i => (h.L (g.depth i) a).obj s)
      (fun le => (h.Ldrop (g.depth_mono le) a).app s) :=
  FullTower.kernel (X := depthRow h g a s false) (Y := depthRow h g a s true)
    (fun i => (h.inc (g.depth i) a).app s) (fun i => (h.trim (g.depth i) a).app s)
    (fun i => (h.row_ses (g.depth i) a).app s)
    (fun le => congr(($(h.Ldrop_inc (depth_mono g le) a)).app s))
    (fun le => congr(($(h.rowDrop_trim (depth_mono g le) a)).app s))
    (full_depthRow h g a s _) (full_depthRow h g a s _)

end Depth

open Opposite
variable [Fintype I]
variable {p q : k.Stage m}

private lemma rises (le : p ≤ q) (s) :
    (h.chord q s).Rises Finset.univ (h.chord p s)
      (Submodule.inclusion (h.smaller le s)) (fun a => (h.Ldrop le a).app s) := by
  intro a _ _
  refine ⟨fun off => (off trivial).elim,fun _ x _ y hy => ?_⟩
  change El ((h.L q a).obj s) at y
  change ap ((h.inc q a).app s) y = h.tone q s a false x.val at hy
  change ap ((h.inc p a).app s) (ap ((h.Ldrop le a).app s) y) = h.tone p s a false x.val
  rw [← ap_comp, ← NatTrans.comp_app, Ldrop_inc, NatTrans.comp_app,ap_comp,hy,tone_drop]

section
-- The stage filtration works across any parameter tower, including a constant one.
variable (s : Faces V) (ps : ℕ∞ → k.Stage m) (mono : Monotone ps)

private def tower : ℕ∞ᵒᵖ ⥤ C where
  obj i := (h.D (ps i.unop)).obj s
  map f := (h.drop (mono f.unop.le)).app s
  map_id i := by rw [drop_self]; rfl
  map_comp f g := congr(($(h.drop_trans (mono g.unop.le) (mono f.unop.le))).app s)

private lemma layered :
    Layered (fun a (B : ℕ∞ᵒᵖ ⥤ C) => Matches B (fun _ => True)
      (fun i => (h.L (ps i.unop) a).obj s) (fun f => (h.Ldrop (mono f.unop.le) a).app s))
      Finset.univ (tower h s ps mono) :=
  Ribbon.fold (I := ℕ∞ᵒᵖ) (fun i => h.chord (ps i.unop) s) Finset.univ
    (fun f => Submodule.inclusion (h.smaller (mono f.unop.le) s))
    (fun f a => (h.Ldrop (mono f.unop.le) a).app s)
    (fun _ => h.chord_ready _ _)
    (fun f => rises h (mono f.unop.le) s)
    (D := tower h s ps mono)
    (fun i => h.see (ps i.unop) s) (fun _ => h.see_onto _ _)
    (fun _ x => h.see_test _ _ x)
    (fun f => h.see_drop (mono f.unop.le) s)
end

lemma account (p : k.Stage m) (s) (fin : ∀ a, FinLen ((h.L p a).obj s)) :
    FinLen ((h.D p).obj s) ∧
      flen ((h.D p).obj s) = ∑ a, flen ((h.L p a).obj s) :=
  (layered h s (fun _ => p) monotone_const).account (op ⊤) (fun a => flen ((h.L p a).obj s))
    fun a _ _ spec => by
      obtain ⟨e,-⟩ := spec.2
      let iso := e (op ⊤) trivial
      exact ⟨(fin a).iso iso.symm,flen_iso iso⟩

lemma complete [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    [PreservesLimitsOfSize.{0,0} (embedding C)] (g : k.Legal) (s) :
    Filled (fun i => (h.D (g.depth i)).obj s) (fun le => (h.drop (g.depth_mono le)).app s) :=
  (layered h s g.depth (fun _ _ le => g.depth_mono le)).full fun a _ _ spec =>
    FullTower.of_matches spec (h.filled_L g a s)

end BSD.P3.Pocket.Furnace.Ready

end OAI.NumberTheory.BirchSwinnertonDyer
