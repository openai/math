module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Passage.Passage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Layout.Reads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Cech
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Cup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.CrossZip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Copy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoDual

/-!
# Ticket gives a certificate for the layout it presents

We already have the export of calibration data for Plate diagrams (Reads).
Here, given an internal path presentation of a twisted Plate cohomology
object, we give the external certificate.

* Cech: put the presentation in the concrete dual path Čech form.
* Table: from Plate diagrams to Passage tests, with algebraic probes
  for morphisms and cup product. From Betti cohomology to Reader cocycles.
* Action: Reader actors induce Plate Actors and their actions read correctly.
* Certificate: equivariance of transfer for Galois, actors; strictness/filtration.
-/

noncomputable section

/-!
## Table

From Plate diagrams to formal complexes in Passage.
And from Betti cohomology to cocycles in Reader.
We also check horizontal pullback and cup product formulas;
follows Pages.lean on bridging to smooth cubical cochains.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage Passage

namespace Layout

variable {D E F : Dia (QP RdAux.Ω)}

/-- Unroll a Plate word to a finite sum (indexed in universe zero). -/
structure Spelling {A : Type*} (w : Word A) where
  K : Type
  [finite : Fintype K]
  a : K → A
  z : K → ℤ
  run {M : Type} [AddCommGroup M] (f : A → M) :
    w.run f = ∑ i, z i • f (a i)

attribute [local instance] Spelling.finite

local instance {A : Type*} (w : Word A) : Nonempty (Spelling w) := by
  induction w using Word.induction_on with
  | single a => exact ⟨⟨Unit, fun _ => a, fun _ => 1, by simp⟩⟩
  | zero => exact ⟨⟨Empty, Empty.elim, Empty.elim, by simp⟩⟩
  | add u v ih jh =>
    obtain ⟨U⟩ := ih
    obtain ⟨V⟩ := jh
    exact ⟨⟨U.K ⊕ V.K, Sum.elim U.a V.a, Sum.elim U.z V.z, by
      simp [Fintype.sum_sum_type, U.run, V.run]⟩⟩
  | neg u ih =>
    obtain ⟨U⟩ := ih
    exact ⟨⟨U.K, U.a, -U.z, by simp [U.run]⟩⟩

def spell {A : Type*} (w : Word A) : Spelling w := Classical.ofNonempty

abbrev asSpace {X Y : QP RdAux.Ω} (f : X ⟶ Y) : (spaceQP X).Hom (spaceQP Y) :=
  spaceHom f.hom

def automatic (D : Dia (QP RdAux.Ω)) : Layout D where
  fin := Fintype.ofFinite D.I
  E i := (spell (D.δ i)).K
  dst i k := ((spell (D.δ i)).a k).1
  c i := (spell (D.δ i)).z
  arrow i k := asSpace ((spell (D.δ i)).a k).2
  run i _ _ f := (spell (D.δ i)).run f

/-- Table describing a Plate matrix. -/
structure Displays (d : Layout D) (e : Layout E)
    (t : Table d.test e.test) (m : DMat D.X E.X) : Prop where
  run (i) {M : Type} [AddCommGroup M] (f : (Σ j, D.X i ⟶ E.X j) → M) :
    (m i).run f = ∑ k, t.c i k • f ⟨t.dst i k, unspaceQPHom (t.arrow i k)⟩

lemma displays_delta (d : Layout D) : d.Displays d (δ d.test) D.δ := ⟨d.run⟩

lemma table_exists (d : Layout D) (e : Layout E) (m : DMat D.X E.X) :
    ∃ t, d.Displays e t m := by
  let W i := spell (m i)
  exact ⟨{
    K := fun i => (W i).K
    dst := fun i k => ((W i).a k).1
    c := fun i => (W i).z
    arrow := fun i k => asSpace ((W i).a k).2
  }, ⟨fun i => (W i).run⟩⟩

variable {d : Layout D} {e : Layout E} {f : Layout F}
  {t : Table d.test e.test} {u : Table e.test f.test}
  {m : DMat D.X E.X} {n : DMat E.X F.X} {k : ℤ}

lemma Displays.atRow (ht : d.Displays e t m) (i φ) :
    t.atRow i φ = (m i).run (fun a => φ a.1 (asSpace a.2)) :=
  (ht.run i (fun a => φ a.1 (asSpace a.2))).symm

lemma Displays.thenRow (ht : d.Displays e t m) (hu : e.Displays f u n) (i φ) :
    t.thenRow u i φ = ((m ≫ₘ n) i).run (fun a => φ a.1 (asSpace a.2)) := by
  unfold Table.thenRow
  rw [ht.atRow]
  simp_rw [hu.atRow]
  rfl

lemma Displays.degree (ht : d.Displays e t m) (hm : m.Deg D.deg E.deg k) :
    t.Degree k := by
  intro i φ hφ
  rw [ht.atRow]
  exact (hm i).run_zero fun a h => hφ _ h _

lemma valid (d : Layout D) : Valid d.test := by
  refine ⟨d.displays_delta.degree D.δ_deg, fun i φ => ?_⟩
  rw [d.displays_delta.thenRow d.displays_delta, D.δδ]
  rfl

lemma Displays.arrow {g : D.Hom E k} (ht : d.Displays e t g.mat) : t.Arrow k := by
  refine ⟨ht.degree g.deg, fun i φ => ?_⟩
  rw [d.displays_delta.thenRow ht, ht.thenRow e.displays_delta, g.closed]
  rfl

def fork (d : Layout D) (e : Layout E) (p : Layout (D.tensor E)) :
    Fork p.test d.test e.test where
  l i := i.1
  r i := i.2
  L i := asSpace (ProdCat.fst (D.X i.1) (E.X i.2))
  R i := asSpace (ProdCat.snd (D.X i.1) (E.X i.2))
  degree _ := rfl
  chain := by
    rintro ⟨i,j⟩ φ
    rw [p.displays_delta.atRow, d.displays_delta.atRow, e.displays_delta.atRow,
      Dia.δ_tensor_apply]
    rfl

end Layout

/-! ### Inhomogeneous cocycles -/

namespace NP
open RdAux RdAux.Sm

/-- Like a Page, but not necessarily homogeneous. -/
structure Memo (D : Dia (QP RdAux.Ω)) (j : RdAux.Ω →+* ℂ) where
  val : D.eval (co j ℂ)
  cycle : (D.eval (co j ℂ)).Cycle val

abbrev Bet (D : Dia (QP RdAux.Ω)) (j : RdAux.Ω →+* ℂ) := (D.pt j).B ℂ

namespace Memo

variable {D E : Dia (QP RdAux.Ω)} (d : Layout D) {j : RdAux.Ω →+* ℂ} {n : ℤ}

def cl (x : Memo D j) := (D.eval _).cl x.val x.cycle

def image (x : Memo D j) : Bet D j := passage j ℂ D x.cl

def ofPage (x : Page D j ℂ n) : Memo D j := ⟨x.val, x.cycle⟩

lemma surj (u : Bet D j) : ∃ x : Memo D j, x.image = u := by
  obtain ⟨v,rfl⟩ := ((passage_conn j ℂ).iso D).surjective u
  obtain ⟨x,h,rfl⟩ := DG.exists_cl _ v
  exact ⟨⟨x,h⟩, rfl⟩

def total (x : Memo D j) : (theory (positive j ℂ)).Total d.test :=
  d.see (positive j ℂ) x.val

lemma closed (x : Memo D j) : (theory (positive j ℂ)).d d.test (x.total d) = 0 := by
  rw [total, ← d.see_d, x.cycle.eq, map_zero]

lemma total_surj {y} (hy : (theory (positive j ℂ)).d d.test y = 0) :
    ∃ x : Memo D j, x.total d = y := by
  obtain ⟨x,rfl⟩ := (d.see_bijective (positive j ℂ)).2 y
  refine ⟨⟨x,(d.see_bijective (positive j ℂ)).1 ?_⟩, rfl⟩
  rw [d.see_d, map_zero, hy]

lemma zero_iff (x : Memo D j) :
    x.image = 0 ↔ Passage.Exact _ (x.total d) := by
  rw [image, map_eq_zero_iff _ (((passage_conn j ℂ).iso D).injective), cl, DG.cl_eq_zero]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨d.see (positive j ℂ) u, by rw [← d.see_d, hu]; rfl⟩
  · rintro ⟨y,hy⟩
    obtain ⟨u,rfl⟩ := (d.see_bijective (positive j ℂ)).2 y
    exact ⟨u, (d.see_bijective (positive j ℂ)).1 ((d.see_d _ _).trans hy)⟩

def minus (x y : Memo D j) : Memo D j := ⟨_, x.cycle.sub y.cycle⟩

lemma total_minus (x y : Memo D j) : (x.minus y).total d = x.total d - y.total d :=
  map_sub (d.see _) _ _

lemma image_minus (x y : Memo D j) : (x.minus y).image = x.image - y.image := by
  rw [image, show (x.minus y).cl = x.cl - y.cl from DG.cl_sub .., map_sub]; rfl

def pull (f : D.Hom E n) (x : Memo E j) : Memo D j :=
  ⟨_, (f.eval _).cycle x.cycle⟩

lemma image_pull (f : D.Hom E n) (x : Memo E j) :
    (x.pull f).image = (f.pt j).B ℂ x.image := by
  have : (x.pull f).cl = (f.eval _).H x.cl := ((f.eval _).H_cl ..).symm
  rw [image, this]
  exact (passage_conn j ℂ).natural f _

lemma total_pull (e : Layout E) (f : D.Hom E n) (x : Memo E j)
    {t} (ht : d.Displays e t f.mat) :
    (x.pull f).total d = t.pull _ (x.total e) := by
  funext i
  exact (f.get_eval (co j ℂ) x.val i).trans (ht.run i _)

def times (j : RdAux.Ω →+* ℂ) (c : ℂ) : (co j ℂ).Hom (co j ℂ) :=
  (SmRawTh.coeff (AddMonoidHom.smul c)).pre (lens j)

def scale (c : ℂ) (x : Memo D j) : Memo D j :=
  ⟨_, ((times j c).eval D).cycle x.cycle⟩

lemma image_scale (c : ℂ) (x : Memo D j) :
    (x.scale c).image = c • x.image := by
  have : (x.scale c).cl = ((times j c).eval D).H x.cl :=
    (((times j c).eval D).H_cl ..).symm
  rw [image, this, ← Dia.coeff_scale]
  exact bridge_coeff (D.map (lens j)) (AddMonoidHom.smul c : ℂ →+ ℂ) x.cl

lemma total_scale (c : ℂ) (x : Memo D j) :
    Scaled (singular j ℂ) c (x.total d) ((x.scale c).total d) := by
  intro i b v _
  change look (shape j (D.X i)) b (D.get (co j ℂ) (((times j c).eval D) x.val) i) v = _
  rw [Theory.Hom.get_eval₀]
  exact look_coeff _ (AddMonoidHom.smul c) (D.get (co j ℂ) x.val i) v

def cups (j : RdAux.Ω →+* ℂ) : (co j ℂ).Pair (co j ℂ) (co j ℂ) :=
  (SmRawTh.cupWith .mul).pre (lens j)

def cup (x : Memo D j) (y : Memo E j) : Memo (D.tensor E) j :=
  ⟨_, ((cups j).eval D E).cycle x.cycle y.cycle⟩

lemma image_iff (x : Memo D j) (u : Bet D j) :
    x.image = u ↔
    ((SS.quotient ℂ).pre (lens j)).ev D x.cl = ((SS.restrict ℂ).pre (lens j)).ev D u :=
  bridge_iff (D.map (lens j)) x.cl u

lemma image_cup (x : Memo D j) (y : Memo E j) :
    (x.cup y).image = D.ptCup E j ℂ x.image y.image := by
  rw [image_iff, show (x.cup y).cl = (cups j).ev D E x.cl y.cl from
    ((cups j).ev_cl ..).symm]
  unfold cups
  rw [((SS.quotient_cupWith _).pre (lens j)).ev, (x.image_iff _).mp rfl, (y.image_iff _).mp rfl]
  exact (((SS.restrict_cupWith (.mul : ℂ →+ ℂ →+ ℂ)).pre (lens j)).ev D E x.image y.image).symm

lemma sign_par {X : Type} (S : Sing.Shape X) (u : S.raw ℂ)
    (k : ℤ) (p : ℕ) (c : S.Cube p) :
    (S.raw ℂ).par k u c.gen = sign (p * k) • look S p u c := by
  rw [look_good]
  refine (DG.dualOver.par_apply u k c.gen).trans ?_
  rw [c.deg_gen.par, mul_neg, tw_neg_apply, mul_comm, map_tw]
  exact (Dia.sg_smul _ _).symm

lemma outer_eval {X Y : QP RdAux.Ω} (k : ℤ) (x y) (n : ℕ) (c : (shape j (X ×ᶜ Y)).Cube n) :
    let S := shape j (X ×ᶜ Y)
    let T := co j ℂ
    let u := T.pull (ProdCat.fst X Y) x
    let v := T.pull (ProdCat.snd X Y) y
    look S n ((cups j).outer X Y ((T.obj X).par k x) y) c =
      Reader.Cubical.diag (fun p q a b =>
        (sign (p * k) • look S p u a) * look S q v b) n c := by
  intro S T u v
  have h : T.pull (ProdCat.fst X Y) ((T.obj X).par k x) =
      (T.obj (X ×ᶜ Y)).par k u := by
    unfold u; rw [DG.Hom.par_apply, mul_zero, tw_zero_apply]
  rw [Theory.Pair.outer_apply, h, look_good]
  exact rawCup_eval ((S.raw ℂ).par k u) v (fun p a => sign (p * k) • look S p u a)
    (fun q b => look S q v b)
    (sign_par S u k) (fun _ b => (look_good _ _ b).symm) n c

lemma total_cup (e : Layout E) (p : Layout (D.tensor E)) (x : Memo D j) (y : Memo E j) :
    (d.fork e p).Product (singular j ℂ) (x.total d) (y.total e) ((x.cup y).total p) := by
  rintro ⟨i,h⟩ b c hc
  have hc' := (plots j (D.X i ×ᶜ E.X h) b c).mp hc
  exact outer_eval (j := j) (X := D.X i) (Y := E.X h) (E.deg h)
    (D.get _ x.val i) (E.get _ y.val h) b ⟨c,hc'⟩

end Memo
end NP
end BSD.Comparator.RegImage

/-!
## Action

From Reader actors to complex-linear Zips.
-/

namespace BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage Passage

namespace NP
open RdAux RdAux.Sm

variable {j j' : Ω →+* ℂ} (a : On models j j')
  {D E : Dia (QP Ω)} {n : ℤ}

/-- Transport, as graph. -/
def Transit (u : Bet D j) (v : Bet D j') : Prop :=
  let d := Layout.automatic D
  ∃ x : Memo D j, ∃ y : Memo D j', x.image = u ∧ y.image = v ∧
    (a.act _ d.valid).rel (x.total d) (y.total d)

lemma of_arrow (f : D.Hom E n) (e : Layout E) (x : Memo E j) (y : Memo E j')
    (h : (a.act _ e.valid).rel (x.total e) (y.total e)) :
    Transit a ((f.pt j).B ℂ x.image) ((f.pt j').B ℂ y.image) := by
  let d := Layout.automatic D
  obtain ⟨t,ht⟩ := d.table_exists e f.mat
  refine ⟨x.pull f, y.pull f, x.image_pull f, y.image_pull f, ?_⟩
  rw [Memo.total_pull d e f _ ht, Memo.total_pull d e f _ ht]
  exact a.natural _ _ t _ ht.arrow _ _ h

lemma of_layout (d : Layout D) (x : Memo D j) (y : Memo D j')
    (h : (a.act _ d.valid).rel (x.total d) (y.total d)) :
    Transit a x.image y.image := by
  simpa using of_arrow a D.id d x y h

lemma on_page (d : Layout D) (x : Page D j ℂ n) :
    ∃ y : Page D j' ℂ n,
      (a.act _ d.valid).rel (d.total x) (d.total y) ∧ Transit a (value x) (value y) := by
  obtain ⟨y,hy,hdeg⟩ := (a.act _ d.valid).left _ (d.total_cocycle x).2
  obtain ⟨z,rfl⟩ := d.total_surj ⟨hdeg n (d.total_cocycle x).1,
    ((a.act _ d.valid).closed _ _ hy).2⟩
  exact ⟨z, hy, of_layout a d (.ofPage x) (.ofPage z) hy⟩

lemma forward (u : Bet D j) : ∃ v, Transit a u v := by
  let d := Layout.automatic D
  obtain ⟨x,rfl⟩ := Memo.surj u
  obtain ⟨y,hy,_⟩ := (a.act _ d.valid).left _ (x.closed d)
  obtain ⟨z,rfl⟩ := Memo.total_surj d ((a.act _ d.valid).closed _ _ hy).2
  exact ⟨_, of_layout a d x z hy⟩

lemma backward (v : Bet D j') : ∃ u : Bet D j, Transit a u v := by
  let d := Layout.automatic D
  obtain ⟨y,rfl⟩ := Memo.surj v
  obtain ⟨x,hx⟩ := (a.act _ d.valid).right _ (y.closed d)
  obtain ⟨z,rfl⟩ := Memo.total_surj d ((a.act _ d.valid).closed _ _ hx).1
  exact ⟨_, of_layout a d z y hx⟩

variable {u u' : Bet D j} {v v' : Bet D j'}

lemma transit_sub : Transit a u v → Transit a u' v' → Transit a (u-u') (v-v') := by
  rintro ⟨x,y,rfl,rfl,h⟩ ⟨x',y',rfl,rfl,h'⟩
  refine ⟨x.minus x', y.minus y', x.image_minus _, y.image_minus _, ?_⟩
  rw [Memo.total_minus, Memo.total_minus]
  exact (a.act _ (Layout.automatic D).valid).sub _ _ _ _ h h'

lemma transit_scale (c : ℂ) : Transit a u v → Transit a (c • u) (c • v) := by
  rintro ⟨x,y,rfl,rfl,h⟩
  exact ⟨_, _, x.image_scale _, y.image_scale _,
    (a.act _ (Layout.automatic D).valid).scale c _ _ _ _ h (x.total_scale _ _) (y.total_scale _ _)⟩

lemma transit_zero : Transit a u v → (u = 0 ↔ v = 0) := by
  rintro ⟨x,y,rfl,rfl,h⟩
  let d := Layout.automatic D
  rw [x.zero_iff d, y.zero_iff d]
  exact (a.act _ d.valid).exact_iff _ _ h

lemma transit_eq (h : Transit a u v) (h' : Transit a u' v') : u = u' ↔ v = v' := by
  rw [← sub_eq_zero, transit_zero a (transit_sub a h h'), sub_eq_zero]

def run (u : Bet D j) := (forward a u).choose

lemma graphs (u : Bet D j) : Transit a u (run a u) := (forward a u).choose_spec

lemma runs (h : Transit a u v) : run a u = v := (transit_eq a (graphs a u) h).mp rfl

lemma run_sub (u u' : Bet D j) : run a (u-u') = run a u - run a u' :=
  runs a (transit_sub a (graphs a u) (graphs a u'))

lemma run_add (u u' : Bet D j) : run a (u+u') = run a u + run a u' := by
  rw [← sub_eq_iff_eq_add, ← run_sub, add_sub_cancel_right]

lemma run_deg (hu : (Bet D j).Deg n u) : (Bet D j').Deg n (run a u) := by
  obtain ⟨x,rfl⟩ := value_surj hu
  obtain ⟨y,_,h⟩ := on_page a (Layout.automatic D) x
  rw [runs a h]
  exact value_deg y

def runMap (D : Dia (QP Ω)) : (Bet D j).Hom (Bet D j') :=
  .mkZero (AddMonoidHom.mk' (run a) (run_add a)) (fun _ _ h => run_deg a h)
    (fun _ => by rw [DG.d_H, DG.d_H, map_zero])

lemma run_bijective (D : Dia (QP Ω)) : Function.Bijective (runMap a D) := by
  refine ⟨fun x y => (transit_eq a (graphs a x) (graphs a y)).mpr, fun y => ?_⟩
  obtain ⟨x,h⟩ := backward a y
  exact ⟨x, runs a h⟩

lemma run_natural (f : D.Hom E n) (z) :
    run a ((f.pt j).B ℂ z) = (f.pt j').B ℂ (run a z) := by
  apply runs
  obtain ⟨x, y, ex, ey, h⟩ := graphs a z
  rw [← ey, ← ex]
  exact of_arrow a f _ x y h

lemma run_cup (u z) :
    run a (D.ptCup E j ℂ u z) = D.ptCup E j' ℂ (run a u) (run a z) := by
  apply runs
  obtain ⟨x, x', ex, ex', hx⟩ := graphs a u
  obtain ⟨y, y', ey, ey', hy⟩ := graphs a z
  rw [← ex', ← ey', ← ex, ← ey, ← Memo.image_cup, ← Memo.image_cup]
  apply of_layout a (Layout.automatic _)
  exact a.tensor _ _ _ ((Layout.automatic D).fork (Layout.automatic E) _) _ _ _ _ _ _
    hx hy (x.total_cup _ _ _ _) (x'.total_cup _ _ _ _)

open Mesh QP

def zip : Zip j j' ℂ (pure ()) where
  move D _ := runMap a D
  auto _ := .refl ℂ
  semi _ := Filter.eventually_pure.mpr fun c u => runs a (transit_scale a c (graphs a u))
  bij D := Filter.eventually_pure.mpr (run_bijective a D)
  natural f := Filter.eventually_pure.mpr (run_natural a f)
  cupping _ _ := Filter.eventually_pure.mpr (run_cup a)

open scoped Common.Analytic in
lemma zip_mark : ∃ w : ℂˣ, (zip a).abs (gm Ω) () ((gmMark j).winding ℂ) =
    (w : ℂ)⁻¹ • (gmMark j').winding ℂ := by
  let f := (zip a).abs (gm Ω) ()
  obtain ⟨c,hc⟩ : ∃ c : ℂ, f ((gmMark j).winding ℂ) = c • (gmMark j').winding ℂ :=
    ⟨_, ((gmMark j').evalLoop_smul_winding (f.deg₀ (gmMark j).deg_winding)).symm⟩
  have : c ≠ 0 := by
    rintro rfl
    have hinj : Function.Injective f := (run_bijective a _).injective
    apply (gmMark j).winding_ne_zero (R := ℂ)
    exact hinj (by rw [map_zero, hc, zero_smul])
  refine ⟨(Units.mk0 c this)⁻¹, ?_⟩
  rw [Units.val_inv_eq_inv_val, inv_inv]
  exact hc

abbrev alt (g : GalAbs ℚ) := arch (placeAlg g)

lemma from_actor (g : GalAbs ℚ) (a : On models inc (alt g)) :
    ∃ w : ℂˣ, ∃ b : Plate.Actor g w, (Plate.Actor.view b).z = zip a := by
  obtain ⟨w,hw⟩ := zip_mark a
  obtain ⟨b,hb⟩ := Plate.Actor.view.surjective (⟨zip a,rfl,hw⟩ : OpenActor g w)
  exact ⟨w,b,by rw [hb]⟩

open scoped TensorProduct

lemma move_aux {g : GalAbs ℚ} {w : ℂˣ} (a : On models inc (alt g))
    (b : Plate.Actor g w) (hb : (Plate.Actor.view b).z = zip a)
    (D : Dia (QP ℚ)) {r} (e : (placeAlg g).comp (placeQ ()) = r)
    (x : Bet (over D) inc) :
    rehome D (r := floorQ (alt g)) (arch r) (run a x) = (b.zip e).move D () x := by
  subst r
  rw [b.zip_move, hb]
  rfl

lemma moves {g : GalAbs ℚ} {w : ℂˣ} (a : On models inc (alt g))
    (b : Plate.Actor g w) (hb : (Plate.Actor.view b).z = zip a)
    {D : Dia (QP ℚ)} (d : Layout D) (n t : ℤ)
    (z : Module.End ℂ (ℂ ⊗[ℚ] ((story D inc).B ℚ).slice n))
    (hz : ∀ v, (b.zip (joinsQ g).eq).move D () ((story D inc).inflateN ℂ n v) =
      (story D inc).inflateN ℂ n (z v)) :
    Moves a (d.basis n t) z := by
  refine ⟨d.geo.valid, fun v => ?_⟩
  obtain ⟨x,hx⟩ : ∃ x : Page (over D) inc ℂ n, value x = (story D inc).inflateN ℂ n v :=
    value_surj ((story D inc).inflateN ℂ n v).property
  obtain ⟨y,hr,hy⟩ := on_page a d.geo x
  refine ⟨_, _, hr, (read_id d t v x).mpr hx,
    (read_iff d t (z v) (.id ℂ) y).mpr ?_⟩
  rw [Dia.coeff_id]
  rewrite [← runs a hy, hx]
  exact (move_aux a b hb D (joinsQ g).eq _).trans (hz v)

end NP
end BSD.Comparator.RegImage

/-! ## Certificate -/

namespace BSD.Comparator.RegImage

open BSD.Common BSD.Plate BSDSpec.RegImage Passage

namespace NP
open RdAux Mesh ExtQ Function
open scoped TensorProduct

section Transfer
variable {X Y : Cord meshQ}

-- Interpret a map f : X∨ → Y over another field.
def tx (X Y : Cord meshQ) (f : X.dual.space →ₗ[ℚ] Y.space)
    (K : Type) [Field K] [CharZero K] :
    Module.Dual K (K ⊗[ℚ] X.space) →ₗ[K] K ⊗[ℚ] Y.space :=
  (f.baseChange K).comp (covectors K X.space).symm.toLinearMap

variable {f : X.dual.space →ₗ[ℚ] Y.space}

lemma tx_emb (K : Type) [Field K] [CharZero K] (x : Module.Dual ℚ X.space)
    (y : Module.Dual K (K ⊗[ℚ] X.space)) (h : ∀ v, y (1 ⊗ₜ v) = x v) :
    tx X Y f K y = 1 ⊗ₜ f x := by
  have e : y = covectors K X.space (emb K x) := by
    rw [covectors_emb]
    apply LinearMap.ext
    intro z
    induction z using induction_emb with
    | emb z =>
        rw [row_emb]
        exact h z
    | _ => simp [*]
  change (f.baseChange K) ((covectors K X.space).symm y) = _
  rw [e, LinearEquiv.symm_apply_apply]
  exact baseChange_emb ..

lemma tx_F (hx : X.Honest) (hf : X.dual.HomQ Y f) (hs : Surjective f) (i : ℤ) :
    Y.hodge.F i = (X.hodge.F (1-i)).dualAnnihilator.map (tx X Y f ℂ) := by
  rw [(hx.mh.dual.map hf hs).eq, tx, Submodule.map_comp, Submodule.map_equiv_eq_comap_symm]
  rfl

lemma tx_fly (hf : X.dual.HomQ Y f) (e : meshQ.E () ()) (x) :
    Y.fly e (tx X Y f ℂ (x.comp (X.fly e).toLinearMap)) = tx X Y f ℂ x := by
  change Y.fly e (f.baseChange ℂ _) = f.baseChange ℂ _
  rw [← hf.comm]
  apply congrArg (f.baseChange ℂ)
  apply (covectors ℂ X.space).injective
  refine LinearMap.ext fun u => ?_
  obtain ⟨v, rfl⟩ := (X.fly e).surjective u
  erw [X.dual_fly_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

lemma tx_gal (hx : X.Honest) (hy : Y.Honest) (hf : X.dual.HomQ Y f)
    (p : Nat.Primes) (g : GalAbs ℚ) (x) :
    Y.gal p g (tx X Y f ℚ_[p] (x.comp (X.gal p g))) = tx X Y f ℚ_[p] x := by
  have hf' := hf.flight (hx.flight_dual p g⁻¹) (hy.flight p g⁻¹)
  rw [inv_inv] at hf'
  change Y.gal p g (f.baseChange _ _) = f.baseChange _ _
  refine Eq.trans ?_ (hy.gal_inv p g _)
  rw [← hf']
  congr 2
  apply (covectors ℚ_[p] X.space).injective
  refine LinearMap.ext fun v => ?_
  erw [covectors_transpose, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

end Transfer

-- On untwisted realizations every Reader Actor is tested at one mesh edge,
-- uniformly in all diagrams and layouts.
lemma acting (g : GalAbs ℚ) (a : On models inc (alt g)) :
    ∃ e : meshQ.E () (), ∀ (D : Dia (QP ℚ)) (d : Layout D) (n t : ℤ),
      Moves a (d.basis n t) ((D.cordNQ n).fly e).toLinearMap := by
  obtain ⟨w,b,hb⟩ := from_actor g a
  let e : meshQ.E () () := ⟨g,joinsQ g,w,b⟩
  refine ⟨e,fun D d n t => moves a b hb d n t _ (fun v => ?_)⟩
  rw [← Plate.Actor.cross_eq]
  exact congrArg Subtype.val (D.fly_cordN placeQ n e v).symm

variable {D E : Dia (QP ℚ)} (d : Layout D) (r : Layout E) (n t : ℤ)
abbrev C (D : Dia (QP ℚ)) (n t : ℤ) := (D.cordNQ n).twist t

lemma certificate (pr) (h : (C D n t).HomQ (Cord.unit meshQ) pr)
    (f) (hf : (C E 0 0).dual.HomQ (C D n t) f) (hs : Surjective f) :
    Nonempty (Certificate (d.basis n t) pr (r.basis 0 0)) := by
  have hx := (r.checks 0 0).2.2.2
  have hy := (d.checks n t).2.2.2
  refine ⟨⟨f, hs, tx _ _ f, tx_emb (f := f), tx_F hx hf hs, tx_gal hx hy hf, ?_⟩⟩
  intro g a
  obtain ⟨e,he⟩ := acting g a
  refine ⟨_, _, ((meshQ.wave e : ℂ)^t), he D d n t, he E r 0 0,
    zpow_ne_zero _ (meshQ.wave e).ne_zero, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    have hd := h.comm e v
    rw [Cord.twist_fly] at hd
    exact hd
  · intro x
    have hd := tx_fly hf e x
    have : ((C E 0 0).fly e).toLinearMap = ((E.cordNQ 0).fly e).toLinearMap :=
      LinearMap.ext fun y => (Cord.twist_fly _ _ _ _).trans (by rw [zpow_zero, one_smul]; rfl)
    rw [Cord.twist_fly, this] at hd
    exact hd

end NP

namespace Layout

variable {D : Dia (QP ℚ)} (L : Layout D) (n t : ℤ)

public theorem pass (pr) (h : ((D.cordNQ n).twist t).HomQ (Cord.unit meshQ) pr)
    {d : ℕ} (T : P6.PathMark.Ticket ((D.cordNQ n).twist t) pr d) (ht : Function.Surjective T.t) :
    Passage.Pass d (L.reads n t).toBasis pr := by
  obtain ⟨E,r,f,path,hf,hs⟩ := cechPass T ht
  exact ⟨_, path, _, r.reads 0 0, NP.certificate L r n t pr h f
    (hf.comp (E.cordNQ 0).over_twist_zero.symm.dualMap) hs⟩

end Layout
end BSD.Comparator.RegImage

end OAI.NumberTheory.BirchSwinnertonDyer
