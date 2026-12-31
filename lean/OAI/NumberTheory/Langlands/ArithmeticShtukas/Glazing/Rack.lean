module

public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.SeqConst
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Goal
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShuttleSouvenir
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.BandDef
public import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.Price.SeqDefs
public import OAI.NumberTheory.Langlands.Price.TangentDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.TwNatural
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.CpxCost
import OAI.NumberTheory.Langlands.Price.SRCCut
import OAI.NumberTheory.Langlands.Cuts.SeqCut
import OAI.NumberTheory.Langlands.Price.Tangent

/-!
# Low-cut charges and brutal truncation

Core of a variant of P5 window:diagram. To identify
two bounded charges we show the difference charge vanishes on every
low cut at a fixed threshold, using stripe tests on matrix cones. This
file handles the argument from the P4 box-generation API and the raw
matrix, assuming the elementary brutal-truncation triangles (Seams)
and that we have arranged all the raw cell prices of that box in the
heart just below our threshold.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open _root_.CategoryTheory

variable {C : TriCat.{0}} {P : Price C} {W : C → ℂ} {p : ℝ} {A X B : C}

/-- Cost of prepending sufficiently low terms. -/
lemma prepend (t : C.ext A X B) (l : P.Low (p-1) A) (h : IsCharge W) :
    W (P.lower p X) = W A + W (P.lower p B) := by
  obtain ⟨_,s⟩ := C.exists_susp A
  -- after rotation, the third term is low
  obtain ⟨Y,u,v⟩ := (P.cut p X).ext.assoc (t.rot s)
  have cut : P.IsCut p _ B Y :=
    ⟨P.upper_high _ _, P.low_ext v (P.lower_low _ _) (by
      simpa using ((P.low_susp s).mpr l)), u⟩
  rw [h.iso cut.lower.some,h v,h.susp s]
  abel

/-- Appending sufficiently high terms doesn't change the low charge. -/
lemma append (t : C.ext A X B) (b : P.High (p+1) B) (h : IsCharge W) :
    W (P.lower p X) = W (P.lower p A) := by
  obtain ⟨_,s⟩ := C.exists_loop B
  obtain ⟨Y,u,v⟩ := (t.rot' s).assoc' (P.cut p X).ext
  have cut : P.IsCut p Y A _ :=
    ⟨P.high_ext v ((P.high_susp s).mp b) (P.upper_high _ _), P.lower_low _ _, u⟩
  exact (h.iso cut.lower.some).symm

/-- To prove vanishing on everything suffices to prove it after
one fixed low cut (shift a given object so it fits). -/
lemma of_lower (h : IsCharge W) (test : ∀ Y, W (P.lower p Y) = 0) (X : C) :
    W X = 0 := by
  obtain ⟨_,b,_,u,l⟩ := P.bounded_lt X
  obtain ⟨n,hn⟩ := exists_nat_gt (b - p)
  have low : P.Low (p + n) X := P.low_mono l (by linarith)
  clear l hn u
  induction n generalizing X with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at low
    exact (h.iso (P.lower_low_iso low).some.symm).trans (test X)
  | succ n ih =>
    obtain ⟨Y,s⟩ := C.exists_loop X
    rw [h.susp s,ih Y (P.low_shift s low (by push_cast; linarith)),neg_zero]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## Stripe tests give all low cuts
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open _root_.CategoryTheory

variable {C : TriCat.{0}} {P : Price C} {W V : C → ℂ}

/-- All the low-cut charges vanish. -/
def Clean (P : Price C) (W : C → ℂ) (X : C) :=
  ∀ p, W (P.lower p X) = 0

lemma Clean.whole (w : IsCharge W) {X} (h : Clean P W X) : W X = 0 := by
  obtain ⟨_,_,_,_,l⟩ := P.bounded_lt X
  exact (w.iso (P.lower_low_iso l).some.symm).trans (h _)

lemma Clean.iso (w : IsCharge W) {X Y} (h : Clean P W X) (e : X ≅ Y) : Clean P W Y :=
  fun p => (w.iso (P.lower_iso p e.symm).some).trans (h p)

lemma wash (r : P.Regular) (w : P.BddCharge W) (v : P.BddCharge V) {X}
    (eq : ∀ a b, P.bandHigh W a b X = P.bandHigh V a b X) :
    Clean P (fun Y => W Y - V Y) X := by
  have d {q : C → ℂ} (b : P.BddCharge q) (p : ℝ) :
      derivWithin (fun t => P.bandHigh q p t X) (Set.Ici p) p = q (P.upper p X) := by
    simp only [Price.bandHigh_eq]
    exact intervalIntegral.derivWithin_integral_right (by simp)
      (b.upper_stronglyMeasurable X).stronglyMeasurableAtFilter
      ((b.upper_continuousWithinAt (r X p)).mono Set.Ioi_subset_Ici_self)
  have e p : W (P.upper p X) = V (P.upper p X) := by
    simp only [← d w p, ← d v p,eq]
  obtain ⟨a,_,_,u,_⟩ := P.bounded_lt X
  have h := (P.upper_high_iso u).some
  have total := (w.charge.iso h).symm.trans ((e a).trans (v.charge.iso h))
  intro p
  rw [w.charge (P.cut p X).ext, v.charge (P.cut p X).ext, e p] at total
  exact sub_eq_zero.mpr (add_left_cancel total)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## One low cut decided by tests on matrices
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false
variable {R : Type} [SmallCategory R] [Preadditive R] [Linear ℚ R]

/-- Complex concentrated in shift zero. -/
def Bare (T : (cpx R).Obj) := ∀ i, T.shift i = 0

/-- Matrix cone in complexes over R. -/
def MatrixCone (K : (cpx R).Obj) :=
  ∃ T U, Bare T ∧ Bare U ∧ (cpx R).triCat.ext T U K

/-- Split a complex at shifts -1/0 and 1/2. -/
def Seamed (K : (cpx R).Obj) :=
  ∃ A X B Y, (cpx R).triCat.ext A K X ∧ (∀ i, A.shift i ≤ -1) ∧
    (cpx R).triCat.ext Y X B ∧ (∀ i, 2 ≤ B.shift i) ∧ MatrixCone Y

/-- The needed tests on a crate of cells. -/
structure Primed {C : TriCat.{0}} (P : Price C) (W : C → ℂ)
    (F : (cpx R).Obj ⥤ C) (p : ℝ) : Prop where
  exact : @TriCat.Exact (cpx R).triCat C F
  shade (x : R) : P.Ioc (p-1) p (F.obj (cpx.single _ x))
  leaf (x : R) : W (F.obj (cpx.single _ x)) = 0
  test (Y) : MatrixCone Y → Clean P W (F.obj Y)

variable {C : TriCat.{0}} {P : Price C} {W : C → ℂ} {F : (cpx R).Obj ⥤ C}
    {p : ℝ}

lemma Primed.high (h : Primed P W F p) (K : (cpx R).Obj) (n : ℤ)
    (l : ∀ i, n ≤ K.shift i) :
    P.High (p - 1 + n) (F.obj K) := by
  refine P.high_tw h.exact K (fun i => P.high_mono (h.shade (K.cell i)).1 ?_)
  linarith only [show (n : ℝ) ≤ K.shift i by exact_mod_cast l i]

lemma Primed.full (h : Primed P W F p) (w : IsCharge W) (K : (cpx R).Obj) :
    W (F.obj K) = 0 := by
  refine (h.exact.filtered_tw K).extends_cellwise (fun X => W X = 0)
    (fun _ => w.isZero) (fun t a b => by rw [w t, a, b, zero_add]) (fun i => ?_)
  suffices ∀ n, W (C.shift (F.obj (cpx.single _ (K.cell i))) n) = 0 from this _
  refine TriCat.shift_ind ?_ (fun n => ?_)
  · rw [TriCat.shift_zero, h.leaf]
  · rw [w.susp (C.susp_shift _ n),neg_eq_zero]

/-- One low cut vanishes on finite raw complexes. -/
lemma Primed.brutal (h : Primed P W F p) (w : IsCharge W) (K : (cpx R).Obj)
    (s : Seamed K) :
    W (P.lower p (F.obj K)) = 0 := by
  obtain ⟨A,X,B,Y,t,a,u,b,y⟩ := s
  have lo : P.Low (p-1) (F.obj A) := by
    refine P.low_tw h.exact A (fun i => P.low_mono (h.shade (A.cell i)).2 ?_)
    linarith only [show (A.shift i : ℝ) ≤ -1 by exact_mod_cast a i]
  have hi : P.High (p+1) (F.obj B) :=
    P.high_mono (h.high B 2 b) (by push_cast; linarith)
  rw [prepend (t.map h.exact) lo w, h.full w A,
      zero_add, append (u.map h.exact) hi w, h.test Y y p]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## Passage through SRC sequences
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false

open Filter Topology

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat} {W : D.triCat → ℂ}

/-- The low charges recover the low charge of the limit, if the
sequence is uniformly bounded below. -/
lemma dry (d : P.DirectComplete) (w : P.BddCharge W)
    {K : Diag seq D} {X} {f : K ⟶ DG.seq.const X} (s : P.SRC f) {a p : ℝ}
    (l : ∀ i, P.High a (K.ob i))
    (k : ∀ i, W (P.lower p (K.ob i)) = 0) :
    W (P.lower p X) = 0 := by
  obtain ⟨_,L,⟨_,_,t⟩,cuts⟩ := P.cut_seq p K
  obtain ⟨_,_,_,g,_,_,_,cg,_,_,e,b⟩ := s.cut d
    (tendsto_const_nhds (x := p)) (fun _ => le_rfl) t
    (fun i => ⟨(cuts i).high,(cuts i).low⟩)
  have bd : P.Bounded L.ob :=
    ⟨a,p,fun i => ⟨(cuts i).high_B (l i),(cuts i).low⟩⟩
  obtain ⟨R,_,bound⟩ := w.bound
  have tend := (cg.seqConv bd).error.const_mul R
  rw [mul_zero] at tend
  refine norm_le_zero_iff.mp (ge_of_tendsto tend (.of_forall fun i => ?_))
  have cut : P.IsCut p _ X _ := ⟨(b i).1,(b i).2,(e.vertex i).ext⟩
  have z : W (L.ob i) = 0 := (w.charge.iso (cuts i).lower.some.symm).trans (k i)
  rw [w.charge.iso cut.lower.some, w.charge (D.triCat.coneObj_ext (atV g i)), z, zero_add]
  exact bound _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## Glazing via a crate of raw cells
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply PIT Shuttle

/-- Elementary brutal-truncation input. -/
def Seams := ∀ {R : Type} [SmallCategory R] [Preadditive R] [Linear ℚ R]
    (K : (cpx R).Obj), Seamed K

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
    {D : DGCat.{0}} [Stable D] {P : Price D.triCat} {W : D.triCat → ℂ}
    {j : Enh (cpx (Raw H v)) D}

structure Swatch (P : Price D.triCat) (j : Enh (cpx (Raw H v)) D)
    (W : D.triCat → ℂ) : Prop where
  leaf (x : Raw H v) : W (j.ob (cpx.single _ x)) = 0
  test (Y) : MatrixCone Y → Clean P W (j.ob Y)

variable {A : Face} {sub : A ⊆ H.st.F} {B : Crate A} {p : ℝ}

def Tempered (P : Price D.triCat) (j : Enh (cpx (Raw H v)) D)
    (sub : A ⊆ H.st.F) (B : Crate A) (p : ℝ) : Prop :=
  ∀ x, P.Ioc (p-1) p (j.ob (cpx.single _ ((B.pour H v sub).obj x)))

lemma primed (t : Tempered P j sub B p) (s : Swatch P j W) :
    Primed P W (B.restrict sub j).h p := by
  let g := B.pour H v sub
  have e x : (B.restrict sub j).h.obj (cpx.single _ x) =
      j.ob (cpx.single _ (g.obj x)) :=
    congrArg j.ob (cpx.map_single g x)
  refine ⟨(B.restrict sub j).exact,fun x => (e x).symm ▸ t x,
    fun x => ?_, ?_⟩
  · rw [e]; exact s.leaf _
  · rintro K ⟨Y,Z,a,b,h⟩
    exact s.test ((cpx.map g).obj K) ⟨_,_,a,b,h.map (cpx.map g).exact⟩

/-- SRC presentation in one crate with terms in the chosen heart suffices. -/
theorem glazing (seams : Seams) {θ} (face : FaceGoal sub P j θ)
    (d : P.DirectComplete) (t : Tempered P j sub B p)
    (w : P.BddCharge W) (s : Swatch P j W) :
    ∀ X, W X = 0 := by
  have ready := primed t s
  apply of_lower (P := P) (p := p) w.charge
  intro X
  obtain ⟨a,_,_,h,_⟩ := P.bounded_lt X
  obtain ⟨v',core⟩ := B.core_exists
  obtain ⟨q,b⟩ := exists_int_gt (θ (-v') - a)
  obtain ⟨K,_,_,degrees,_,src⟩ := face.supplies B a X q (-v') h
    (by simpa) (by linarith only [b])
  refine dry d w src (fun i => ready.high (K.ob i) (-q) ?_)
    (fun i => ready.brutal w.charge (K.ob i) (seams _))
  intro l
  exact neg_le.mpr ((degrees i).1 l)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## A uniformly lit crate
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply PIT Shuttle

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {T : Theme I}
    (x : Emission.Years K T) (U : UFrame I) (F : Face) (m : T.Records)

abbrev bill := (x.stage U).bill F m
abbrev garden := x.garden U F m
abbrev raw := x.raw U F m

abbrev studio := (bill x U F m).studio
abbrev scene := x.scene U F m
abbrev venue := x.venue U .direct F m

abbrev window (a : raw x U F m) : (studio x U F m).seed.Obj :=
  ⟨index a,(0 : Idle)⟩

lemma live (a : raw x U F m) (p : (studio x U F m).test.Packet) :
    (studio x U F m).roll.live (window x U F m a) p ↔
      F.White (a.grain.width + p.val.tag.width) := by
  change F.White (0 + a.grain.width + p.val.tag.width) ↔ _
  rw [zero_add]

lemma live_persist {a b : raw x U F m} {p : (studio x U F m).test.Packet}
    (h : (studio x U F m).roll.live (window x U F m a) p)
    (higher : ∀ c ∈ F, a.grain.width c ≤ b.grain.width c) :
    (studio x U F m).roll.live (window x U F m b) p := by
  have off c (hc : c ∉ F) : b.grain.width c = a.grain.width c :=
    (b.grown.width.supports c hc).trans (a.grown.width.supports c hc).symm
  have l : a.grain.width + p.val.tag.width ≤ b.grain.width + p.val.tag.width :=
    add_le_add (fun c => if g : c ∈ F then higher c g else (off c g).ge) le_rfl
  rw [live] at h ⊢
  refine ⟨fun c hc => ?_, h.nonneg.trans l, fun i hi => ?_⟩
  · simpa only [Pi.add_apply, off c hc] using h.supports c hc
  · obtain ⟨j,p⟩ := h.positive i hi
    exact ⟨j,p.trans_le (l _)⟩

abbrev over (F : Face) (w : Col → ℚ) : Crate F :=
  ⟨w, fun c => w c + 1, fun _ _ => lt_add_one _⟩

abbrev place (B : Crate F) := B.pour (garden x U F m) (x.viewer m) (by rfl)

open Probe Filter

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

lemma sunny (P : (studio x U F m).test.Pencil d s)
    (k : (studio x U F m).High P) :
    ∃ (B : Crate F) (a : σ → ℚ), ∀ t ≥ a, ∀ b,
      ((studio x U F m).film P).live
        (window x U F m ((place x U F m B).obj b)) (bundle d t) := by
  by_cases h : Nonempty (raw x U F m)
  · obtain ⟨z⟩ := h
    have often : ∀ᶠ t in atTop, ((studio x U F m).film P).live
        (window x U F m z) (bundle d t) :=
      k _
    obtain ⟨a,e⟩ := eventually_atTop.mp often
    refine ⟨over F z.grain.width,a, fun t ht b => ?_⟩
    exact live_persist x U F m (e t ht) (fun c hc => (b.grown.2 c hc).1.le)
  · exact ⟨over F 0,0,fun _ _ b => False.elim (h ⟨(place x U F m _).obj b⟩)⟩

def half : ℝ := 1/2

/-- Local seam: Light.Shines.narrow at e=1/2. -/
def Noon : Prop :=
  ∀ {ι σ : Type} [Fintype σ] {d : σ → ℕ}
    {C : DGCat.{0}} [Stable C] {M : Metal}
    {L : Lab ι} {s : Lab.Stencil σ ι}
    {p : (ι → ℂ) → Price C.triCat} {j : Light C M d},
  Light.Shines j L s p 1 → M.Good → s.Covers L → ∀ a : σ → ℚ,
  ∃ z ∈ L.tube, ∀ X, (∀ t, a ≤ t →
      M.ok ((j.h ⋙ Probe.tests ℚ d M.C t).obj X)) →
    (p z).Ioc (half-1) half X

omit [Serre.Available] in
private lemma lit_iso {C : TriCat.{0}} (P : Price C) {a b X Y}
    (h : P.Ioc a b X) (e : X ≅ Y) : P.Ioc a b Y :=
  ⟨P.high_iso h.1 e,P.low_iso h.2 e⟩

omit [Serre.Available] in
private lemma curtain {ι} {L : Lab ι} {s : Lab.Stencil σ ι}
    {C : DGCat.{0}} [Stable C] {G : Graph} {p : (ι → ℂ) → Price C.triCat}
    {g : G.Rep C.Obj} {H : Heart} {Y : Mint H} {R : Roll G (Line ℚ d) H.C}
    (beam : ProbeBeam L s (R.post Y.up) p g 1)
    (c : s.Covers L) (m : Y.metal.Good) (a : σ → ℚ) (noon : Noon) :
    ∃ z ∈ L.tube, ∀ i, (∀ t, a ≤ t → R.live i (bundle d t)) →
      (p z).Ioc (half-1) half (g.obj i) := by
  obtain ⟨_,j,f⟩ := beam
  obtain ⟨z,hz,v⟩ := noon j m c a
  refine ⟨z,hz,fun i h => v _ (fun t ht => ?_)⟩
  have e := (f.some.vertex i).iso _ (h t ht)
  exact lit_iso Y.metal.price (Y.lift _).2 e.symm

abbrev price := (venue x U F m).P.price
abbrev gen := (scene x U F m).gen .direct

lemma single_iso {dim} (gift : x.Gift U F m dim) (a : raw x U F m) :
    Nonempty ((x.matrix U F m).ob (cpx.single _ a) ≅
      (gen x U F m).obj (window x U F m a)) :=
  ⟨Graph.Rep.isoAt gift.read.some (index a)⟩

lemma tempered [SealLaw] [MintLaw] {dim}
    (gift : x.Gift U F m dim) (noon : Noon)
    (plank : (studio x U F m).Plank F.cone)
    (works : (studio x U F m).Works F.cone) :
    ∃ z ∈ F.cone.tube, ∃ B : Crate F, Tempered (price x U F m z)
      (x.matrix U F m) (by rfl) B half := by
  obtain ⟨_,_,_,_,P,c,k⟩ := plank
  obtain ⟨B,a,h⟩ := sunny x U F m P k
  obtain ⟨z,hz,n⟩ := curtain (works.beam .direct P) c
    (studio x U F m).heart.master.metal a noon
  exact ⟨z,hz,B,fun b => lit_iso _ (n _ (fun t ht => h t ht b))
    (single_iso x U F m gift _).some.symm⟩

lemma zero [SealLaw] {dim z B} (gift : x.Gift U F m dim)
    (works : (studio x U F m).Works F.cone) (seams : Seams)
    (hz : z ∈ F.cone.tube)
    (t : Tempered (price x U F m z) (x.matrix U F m)
      (A := F) (by rfl) B half)
    {W} (w : (price x U F m z).BddCharge W)
    (s : Swatch (price x U F m z) (x.matrix U F m) W) :
    ∀ X, W X = 0 := by
  have face := gift.face (A := F) (by rfl) (z := z) rfl hz
    (by change (venue x U F m).P.Redeems (F.route F z) z; rw [Face.route_self]; exact .self hz)
  exact glazing seams face ((works.ready.complete .direct hz).direct (by trivial)) t w s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## Lift the full seed graph through raw complexes
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply PIT Shuttle

variable {I : Type} {M : Machine I} (H : Hedge M) (v : Viewer M)
    (G : Graph)

def brace : (H.grove.graph.box G).Rep (cpx (Raw H v)).Obj where
  obj i := cpx.single _ ((caught H v).obj i.1)
  map f := match f with
    | .horizontal e _ => (cpx.ι _).map ((caught H v).map e)
    | .vertical _ _ => 𝟙 _

variable {H v G} {V : H.st.F.cone.Venue} {x : (H.grove.graph.box G).Rep V.C.Obj}
    {i : G.Obj} {s : ℕ → ℕ}

lemma brace_reads [Subsingleton G.Obj] (gift : Souvenir H v V x i s) :
    Nonempty ((brace H v G).post (engrave H v (x.row i)).h ≅ x) := by
  obtain ⟨e⟩ := gift.read
  let c : ∀ a b, ((brace H v G).post (engrave H v (x.row i)).h).obj (a,b) ≅ x.obj (a,b) :=
    fun a b => by
      obtain rfl : i = b := Subsingleton.elim ..
      exact Graph.Rep.isoAt e a
  refine ⟨Graph.Rep.boxIso _ x c (fun f b => ?_) (fun a {_ b} f => ?_)⟩
  · obtain rfl : i = b := Subsingleton.elim ..
    exact e.hom.naturality f
  · rename_i j
    obtain rfl : j = b := Subsingleton.elim ..
    rw [gift.rest,Category.comp_id]
    change (engrave _ _ _).h.map (𝟙 _) ≫ _ = _
    erw [CategoryTheory.Functor.map_id, Category.id_comp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing
