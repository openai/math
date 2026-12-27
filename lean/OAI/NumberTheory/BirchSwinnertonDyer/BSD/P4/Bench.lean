module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Metal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinWind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Grove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Sep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units

/-!
# Changing cutoff at the root, with local capture

`Bench` is one ribbon layout; vary coefficients at will.
All objects and morphisms used in the leg readings are accessible,
and the bench supports shrink and price calculations.

* `Inkpot` is a coefficient. `Nib` an equivariant matrix, globally
  working as a unary operation.
* Coefficient tags change the word but not any cuts or twist.
* `Bench.E`, `Bench.B` are VP representatives (here always over the
  rational glass). `drawE`, `drawB` apply a `Nib`. On raws they are
  exactly the ribbon arrow.
* `charge`, `strip`: raising cutoff and leg multiplication via nibs.
* Leg recovery and separation then yield the interval properties in VP.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX
open P2 SharedCat QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound LegTwist _root_.CategoryTheory CategoryTheory Ribbon
attribute [local irreducible] P2.Γ

variable {C : Context} {W : WX C}

structure Inkpot (W : WX C) where
  ink : W.α → Wrd Unit
  ctrl : WrdCtrl W.b.u ink

structure Nib (x y : W.Inkpot) where
  mat : ∀ i, Matrix (y.ink i).ι (x.ink i).ι ℤ
  ctrl : Wrd.UnaryCtrl W.b.u x.ink y.ink mat
  eqv : ∀ i, (x.ink i).coeff.IsEquivariant (y.ink i).coeff (mat i)

variable {x y : W.Inkpot}

/-- A light ribbon layout. -/
structure Bench (W : WX C) where
  X : W.α → Ribbon
  p : W.Pose
  lays : p.Lays X
  light : W.b.Light

namespace Bench
variable (k : W.Bench)

abbrev root := k.p.root

abbrev rim (x : W.Inkpot) (i : W.α) := (k.X i).tag (x.ink i)

lemma lays_rim (x : W.Inkpot) : k.p.Lays (k.rim x) :=
  k.lays.tag x.ctrl (.inl k.light)

abbrev wide (x : W.Inkpot) (i : W.α) := (k.rim x i).wide C

abbrev arrow (f : Nib x y) (i : W.α) : k.wide x i ⟶ k.wide y i :=
  Ribbon.arrow C (k.rim x i) (k.rim y i) (f.mat i)

lemma fits (f : Nib x y) (i) : (k.arrow f i).Fits 1 :=
  unary_arrow_fits (k.lays.valid i) (f.ctrl.unary i) (f.eqv i)

/-! ## Slots. -/

abbrev word (x : W.Inkpot) (i : W.α) :=
  (x.ink i).reaxis (fun _ => k.root)

lemma valid (x : W.Inkpot) : W.Valid (k.word x) :=
  C.model.valid k.light W.allows (x.ctrl.reaxis _)

abbrev cuts := k.lays.box.ps
abbrev twist (a : W.Cap) := k.lays.top a

lemma twist_mono {a b : W.Cap} (e : a ≤ b) : k.twist a ≤ k.twist b :=
  k.lays.top_mono e

abbrev pinCuts (v : W.Plc) (t : W.Depth) := W.pin k.root v t :: k.cuts

lemma spokes (x) : W.station.Slot k.cuts (k.word x) :=
  k.lays.spokes (k.valid x)

lemma mark (x v t) : W.station.Slot (k.pinCuts v t) (k.word x) :=
  k.lays.spokes_mark (k.valid x) v t

abbrev tray (ps) (x : W.Inkpot) := W.shelf ps (k.word x)

abbrev slot (ps) (x : W.Inkpot) :=
  (k.tray ps x).slotG (.rat _)

abbrev recipe (f : Nib x y) : W.Recipe (k.word x) (k.word y) :=
  stampRecipe f.mat

abbrev slash (ps) (f : Nib x y) : Sat (k.slot ps x) (k.slot ps y) 0 :=
  W.evalG (.rat _) ps 0 (k.recipe f)

abbrev slashZ (ps) (f : Nib x y) : Sat (k.tray ps x).slot (k.tray ps y).slot 0 :=
  W.station.eval ps 0 (k.recipe f)

/-! ## VP representatives. -/

abbrev wire (x : W.Inkpot) (i) := (k.rim x i).wire C

abbrev High (x : W.Inkpot) (a : W.Cap) :=
  ∀ i, (k.wide x i).High (a i)

abbrev cE (x : W.Inkpot) (a : W.Cap) (i) := (k.wire x i).dressE (a i)
abbrev cB (x : W.Inkpot) (v : W.Plc) (l h : W.Depth) (i) :=
  (k.wire x i).dressB (v i) (l i) (h i)

variable {a b : W.Cap}

private lemma high (hx : k.High x a) : (k.lays_rim x).wireBox.High a :=
  ((k.lays_rim x).records.high _).mpr hx

abbrev cellE (x : W.Inkpot) (a : W.Cap) :=
  (k.tray k.cuts x).box (k.twist a)

abbrev cellB (x : W.Inkpot) (v : W.Plc) (l h : W.Depth) :=
  (k.tray (k.pinCuts v (h-l)) x).box (k.twist (v.single (-l)))

lemma capE (hx : k.High x a) : (k.cellE x a).Captures (k.cE x a) :=
  (k.lays_rim x).records.capturesE a (k.high hx)

lemma capB (x v l h) : (k.cellB x v l h).Captures (k.cB x v l h) :=
  (k.lays_rim x).records.capturesB v l h

lemma ratE (hx : k.High x a) : (k.cellE x a).CapturesG (.rat _) (k.cE x a) :=
  (k.capE hx).push _

lemma ratB (x v l h) : (k.cellB x v l h).CapturesG (.rat _) (k.cB x v l h) :=
  (k.capB x v l h).push _

abbrev E (hx : k.High x a) := (k.ratE hx).vp
abbrev B (x v l h) := (k.ratB x v l h).vp

def repE (hx : k.High x a) :
    RepBy ((Γ (k.slot k.cuts x)).obj (k.twist a)) (k.E hx) :=
  (k.ratE hx).rep

def repB (x v l h) :
    RepBy ((Γ (k.slot (k.pinCuts v (h-l)) x)).obj (k.twist (v.single (-l)))) (k.B x v l h) :=
  (k.ratB x v l h).rep

lemma conc (hx : k.High x a) : Concentrated (k.slot k.cuts x) (k.twist a) :=
  (k.ratE hx).sound.conc

lemma strictE (hx : k.High x a) : (k.E hx).IsConcrete :=
  (k.capE hx).strict_more (Glass.rat _) (((k.lays_rim x).strict k.light).strictE a (k.high hx))

lemma strictB (x v l h) : (k.B x v l h).IsConcrete :=
  (k.capB x v l h).strict_more (Glass.rat _) ((k.lays_rim x).strictB ..)

/-! ## Drawing a nib. -/

abbrev drawEZ (f : Nib x y) (hx : k.High x a) (hy : k.High y a) (i) :=
  (k.arrow f i).onE (hx i) (hy i) ((k.fits f i).refl _)

private lemma lifts_EZ (f : Nib x y) (hx : k.High x a) (hy : k.High y a) :
    (k.capE hx).Lifts (k.capE hy) ((k.slashZ k.cuts f).Γ.now (k.twist a))
      (k.drawEZ f hx hy) := by
  cases isEmpty_or_nonempty W.α
  · exact fun i => isEmptyElim i
  have sail := (k.lays_rim x).sail_arrow (k.lays_rim y) k.light f.ctrl f.eqv
  exact (sail.onE_of_le (le_refl a)
    ((k.lays_rim x).unary_top (k.lays_rim y) le_rfl)).lifts (k.high hx) (k.high hy)

abbrev drawBZ (f : Nib x y) (v : W.Plc) (l h : W.Depth) (i) :=
  ((k.arrow f i).localMap (v i)).app
    ((k.fits f i _).refl (l i)) ((k.fits f i _).refl (h i))

private lemma lifts_BZ (f : Nib x y) (v l h) :
    (k.capB x v l h).Lifts (k.capB y v l h)
      ((k.slashZ (k.pinCuts v (h-l)) f).Γ.now (k.twist (v.single (-l))))
      (k.drawBZ f v l h) := by
  cases isEmpty_or_nonempty W.α
  · exact fun i => isEmptyElim i
  exact ((k.lays_rim x).onB_arrow (k.lays_rim y) k.light f.ctrl v f.eqv l h).lifts

private lemma push_rel {x y : W.Tray} {d} {D D' : W.α → Dress C}
    {cx : (x.box d).Captures D}
    {cy : (y.box d).Captures D'}
    (G : Glass C.R) (f : Sat x.slot y.slot 0)
    (g : Sat (x.slotG G) (y.slotG G) 0)
    (h : (x.pushSlot G).Rel (y.pushSlot G) f g)
    {j} (r : cx.Lifts cy (f.Γ.now d) j) :
    (cx.push G).Lifts (cy.push G) (g.Γ.now d)
      (fun i => G.push.map (j i)) :=
  r.more G (Skip.square_iff.mpr (h.comm _ _ _))

private lemma push {ps d} {D D' : W.α → Dress C}
    {cx : ((k.tray ps x).box d).Captures D}
    {cy : ((k.tray ps y).box d).Captures D'}
    {f : Nib x y}
    {j : ∀ i, (D i).raw ⟶ (D' i).raw}
    (r : cx.Lifts cy ((k.slashZ ps f).Γ.now d) j) :
    (cx.push (.rat _)).Lifts (cy.push (.rat _)) ((k.slash ps f).Γ.now d)
      (fun i => (Shore.rat C.R).map (j i)) :=
  push_rel (.rat _) (k.slashZ ps f) (k.slash ps f)
    (W.rel_evalG (.rat _) ps 0 (k.recipe f)) r

lemma lifts_E (f : Nib x y) (hx : k.High x a) (hy : k.High y a) :
    (k.ratE hx).Lifts (k.ratE hy) ((k.slash k.cuts f).Γ.now (k.twist a))
      (fun i => (Shore.rat C.R).map (k.drawEZ f hx hy i)) :=
  k.push (k.lifts_EZ f hx hy)

lemma lifts_B (f : Nib x y) (v l h) :
    (k.ratB x v l h).Lifts (k.ratB y v l h)
      ((k.slash (k.pinCuts v (h-l)) f).Γ.now (k.twist (v.single (-l))))
      (fun i => (Shore.rat C.R).map (k.drawBZ f v l h i)) :=
  k.push (k.lifts_BZ f v l h)

abbrev drawE (f : Nib x y) (hx : k.High x a) (hy : k.High y a) :
    k.E hx ⟶ k.E hy :=
  (k.lifts_E f hx hy).hom

abbrev drawB (f : Nib x y) (v l h) : k.B x v l h ⟶ k.B y v l h :=
  (k.lifts_B f v l h).hom

lemma relE (f : Nib x y) (hx : k.High x a) (hy : k.High y a) :
    (k.repE hx).Rel (k.repE hy) ((k.slash k.cuts f).Γ.now (k.twist a)) (k.drawE f hx hy) :=
  (k.lifts_E f hx hy).rel

lemma relB (f : Nib x y) (v l h) :
    (k.repB x v l h).Rel (k.repB y v l h)
      ((k.slash (k.pinCuts v (h-l)) f).Γ.now (k.twist (v.single (-l)))) (k.drawB f v l h) :=
  (k.lifts_B f v l h).rel

/-! ## Increasing poles. -/

lemma high_mono (hx : k.High x a) (le : a ≤ b) : k.High x b :=
  fun i => (hx i).mono (le i)

private lemma lifts_incZ (hx : k.High x a) (le : a ≤ b) :
    (k.capE hx).Lifts (k.capE (k.high_mono hx le))
      ((Γ (k.tray k.cuts x).slot).map (homOfLE (k.twist_mono le)))
      (fun i => (k.wide x i).inc (hx i) (le i)) := by
  have := (k.lays_rim x).records.lifts_inc (k.high hx) le
  rw [WireBox.refinesE_hom] at this
  exact this
  exact le

lemma lifts_inc (hx : k.High x a) (le : a ≤ b) :
    (k.ratE hx).Lifts (k.ratE (k.high_mono hx le))
      ((Γ (k.slot k.cuts x)).map (homOfLE (k.twist_mono le)))
      (fun i => (Shore.rat C.R).map ((k.wide x i).inc (hx i) (le i))) :=
  (k.lifts_incZ hx le).more (Glass.rat _) (Skip.square_iff.mpr
    (((k.tray k.cuts x).pushSlot (.rat _)).naturality (k.twist_mono le)))

abbrev inc (hx : k.High x a) (le : a ≤ b) :
    k.E hx ⟶ k.E (k.high_mono hx le) :=
  (k.lifts_inc hx le).hom

lemma rel_inc (hx : k.High x a) (le : a ≤ b) :
    (k.repE hx).Rel (k.repE (k.high_mono hx le))
      ((Γ (k.slot k.cuts x)).map (homOfLE (k.twist_mono le))) (k.inc hx le) :=
  (k.lifts_inc hx le).rel

end Bench

/-! ## Steps and twists. -/

abbrev Heat (W : WX C) := {q // Lin W.b.u q}

namespace Bench

abbrev cold (W : WX C) (t : ℝ) : W.Heat := ⟨fun _ => t, .const ..⟩

variable {q r t : W.Heat}

abbrev minus (x : W.Inkpot) (q r : W.Heat) (n : ℕ) : W.Inkpot :=
  ⟨fun i => (x.ink i).minus () (q.val i) (r.val i) n, x.ctrl.minus _ q.2 r.2 n⟩

abbrev hot (a : Forge) (q : W.Heat) : W.Inkpot :=
  ⟨fun i => a.word (q.val i), by
    induction a with
    | plain => exact WrdCtrl.ins _ _ q.2
    | minus _ _ _ n ih => exact ih.minus _ (.const ..) (.const ..) n⟩

abbrev charge (a : Forge) (h : q ≤ r) : Nib (hot a q) (hot a r) where
  mat _ := align _ _
  ctrl := .rise (hot a q).ctrl (hot a r).ctrl (fun i => a.rises (h i))
  eqv i := (a.rises (h i)).isEquivariant

abbrev strip (x : W.Inkpot) (n : ℕ) (h : q ≤ r) : Nib (minus x q r n) x where
  mat i := (x.ink i).muMat () _ _ n
  ctrl := .mu x.ctrl q.2 r.2 h n
  eqv _ := WW.muMat_equivariant _ _ _ _ n

variable (k : W.Bench)

abbrev stair (h : q ≤ r) : W.Stair :=
  ⟨k.root, q.val, r.val, k.light, q.2, r.2, h⟩

abbrev cut (h : q ≤ r) := (k.stair h).cut

abbrev dots (f : Nib x y) : W.Marks (k.word x) (k.word y) := f.mat

lemma bid_strip (x : W.Inkpot) (n : ℕ) (h : q ≤ r) :
    W.Bid (n • k.cut h) (n • k.cut h) (k.dots (strip x n h)) :=
  (k.stair h).peel_bid n (k.valid x)
    (z := fun i => (Leg.plate () (q.val i) (r.val i) n).reaxis (fun _ => k.root))
    (fun _ => Leg.plate_reaxis ..)

open scoped Kronecker in
private lemma align_kron (x y z : Shape) (e : x = y) :
    align x y ⊗ₖ (1 : Matrix z z ℤ) = align (x.prod z) (y.prod z) := by
  subst y
  rw [align_self, Matrix.one_kronecker_one, align_self]

private lemma bid_congr {u v} {p q} {f f' : W.Marks u v}
    (h : W.Bid p q f) (e : ∀ i, f i = f' i) : W.Bid p q f' :=
  funext e ▸ h

lemma bid_charge (a : Forge) (h : q ≤ r) :
    W.Bid (a.height • k.cut h) 0 (k.dots (charge a h)) := by
  induction a with
  | plain A =>
    refine bid_congr ((k.stair h).bid_height A) (fun i => ?_)
    exact (align_self A.obj.ι).symm
  | minus a t s n ih =>
    let z := (Leg.plate () t s n).reaxis (fun _ => k.root)
    refine bid_congr (ih.right (C.model.valid k.light W.allows (.const _ z))) (fun i => ?_)
    exact align_kron (a.word (q.val i)).ι (a.word (r.val i)).ι z.ι
      (congrArg Coeff.ι (a.rises (h i)).coeff_eq)

lemma regular (x : W.Inkpot) (n : ℕ) (h : q ≤ r) :
    Reg (k.slot k.cuts x) (n • k.cut h) := by
  rw [(k.stair h).thick_cut]
  exact (W.loose_rat.regular (k.valid x)
    (k.lays.mark_rooted (.leg _ rfl)).forest) _ k.cuts (.refl _)

lemma sep (x : W.Inkpot) (n m : ℕ) (h : q ≤ r) (e : r ≤ t) :
    IsIso (increase (QSlot (k.slot k.cuts x) [n • k.cut h]) (m • k.cut e)) := by
  suffices s : UnitCut
      (QSlot (W.XG (.rat _) (k.word x)) [n • k.cut h]) (m • k.cut e) from
    s.res (qs := n • k.cut h :: k.cuts) (killed_of_subset _ (by simp))
  rw [(k.stair h).thick_cut, (k.stair e).thick_cut]
  refine W.sep_rat k.light (k.valid x) k.root _ _ ?_
  intro i z
  change (n • Leg.band (q.val i) (r.val i)) z = 0 ∨ (m • Leg.band (r.val i) (t.val i)) z = 0
  rw [Leg.nsmul_apply, Leg.nsmul_apply]
  by_cases lt : z < r.val i
  · right
    rw [Leg.band_apply, ite_eq_right lt.not_ge, ite_eq_right (lt.trans_le (e i)).not_ge, sub_self, smul_zero]
  · left
    rw [Leg.band_apply, ite_eq_left ((h i).trans (not_lt.mp lt)), ite_eq_left (not_lt.mp lt), sub_self, smul_zero]

lemma recovers (a : Forge) (h : q ≤ r) :
    (k.slash k.cuts (charge a h)).Recovers (a.height • k.cut h) :=
  (k.bid_charge a h).recovers_eval _ (k.spokes _) (k.spokes _)

lemma wraps (x : W.Inkpot) (n : ℕ) (h : q ≤ r) :
    (k.slash k.cuts (strip x n h)).Wraps (n • k.cut h) :=
  (k.bid_strip x n h).wraps_eval _ (k.spokes _) (k.spokes _)

/-! ## The interval properties, in VP. -/

variable (a : Forge) {b : W.Cap} (n : ℕ)

abbrev rise (h : q ≤ r) (hq : k.High (hot a q) b) (hr : k.High (hot a r) b) :=
  k.drawE (charge a h) hq hr

abbrev mu (h : q ≤ r) (mx : k.High (minus x q r n) b) (hx : k.High x b) :=
  k.drawE (strip x n h) mx hx

lemma split_rise (h : q ≤ r) (hq : k.High (hot a q) b) (hr : k.High (hot a r) b) :
    IsSplitMono (k.rise a h hq hr) :=
  (k.recovers a h).split (k.regular _ _ h) (k.relE _ _ _)

lemma split_mu (h : q ≤ r) (mx : k.High (minus x q r n) b) (hx : k.High x b) :
    IsSplitMono (k.mu n h mx hx) :=
  (k.wraps x n h).split (k.regular _ _ h) (k.relE _ _ _)

lemma factors (hn : a.height ≤ n) (h : q ≤ r) (mr : k.High (minus (hot a r) q r n) b)
    (hq : k.High (hot a q) b) (hr : k.High (hot a r) b) :
    ∃ g, g ≫ k.rise a h hq hr = k.mu n h mr hr :=
  ((k.recovers a h).mono (show _ ≤ n • k.cut h from nsmul_le_nsmul_left (k.cut h).2 hn)).factors_rep
    (k.wraps _ n h) (k.relE _ _ _) (k.relE _ _ _)

lemma mv (h : q ≤ r) (e : r ≤ t)
    (mr : k.High (minus (hot a r) q r n) b) (mt : k.High (minus (hot a t) q r n) b)
    (hr : k.High (hot a r) b) (ht : k.High (hot a t) b) :
    ∃ g, SplitMV (k.mu n h mr hr) g (k.rise a e hr ht) (k.mu n h mt ht) :=
  (k.recovers a e).mv (k.wraps _ n h) (k.wraps _ n h)
    (k.regular _ _ h) (k.regular _ _ h) (k.sep _ _ _ h e) (k.sep _ _ _ h e)
    (k.conc mr) (k.conc mt) (k.relE _ _ _) (k.relE _ _ _) (k.relE _ _ _)

/-! ## Formulas on raws (definitional). -/

lemma rise_raw (h : q ≤ r) (hq : k.High (hot a q) b) (hr : k.High (hot a r) b)
    (i : W.α) :
    (k.rise a h hq hr).raw i = a.alphaQ (k.lays.valid i) (h i) (hq i) (hr i) := rfl

lemma mu_raw (h : q ≤ r) (mt : k.High (minus (hot a t) q r n) b)
    (ht : k.High (hot a t) b) (i : W.α) :
    (k.mu n h mt ht).raw i = a.muQ (k.lays.valid i) n (h i) (mt i) (ht i) := rfl

end Bench
end BSD.P4.WX

namespace BSD.P4.SoundImpl

open _root_.CategoryTheory CategoryTheory Log WX Bench Forge

variable {C : Context} {X : Ribbon}
variable (a : Forge) (v : X.Valid C) {q r t : ℝ}
variable {d : Wide.Pole (Place ℚ)} (n : ℕ)

private lemma square (h : q ≤ r) (e : r ≤ t)
    (mr : (a.minus q r n).High C X r d) (mt : (a.minus q r n).High C X t d)
    (hr : a.High C X r d) (ht : a.High C X t d) :
    a.muOver v n h mr hr ≫ a.alphaOver v e hr ht =
      (a.minus q r n).alphaOver v e mr mt ≫ a.muOver v n h mt ht := by
  apply (RawOver.forget _).map_injective
  change a.muQ v n h mr hr ≫ a.alphaQ v e hr ht =
    (a.minus q r n).alphaQ v e mr mt ≫ a.muQ v n h mt ht
  unfold muQ alphaQ
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (Shore.rat C.R).map
    ((a.mu v n h).alpha_onE e mr mt hr ht ((a.fits_mu v n h _).refl _) ((a.fits_mu v n h _).refl _)).symm

private abbrev win := basis v.block

private abbrev seat : (win v).Bench :=
  ⟨fun _ => X, _, ((covers_basis v.block).lays v).choose_spec, Budget.light_finite (ι := Unit) _⟩

private abbrev survey : (win v).vpG (.rat _) ⥤ RawOver (shop C X) :=
  VP.evalOver () ⋙ RawOver.enlarge (by
    change C.R.paletteAQ.live ((basis v.block).support ()) ≤ _
    rw [support_basis])

private abbrev padded (hq : a.High C X q d) :
    (seat v).High (hot a (cold _ q)) (P2.Ctrl.const _ d) :=
  fun _ => hq

private abbrev paddedM (mt : (a.minus q r n).High C X t d) :
    (seat v).High (minus (hot a (cold _ t)) (cold _ q) (cold _ r) n) (P2.Ctrl.const _ d) :=
  fun _ => mt

private lemma pad_le (h : q ≤ r) : cold (win v) q ≤ cold _ r := fun _ => h

private theorem carry {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E)
    {x y} {f : x ⟶ y} (h : IsSplitMono f) : IsSplitMono (F.map f) := by
  infer_instance

private lemma split_mu (h : q ≤ r) (mt : (a.minus q r n).High C X t d)
    (ht : a.High C X t d) : IsSplitMono (a.muOver v n h mt ht) :=
  carry (survey v)
    ((seat v).split_mu n (pad_le v h) (paddedM a v n mt) (padded a v ht))

/-- Specialize the VP results to a point, with supports. -/
theorem metal : a.Metal v where
  alpha_split h _ hq hr :=
    carry (survey v) ((seat v).split_rise a (pad_le v h) (padded a v hq) (padded a v hr))
  mu_split n _ _ h _ _ mt ht := split_mu a v n h mt ht
  factors := by
    intro n hn _ _ h _ mr hq hr
    obtain ⟨f,hf⟩ := (seat v).factors a n hn (pad_le v h) (paddedM a v n mr)
      (padded a v hq) (padded a v hr)
    exact ⟨(survey v).map f, ((survey v).map_comp _ _).symm.trans (congrArg (survey v).map hf)⟩
  mv n _ _ _ h e _ mr mt hr ht := by
    suffices ∃ g, SharedCat.SplitMV (a.muOver v n h mr hr) g (a.alphaOver v e hr ht)
        (a.muOver v n h mt ht) by
      obtain ⟨g,hg⟩ := this
      have := split_mu a v n h mt ht
      rwa [← (cancel_mono _).mp (hg.w.symm.trans (square a v n h e mr mt hr ht))]
    obtain ⟨g,hg⟩ := (seat v).mv a n (pad_le v h) (pad_le v e)
      (paddedM a v n mr) (paddedM a v n mt) (padded a v hr) (padded a v ht)
    exact ⟨(survey v).map g, hg.map (survey v)⟩

end BSD.P4.SoundImpl

end OAI.NumberTheory.BirchSwinnertonDyer
