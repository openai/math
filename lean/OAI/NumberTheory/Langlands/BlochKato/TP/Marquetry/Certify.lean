module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Quad
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Handle
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Play
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Work

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Judgment
/-! Mill descent to judgments on inputs. -/

open FIN Function

variable {R V E : Type} [Ring R] {x y : E → V}

def Witness (r : Rack R x y) (e : E) (u : r.v (x e)) (v : r.v (y e)) : Prop :=
  ∃ a b c, r.evy e v - r.evx e u = r.el e a + r.er e b + r.ek e c

namespace Judgment

variable (D : Mill R x y) (n : ℕ)

abbrev Class (i : V) := ((D.v i).D.X n).H 1

def holds (e : E) : Submodule R ((D.A (x e)).X n × (D.A (y e)).X n) :=
  (LinearMap.range ((D.sum e).f n)).comap
    (((D.evy e).f n).comp (LinearMap.snd ..) - ((D.evx e).f n).comp (LinearMap.fst ..))

private theorem witness (e u v) :
    (u,v) ∈ holds D n e ↔ Witness (D.rack n) e u v := by
  constructor
  · rintro ⟨⟨a,b,c⟩,h⟩
    exact ⟨a,b,c,h.symm⟩
  · rintro ⟨a,b,c,h⟩
    exact ⟨⟨a,b,c⟩,h.symm⟩

variable {D} (h : D.Primed)

abbrev pass (i) : (D.A i).X n →ₗ[R] Class D n i :=
  (h.v_cart i).step n

theorem pass_surj (i) : Surjective (pass n h i) :=
  (h.v_cart i).step_surjective (h.surjH i n) (h.surjS i n)

def edge (e : E) : Submodule R (Class D n (x e) × Class D n (y e)) :=
  (holds D n e).map ((pass n h _).prodMap (pass n h _))

private theorem of_match (e u v) {a b α β}
    (m : D.raw.Match n e (pass n h _ u) (pass n h _ v) a b α β) :
    (u,v) ∈ holds D n e :=
  h.at_edge e u v m.homog (DC.pp_self ..) (DC.pp_self ..) (DC.pp_self ..) (DC.pp_self ..)

theorem matches_edge (e s t) {a b α β} (m : D.raw.Match n e s t a b α β) :
    (s,t) ∈ edge n h e := by
  obtain ⟨u,rfl⟩ := pass_surj n h _ s
  obtain ⟨v,rfl⟩ := pass_surj n h _ t
  exact ⟨(u,v),of_match n h e u v m,rfl⟩

private theorem mem_pass (e u v) :
    (pass n h _ u,pass n h _ v) ∈ edge n h e ↔ (u,v) ∈ holds D n e := by
  refine ⟨?_,fun a => ⟨(u,v),a,rfl⟩⟩
  rintro ⟨⟨u',v'⟩,k,eq⟩
  have pu : pass n h _ u = pass n h _ u' := congrArg Prod.fst eq.symm
  have pv : pass n h _ v = pass n h _ v' := congrArg Prod.snd eq.symm
  rw [← (holds D n e).sub_mem_iff_left k]
  apply of_match n h e (u-u') (v-v') (a := 0) (b := 0) (α := 0) (β := 0)
  rw [map_sub,map_sub,pu,pv,sub_self,sub_self]
  exact .zero ..

theorem criterion (e u v) :
    (pass n h _ u,pass n h _ v) ∈ edge n h e ↔ Witness (D.rack n) e u v :=
  (mem_pass n h e u v).trans (witness D n e u v)

abbrev release (D : Mill R x y) (n i) : Class D n i →ₗ[R] (D.T i).X n :=
  ((D.out i).d.f n).H 1

private theorem cut_release (i u) :
    (D.cut h.t_cart i).f n u = release D n i (pass n h i u) :=
  (h.v_cart i).step_nat (h.t_cart i) (h.out i) u

theorem through :
    CutsThrough D n (fun i => Ob.of _ (Class D n i)) (release D n) (edge n h) :=
  ⟨pass n h, pass_surj n h, fun _ => cut_release n h, mem_pass n h⟩

theorem prints (v : ∀ i, (D.T i).X n) :
    v ∈ ((D.blade h.t_cart).stage n).K ↔
    ∃ u : ∀ i, Class D n i, (∀ e, (u (x e),u (y e)) ∈ edge n h e) ∧
      ∀ i, release D n i (u i) = v i := by
  constructor
  · rintro ⟨u,⟨w,k⟩,rfl⟩
    exact ⟨fun i => pass n h i (u i),
      fun e => (mem_pass ..).mpr ⟨w e,congrFun k e⟩,
      fun i => (cut_release n h i (u i)).symm⟩
  · rintro ⟨u,k,e⟩
    choose z hz using fun i => pass_surj n h i (u i)
    have ex (j) : ∃ w, (D.sum j).f n w =
        (D.evy j).f n (z (y j)) - (D.evx j).f n (z (x j)) :=
      (mem_pass n h j (z (x j)) (z (y j))).mp (by rw [hz,hz]; exact k j)
    choose w hw using ex
    refine ⟨z,⟨w,funext hw⟩,funext fun i => (cut_release n h i (z i)).trans ?_⟩
    rw [hz,e]

end Judgment

end Judgment

section Seal
/-! Pulse boundary for any cartesian quad. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

open Function

structure Broader (q r : Quad) : Prop where
  day : r.d ≤ q.d
  hot : r.h ≤ q.h
  stake : r.s ≤ q.s
  wide : r.w ≤ q.w

namespace Gallery.Stock

variable {Y : Yard A p I} {T : Tablet K A.E.R} {g : Gallery Y T}
  (h : g.Stock)
variable (n : ℕ) (q : Quad) (l : Layer) (x : ↥Y.J)

/-- Boundary at a cartesian quad. -/
def chop (c : (q.slot (Y.vertex x l)).Cart) :
    etch (g.veneer n) x l q.w →ₗ[A.E.R] Y.box n x l q.d :=
  c.step n ∘ₗ (h.press n x l q.w).symm.toLinearMap

variable (c : (q.slot (Y.vertex x l)).Cart)

theorem chop_press (z) : h.chop n q l x c (h.press n x l q.w z) = c.step n z :=
  congrArg (c.step n) ((h.press n x l q.w).symm_apply_apply z)

theorem chop_surj
    (a : (((Y.vertex x l).slot q.h).X n).Van 1)
    (b : (((Y.vertex x l).slot q.s).X n).Van 1) :
    Surjective (h.chop n q l x c) := by
  intro y
  obtain ⟨z,hz⟩ := c.step_surjective a b y
  exact ⟨_,(h.chop_press n q l x c z).trans hz⟩

theorem chop_zero (u) :
    h.chop n q l x c u = 0 ↔
    u.val ∈ etch (g.veneer n) x l q.h ⊔ etch (g.veneer n) x l q.s := by
  obtain ⟨z,rfl⟩ := (h.press n x l q.w).surjective u
  rw [chop_press, press_val, Submodule.mem_sup]
  refine (c.step_zero z).trans ?_

  let a := ((Y.vertex x l).up q.hw).Γ.f n
  let b := ((Y.vertex x l).up q.sw).Γ.f n
  change (∃ v w, a v + b w = z) ↔ _
  constructor
  · rintro ⟨v,w,e⟩
    refine ⟨_,g.pen_mem n x l _ v,_,g.pen_mem n x l _ w,?_⟩
    rw [← e,map_add,g.pen_up,g.pen_up]
  · rintro ⟨v,p,w,p',e⟩
    rw [← g.pen_range n x] at p p'
    obtain ⟨u,rfl⟩ := p
    obtain ⟨t,rfl⟩ := p'
    refine ⟨u,t,h.pen_inj n x l q.w ?_⟩
    rw [map_add,g.pen_up,g.pen_up,e]

theorem chop_step {m : Layer} (s : Step l m) (k : (q.slot (Y.vertex x m)).Cart)
    (u v) (eq : u.val = v.val) :
    ((Y.lift x l m q.d).slot.f n).H 1 (h.chop n q l x c u) = h.chop n q m x k v := by
  obtain ⟨z,rfl⟩ := (h.press n x l q.w).surjective u
  let y := (Y.lift x l m q.w).Γ.f n z
  have vy : h.press n x m q.w y = v :=
    Subtype.ext ((h.pen_step n x q.w s z).trans eq)
  rw [← vy,chop_press,chop_press]
  have nat := (q.fits_diag (Y.lift x l m) (fun _ _ => Beam.fits_op (Y.lifting x l m) _ _)).slot
  exact (c.step_nat k nat z).symm

theorem chop_move (r : Quad) (w : Broader q r) (k : (r.slot (Y.vertex x l)).Cart)
    (u v) (eq : u.val = v.val) :
    (((Y.vertex x l).up w.day).slot.f n).H 1 (h.chop n q l x c u) =
      h.chop n r l x k v := by
  obtain ⟨z,rfl⟩ := (h.press n x l q.w).surjective u
  let G := Y.vertex x l
  let y := (G.up w.wide).Γ.f n z
  have vy : h.press n x l r.w y = v :=
    Subtype.ext ((g.pen_up n x l w.wide z).trans eq)
  rw [← vy,chop_press,chop_press]
  let m : Quad.Map q r G G := ⟨G.up w.day,G.up w.hot,G.up w.stake,G.up w.wide⟩
  have nat : Quad.Fits m :=
    ⟨Beam.fits_up G w.day w.hot, Beam.fits_up G w.day w.stake,
      Beam.fits_up G w.hot w.wide, Beam.fits_up G w.stake w.wide⟩
  exact (c.step_nat k nat.slot z).symm

end Gallery.Stock

end Seal

section Tags
/-! Tagging at all depths, validity and fullness. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

open Function

theorem broader_thaw (r : FIN.Route) (w t) :
    Broader (r.frozen w t) (r.thawed w t) :=
  ⟨r.day_le_cold,le_rfl,r.sunStake_le_stake,le_rfl⟩

theorem Trunk.broader (g : Trunk) (archS : arch ∈ g.S) (w)
    {D D' t t'} (le : D ≤ D') (h : t' ≤ t) :
    Broader ((g.r D').frozen w t') ((g.r D).frozen w t) := by
  have hd := g.cold_mono le
  have q : (g.r D).day ≤ (g.r D').day := by
    intro x
    by_cases e : x = arch
    · rw [e,(g.r D).day_arch archS,(g.r D').day_arch archS]
    · rw [(g.r D).day_ne e,(g.r D').day_ne e]
      exact hd x
  have k (v : VPlace) : Finsupp.single v (t' : ℝ) ≤ Finsupp.single v (t : ℝ) :=
    Finsupp.single_le_single.mpr (NNReal.coe_le_coe.mpr h)
  have hot : (g.r D).hot t ≤ (g.r D').hot t' := sub_le_sub q (k _)
  exact ⟨hd,hot,sub_le_sub hd (k w),sub_le_sub hot (k w)⟩

namespace Gallery.Stock

variable {Y : Yard A p I} {T : Tablet K A.E.R} {g : Gallery Y T}
  (h : g.Stock)

include h

theorem handle (x : ↥Y.J) (l) : (Y.vertex x l).Handle p {x.val} := by
  have r := h.planed x l
  exact ⟨⟨r.flat,r.canopy⟩,.nil _, Finset.mem_singleton_self _⟩

variable {w : VPlace} (hne : w ≠ arch) (n : ℕ)

include hne

theorem frozen (D t l) (x : ↥Y.J) :
    (((Y.r D).frozen w t).slot (Y.vertex x l)).Cart :=
  Quad.cart (h.handle x l) (Quad.cross_frozen _ hne t)

theorem thawed (D t l) (x : ↥Y.J) :
    (((Y.r D).thawed w t).slot (Y.vertex x l)).Cart :=
  Quad.cart (h.handle x l) (Quad.cross_thawed _ hne t)

def tags : Tags (g.veneer n) Y.toTrunk w (Y.shelf n) where
  tag D t l x := h.chop n ((Y.r D).frozen w t) l x (h.frozen hne D t l x)

/-- Tags agree with quad boundaries. -/
theorem tag_press (D t l) (x : ↥Y.J)
    (c : (((Y.r D).frozen w t).slot (Y.vertex x.val l)).Cart) (z) :
    (h.tags hne n).tag D t l x (h.press n x l ((Y.r D).wide w t) z) = c.step n z :=
  h.chop_press n ((Y.r D).frozen w t) l x c z

theorem peeled (D t x) :
    (h.tags hne n).peeled D t x = h.chop n ((Y.r D).thawed w t) wood x (h.thawed hne D t wood x) :=
  LinearMap.ext (fun u => h.chop_move n ((Y.r D).frozen w t) wood x (h.frozen hne D t wood x) _
    (broader_thaw _ w t) (h.thawed hne D t wood x) u u rfl)

theorem valid (ha : arch ∈ Y.S) : (h.tags hne n).Valid where
  ker D t l x := h.chop_zero n ((Y.r D).frozen w t) l x (h.frozen hne D t l x)
  peel D t x := by
    rw [h.peeled hne]
    exact h.chop_zero n ((Y.r D).thawed w t) wood x (h.thawed hne D t wood x)
  step D t l m s x := h.chop_step n ((Y.r D).frozen w t) l x
    (h.frozen hne D t l x) s (h.frozen hne D t m x)
  rel {D D' t t'} le k l x := h.chop_move n ((Y.r D').frozen w t') l x
    (h.frozen hne D' t' l x) ((Y.r D).frozen w t) (Y.broader ha w le k) (h.frozen hne D t l x)

theorem full [Fabric.ForestTheorem] (D) :
    ∀ᶠ t in atTop, ∀ n, (h.tags hne n).Full D t := by
  classical
  let : Fintype Layer := ⟨{.base, .brick, .wood, .glass, .crown}, by intro i; cases i <;> simp⟩
  filter_upwards [eventually_all.mpr (fun x => eventually_all.mpr
    (fun l => (h.handle x l).heat (Y.r D) w))] with t ht n
  constructor
  · intro l x
    exact h.chop_surj n ((Y.r D).frozen w t) l x (h.frozen hne D t l x)
      ((ht x l).1 n 1 (by decide)) ((ht x l).2.1 n 1 (by decide))
  · intro x
    rw [peeled]
    exact h.chop_surj n ((Y.r D).thawed w t) wood x (h.thawed hne D t wood x)
      ((ht x wood).1 n 1 (by decide)) ((ht x wood).2.2.1 n 1 (by decide))

end Gallery.Stock

end Tags

section Certify
/-! Verify Stamp conditional on test equations for sections at edges. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

namespace Yard

variable (Y : Yard A p I) {D : ℝ≥0} {w : VPlace} {t t' : ℝ≥0} {le : t ≤ t'}
  (p0 : ((Y.q D).mill w t t' le).Primed)

def judges (n) : Y.Judgments n D := by
  let e := Judgment.edge n p0
  exact e

theorem prints (n) : (Y.stamp D w t t' le n (Y.judges p0 n)).Prints := by
  intro v
  have r := Judgment.prints n p0 v
  have b : (Y.q D).Bond w t t' le := p0.t_cart
  have e : (Y.q D).band w t t' le n =
      ((((Y.q D).mill w t t' le).blade b).stage n).K := dite_eq_left b
  exact (iff_of_eq (congrArg (fun W => v ∈ W) e)).trans r

theorem judges_descend (n) : Y.Descends D w t t' le n (Y.judges p0 n) := by
  have k := Judgment.through n p0
  exact k

theorem judges_match (n e x y) {a b α β}
    (m : (Y.q D).rawTest.Match n e x y a b α β) : (x,y) ∈ Y.judges p0 n e := by
  have z := Judgment.matches_edge n p0 e x y (a := a) (b := b) (α := α) (β := β) m
  exact z

end Yard

namespace Gallery

variable {Y : Yard A p I} {T : Tablet K A.E.R} (g : Gallery Y T)

def Trace (D : ℝ≥0) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') (n : ℕ) : Prop :=
  ∀ᶠ z in atTop, ∀ (e : Edge Y.J) (x : Y.Section n e.x.val brick ((Y.r D).wide w t))
    (y : Y.Section n e.y.val brick ((Y.r D).wide w t)),
    Witness ((Y.q D).rack w t t' le n) e x y ↔
      Test (T.j n) (g.veneer n) (Y.r D) w t t' z e
        (g.pen n e.x brick ((Y.r D).wide w t) x)
        (g.pen n e.y brick ((Y.r D).wide w t) y)

namespace Stock

variable {g} (h : g.Stock) {D : ℝ≥0} {w : VPlace} (hne : w ≠ arch)
  {t t' : ℝ≥0} {le : t ≤ t'} (p0 : ((Y.q D).mill w t t' le).Primed) (n : ℕ)

theorem tags_pass (i x) :
    (h.tags hne n).tag D t brick i (h.press n i brick _ x) =
      Judgment.pass n p0 i x := by
  have eq := h.tag_press hne n D t brick i (p0.v_cart i) x
  exact eq

theorem certify (full : (h.tags hne n).Full D t) (tr : g.Trace D w t t' le n)
    (lit : ∀ᶠ s in atTop,
      (h.tags hne n).Literal (T.j n) D t t' ((Y.q D).band w t t' le n) s ∧
        ∀ e, Carriage (g.veneer n) (T.j n) (Y.r D) w t t' s e) :
    (h.tags hne n).Verified (T.j n) D t t'
      (Y.stamp D w t t' le n (Y.judges p0 n)) where
  full := full
  prints := Y.prints p0 n
  literal := lit.mono fun _ => And.left
  carriage := lit.mono fun _ => And.right
  test := by
    refine tr.mono (fun s tr' e x y => ?_)
    obtain ⟨x,rfl⟩ := (h.press n e.x brick ((Y.r D).wide w t)).surjective x
    obtain ⟨y,rfl⟩ := (h.press n e.y brick ((Y.r D).wide w t)).surjective y
    rw [h.tags_pass hne p0 n, h.tags_pass hne p0 n]
    have a := Judgment.criterion n p0 e x y
    have b := tr' e x y
    have z := a.trans b
    exact z

include h hne in
theorem work [Fabric.ForestTheorem] (ha : arch ∈ Y.S)
    (event : ∀ᶠ D in atTop, ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
      ((Y.q D).mill w t t' le).Primed ∧ ∀ n, g.Trace D w t t' le n ∧
        ∀ᶠ s in atTop, (h.tags hne n).Literal (T.j n) D t t' ((Y.q D).band w t t' le n) s ∧
        ∀ e, Carriage (g.veneer n) (T.j n) (Y.r D) w t t' s e) :
    Y.Work T w g.veneer := by
  refine ⟨h.tags hne,fun n => h.valid hne n ha,h.full hne, ?_⟩
  filter_upwards [event] with D hd
  filter_upwards [hd,h.full hne D] with t ht hf
  filter_upwards [ht] with t' ht' le n
  obtain ⟨prim,tr⟩ := ht' le
  exact ⟨_,h.certify hne prim n (hf n) (tr n).1 (tr n).2, Y.judges_descend prim n,
    fun e x y _ _ _ _ => Y.judges_match prim n e x y⟩

end Stock

end Gallery

end Certify

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
