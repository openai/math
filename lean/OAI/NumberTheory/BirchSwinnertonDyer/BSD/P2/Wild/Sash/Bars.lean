module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sash.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slat
import OAI.NumberTheory.BirchSwinnertonDyer.DisplacementKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Finite

/-!
# Reducing the profile budget proof to gridded panels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

namespace Sash

open Rx Tape Guard H
open Filter Topology _root_.MeasureTheory MeasureTheory
open scoped ENNReal

variable {F : Level} {G : Fence} {v : Place F} {k : F.G} {D P Q : Rx}

/-- Panels below an increment. A panel height is covered on
its whole **closed** strip. -/
structure Bars (v : Place F) (k : F.G) (G : Fence) where
  top : Rx
  reg : top.Reg F
  chart : Chart v (k • v) top
  S : Finset (Strip F)
  h : Strip F → ℝ
  slit ⦃I⦄ : I ∈ S → G.Slit I
  pos ⦃I⦄ : I ∈ S → 0 < h I
  floor ⦃I x⦄ : I ∈ S → x ∈ I.set → h I ≤ top.seam.down F x
  le : (∑ I ∈ S, I.panel (h I)) ≤ top

namespace Bars

variable {I J : Strip F}

variable (L R : Bars v k G)

def bar (I : Strip F) := I.panel (L.h I)

def total := ∑ I ∈ L.S, L.bar I

lemma ok (i : I ∈ L.S) : (L.bar I).Reg F := (I.steps_panel (L.pos i).le).toReg

lemma ok_total : L.total.Reg F := reg_sum (fun _ i => L.ok i)

lemma pin : L.total.x = 0 := by simp [total, bar, Strip.panel]

lemma lit (i : I ∈ L.S) {x} (hx : x ∈ I.set) : 0 < L.top.seam.down F x :=
  (L.pos i).trans_le (L.floor i hx)

lemma loc (i : I ∈ L.S) : I.g • v = k • v :=
  L.chart.seam (x := I.tip) (L.lit i I.right_mem).ne'

lemma disjoint (sep : L.top ⊓ R.top = 0) (i : I ∈ L.S) (j : J ∈ R.S) :
    Disjoint I.set J.set := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h := lt_min (L.lit i hx) (R.lit j hy)
  rw [← Profile.down_inf,← seam_inf,sep] at h
  exact lt_irrefl _ h

lemma bars (hp : P.Reg F) (c : Chart v (k • v) P) (G : Fence) :
    ∃ L : Bars v k G, L.top = P ∧ L.total.seam =ᵐ[volume] G.lower P.seam := by
  obtain ⟨S,h,m,trim⟩ := Fence.panels (G.cuts_lower hp.reg.lsc) (G.lower_reg hp.reg)
  refine ⟨⟨P,hp,c,S,h,(fun _ i => (m _ i).1),(fun _ i => (m _ i).2.1),?_,
    trim.le.trans ⟨G.lower_le hp.reg.lsc,hp.nonneg.2⟩⟩,rfl,trim.ae⟩
  intro I x i hx
  exact (m _ i).2.2.trans_le (Fence.lower_closed hp.reg.lsc (m _ i).1 hx)

lemma fills (hp : P.Reg F) (c : Chart v (k • v) P) (n : P.x = 0) {d} (hd : 0 < d) :
    ∃ L : ∀ m, Bars v k (Fence.dyadic hd m), (∀ m, (L m).top = P) ∧
      Fills F P (fun m => (L m).total) := by
  choose L eq ae using fun m => bars hp c (Fence.dyadic hd m)
  refine ⟨L,eq,fun m => (L m).ok_total, fun m => (L m).le.trans_eq (eq m), ?_,
    fun m => (L m).pin.trans n.symm⟩
  rw [← F.ae_resTime]
  filter_upwards [ae_all_iff.mpr ae] with x hx
  simp only [fun m => (L m).ok_total.reg.atLevel.down_resTime, hp.reg.atLevel.down_resTime, hx]
  exact Fence.tendsto_lower hd hp.reg.lsc x

end Bars

universe u
variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
variable {w s : ℝ}

def OnBars (v : Place F) (k : F.G) (G : Fence) (s : ℝ) : Prop :=
  ∀ (L R : Bars v k G), L.top ⊓ R.top = 0 →
    Bill v k L.top R.top (ENNReal.ofReal s) →
    ∀ ⦃w D⦄, Square F w D L.total R.total → D.x = 0 →
    Paid T v w D L.total R.total s

variable {T}

lemma plain_bars {d} (hd : 0 < d)
    (h : ∀ᶠ m in atTop, OnBars T v k (Fence.dyadic hd m) s) :
    Plain T v k s := by
  intro w D P Q sq n p q c d b
  obtain ⟨L,e,f⟩ := Bars.fills sq.left c p hd
  obtain ⟨R,E,g⟩ := Bars.fills sq.right d q hd
  refine f.paid g sq (h.mono fun m hm k => hm (L m) (R m) ?_ ?_ k n)
  · rw [e,E]; exact sq.apart
  rwa [e,E]

namespace Bars

variable (L R : Bars v k G)
variable {I : Strip F}

omit [T.Detection] in
lemma fee_grid {U V : Finset (Strip F)} (u : U ⊆ L.S) (v' : V ⊆ R.S)
    (sq : Square F w D (∑ I ∈ U, L.bar I) (∑ J ∈ V, R.bar J)) (no : D.x = 0)
    (hs : 0 ≤ s) {a b : Strip F → ℝ≥0∞}
    (le : ∑ I ∈ U, a I + ∑ J ∈ V, b J ≤ ENNReal.ofReal s)
    (h : ∀ I ∈ U, ∀ J ∈ V, a I ≠ ⊤ → b J ≠ ⊤ →
      Pays T v (L.bar I) (a I).toReal (R.bar J) (b J).toReal) :
    Paid T v w D (∑ I ∈ U, L.bar I) (∑ J ∈ V, R.bar J) s := by
  obtain ⟨fa,fb⟩ := ENNReal.add_ne_top.mp (le.trans_lt ENNReal.ofReal_lt_top).ne
  have A' := ENNReal.sum_ne_top.mp fa
  have B' := ENNReal.sum_ne_top.mp fb
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal hs, ENNReal.toReal_add fa fb,
    ENNReal.toReal_sum A', ENNReal.toReal_sum B'] at r
  exact ((grid (a := fun i => (a i).toReal) (b := fun j => (b j).toReal)
    (fun i hi => ⟨L.ok (u hi),rfl, ENNReal.toReal_nonneg⟩)
    (fun j hj => ⟨R.ok (v' hj),rfl, ENNReal.toReal_nonneg⟩)
    (fun i hi j hj => h i hi j hj (A' i hi) (B' j hj))).paid sq no).more r

lemma core {x} (nz : (L.bar I).seam.down F x ≠ 0) : x ∈ I.core := by
  classical
  rw [bar,Strip.panel_down] at nz
  exact by_contra fun n => nz (_root_.ite_eq_right n)

lemma on : On (L.bar I).seam I.set := fun _ nz => I.core_sub (L.core nz)

lemma cap (i : I ∈ L.S) : Cap F (L.bar I).seam (L.h I) := by
  classical
  refine ⟨(L.ok i).reg, fun x => ?_⟩
  rw [bar,Strip.panel_down]
  split
  · exact le_rfl
  exact (L.pos i).le

end Bars

section Finite
open scoped Classical Pointwise

variable {u : FPlace F} {I J : Strip F}

lemma fin_bound (o : SameOrbit u I.tip J.tip)
    (i : I.len < Guard.period u) (j : J.len < Guard.period u) :
    ENNReal.ofReal (ratio (.finite u) I J) ≤ M u (some I.tip) (some J.tip) := by
  by_cases e : I.tip = J.tip
  · rw [e,M_self]; exact le_top
  rw [M_eq_gamma u o e,ratio, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' le_rfl ((ENNReal.ofReal_toReal_le).trans (measure_mono_ae ?_))
  filter_upwards [ae_gamma_mem_deck u] with z hz
  rw [← Strip.set_inv, ← Strip.set_mul]
  intro h
  let b := I.tip⁻¹ * J.tip
  have a : SameOrbit u z b := (deckGroup u).mul_mem ((deckGroup u).inv_mem hz) o
  have lt : |b.t - z.t| < Guard.period u := by
    have low : -I.b + J.a ≤ z.t := h.1.1
    have high : z.t ≤ -I.a + J.b := h.1.2
    change |-I.b + J.b - z.t| < _
    unfold Strip.len at i j
    rw [abs_lt]
    constructor <;> linarith
  exact TimeType.ext (a.t_eq lt) h.2

def orbitID (u : FPlace F) (I : Strip F) := orbit u I.tip

lemma orbitID_eq (rep : G.Repeats (Guard.period u)) (i : G.Slit I) (j : G.Slit J)
    {x y} (hx : x ∈ I.core) (hy : y ∈ J.core) (o : SameOrbit u x y) :
    orbitID u I = orbitID u J := by
  apply SameOrbit.orbit_eq
  obtain ⟨m,eq,g⟩ := (sameOrbit_iff u).mp o
  rw [hx.2,hy.2] at g
  refine (sameOrbit_iff u).mpr ⟨m,?_,g⟩
  have e := (j.eq (rep.gap i m) hy.1 (by constructor <;> linarith [hx.1.1,hx.1.2])).2
  exact (show J.b - I.b = _ by linarith)

namespace Bars

variable (L R : Bars (.finite u) k G)

def fiber (o) := L.S.filter (fun i => orbitID u i = o)

lemma sub (o) : L.fiber o ⊆ L.S := Finset.filter_subset _ _

def chunk (o) := ∑ I ∈ L.fiber o, L.bar I

lemma split (rep : G.Repeats (Guard.period u)) {a b} (ne : a ≠ b) :
    Apart (.finite u) (L.chunk a) (R.chunk b) := by
  have reg := reg_sum (fun J h => R.ok (R.sub b h))
  refine Apart.sum reg fun I i => (Apart.sum (L.ok (L.sub a i)) fun J j => ?_).symm
  obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp i
  obtain ⟨hj,rfl⟩ := Finset.mem_filter.mp j
  refine Apart.symm ⟨L.ok hi,R.ok hj,
    apart_down (L.ok hi) (R.ok hj) ?_ (by simp [bar,Strip.panel]),
    contact_zero ?_ (by simp [bar,Strip.panel]) (by simp [bar,Strip.panel])⟩
  · exact fun _ h g => ne (orbitID_eq rep (L.slit hi) (R.slit hj)
      (L.core h) (R.core g) (.refl ..))
  intro x
  filter_upwards [ae_gamma_mem_deck u] with y hy h g
  apply ne
  refine orbitID_eq rep (L.slit hi) (R.slit hj) (L.core h) (R.core g) ?_
  rwa [sameOrbit_def,inv_mul_cancel_left]

lemma parts (rep : G.Repeats (Guard.period u)) :
    Parts (.finite u) L.total (L.S.image (orbitID u)) L.chunk where
  reg a _ := reg_sum fun _ h => L.ok (L.sub a h)
  sum := Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem _) _
  apart _ _ _ _ := L.split L rep

variable (x : F.Time)

def tab (I : Strip F) :=
  weight u (x.g • Place.finite u) L.top (some I.tip) * peak u x R.top (some I.tip)

lemma tip_orbit (i : I ∈ L.fiber (orbit u x)) : SameOrbit u x I.tip :=
  show I.tip ∈ orbit u x by rw [← (Finset.mem_filter.mp i).2]; exact self_mem_orbit ..

lemma active (i : I ∈ L.fiber (orbit u x)) :
    some I.tip ∈ finPts u x L.top :=
  ⟨some_mem_points.mpr (L.tip_orbit x i), L.lit (L.sub _ i) I.right_mem⟩

lemma tabs :
    ∑ I ∈ L.fiber (orbit u x), L.tab R x I ≤ finCharge u x L.top R.top := by
  let t := L.fiber (orbit u x)
  let f : t → points (orbit u x) := fun i => ⟨_,(L.active x i.prop).1⟩
  rw [← t.sum_attach, Finset.attach_eq_univ, ← tsum_fintype (L := .unconditional _)]
  unfold finCharge
  refine Summable.tsum_le_tsum_of_inj f ?_ (fun _ _ => zero_le) (fun _ => le_rfl)
    ENNReal.summable ENNReal.summable
  intro i j e
  exact Subtype.ext ((L.slit (L.sub _ i.prop)).tip (L.slit (L.sub _ j.prop))
    (Option.some.inj (congrArg Subtype.val e)))

lemma pay (i : I ∈ L.fiber (orbit u x)) (j : J ∈ R.fiber (orbit u x))
    {r} (bound : ENNReal.ofReal r ≤ M u (some I.tip) (some J.tip))
    (fin : L.tab R x I ≠ ⊤) :
    L.h I * r ≤ (L.tab R x I).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal fin, ENNReal.ofReal_mul (L.pos (L.sub _ i)).le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (L.floor (L.sub _ i) I.right_mem))
    (bound.trans (le_peak _ _ (R.active x j) _))

end Bars

variable (T)

lemma finite_bars (rep : G.Repeats (Guard.period u))
    (fine : G.Fine (Guard.period u/2)) (hs : 0 ≤ s) :
    OnBars T (.finite u) k G s := by
  intro L R sep b w D sq no
  refine (L.parts rep).pairs (R.parts rep) sq fun a ha d _ e => ?_
  by_cases ne : a ≠ d
  · exact (L.split R rep ne).paid T e
  obtain rfl := not_ne_iff.mp ne
  obtain ⟨K,hK,eq⟩ := Finset.mem_image.mp ha
  subst a
  let x := K.tip
  refine L.fee_grid R (L.sub _) (R.sub _) e no hs (le_trans
    (add_le_add (L.tabs R x) (R.tabs L x)) (b x (L.loc hK))) fun I i J j f g => ?_
  have hi := L.sub _ i
  have hj := R.sub _ j
  have short {I : Strip F} (h : G.Slit I) : I.len < Guard.period u :=
    (fine.gap h).trans_lt (half_lt_self (period_pos _))
  have bound := fin_bound ((L.tip_orbit x i).symm.trans (R.tip_orbit x j))
    (short (L.slit hi)) (short (R.slit hj))
  exact box_pays T (L.cap hi) (R.cap hj) L.on R.on (L.disjoint R sep hi hj)
    (L.pay R x i j bound f) (R.pay L x j i (bound.trans_eq (M_comm ..)) g)

lemma plain_finite (hs : 0 ≤ s) :
    Plain T (.finite u) k s :=
  plain_bars (period_pos u) ((Fence.eventually_fine (period_pos u) (half_pos (period_pos u))).mono
    fun _ f => finite_bars T (Fence.repeats_dyadic (period_pos u) _) f hs)

end Finite

end Sash

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
