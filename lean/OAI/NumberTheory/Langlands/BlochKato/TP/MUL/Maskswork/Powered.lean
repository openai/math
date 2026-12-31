module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Stencil
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Sidelit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Calx
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Transform
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Taps

/-!
# Powering masks

The gauge estimate gives the smallness criterion needed for the
real-label action on X. We verify mask laws there by promoting the
integral masks.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open DC Filter Studio Scale
open scoped ENNReal
open Pixel Studio.Fabric
variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def clasp (l : Light.Lace K) : Clasp (Pole K) where
  J := l.I
  fin := l.fin
  piece := l.pole
  nonneg := l.pole_nonneg
  apart := l.pole_apart
  inj := by
    intro i j e
    by_contra ne
    have h : l.pole i ⊓ l.pole j = 0 := l.pole_apart ne
    rw [← e, inf_idem] at h
    have o : l.cell i = 0 := congrArg Prod.snd h
    have pos := l.spot i
    rw [o] at pos
    exact lt_irrefl _ pos

def knot (a : Buoy I K) (u : Mesh K) (x : ℕ) : Knot I K where
  axis := x
  pole := a.pole
  rl n i := clasp (a.lace u n i)
  draw_pole := by
    have e : (fun n i => (clasp (a.lace u n i)).total) = _ :=
      funext fun n => funext (a.total_lace u n)
    rw [e]
    exact a.draw_pole

variable (p : Duo I K)

def pairL : Knot I K := knot p.a p.u p.x
def pairR : Knot I K := pairL p.swap

lemma cut_left : (pairL p).cut = p.A := rfl

lemma cut_right : (pairR p).cut = p.B := rfl

lemma lr : (pairL p).axis ≠ (pairR p).axis := p.xy

def color : Zrows p.cells →+* Color (pairL p) (pairR p) where
  toFun z n i j j' := z n ⟨i, j, j'⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma forest : Forest (hRoad I K) p.cuts :=
  (pairL p).forest₂ (pairR p) (lr p)

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {β : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P β T)
variable {U}

/-- Inputs to both layers of masks. -/
structure Powered (v : HR → Grid.Gauge U.system) (φ : Zrows I →+* (U.F I).A.End) : Prop where
  theory : Grid.Theory
  portal : RawPortal
  br : Bridge I U
  clear : U.Clear I
  air : U.Air I
  velvet : U.Velvet v
  heave : Grid.Heave v
  good {cuts} : Forest (hRoad I K) cuts → (U.dust I v).Good cuts
  rate : (U.dust I v).Row φ
  square (z : Zrows I) (x) : ∀ᶠ ω in T.env, ∀ i,
    row U I ((φ z).f x) ω i = z (T.idx ω) i • row U I x ω i

namespace Powered
variable {v : HR → Grid.Gauge U.system} {φ : Zrows I →+* (U.F I).A.End}
  (w : Powered v φ)
include w

theorem ready : Ready I U :=
  letI := w.theory
  letI := w.portal
  w.br.ready w.clear w.air

def stencil : Stencil (U.F I) where
  ink p := (w.ready.map (lr p)).comp (color p)

lemma good_pair : (U.dust I v).Good p.cuts :=
  w.good (forest p)

omit w in
lemma played {p : Duo I K} {z t x y} (h : cellwise U p z t x y) :
    Played U (color p z) t x y := h

lemma writes {z d x y} (h : Reading U (color p z) d x y) :
    (w.stencil.ink p z).Writes d d x y :=
  w.ready.writes (lr p) h

lemma paints : w.stencil.Paints := by
  intro p z m j d t e ht ha hb x y hx hy h
  let := w.portal
  have seed := (w.br.ok.fueled w.air w.clear.batch).toSeed
  rw [← cut_left] at ha
  rw [← cut_right] at hb
  exact w.writes p
    ((played h).reading w.br.ok j e ha hb (U.tap_mem seed e ht hx) (U.tap_mem seed e ht hy))

lemma ink_row (z : Zrows I) :
    w.stencil.ink p (fun n j => z n j.1) = w.rate.token p.cuts z := by
  rw [w.rate.token_eq]
  exact w.ready.pays (lr p) _ z (w.square z)

theorem selects : Dust.Select (w.good_pair p) (w.stencil.ink p) where
  uniform t d := by
    rw [w.ink_row p (fun n _ => d.rep n)]
    exact (w.rate.select (w.good_pair p)).uniform t d
  small t r r' hr hr' z hz x hx := by
    let := w.theory
    let := w.portal
    have := w.clear.batch.finite
    obtain ⟨l, ln, qp, le⟩ := uniform z r r' hz
    have high := sidelit_scaled w.clear w.velvet w.heave (lr p) (color p z) hr hr' ln qp
      (le.mono fun n le i j j' => le ⟨i, j, j'⟩)
    obtain ⟨x, hx', rfl⟩ := w.rate.toOK.mem_ball.mp hx
    obtain ⟨y, hy, h⟩ := high.reading w.clear w.air (w.velvet.rect _) (w.velvet.rect _) x.prop hx'
    have write : (w.stencil.ink p z).Writes t t x.val y := w.ready.writes (lr p) h
    unfold Op.diag
    rw [write.eqn]
    exact w.rate.toOK.rf_mem_ball hy

/-- Real masks. -/
def masks : Mask (U.dust I v).X where
  map p := (w.selects p).act

lemma bottom : w.masks.Bottom :=
  ⟨w.stencil, w.paints, fun p => ⟨w.good_pair p, w.selects p, rfl⟩⟩

lemma promotes {d z x} (h : Round d z x) :
    Dust.Promotes (w.good_pair p) (w.good_pair p) d (w.stencil.ink p z) (w.masks.map p x) :=
  (w.selects p).promotes h

lemma pays : w.masks.Pays w.rate.coef := by
  intro p x
  have prom := w.promotes p (Round.floor_round (p.ofRow x))
  have e : w.stencil.ink p (Round.floor (p.ofRow x)) =
      w.rate.token p.cuts (Round.floor x) :=
    w.ink_row p (Round.floor x)
  rw [e] at prom
  exact prom.unique (w.rate.coef_promotes _ (Round.floor_round x))

lemma promotes_cut {c} (g : (U.dust I v).Good c) (ip : p.cuts ⊆ c) (x : Aqp p.cells) :
    Dust.Promotes g g Q ((w.stencil.ink p (Round.floor x)).cut ip)
      ((w.masks.map p x).cut ip) :=
  (w.promotes p (Round.floor_round x)).restrict g g _ _

theorem ok : w.masks.OK where
  swap p x := by
    have prom := w.promotes_cut p.swap (w.good_pair p) p.cuts_swap.subset (p.flipTo x)
    have e : (w.stencil.ink p.swap (Round.floor (p.flipTo x))).cut p.cuts_swap.subset =
        w.stencil.ink p (Round.floor x) :=
      w.ready.swap (lr p) (color p (Round.floor x)) _
    rw [e] at prom
    exact prom.unique (w.promotes p (Round.floor_round x))
  left p v' c hx hy x := by
    intro q D pD qD
    let C : Set (HD I K) := {p.A, p.B, q.B}
    have good : (U.dust I v).Good C :=
      w.good ((pairL p).forest₃ (pairR p) (pairR q) p.xy hx hy)
    have ip : p.cuts ⊆ C := Set.insert_subset (by simp [C]) (by simp [C])
    have iq : q.cuts ⊆ C :=
      Set.insert_subset (show p.A ∈ C by simp [C]) (by simp [C])
    have e : (w.stencil.ink p (Round.floor (p.ofLeft x))).cut ip =
        (w.stencil.ink q (Round.floor (q.ofLeft x))).cut iq :=
      w.ready.left (lr p) (c := pairR q) hx hy _ _ (fun n i j => Round.floor x n ⟨i, j⟩)
    have prom := w.promotes_cut p good ip (p.ofLeft x)
    rw [e] at prom
    have same := prom.unique (w.promotes_cut q good iq (q.ofLeft x))
    have sub : C ⊆ D := Set.insert_subset (pD (by simp [Duo.cuts]))
      (Set.insert_subset (pD (by simp [Duo.cuts])) (Set.singleton_subset_iff.mpr
        (qD (by simp [Duo.cuts]))))
    simpa only [Op.cut_cut] using congrArg (fun f => f.cut sub) same

end Powered

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
