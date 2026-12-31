module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Intercom
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Channel.Wiring

/-! Scaled and hopped edge readings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

namespace Line
open Lab
variable {R : Type} [Ring R] {p : ℕ}

def left (ι κ : Type) (V : Type) [AddCommGroup V] [Module R V] :
    (ι → V) →ₗ[R] (ι ⊕ κ → V) :=
  LinearMap.pi (Sum.elim LinearMap.proj 0)

variable (ι κ : Type)

lemma left_apply (V : Type) [AddCommGroup V] [Module R V] (v) :
    left (R := R) ι κ V v = Sum.elim v 0 :=
  funext (by rintro (_|_) <;> rfl)

lemma reaches_left (p : ℕ) [Fintype ι] [Fintype κ] (X : LiftChain R) :
    (grid p ι X).Reaches (grid p (ι ⊕ κ) X)
      (fun _ v => Sum.elim v 0) (left ι κ (node p X)) := by
  unfold left
  refine pi (A := grid p ι X) (F := fun i _ v => Sum.elim v 0 i) ?_
  rintro (i|i)
  · exact proj p X i
  · exact zero

end Line

namespace Lab.Channel

open Studio Local BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
  {c q r : Channel U p} {ι : Type} {x : ℕ}
  (g : Gleam p U (tack K))

lemma knob_wire (h : c.Sees x) (k : q.Sees x) (i : c.To q) (a z) :
    wire i (knob g h a z) = knob g k a (wire i z) := by
  have e := congrArg (port p) (chain_amp g h k i a)
  rw [port_comp, port_comp] at e
  have hz := DFunLike.congr_fun e z
  exact hz

abbrev tap (i : c.To q) (m)
    (v : ι → (c.line.X m).cycles 0) :=
  fun j => ((chain i).f m).cycles 0 (v j)

lemma tap_val (i : c.To q) (m) (v : ι → (c.line.X m).cycles 0) (j) :
    (tap i m v j).val = (i m).map.f (v j).val := rfl

variable [Fintype ι]

lemma reaches_tap (ι : Type) [Fintype ι] (i : c.To q) :
    (Line.grid p ι c.line).Reaches (Line.grid p ι q.line) (tap i) (across (wire i)) :=
  Line.map p ι (chain i)

lemma reaches_scale (h : q.Sees x) (k : r.Sees x)
    (M : Matrix ι ι (Light p)) (i : c.To q) (j : q.To r) :
    (Line.grid p ι c.line).Reaches (Line.grid p ι r.line)
      (fun m v => tap j m (Line.stripAt (M.map (amp g h)) m (tap i m v)))
      (via (knob g k) M ∘ₗ across (wire (i.trans j))) := by
  have comm : via (knob g k) M ∘ₗ across (wire (i.trans j)) =
      across (wire j) ∘ₗ via (knob g h) M ∘ₗ across (wire i) := by
    refine LinearMap.ext fun v => funext fun a => ?_
    change ∑ t, knob g k (M a t) (wire (i.trans j) (v t)) =
      wire j (∑ t, knob g h (M a t) (wire i (v t)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [knob_wire g h k, route]
  erw [comm]
  have d : (Line.grid p ι q.line).Reaches (Line.grid p ι q.line)
      (Line.stripAt (M.map (amp g h))) (via (knob g h) M) := by
    have s := Line.strip p (M.map (amp g h))
    exact s
  exact (reaches_tap ι j).comp (d.comp (reaches_tap ι i))

end Lab.Channel

open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Wald Function
open scoped Tower
variable (j : Office F)
local notation "N" => h.net j b D
local notation "P" => Bench.Net.wire (h.net j b D)
open Bench

open Lab Channel

variable (o : F.Opus b)
local notation "B" => F.band
local notation "T" => h.trio g o
local notation "G" => Trio.pilot (h.trio g o)

def LitUp (e : Edge F.J) :=
  Line.grid p F.kit.Wide ((T).paid e).line

abbrev bean (F : Festival A p I) (b : Board) :=
  (Shader.ofKit F.wing.over).rise b.C b.C b.B b.C

abbrev wax (e : Edge F.J) (m) (x : (Col F e.x).X.X m) :
    (h.LitUp g o e).X.X m :=
  tap ((T).coin e) m
    (Line.stripAt ((bean F b).map (amp F.g (F.band.edge b e 0).sees))
      m (tap ((T).lanes e 0).1 m x))

abbrev way (e : Edge F.J) (m) (y : (Col F e.y).X.X m) :
    (h.LitUp g o e).X.X m :=
  Line.stripAt ((T).flap e) m (tap ((T).lanes e 0).2 m y)

lemma reaches_way (e : Edge F.J) :
    (Col F e.y).Reaches (h.LitUp g o e) (h.way g o e) ((T).wy e) := by
  have s := (Line.strip p ((T).flap e)).comp (reaches_tap _ ((T).lanes e 0).2)
  exact s

lemma reaches_wax (pl : (panel p b).Placed b) (e : Edge F.J) :
    (Col F e.x).Reaches (h.LitUp g o e) (h.wax g o e) ((T).wx e) := by
  have s := reaches_scale F.g (F.band.edge b e 0).sees ((T).paid e).sees
    (bean F b) ((T).lanes e 0).1 ((T).coin e)
  unfold Trio.wx Panel.next
  erw [pl.next_eq_rise (e := b.C)]
  exact s

set_option backward.isDefEq.respectTransparency.types false in
def credit (e : Edge F.J) :=
  Line.left I F.kit.Pos _ ∘ₗ Lab.across ((G).pay e) ∘ₗ (h.play g e).toLinearMap

lemma credit_apply (e : Edge F.J) (v) :
    h.credit g o e v = Sum.elim (Lab.across ((G).pay e) (h.play g e v)) 0 :=
  Line.left_apply _ _ _ (R := A.E.R) (Lab.across ((G).pay e) (h.play g e v))

abbrev credited (e : Edge F.J) (m) (z : (Output e g).X.X m) :
    (h.LitUp g o e).X.X m :=
  Sum.elim (tap ((T).pay e) m (fun i =>
    (F.coat.dec e.x b.B b.C m (b.rim K e) (-drip K e.x (Q).cold) i).cycles 0 z)) 0

lemma reaches_credit (e : Edge F.J) :
    (Output e g).Reaches (h.LitUp g o e) (h.credited g o e) (h.credit g o e) := by
  have s := (Line.reaches_left I F.kit.Pos p ((T).paid e).line).comp
    ((reaches_tap I ((T).pay e)).comp (h.reaches_play g e))
  exact s

abbrev fileUp (e : Edge F.J) (m) (z : (Output e g).X.X m) :=
  (((F.tier.patch e.x b.B b.C).F m).capUp [tuner p |>.trig K e.x] (b.rim K e)
    ((T).cost e e.x)).cycles 0 z

variable (e : Edge F.J)
local notation "V" => F.band.house b e
local notation "C" => F.band.edge b e 0

lemma wax_val (m x i) :
    (h.wax g o e m x i).val =
      ((V).up m ((T).charge e)).f
        (glide ((V).capL m 0) (bean F b)
          (fun j => (((T).lanes e 0).1 m).map.f (x j).val) i) := by
  unfold wax
  rw [tap_val, Line.stripVal]
  rfl

lemma way_val (m y i) :
    (h.way g o e m y i).val =
      DC.matVec (((T).flap e).map (·.f m))
        (fun j => (((T).lanes e 0).2 m).map.f (y j).val) i := by
  have s := Line.stripVal ((T).flap e) m (tap ((T).lanes e 0).2 m y) i
  exact s

lemma credited_val (m z i) :
    (h.credited g o e m z i).val =
      Sum.elim (F.coat.cab e.x b.B b.C m (b.rim K e) ((T).price e)
        (h.fileUp g o e m z).val) 0 i := by
  rcases i with i|i
  · have s := F.coat.dec_up e.x b.B b.C m (b.rim K e) ((T).cost e e.x) i z.val
    exact s.symm
  · rfl

lemma difference (m x y z)
    (eq : h.credited g o e m z = h.way g o e m y - h.wax g o e m x) :
    Difference F.coat F.wing F.g e.x e.y (FIN.side K (b.win e))
      b.C b.B b.C ((T).fee e) ((T).charge e) ((T).flap e) m
      (fun i => (((T).lanes e 0).1 m).map.f (x i).val)
      (fun i => (((T).lanes e 0).2 m).map.f (y i).val) (h.fileUp g o e m z) := by
  funext i
  have val : (h.way g o e m y i).val - (h.wax g o e m x i).val =
      (h.credited g o e m z i).val := by
    erw [eq]
    rfl
  rw [wax_val, way_val, credited_val] at val
  exact val

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
