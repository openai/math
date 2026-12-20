module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Weather
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ConvoyContext
import OAI.NumberTheory.RankCircuits.Aero.Lift

/-!
# Convexity on exact days

At actual day samples the base distances are exact. The moving
ledger paths are convex in context cost by RC/Aero convoy rules.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {ξ β : Type}

/-- Daylight condition: apartment distances exact on this tick. -/
structure Clear (i : (self p).State D.S) : Prop where
  dist (x y : Base) : i.price.dist (D.a.site x) (D.a.site y) = dist x y

lemma clear (G : Gala c) (v j) : ∀ᶠ i in (G.day v j).f, Clear i.pf := by
  apply eventually_map.mp
  rw [G.good v.val j]
  change ∀ᶠ p in j.f.toFilter, Clear p.2.state
  exact .of_forall fun p => ⟨fun x y => (p.2.dist x y).trans (by simp)⟩

variable {t : ℝ}

abbrev box (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : State D.S p) :=
  (self p).window (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩) i.pf

open OAI.NumberTheory.Transcendence.Tensor in
lemma path (ht : t ∈ Set.Ioo (0:ℝ) 1) {i : State D.S p} (hi : Clear i.pf)
    {x y z : Base} (hz : z = (1-t) • x + t • y) :
    (box ht i).Paths (D.a.site x) (D.a.site y) (D.a.site z) := by
  simp only [Aero.Window.Paths, WireGeometry.Between, box, Aero.Inner.window_dist, hi.dist, hz]
  exact Aero.mix_dist ⟨ht.1.le,ht.2.le⟩ x y

/-- An interpolable path of ledgers on clear days by raw representatives. -/
structure Moves (f : ℝ → Pouch D p ξ) : Prop where
  drifts : ∃ r : ℝ → ∀ i : State D.S p, Aero.Ledger i.market ξ,
    (∀ a, f a = stash (pack (r a))) ∧
    (∀ a b (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : State D.S p), Clear i.pf →
      Aero.Convoy (box ht i) (r a i) (r b i) (r ((1-t)*a+t*b) i) 0)

lemma Moves.convex [Finite ξ] {f : ℝ → Pouch D p ξ} (h : Moves f) {d : Day D.S p}
    (hd : ∀ᶠ i in d.f, Clear i.pf) (z : Pouch D p ξ) :
    ConvexTab fun t => tab d (z + f t) where
  le {a b r s} hr hs {t} ht := by
    obtain ⟨g,hg,convoy⟩ := h.drifts
    obtain ⟨z,rfl⟩ := stash_surj z
    obtain ⟨z,rfl⟩ := pack_surj z
    have test (j) :
        Tendsto (fun i => Aero.cost (z i + g j i)) d.f
          (𝓝 (tab d (stash (pack z) + f j))) := by
      rw [hg, ← map_add, tab_stash, ← pack_add]
      exact cost_spec ..
    apply eclose
    intro ε hε
    apply le_of_tendsto (test _)
    have r' : (r:EReal) < ↑(r+ε) := EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)
    have s' : (s:EReal) < ↑(s+ε) := EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)
    filter_upwards [hd, (test a).eventually_le_const (hr.trans_lt r'),
      (test b).eventually_le_const (hs.trans_lt s')] with i hi ha hb
    rw [← EReal.coe_add, show (1-t)*r+t*s+ε = (1-t)*(r+ε)+t*(s+ε)+0 by ring]
    exact (convoy _ _ _ ht i hi).context _ ha hb

lemma Moves.zero : Moves (fun _ => (0 : Pouch D p ξ)) :=
  ⟨fun _ _ => 0, fun _ => rfl, fun _ _ _ _ _ _ => Aero.convoy_zero⟩

lemma Moves.add {f g : ℝ → Pouch D p ξ} (h : Moves f) (h' : Moves g) :
    Moves (fun t => f t + g t) := by
  obtain ⟨z,hz,b⟩ := h.drifts
  obtain ⟨w,hw,c⟩ := h'.drifts
  refine ⟨fun t i => z t i + w t i,
    fun _ => by rw [pack_add, map_add, hz, hw],
    fun _ _ _ ht _ hi => (b _ _ _ ht _ hi).plus (c _ _ _ ht _ hi)⟩

lemma Moves.sum {I : Type} [Fintype I] {f : I → ℝ → Pouch D p ξ}
    (h : ∀ j, Moves (f j)) :
    Moves (fun t => ∑ j, f j t) := by
  classical
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Moves.zero
  | insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

lemma moves_cash {f : ℝ → ℝ} (h : ∀ a b t, f ((1-t)*a+t*b) = (1-t)*f a+t*f b) :
    Moves (fun t => (cash (f t) : Pouch D p ξ)) :=
  ⟨fun a _ => Aero.coin (f a), fun _ => rfl,
    fun _ _ _ _ _ _ => (Aero.convoy_coin ..).weaken (by rw [h, sub_self])⟩

lemma moves_badge [Finite ξ] [Nonempty ξ] (o v : Base) (x : ξ → β) :
    Moves (fun t => badge D p (o + t • v) x) := by
  refine ⟨fun t i => Aero.stamp i.market (D.a.site (o+t • v)) x,
    fun _ => rfl, fun a b t ht i hi => ?_⟩
  have e : o + ((1-t)*a+t*b) • v = (1-t) • (o + a • v) + t • (o + b • v) := by module
  exact (Aero.convoy_stamp ⟨_,_,_,path ht hi e⟩ x _).weaken (by simp)

lemma moves_double [Finite ξ] [Nonempty ξ] (o d e : Base) (x : ξ → β) :
    Moves (double D p o d e x 1) := by
  unfold double
  simp only [one_smul]
  exact ((moves_badge ..).add (moves_badge ..)).add (moves_cash (fun _ _ _ => by ring))

section Hit
open Aero OAI.NumberTheory.Transcendence.Tensor

variable {K S T L : Type} [Field K] [Field L]
variable {v : AbsoluteValue L ℝ} {W : Finset S → ℝ}
variable {q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v} {w : Window q t T}

/-- Convoy for a hit with moving column. Adapted from Market/Vat/Blend. -/
lemma hit_convoy (C : Charge.Card K) (σ : K →+* L)
    (n : ℕ+) (x : ξ → C.X) {l r m} (hp : w.Paths l r m) (s : S)
    (a b : ℝ) :
    Convoy w (C.ledger σ _ n x l s a 1)
      (C.ledger σ _ n x r s b 1) (C.ledger σ _ n x m s ((1-t)*a+t*b) 1) 0 := by
  refine Convoy.plus ?_ ((convoy_coin ..).weaken (le_of_eq (by ring)))
  let u (z) := C.dev n x (S:=Lane w) ⟨_,_,_,hp⟩ ⟨_,_,_,w.paths_refl s⟩ z 1
  let d : Truck w (ξ → L) :=
    ⟨_, (u a).loc, Layout.finite_supp _, fun i x => σ ((u a).val i x),
     (u a).w, (u b).w, (u ((1-t)*a+t*b)).w,
     (u a).isScore, (u b).isScore, (u ((1-t)*a+t*b)).isScore,
     by intro; dsimp [u, Charge.Card.dev, Charge.Card.render]; apply le_of_eq; ring⟩
  refine ⟨d, _, ?_, ?_, ?_, rfl, ?_⟩
  · exact Layout.finite_supp _
  · exact congrArg _ (dev_congr (by rw [Layout.map_prod, Layout.map_atom, Layout.map_atom]))
  · exact congrArg _ (dev_congr (by rw [Layout.map_prod, Layout.map_atom, Layout.map_atom]))
  rw [map_zero, add_zero]
  exact le_of_eq (congrArg _ (dev_congr (by
    rw [Layout.map_prod, Layout.map_prod]
    simp only [Layout.map_atom])))

end Hit

lemma moves_thump (v : FinPlace F) (q : Charge.Card F) (x : ξ → q.X) (o d : Base) :
    Moves (thump D v q x o d 1) := by
  unfold thump
  simp only [one_smul, one_mul]
  refine ⟨fun t i => q.ledger v.2 i.market ⟨i.t,i.pos⟩ x
    (D.a.site (o + t • d)) (D.a.site o) t 1, fun _ => rfl,
    fun _ _ _ ht _ hi => hit_convoy _ _ _ _ (path ht hi (by module)) _ _ _⟩

lemma weather {v : FinPlace F} {g : Day D.S v.1} (h : ∀ᶠ i in g.f, Clear i.pf) :
    Weather v g where
  stamps _ _ _ _ := (Moves.sum (fun _ => moves_badge ..)).convex h _
  move_double _ _ _ _ _ := (moves_double ..).convex h _
  move_thump _ _ _ _ _ := (moves_thump ..).convex h _

public theorem weatherAPI : WeatherAPI where
  day G v j := weather (clear G v j)

end OAI.NumberTheory.BSD.RADCOM.CT
