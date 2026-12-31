module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Friends

/-!
Turning a cap from one axis to another.

For a beam crossing from one axis to another, turn its *source* and
then use the ordinary cap map in the target axis.
Fitting on a mileage schedule yields geometric gains in fog.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP
open scoped LiftChain Tower

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {N M : Node K R} {d e f g : Holes} {u : Tuner} {x y z p : ℕ}

namespace Node

abbrev root (N : Node K R) (d) (u) := N.Tail d u N.x
abbrev deep (N : Node K R) (p d u) := N.fog p d u N.x
abbrev rise (N : Node K R) (i : e ≤ d) (u) := (N.up i).tail u N.x

def Turn (N : Node K R) (u : Tuner) (x y : ℕ) : Prop :=
  ∀ m, (N.W.F m).CoTimer (u.trig K y) (u.trig K x) N.cuts

lemma turn_self (N : Node K R) (u x) : N.Turn u x x :=
  fun _ => Fabric.CoTimer.refl _ _ _

namespace Turn

variable (t : N.Turn u x y)

lemma trans (t : N.Turn u x y) (s : N.Turn u y z) : N.Turn u x z :=
  fun m => (s m).trans (t m)

def cap (t : N.Turn u x y) (d) : N.cap d u x ⟶l N.cap d u y :=
  N.W.capMap (fun m => (t m).capTo _)

abbrev tail (t : N.Turn u x y) (d) : N.Tail d u x ⟶t N.Tail d u y := (t.cap d).cycles 0


lemma tail_self (s : N.Turn u x x) (d) : s.tail d = Tower.Hom.id _ := by
  ext m a
  apply Subtype.ext
  exact ((s m).capTo _).map_self a.1

lemma tail_trans (s : N.Turn u y z) (d) :
    (s.tail d).comp (t.tail d) = (t.trans s).tail d := by
  ext m a
  apply Subtype.ext
  exact ((t m).capTo _).map_trans ((s m).capTo _) a.1

lemma bij (s : N.Turn u y x) (d m) : Bijective ((t.tail d).f m) := by
  exact cycles_bij (((t m).capTo _).map_bij ((s m).capTo _)) 0

lemma tail_up (i : e ≤ d) :
    (t.tail e).comp ((N.up i).tail u x) =
      ((N.up i).tail u y).comp (t.tail d) := by
  ext m a
  apply Subtype.ext
  exact ((N.W.F m).capUpTo [u.trig K x] N.cuts (N.anti i)).diamond
    ((t m).capTo _) ((t m).capTo _)
    ((N.W.F m).capUpTo [u.trig K y] N.cuts (N.anti i)) a.1

lemma load (d) : (t.tail d).comp (N.load d u x) = N.load d u y := by
  ext m a
  apply Subtype.ext
  exact (((t m).capTo _).map_slot (.refl ..) a.1).trans (congrArg _ (Fabric.To.map_self _ _))

end Turn

lemma Handle.deep_eq {T} (h : N.Handle p T) (R : Route) (hu : u.v ∈ R.S)
    {s} (hs : 0 ≤ s) :
    N.deep p R.cold u s = LinearMap.range ((N.rise (R.cold_le_climb hs) u).L p) :=
  h.fog_eq_up u _ (by rw [Route.climb, blanket_eq _ _ hu, R.cold_eq hu, add_sub_cancel_left])

end Node



lemma t_assoc {A B C D : Tower R} (f : C ⟶t D) (g : B ⟶t C) (k : A ⟶t B) :
    (f.comp g).comp k = f.comp (g.comp k) := rfl

namespace Beam

lemma tail_comp {O : Node K R} (b : Beam M e O f) (a : Beam N d M e) (u x) :
    (b.comp a).tail u x = (b.tail u x).comp (a.tail u x) := rfl

/-- The map on root tails of a beam crossing axes.
Assumes turning possible in the source. -/
def across (a : Beam N d M e) (t : N.Turn u N.x M.x) :
    N.root d u ⟶t M.root e u :=
  (a.tail u M.x).comp (t.tail d)

lemma load_across (a : Beam N d M e) (t : N.Turn u N.x M.x) :
    (M.load e u M.x).comp a.Γ = (a.across t).comp (N.load d u N.x) := by
  rw [a.load,across,t_assoc,t.load]

lemma Fits.tail {a : Beam N d M e} {b : Beam N f M g} (h : a.Fits b)
    (u x) (i : f ≤ d) (j : g ≤ e) :
    ((M.up j).tail u x).comp (a.tail u x) =
      (b.tail u x).comp ((N.up i).tail u x) := by
  rw [←tail_comp,←tail_comp,h i j]

lemma Fits.across {a : Beam N d M e} {b : Beam N f M g} (h : a.Fits b)
    (t : N.Turn u N.x M.x) (i : f ≤ d) (j : g ≤ e) :
    (M.rise j u).comp (a.across t) =
      (b.across t).comp (N.rise i u) := by
  unfold Node.rise Beam.across
  rw [←t_assoc, h.tail _ _ i j,t_assoc,
      ←t.tail_up,t_assoc]

end Beam


lemma Mileage.gains {R : Route} {ok : Holes → Holes → Prop} {r} (m : Mileage R ok r)
    {T U} (h : N.Handle p T) (k : M.Handle p U) (hu : u.v ∈ R.S)
    (t : N.Turn u N.x M.x)
    (a : Beam N R.cold M R.cold)
    (fit : ∀ d e, ok d e → ∃ b : Beam N d M e, b.Fits a) :
    Gains (N.deep p R.cold u) (M.deep p R.cold u) ((a.across t).L p) R.D r := by
  intro s w hs hw hsw
  obtain ⟨b, hb⟩ := fit (R.climb s) (R.climb w)
    (m.gain (le_add_of_nonneg_right hs) hsw)
  rw [h.deep_eq R hu hs, k.deep_eq R hu hw]
  rintro _ ⟨v,rfl⟩
  refine ⟨(b.across t).L p v, ?_⟩
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L, hb.across t (R.cold_le_climb hs), Tower.Hom.comp_L]
  rfl


/-! Naturality of turning. Windows need not have the same
comparison speeds in different layers. -/

private def same (N : Node K R) (d u x m) (t : ℝ) (ht : 0 ≤ t)
    (v w : (N.cap d u x).X m) : Prop :=
  ((N.window d u x t ht).f m).f v = ((N.window d u x t ht).f m).f w

private lemma early {m} {s r} (hs : 0 ≤ s) (i : s ≤ r) {v w}
    (h : same N d u x m r (hs.trans i) v w) :
    same N d u x m s hs v w :=
  ((N.W.F m).capEval_short [u.trig K x] _ _ hs i v).symm.trans
    ((congrArg _ h).trans ((N.W.F m).capEval_short [u.trig K x] _ _ hs i w))

namespace Node.Turn

lemma on_eval (t : N.Turn u x y) (d m z) :
    ((t.cap d).f m).f (((N.eval d u x).f m).f z) =
      ((N.eval d u y).f m).f z :=
  (((t m).capTo _).map_slot (.refl ..) z).trans (congrArg _ (Fabric.To.map_self _ _))

private lemma cont (t : N.Turn u x y) (d m s) (hs : 0 ≤ s) :
    ∃ r, ∃ hr, ∀ v w, same N d u x m r hr v w →
      same N d u y m s hs (((t.cap d).f m).f v) (((t.cap d).f m).f w) := by

  let i := (t m).capTo (N.twist d)
  obtain ⟨r,hr,j⟩ := i.step s hs
  exact ⟨r,hr,fun v w h =>
    (i.eval_map hr hs j v).trans ((congrArg _ h).trans (i.eval_map hr hs j w).symm)⟩

end Node.Turn

namespace Beam

lemma cap_turn (a : Beam N d M e) (t : N.Turn u x y) (t' : M.Turn u x y)
    (m v) :
    ((t'.cap e).f m).f (((a.cap u x).f m).f v) =
      ((a.cap u y).f m).f (((t.cap d).f m).f v) := by
  refine (M.W.F m).cap_ext [u.trig K y] _ _ fun s hs => ?_
  obtain ⟨r,hr,fr⟩ := t.cont d m s hs
  obtain ⟨q,hq,fq⟩ := t'.cont e m s hs
  obtain ⟨z,hz⟩ := N.match_window d u x m (max r q) (hr.trans (le_max_left ..)) v
  let w := ((N.eval d u x).f m).f z
  have eq :
      ((t'.cap e).f m).f (((a.cap u x).f m).f w) =
        ((a.cap u y).f m).f (((t.cap d).f m).f w) := by
    unfold w
    rw [a.on_slot,t'.on_eval,t.on_eval,a.on_slot]
  exact (Eq.symm (fq _ _ (a.window _ _ _ _ _
    (early hq (le_max_right r q) hz)))).trans
    ((congrArg _ eq).trans (a.window _ _ _ _ _ (fr w v (early hr (le_max_left r q) hz))))


lemma tail_turn (a : Beam N d M e) (t : N.Turn u x y) (t' : M.Turn u x y) :
    (t'.tail e).comp (a.tail u x) =
      (a.tail u y).comp (t.tail d) := by
  ext m v
  exact Subtype.ext (a.cap_turn t t' m v.1)

end Beam

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
