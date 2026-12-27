module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Across
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Matched
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station

/-!
# Motion on a point window

Specify the matched operations and their compatibilities with horizontal maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 Log Probe SharedCat
open _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} {A : Finset ℝ} {U : C.R.sat.C}
  (t : Mask.Test C.R A U) (W : WX C) (i : W.α)

/-- All window axes active. -/
structure Active (_t : Mask.Test C.R A U) (W : WX C) (i : W.α) : Prop where
  one : Subsingleton W.α
  axes : ∀ j, realAxis (W.k i j) ∈ A

namespace Active

abbrev baseline : Twist W.I Pole Seam :=
  Twist.rectangle (fun j => t.band.baseline C.R.b (realAxis (W.k i j)))

/-- Matched **leg-free** twists. -/
structure Match (d e : W.T) : Prop where
  src : (d.eval i).leg = 0
  tgt : (e.eval i).leg = 0
  match_twist : t.band.slope.Match (baseline t W i) (baseline t W i)
    (d.eval i).twist (e.eval i).twist

theorem match_base :
    Match t W i (LegTwist.base W.ref) (LegTwist.base W.ref) := by
  constructor <;> rw [LegTwist.eval_base] <;> try rfl
  exact Slope.match_rect_iff.mpr <| Slope.match_pi.mpr fun _ =>
    t.band.match_ref C.R.b_pos.le _

abbrev Word := W.α → Wrd W.I

abbrev Paired (x y : Word W) : Prop :=
  WW.Matched t.band.slope (x i) (y i)

abbrev Filter (W : WX C) (U : C.R.sat.C) (i : W.α) :=
  Obj.change ((VP.eval i : House C.R W.b W.B ⥤ _) ⋙ C.R.gauge U 0)

abbrev Operation (x y : Word W) :=
  Across.One (Across.charts W.I (Filter W U i)) (W.station.X x) (W.station.X y) (Match t W i)

/-- Operations across all word pairs. -/
structure Flow where
  move {x y : Word W} (hw : Paired t W i x y) : Operation t W i x y

abbrev SatOp (x x' : Word W) (ps : List (Cut W.T)) (a : W.T) :=
  Sat (W.station.slot x ps) (W.station.slot x' ps) a

abbrev pin (p : Nat.Primes) (n : ℕ) : W.Probe :=
  Sonde.mk i p n

/-- `F` acts by `f` on key `k`, as tested by the probes at one prime. -/
structure Horizontal (p : Nat.Primes) (k : WKey W.I)
    {x x' : Word W} {ps : List (Cut W.T)} {a : W.T}
    (F : SatOp W x x' ps a) (f : WOp (x i) (x' i)) : Prop where
  src : W.station.Slot ps x
  tgt : W.station.Slot ps x'
  wf : k.WFAt p
  cuts : ps.map (TMap.ofHom (W.dial.eval i)).cut = k.cuts
  single : f.Single k
  cost : f.cost ≤ a.eval i
  admits (n : ℕ) :
    f.Admits (pin W i p n).sense ((pin W i p n).cuts W.dial ps)
  rel (n : ℕ) :
    (src.test (pin W i p n)).Rel (tgt.test (pin W i p n))
      F (f.eval (pin W i p n).sense ((pin W i p n).cuts W.dial ps))

end Active

namespace WKey

variable {I : Type}

/-- Same keys up to cut thickness. For edges use the same orientation. -/
inductive Parallel : WKey I → WKey I → Prop where
  | glob : Parallel .glob .glob
  | pin {j v r s} : Parallel (.pin j v r) (.pin j v s)
  | edge {i j e f} : Parallel (.edge i j e) (.edge i j f)

lemma Parallel.refl (k : WKey I) : Parallel k k := by cases k <;> constructor

end WKey

variable {t W i}

namespace Active.Flow

/-- Compatibility with horizontal operators. -/
structure Coherent (m : Flow t W i) : Prop where
  square {x x' y y' : Word W} (hw : Paired t W i x y) (hw' : Paired t W i x' y')
      {ps qs} {a b} {F : SatOp W x x' ps a} {G : SatOp W y y' qs b}
      {p k l f g}
      (hf : Horizontal W i p k F f) (hg : Horizontal W i p l G g)
      (hk : k.Parallel l) (hm : ∀ z, HEq (f.mat p z) (g.mat p z))
      {d e d' e'} (h : Corners (Match t W i) ps qs d e)
      (h' : Corners (Match t W i) ps qs d' e')
      (hd : d + a ≤ d') (he : e + b ≤ e') :
    (Filter W U i).map (F.Γ.app d d' hd) ≫
      ((m.move hw').qslot ps qs).Γ.app d' e' h' =
    ((m.move hw).qslot ps qs).Γ.app d e h ≫
      (Filter W U i).map (G.Γ.app e e' he)

end Active.Flow

open Active

namespace Station

variable {x y : Word W} {ps : List (Cut W.T)} {a : W.T}
  {f : ∀ j, WOp (x j) (y j)}

theorem Has.horizontal (h : W.station.Has ps a f) (p : Nat.Primes) (k : WKey W.I)
    (hk : k.WFAt p) (hc : ps.map (TMap.ofHom (W.dial.eval i)).cut = k.cuts)
    (hs : (f i).Single k) :
    Horizontal W i p k (W.station.eval ps a f) (f i) where
  src := h.src
  tgt := h.tgt
  wf := hk
  cuts := hc
  single := hs
  cost := h.cost i
  admits n := h.admits (pin W i p n)
  rel n := h.rel (pin W i p n)

theorem Has.horizontalX (h : W.station.Has [] a f) (p : Nat.Primes)
    (hs : (f i).Single .glob) :
    Horizontal W i p .glob (W.station.eval [] a f) (f i) :=
  h.horizontal _ _ (WKey.wfAt_glob _) rfl hs

variable {k : Gate W.b W.I}

theorem Has.horizontalGate (h : W.station.Has (k.cuts W.dial) a f) (p : Nat.Primes)
    (hk : k.WF) (hs : (f i).Single (k.key i)) :
    Horizontal W i p (k.key i) (W.station.eval (k.cuts W.dial) a f) (f i) := by
  refine h.horizontal _ _ ⟨hk.key _,?_⟩ (k.cuts_eval ..) hs
  cases k <;> simp

theorem Works.horizontal (h : W.station.Works k a f) (p : Nat.Primes) :
    Horizontal W i p (k.key i) (W.station.eval (k.cuts W.dial) a f) (f i) :=
  h.has.horizontalGate p h.wf (h.single _)

end Station

namespace Active.Flow.Coherent

variable {m : Flow t W i} (hm : m.Coherent)
  {x x' y y' : Word W} (hw : Paired t W i x y) (hw' : Paired t W i x' y')
  {a b d e d' e' : W.T}

include hm

theorem squareX {F : SatOp W x x' [] a} {G : SatOp W y y' [] b}
    {p f g} (hf : Horizontal W i p .glob F f) (hg : Horizontal W i p .glob G g)
    (heq : ∀ z, HEq (f.mat p z) (g.mat p z))
    (h : Match t W i d e) (h' : Match t W i d' e')
    (hd : d + a ≤ d') (he : e + b ≤ e') :
    (Filter W U i).map (F.Γ.app d d' hd) ≫ (m.move hw').Γ.app d' e' h' =
      (m.move hw).Γ.app d e h ≫ (Filter W U i).map (G.Γ.app e e' he) := by
  simpa only [Across.qslot_nil_Γ] using!
    hm.square hw hw' hf hg .glob heq (Corners.nil h) (Corners.nil h') hd he

variable {f : ∀ j, WOp (x j) (x' j)} {g : ∀ j, WOp (y j) (y' j)}

theorem evalX (hf : W.station.Has [] a f) (hg : W.station.Has [] b g)
    (hs : (f i).Single .glob) (hs' : (g i).Single .glob)
    (heq : ∀ p z, HEq ((f i).mat p z) ((g i).mat p z))
    (h : Match t W i d e) (h' : Match t W i d' e')
    (hd : d + a ≤ d') (he : e + b ≤ e') :
    (Filter W U i).map ((W.station.evalX a f).Γ.app d d' hd) ≫ (m.move hw').Γ.app d' e' h' =
      (m.move hw).Γ.app d e h ≫ (Filter W U i).map ((W.station.evalX b g).Γ.app e e' he) :=
  hm.squareX hw hw' (hf.horizontalX default hs) (hg.horizontalX _ hs') (heq _) h h' hd he

theorem evalGate {k l}
    (hf : W.station.Works k a f) (hg : W.station.Works l b g)
    (hk : (k.key i).Parallel (l.key i))
    (heq : ∀ p z, HEq ((f i).mat p z) ((g i).mat p z))
    (h : Corners (Match t W i) (k.cuts W.dial) (l.cuts W.dial) d e)
    (h' : Corners (Match t W i) (k.cuts W.dial) (l.cuts W.dial) d' e')
    (hd : d + a ≤ d') (he : e + b ≤ e') :
    (Filter W U i).map ((W.station.eval _ a f).Γ.app d d' hd) ≫
      ((m.move hw').qslot _ _).Γ.app d' e' h' =
    ((m.move hw).qslot _ _).Γ.app d e h ≫
      (Filter W U i).map ((W.station.eval _ b g).Γ.app e e' he) :=
  hm.square hw hw' (hf.horizontal default) (hg.horizontal _) hk (heq _) h h' hd he

end Active.Flow.Coherent
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
