module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Proof.Travel

/-!
# Short seam phase API

These comparison and composition laws use the
[admissibility conditions](../Ready.lean) for each phase.

-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

namespace Ready

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}
variable {e' e'' : Crossing (hs.wx u)} {f' f'' : (hs.wx u).Depth} {F' : Flavor I}
  {w' : (hs.wx u).α → Wrd (hs.wx u).I} {ps' : List (Cut (hs.wx u).T)}

/-- Centrality with respect to integral arrows. Target is on a free forest. -/
lemma central (h : Ready P e f F) (h' : Ready P e' f' F)
    (x : e.x = e'.x) (y : e.y = e'.y)
    (fr : Free (hs.wx u) ps')
    (hw : (hs.wx u).Valid w) (hw' : (hs.wx u).Valid w')
    (k : Forced e w ps) (k' : Forced e' w' ps')
    {d} (g : Sat (WX.Paint.origin (hs.wx u) w ps) (WX.Paint.origin (hs.wx u) w' ps') d)
    {d'} (a : charge e f + d ≤ d') (b : d + charge e' f' ≤ d') :
    ((h.on hw k).comp ((P.paint hs).push g)).relax a =
    (((P.paint hs).push g).comp (h'.on hw' k')).relax b := by
  exact Proof.central h h' x y fr hw hw' k k' g a b

lemma compare (h : Ready P e f F) (h' : Ready P e' f' F)
    (x : e.x = e'.x) (y : e.y = e'.y)
    (fr : Free (hs.wx u) ps) (hw : (hs.wx u).Valid w)
    (k : Forced e w ps) (k' : Forced e' w ps)
    {d} (a : charge e f ≤ d) (a' : charge e' f' ≤ d) :
    (h.on hw k).relax a = (h'.on hw k').relax a' := by
  have m := h.central h' x y fr hw hw k k' (.id _)
    ((add_zero _).le.trans a) ((zero_add _).le.trans a')
  simpa only [WX.Paint.push_id,Sat.comp_id,Sat.id_comp,Sat.relax_relax] using m

lemma edge_relax (h : Ready P e f F) (h' : Ready P e f' F)
    (le : charge e f ≤ charge e f') (hw : (hs.wx u).Valid w) :
    (h.edge hw).relax le = h'.edge hw := by
  have m := h.compare h' rfl rfl (free_edge e) hw
    (forced_single _ _ rfl) (forced_single _ _ rfl) le le_rfl
  rw [on_self,on_self] at m
  exact m

lemma relax (h : Ready P e f F) (h' : Ready P e f' F)
    (le : charge e f ≤ charge e f') (hw : (hs.wx u).Valid w)
    (k : Forced e w ps) :
    (h.on hw k).relax le = h'.on hw k := by
  unfold Ready.on
  rw [← Sat.descend_relax,h.edge_relax h']

/-- Swap on a forest. -/
lemma swap (h : Ready P e f F) (h' : Ready P e' f' F')
    (fr : Free (hs.wx u) ps) (hw : (hs.wx u).Valid w)
    (k : Forced e w ps) (k' : Forced e' w ps) :
    (h.on hw k).comp (h'.on hw k') =
    ((h'.on hw k').comp (h.on hw k)).relax (add_comm ..).le := by
  exact Proof.swap h h' fr hw k k'

variable {b b' b'' o : I → ℝ}

/-- Triangle, after relaxing costs. -/
lemma triangle (h : Ready P e f (.exp b)) (h' : Ready P e' f' (.exp b'))
    (h'' : Ready P e'' f'' (.exp b''))
    (x : e.x = e''.x) (y : e.y = e'.x) (z : e'.y = e''.y) (sum : b + b' = b'')
    (fr : Free (hs.wx u) ps) (hw : (hs.wx u).Valid w)
    (k : Forced e w ps) (k' : Forced e' w ps) (k'' : Forced e'' w ps)
    {d} (a : charge e f + charge e' f' ≤ d) (c : charge e'' f'' ≤ d) :
    ((h.on hw k).comp (h'.on hw k')).relax a =
    (h''.on hw k'').relax c := by
  exact Proof.triangle h h' h'' x y z sum fr hw k k' k'' a c

lemma roundtrip (h : Ready P e f (.exp b)) (h' : Ready P e' f' (.exp b'))
    (x : e.x = e'.y) (y : e.y = e'.x) (sum : b + b' = 0)
    (fr : Free (hs.wx u) ps) (hw : (hs.wx u).Valid w)
    (k : Forced e w ps) (k' : Forced e' w ps) :
    (h.on hw k).comp (h'.on hw k') =
    (Sat.id _).relax (add_nonneg h.charge_nonneg h'.charge_nonneg) := by
  exact Proof.roundtrip h h' x y sum fr hw k k'

lemma stripe_full (h : Ready P e f (.stripe o))
    (full : ∀ i, (e.p i).times ⊆ (grid (o i)).stripe)
    (hw : (hs.wx u).Valid w) :
    h.edge hw = (Sat.id _).relax h.charge_nonneg := by
  exact Proof.stripe_full h full hw

lemma stripe_void (h : Ready P e f (.stripe o))
    (void : ∀ i, (e.p i).times ⊆ (grid (o i)).stripeᶜ)
    (hw : (hs.wx u).Valid w) :
    h.edge hw = 0 := by
  exact Proof.stripe_void h void hw

lemma stripe_eq (h : Ready P e f (.stripe o)) {o'} (h' : Ready P e f (.stripe o'))
    (agree : ∀ i t, t ∈ (e.p i).times →
      (t ∈ (grid (o i)).stripe ↔ t ∈ (grid (o' i)).stripe))
    (hw : (hs.wx u).Valid w) :
    h.edge hw = h'.edge hw := by
  exact Proof.stripe_eq h h' agree hw

lemma saw_zero (h : Ready P e f (.saw o 0))
    (h' : Ready P e f (.exp (-o)))
    (hw : (hs.wx u).Valid w) :
    h.edge hw = h'.edge hw := by
  exact Proof.saw_zero h h' hw

/-! ### Reindexing and products

We state these with arbitrary trays specifying the singleton slots; thus one may
use any description of the geometry as long as one shows it equals the edge.
-/

variable {Q : Rail v} {r : J → I}
variable {e₂ : Crossing (hs.wx v)} {f₂ : (hs.wx v).Depth} {F₂ : Flavor J}

lemma along (h : Ready P e f F) (hr : P.Pass Q r) (h₂ : Ready Q e₂ f₂ F₂)
    (seam : e.step (hs.step r hr.param) = e₂)
    (fee : feeStep (hs.step r hr.param) f = f₂) (flavor : F.reindex r = F₂)
    {x : (hs.wx u).Tray} {y : (hs.wx v).Tray}
    (hx : x.Blank) (hy : y.Blank) (m : (hs.step r hr.param).MatchTray x y)
    (l : x.ps = [e.cut]) (l₂ : y.ps = [e₂.cut]) :
    ((hr.along hs).txn hx hy m).Rel ((hr.along hs).txn hx hy m)
      (h.on hx.1 (forced_single _ _ l)) (h₂.on hy.1 (forced_single _ _ l₂)) := by
  exact Proof.along h hr h₂ seam fee flavor hx hy m l l₂

open WX.Limb
variable {t z : Finset ℝ} {hz : C.Zone z} {d : SplitZone s t z}
variable {x : ((hz.mono d.sub_left).wx u).Tray}
  {y : ((hz.mono d.sub_right).wx u).Tray} {a : (hz.wx u).Tray}
  {E : Crossing (hz.wx u)} {g : (hz.wx u).Depth}

lemma pair_left {c : Crossing ((hz.mono d.sub_left).wx u)}
    {p : ((hz.mono d.sub_left).wx u).Depth}
    (h : Ready P c p F) (h₂ : Ready P E g F)
    (seam : c.step (d.limbL hz u).step = E)
    (fee : feeStep (d.limbL hz u).step p = g)
    (q : QWeft (d.limbL hz u) (d.limbR hz u) (.clear _) x y a)
    (edge : x.ps = [c.cut]) (nil : y.ps = []) (final : a.ps = [E.cut]) :
    ((P.pair hz d).stack q).Rel ((P.pair hz d).stack q)
      (h.on q.left (forced_single _ _ edge)) (.id _)
      (h₂.on q.final (forced_single _ _ final)) := by
  exact Proof.pair_left h h₂ seam fee q edge nil final

lemma pair_right {c : Crossing ((hz.mono d.sub_right).wx u)}
    {p : ((hz.mono d.sub_right).wx u).Depth}
    (h : Ready P c p F) (h₂ : Ready P E g F)
    (seam : c.step (d.limbR hz u).step = E)
    (fee : feeStep (d.limbR hz u).step p = g)
    (q : QWeft (d.limbL hz u) (d.limbR hz u) (.clear _) x y a)
    (edge : y.ps = [c.cut]) (nil : x.ps = []) (final : a.ps = [E.cut]) :
    ((P.pair hz d).stack q).Rel ((P.pair hz d).stack q)
      (.id _) (h.on q.right (forced_single _ _ edge))
      (h₂.on q.final (forced_single _ _ final)) := by
  exact Proof.pair_right h h₂ seam fee q edge nil final


end Ready

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
