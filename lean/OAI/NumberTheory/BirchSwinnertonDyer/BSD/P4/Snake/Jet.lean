module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinWind

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Replace

/-!
# Station payload for a positive face map

Explicit formula in a performed positive list.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


set_option maxHeartbeats 30000
namespace Perf

variable (X : Perf C T v u)

def cable (x y : ℝ) : J → Spoke :=
  if x = y then fun _ => 0 else X.spoke (x,y)

lemma cable_eq (p : x < y) : X.cable x y = X.spoke (x,y) := ite_eq_right p.ne

lemma cable_self (x) : X.cable x x = fun _ => 0 := ite_eq_left rfl

variable (o) (a b : ↥(o.axes T))

abbrev jet (k : J) : WOp (X.mark a k) (X.mark b k) :=
  ((X.cable a b k).go a b (X.tone a k) (X.tone b k)).op

def jetPrice : (X.W o).T :=
  if (a : ℝ) = (b : ℝ) then 0 else (X.W o).pole b (X.ticket (a,b))

lemma jet_live (l : Live (o.axes T) e) : X.jet o l.src l.dst = X.sail o l := by
  funext k
  rw [jet,X.cable_eq l.lt,Spoke.go_move _ _ _ l.lt'.ne]

lemma jetPrice_live (l : Live (o.axes T) e) : X.jetPrice o l.src l.dst = X.price o l :=
  ite_eq_right l.lt.ne

abbrev jetSat (ps) :=
  (X.W o).realize ps (X.jetPrice o a b) (X.jet o a b)

abbrev fly (ps d) := (X.jetSat o a b ps).advance d

lemma jet_works : (X.W o).station.Works .glob 0 (X.jet o a a) := by
  unfold jet
  simp only [Spoke.go_same]
  exact Wrd.rise_works (X.tone_ctrl _) (X.tone_ctrl _) (.inl (Budget.light_basic _))
    (fun k => Wrd.rise_refl _) _

lemma jet_id : (X.W o).realize [] 0 (X.jet o a a) = Sat.id _ := by
  have w := X.jet_works o a
  have s := w.has.src
  refine (w.has.eval_eq w.single w.wf s.id (by simp) ?_).trans s.eval_id
  intro i p g _
  rw [jet,Spoke.mat_go,div_self',map_one,Ribbon.align_self,Matrix.castInt_one]
  exact Matrix.one_mul _

lemma fly_self {ps} (s : (X.W o).station.Slot ps (X.mark a)) :
    X.fly o a a ps 0 = Sat.id _ := by
  rw [fly,jetSat,jetPrice,ite_eq_left rfl]
  rw [Sat.advance_self]
  rw [← (X.W o).descend_realize (ps := []) (X.jet_works o a).has s s (List.nil_subset _),
    jet_id,Sat.descend_id]

variable {X o} {K : Finset ℝ} (q : K ⊆ T.posLists) (sub : K ⊆ o.axes T)
        {F G : List (Edge ℝ)}

abbrev atAxis (hx : x ∈ K) : ↥(o.axes T) := ⟨x,sub hx⟩

include q in
private lemma seat (fr : Forest F) (hx : x ∈ K) :
    (X.W o).station.Slot (X.cuts _ F) (X.mark (atAxis sub hx)) :=
  X.solid _ (X.valid_word o ((Line.single q sub).v hx)) fr

namespace Player

variable (D : X.Player o) (dim : D.glow = .dim ..)
include dim

private lemma playOn_pos (fr : Forest F)
    (hx : x ∈ K) (hy : y ∈ K) (h : x < y) (mem : (x,y) ∈ F) (p : T.scene.Covers F [(x,y)]) :
    D.playOn ((Line.single q sub).run hx hy h) p =
      D.paint.push (X.fly o (atAxis sub hx) (atAxis sub hy) _ _) := by
  let r := (Line.single q sub).run hx hy h
  have inc : X.cuts (o.axes T) [(x,y)] ⊆ X.cuts _ F :=
    List.map_subset _ (fun _ a => List.mem_singleton.mp a ▸ mem)
  rw [D.playOn_dim _ _ dim fr]
  refine congrArg D.paint.push ?_
  rw [fly,jetSat,X.jetPrice_live o r.live, X.jet_live o r.live]
  apply congrArg (Sat.advance · _)
  rw [strikeOn,X.strike_pos]
  exact (X.W o).descend_realize (X.has_sail _ _) (seat q sub fr hx) (seat q sub fr hy) inc

lemma glide_pos (fr : Forest F)
    (hx : x ∈ K) (hy : y ∈ K) (h : x ≤ y) (mem : x < y → (x,y) ∈ F)
    (p : x < y → T.scene.Covers F [(x,y)]) :
    D.glide (Line.single q sub) hx hy h p =
      D.paint.push (X.fly o (atAxis sub hx) (atAxis sub hy) _ _) := by
  rcases h.eq_or_lt with rfl|lt
  · rw [glide_self]
    suffices ∀ (d : (X.W o).T) (e : d = 0),
      (Sat.id _).relax e.ge = D.paint.push
        (X.fly o (atAxis sub hx) (atAxis sub hx) (X.cuts _ F) d) from this _ (sub_self _)
    rintro _ rfl
    rw [X.fly_self _ _ (seat q sub fr hx),D.paint.push_id]
    rfl
  · rw [glide_lt (t := lt), D.playOn_pos q sub dim fr hx hy lt (mem lt)]
    let f d := D.paint.push
      (X.fly o (atAxis sub hx) (atAxis sub hy) (X.cuts _ F) d)
    suffices ∀ d d' (e : d' = d), (f d).relax e.ge = f d' from
      this _ _ (X.bias_sub o ((Line.single q sub).run hx hy lt))
    rintro _ _ rfl
    rfl

end Player
end Perf

/-! ## Integral slot formula -/

namespace Jet

open QSlot
variable (W : WX C)
variable {v w : W.α → Wrd W.I} {ps qs : List (Cut W.T)}

lemma push_prepend {P : Type*} [Category.{0} P] [Preadditive P] (p : W.Paint P)
    (r : Restr (W.trunk v) ps qs) {d} (f : Sat (W.limb v qs) (W.limb w qs) d) :
    p.push (f.prepend (QSlot.res _ _ _ r)) =
      (p.push f).prepend (QSlot.res _ _ _ (p.restrict r)) := by
  rw [← p.pushMap_res]
  exact Dab.sat_prepend ..

/-- Box in parameters. -/
abbrev box (v : W.α → Wrd W.I) (ps : List (Cut W.T)) (d : W.T) : W.Box where
  w := v
  ps := ps
  d := d

variable (r : Restr (W.trunk v) ps qs)
variable (d : W.T) (j : ∀ i, WOp (v i) (w i))

/-- Station payload at the target list. Restrict, then apply this
payload with its fee advanced to actual pitch difference. -/
def operate (g) :=
  ((W.realize qs d j).advance g).prepend (QSlot.res _ _ _ r)

lemma gap (a b : W.T) : a + (b - a) ≤ b :=
  (add_sub_cancel ..).le

/-- At specified pitches. -/
abbrev ship (a b) :=
  (operate W r d j (b - a)).app a b (gap W a b)

/-- On sections. -/
abbrev send (a b) : (box W v ps a).sec ⟶ (box W w qs b).sec :=
  (sections W.I _).map (ship W r d j a b)

end Jet

namespace Perf

variable (X : Perf C T v u)
variable {K : Finset ℝ} (q : K ⊆ T.posLists) (sub : K ⊆ o.axes T)
variable {i j : Faces K}

abbrev peg (k : Faces K) := atAxis sub (apex_in k)

abbrev holes (o : Voice) (k : Faces K) := X.cuts (o.axes T) (rays k)

abbrev panel (d : Form) (i : Faces K) : (X.W o).Box :=
  Jet.box (X.W o) (X.mark (peg sub i)) (X.holes o i) (X.pitch ((Line.single q sub).tip i) d)

include q in
lemma holes_restr (s : i ≤ j) :
    QSlot.Restr ((X.W o).trunk (X.mark (peg sub i))) (X.holes o i) (X.holes o j) :=
  (X.floor o ((Line.single q sub).tip i)).restr X o ((Line.single q sub).guard.rays_mono s)

abbrev send (d : Form) (s : i ≤ j) :
    (X.panel q sub d i).sec ⟶ (X.panel q sub d j).sec :=
  Jet.send (X.W o) (X.holes_restr q sub s)
    (X.jetPrice o (peg sub i) (peg sub j))
    (X.jet o (peg sub i) (peg sub j)) _ _

abbrev pedal (s : i ≤ j) :=
  Jet.operate (X.W o) (X.holes_restr q sub s)
    (X.jetPrice o (peg sub i) (peg sub j))
    (X.jet o (peg sub i) (peg sub j))

namespace Player

variable {X} (D : X.Player o) (dim : D.glow = .dim ..)
include dim

lemma face_pos (s : i ≤ j) :
    D.face (Line.single q sub) s = D.paint.push (X.pedal q sub s _) := by
  rw [face,D.glide_pos q sub dim (forest_rays j)]
  · symm; exact Jet.push_prepend _ D.paint (X.holes_restr q sub s) _
  · exact fun lt => mem_rays.mpr ⟨mem_fringe.mpr ⟨s (apex_mem _),lt⟩,rfl⟩

lemma charts_pos (d) (f : i ⟶ j) :
    (D.charts (Line.single q sub) d).map f =
      (D.paint.push (X.pedal q sub f.le _)).app _ _ (Jet.gap _ _ _) := by
  rw [charts_map,D.face_pos q sub dim]
  let l := Line.single q sub
  let a := X.pitch (l.tip i) d
  let b := X.pitch (l.tip j) d
  suffices ∀ g g' (h : g = g') h₁ h₂,
        (D.paint.push (X.pedal q sub f.le g)).app a b h₁ =
          (D.paint.push (X.pedal q sub f.le g')).app a b h₂ from
    this _ _ (X.pitch_sub _ _ _).symm _ _
  rintro _ _ rfl; intros; rfl

end Player
end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
