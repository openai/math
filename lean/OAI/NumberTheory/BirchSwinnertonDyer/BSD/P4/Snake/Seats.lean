module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme.Recital.Venue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 BSD.Bound P6 P6.Motion Log

set_option maxHeartbeats 30000

namespace Jet

variable {C : Context} (W : WX C)

/-- Captured at the given ribbon. -/
abbrev Seat (x : W.Box) (R : W.α → Ribbon) (A : W.Cap) :=
  x.Captures (fun i => ((R i).wire C).dressE (A i))

/-- At the given endpoints the station formula realizes the switch. -/
def Reads {v w : W.α → Wrd W.I}
    (ps qs : List (Cut W.T)) (a b d : W.T) (j : ∀ i, WOp (v i) (w i))
    (R S : W.α → Ribbon) (A B : W.Cap) : Prop :=
  ∀ (r : QSlot.Restr (W.trunk v) ps qs)
    (x : Seat W (box W v ps a) R A)
    (y : Seat W (box W w qs b) S B)
    (i : W.α)
    (ha : ((R i).wide C).High (A i)) (hb : ((S i).wide C).High (B i))
    (p : (Ribbon.res C (R i) (S i)).Allows (A i) (B i)),
    (x.sees i).send (y.sees i) (send W r d j a b) =
      (Ribbon.res C (R i) (S i)).onE ha hb p

variable {W} {p q : W.Pose} {R S : W.α → Ribbon}
variable (x : p.Lays R) (y : q.Lays S) {A B : W.Cap}

lemma laid (hi : ∀ i, ((R i).wide C).High (A i)) :
    Seat W (box W (p.word R) x.box.ps (x.top A)) R A :=
  x.records.capturesE _ ((x.records.high _).mpr hi)

lemma reads [Nonempty W.α] (sw : ∀ i, (R i).Switch (S i)) (pay : ∀ i, (R i).Pays (S i) (A i) (B i)) :
    Reads W x.box.ps y.box.ps (x.top A) (y.top B) (x.charge y) (p.go q R S) R S A B := by
  intro r _ _ i ha hb _
  have op : operate W r (x.charge y) (p.go q R S) (x.gain y A B) =
      (x.goSat y (fun i => (sw i).star)).advance (x.gain y A B) :=
    ((x.paid_go y sw pay).advance_prepend (x.goSlot y) (x.first y _)).symm
  rw [send,ship,op]
  exact (x.onE_go y sw pay).sees i ha hb

end Jet

namespace Theme.Recital

set_option maxHeartbeats 30000

variable {T : Theme} {C : Context} {coeff : ℝ → Wrd Unit}
  {cap : ℝ → Wide.Pole (BSD.Place ℚ)}
  (h : T.Recital C coeff cap)
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

/-- Single line on a voice at restored pitch. -/
structure Staff (T : Theme) (o : Voice) (K : Finset ℝ) where
  q : K ⊆ T.posLists
  sub : K ⊆ o.axes T
  d : Form
  restored : crop (o.axes T) d = crop (o.axes T) T.restore

namespace Staff

abbrev L : Staff T .l T.L :=
  ⟨T.L_pos, le_rfl, 0, (map_zero _).trans T.crop_restore_l.symm⟩

abbrev B : Staff T .b T.B :=
  ⟨T.B_pos, le_rfl, 0, (map_zero _).trans T.crop_restore_b.symm⟩

abbrev Y : Staff T .joint T.posLists :=
  ⟨le_rfl,T.pos_all, T.restore,rfl⟩

variable {K : Finset ℝ} (l : Staff T o K)
variable {i j : Faces K}

abbrev notes := h.folder.notes o l.q l.sub
abbrev panel := h.X.panel l.q l.sub l.d
abbrev line := Line.single l.q l.sub
abbrev seat := Perf.peg l.sub
abbrev send (s : i ≤ j) := h.X.send l.q l.sub l.d s

section
variable (i : Faces K)

/-- Use constant family; set the coefficient to tone so the
positioned word for the layout matches literally. -/
abbrev ink (z : Unit) :=
  T.ribbon C (fun x => h.X.tone x z) i

abbrev inkCap (_l : Staff T o K) : (h.W o).Cap := .const _ (cap (apex i))

include l in
lemma erase : ink h i = fun _ => T.ribbon C coeff i := by
  funext z
  refine Ribbon.ext rfl rfl ?_ rfl
  exact h.tone_X (T.pos_all (l.q (apex_in i))) _

def keys : List ↥(o.axes T) :=
  (fringe i).sort.attachWith _ fun _ hx => l.sub (fringe_in i ((Finset.mem_sort _).mp hx))

lemma keys_val : (l.keys i).map Subtype.val = (fringe i).sort := by
  simp [keys]

/-- The layout (in ray order). -/
abbrev pose : (h.W o).Pose where
  root := l.seat i
  nodes := l.keys i
  nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [List.map_cons,keys_val]
    exact List.nodup_cons.mpr ⟨by change apex i ∉ _; simp [fringe], by simp⟩

lemma lays : (l.pose h i).Lays (ink h i) := by
  rw [l.erase]
  refine ⟨WX.Sample.of_cover ((h.positive.sub l.q).valid i) (i := ()) ?_,fun _ => rfl,?_⟩
  · rw [Tempo.ribbon_axes]
    exact ⟨show Subsingleton Unit by infer_instance,
      fun x hx => ⟨⟨x,l.sub (i.property.1 hx)⟩,rfl⟩⟩
  · intro z
    change _ = fringe i
    apply Finset.val_inj.mp
    change (((l.keys i).map Subtype.val) : Multiset ℝ) = _
    rw [keys_val,Finset.sort_eq]

lemma lid :
    (l.lays h i).top (l.inkCap h i) = h.X.tipPitch l.line l.d i := by
  rw [Perf.tipPitch,Perf.height,← h.X.pitch_crop, l.restored,Perf.pitch_crop,Perf.pitch_restore,
    Perf.bias_pos,base_X, Perf.extra_pole,cap_const]
  rfl

lemma high (z) : ((ink h i z).wide C).High (l.inkCap h i z) := by
  rw [l.erase]
  exact (h.positive.sub l.q).highE i

lemma holes :
    (l.lays h i).box.ps = h.X.holes o i := by
  rw [WX.Pose.Lays.box_ps,Perf.holes,Perf.cuts,rays,arms,← l.keys_val,List.map_map,List.map_map]
  apply List.map_inj_left.mpr
  intro a ha
  have lve : Live (o.axes T) (a.val,apex i) := by
    have m : a.val ∈ (l.keys i).map Subtype.val := List.mem_map_of_mem ha
    rw [keys_val,Finset.mem_sort] at m
    exact ⟨a.prop,l.sub (apex_in i),(mem_fringe.mp m).2⟩
  have s : (l.lays h i).seam a = (h.X.seam (a.val,apex i)).val := by
    refine Ctrl.ext (funext fun k => ?_)
    rw [(l.lays h i).seam_apply ha]
    change _ = (h.X.spoke (a.val,apex i) k).seam
    rw [spoke_X]
    rfl
  apply Subtype.ext
  simp only [Function.comp_apply]
  rw [h.X.cut_live lve, WX.Pose.Lays.coe_cut,s]; rfl

abbrev dress (_h : T.Recital C coeff cap) : Dress C :=
  ((T.ribbon C coeff i).wire C).dressE (cap (apex i))

lemma seated : Jet.Seat (h.W o) (l.panel h i) (ink h i) (l.inkCap h i) := by
  have a := Jet.laid (l.lays h i) (l.high h i)
  rw [holes,lid] at a
  exact a

lemma capture : (l.panel h i).Captures (fun _ => dress i h) := by
  have a := l.seated h i
  rw [l.erase] at a
  exact a

end

include l in
lemma switch (s : i ≤ j) (z) : (ink h i z).Switch (ink h j z) := by
  rw [l.erase,l.erase]
  exact (h.positive.sub l.q).switch s

lemma pay (s : i ≤ j) (z) : (ink h i z).Pays (ink h j z) (l.inkCap h i z) (l.inkCap h j z) := by
  rw [l.erase,l.erase]
  exact Ribbon.Pays.switch ((h.positive.sub l.q).pay s)

lemma edge (s : i ≤ j) (z) :
    (l.pose h i).edge (ink h j) z = h.X.cable (apex i) (apex j) z := by
  rcases (apex_mono s).eq_or_lt with e|lt
  · rw [e, Perf.cable_self]
    exact (l.lays h j).edge_zero z (Subtype.ext e)
  · rw [(l.lays h i).edge_eq_connector z (l.switch h s z).star,
      P3.Stars.Aster.connector_move lt.ne,Perf.cable_eq _ lt,spoke_X]
    rfl

lemma go (s : i ≤ j) :
    (l.pose h i).go (l.pose h j) (ink h i) (ink h j) = h.X.jet o (l.seat i) (l.seat j) := by
  funext z
  rw [WX.Pose.go,l.edge h s]
  rfl

lemma price (s : i ≤ j) :
    (l.lays h i).charge (l.lays h j) = h.X.jetPrice o (l.seat i) (l.seat j) := by
  rcases (apex_mono s).eq_or_lt with e|lt
  · rw [WX.Pose.Lays.charge,WX.Pose.Lays.ticket_same _ _ (Subtype.ext e),map_zero,
      Perf.jetPrice, ite_eq_left e]
  · rw [Perf.jetPrice,ite_eq_right lt.ne]
    refine congrArg ((h.W o).pole (l.seat j)) (Ctrl.ext (funext fun z => ?_))
    rw [WX.Pose.Lays.ticket_apply,l.edge h s,Perf.cable_eq _ lt,Perf.ticket_apply]
    exact h.X.charge_tone ..

lemma reads (s : i ≤ j) :
    Jet.Reads (h.W o)
      (h.X.holes o i) (h.X.holes o j)
      (h.X.tipPitch l.line l.d i) (h.X.tipPitch l.line l.d j)
      (h.X.jetPrice o (l.seat i) (l.seat j))
      (h.X.jet o (l.seat i) (l.seat j))
      (fun _ => T.ribbon C coeff i) (fun _ => T.ribbon C coeff j)
      (l.inkCap h i) (l.inkCap h j) := by
  have : Nonempty (h.W o).α := ⟨()⟩
  have k := Jet.reads (l.lays h i) (l.lays h j) (l.switch h s) (l.pay h s)
  rw [l.go h s,l.price h s,holes,holes,lid,lid] at k
  erw [← l.erase h i,← l.erase h j]
  exact k

lemma send_raw (f : i ⟶ j) :
    ((l.capture h i).sees ()).send ((l.capture h j).sees ()) (l.send h f.le) =
      ((l.notes h).map f).raw := by
  let e := h.positive.sub l.q
  exact (l.reads h f.le _ (l.capture h i) (l.capture h j) ()
    (e.highE _) (e.highE _) (e.allows f.le)).trans (e.score_map f).symm

/-- Captured representative. -/
abbrev vp (i : Faces K) := (l.capture h i).vp

abbrev rep (i : Faces K) : RepAt (l.panel h i).slot (l.panel h i).d (l.vp h i) :=
  (l.capture h i).rep

lemma evaluated (f : i ⟶ j) :
    (h.eval o).map ((l.rep h i).send (l.rep h j) (l.send h f.le)) =
      (l.notes h).map f := by
  refine Proj.Hom.raw_ext (((l.capture h i).send_raw (l.capture h j) (l.send h f.le) ()).trans ?_)
  exact l.send_raw h f

abbrev item (i : Faces K) :
    Dawn.Seal ((h.player o).cell l.line i) (h.X.tipPitch l.line l.d i)
      ((l.notes h).obj i) :=
  ⟨(h.paint o).rep (l.rep h i), (h.paint o).conc (b := l.panel h i) (l.capture h i).sound⟩

lemma push (f : i ⟶ j) :
    (l.item h i).rep.send (l.item h j).rep
      ((sections _ _).map (((h.player o).charts l.line l.d).map f)) =
    (l.notes h).map f := by
  rw [(h.player o).charts_pos l.q l.sub rfl]
  exact ((h.paint o).send_push (l.rep h i) (l.rep h j)
    (h.X.pedal l.q l.sub f.le _) (Jet.gap (h.W o) (l.panel h i).d (l.panel h j).d)).trans
    (l.evaluated h f)

abbrev listing : (h.player o).Listing l.line l.d (l.notes h) where
  item := l.item h
  map f := by
    rw [← l.push]
    exact (l.item h _).rep.rel_send ..

end Staff
end Theme.Recital
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
