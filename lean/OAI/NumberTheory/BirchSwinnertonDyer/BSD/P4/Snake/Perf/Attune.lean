module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Tempo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox

/-!
# Retuning along a step reindexing rows

Preserve coefficient and placements. The destination may readjust
caps; phase fee can decrease. Geometry of pitches and payments.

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


namespace Perf

variable {I' J' : Type} {v' : I' → ℝ} {u' : J' → ℝ}
variable {X : Perf C T v u} {Y : Perf C T v' u'} {ρ : J' → J}

/-- Tuning on reindexing. -/
structure Attune (X : Perf C T v u) (Y : Perf C T v' u') (ρ : J' → J) : Prop where
  lin : Lin u' (u ∘ ρ)
  coeff : X.coeff = Y.coeff
  place (j) : X.place (ρ j) = Y.place j
  fee {e : Edge ℝ} (l : Live T.all e) (j) : Y.fee e j ≤ X.fee e (ρ j)

namespace Attune
variable (q : X.Attune Y ρ)

include q in
lemma spoke (e j) : X.spoke e (ρ j) = Y.spoke e j := congrArg
    (fun p : Motion.Place => let z : NNReal := ⟨p.len,p.len_pos.le⟩; fun g => z • T.clock e g) (q.place j)

include q in
lemma dock (j) : X.S.dock (ρ j) = Y.S.dock j :=
  congrArg _ (q.place j)

include q in
lemma tone (x j) : X.tone x (ρ j) = Y.tone x j := by
  unfold Perf.tone Song.tune
  rw [show X.song.coeff = Y.song.coeff from q.coeff,q.place]

include q in
lemma mark (x : ↥s) (j) : X.mark x (ρ j) = Y.mark x j := by
  rw [Perf.mark,Perf.mark,q.tone]

include q in
lemma word (σ : State T s) (j) : X.word σ (ρ j) = Y.word σ j := by
  cases σ <;> simp only [word_vac,word_pos,word_neg,word_ba,word_al,word_tri,q.mark]

variable (o : Voice)

/-- Step. -/
abbrev row : (X.W o).Step (Y.W o) := (X.zone o).step ρ q.lin
abbrev tm := (q.row o).tm

lemma row_word (σ : State T (o.axes T)) : (q.row o).word (X.word σ) = Y.word σ :=
  ((X.zone o).step_word ..).trans (funext (q.word σ))

lemma base : q.tm o (X.base (o.axes T)) = Y.base (o.axes T) :=
  ((X.zone o).step_anchor ..).trans
    (congrArg ((Y.zone o).anchor u') (funext q.dock))

lemma amp (f) : (q.tm o).lin (X.amp (o.axes T) f) = Y.amp (o.axes T) f := by
  rw [amp_eq,amp_eq, tm,row, Context.Zone.step_tm_lin,Scale.actual_lin,Scale.actual_lin]
  change LegTwist.plain
    (Twist.reindex ((X.S.tau C.R _).lin (level v _ f)) ρ
      (Budget.basic_linLe_reindex q.lin).lin) = _
  congr 1
  apply Twist.ext_eval
  intro j
  simp [Scale.tau_lin,level_eval,q.place]

lemma cut (e) : (q.tm o).cut (X.cut (o.axes T) e) = Y.cut (o.axes T) e :=
  Subtype.ext (q.amp o _)

lemma cuts (F) : (X.cuts (o.axes T) F).map (q.tm o).cut = Y.cuts (o.axes T) F := by
  simp [Perf.cuts,Function.comp_def,q.cut]

lemma key (l : Live (o.axes T) e) (j) :
    ((X.gate l).key (ρ j)).reaxis (q.row o).e = (Y.gate l).key j := by
  refine congrArg (WKey.edge l.src l.dst) (Subtype.ext ?_)
  exact congrArg Spoke.seam (q.spoke e j)

lemma vacuum (f) :
    q.tm o (X.pitch (.vac : State T (o.axes T)) f) = Y.pitch .vac f := by
  rw [← add_sub_cancel T.restore.val f, X.pitch_add,Y.pitch_add,
    X.pitch_vac_restore,Y.pitch_vac_restore,TMap.add,q.amp,q.base]

lemma bias (σ : State T (o.axes T)) (f) :
    q.tm o (X.pitch σ f) = Y.pitch .vac f + (q.tm o).lin (X.bias σ) := by
  rw [X.pitch_vac,TMap.add,q.vacuum]

/-- Reindexing of caps. -/
abbrev caps : Caps (Budget.basic u).u →+ Caps (Budget.basic u').u :=
  Ctrl.reindex ρ (Budget.basic_linLe_reindex q.lin).lin

lemma caps_apply (a j) : q.caps a j = a (ρ j) := rfl

lemma pole (a b) :
    (q.tm o).lin ((X.W o).pole a b) = (Y.W o).pole a (q.caps b) :=
  (q.row o).tm_pole ..

lemma fare (l : Live T.all e) : Y.fare e ≤ q.caps (X.fare e) :=
  fun j => Finsupp.single_le_single.mpr (q.fee l j)

lemma ticket (e) : q.caps (X.ticket e) = Y.ticket e :=
  Ctrl.ext (funext fun j => by rw [caps_apply,X.ticket_apply,Y.ticket_apply,q.spoke,q.coeff])

lemma pays {a b} (h : X.Pays e a b) : Y.Pays e (q.caps a) (q.caps b) := by
  intro j l
  rw [← q.ticket,← map_sub,caps_apply,caps_apply,← q.spoke]
  exact h _ _

lemma pays_base (l : Live T.all e) :
    Y.Pays e (q.caps (X.cap e.1)) (q.caps (X.cap e.2) - Y.fare e) :=
  (q.pays (X.pays l)).mono le_rfl (by rw [map_sub]; exact sub_le_sub_left (q.fare l) _)

lemma fuel (l : Live (o.axes T) e) : Y.fuel o l ≤ (q.tm o).lin (X.fuel o l) := by
  rw [Perf.fuel,Perf.fuel,q.pole]
  exact ((Y.W o).pole l.dst).monotone' (q.fare l.active)

lemma price (l : Live (o.axes T) e) : (q.tm o).lin (X.price o l) = Y.price o l := by
  rw [Perf.price,Perf.price,q.pole,q.ticket]

lemma stride (l : Live (o.axes T) e) (a b) :
    (q.tm o).lin (X.stride o l a b) = Y.stride o l (q.caps a) (q.caps b) := by
  rw [Perf.stride,Perf.stride,map_sub,q.pole,q.pole]

/-- Fee for replaying the source edge at the target. -/
abbrev slide (l : Live (o.axes T) e) := (q.tm o).lin (X.step o l)

lemma slide_stride (l : Live (o.axes T) e) :
    q.slide o l = Y.stride o l (q.caps (X.cap e.1)) (q.caps (X.cap e.2)) :=
  q.stride ..

lemma extra (a : ↥(o.axes T)) :
    (q.tm o).lin (X.extra a) = (Y.W o).pole a (q.caps (X.cap a)) := by
  rw [extra_pole,q.pole]

section
variable {ρ' : J' → J} (q' : X.Attune Y ρ')

/-- Positive caps go up, negative caps go down, on moving between two rows. -/
structure Rise : Prop where
  pos {x : ℝ} (hx : x ∈ T.posLists) : q.caps (X.cap x) ≤ q'.caps (X.cap x)
  neg {a} (ha : a ∈ T.A) : q'.caps (X.cap a) ≤ q.caps (X.cap a)

end

/-- Caps match the destination. -/
def Equal : Prop :=
  ∀ x ∈ T.all, q.caps (X.cap x) = Y.cap x

end Attune

section
variable (X)
lemma bias_ba {i a} (hi : Note s T.B i) (ha : Note s T.A a) :
    X.bias (.ba hi ha) = X.extra hi.axis + -X.extra ha.axis := by
  rw [bias,Song.bias,map_add,map_neg]; rfl

lemma bias_al {a x} (ha : Note s T.A a) (hx : Note s T.L x) :
    X.bias (.al ha hx) = -X.extra ha.axis + X.extra hx.axis := by
  rw [bias,Song.bias,map_add,map_neg]; rfl

lemma bias_tri {i a x} (hi : Note s T.B i) (ha : Note s T.A a) (hx : Note s T.L x) :
    X.bias (.tri hi ha hx) = X.extra hi.axis + (-X.extra ha.axis + X.extra hx.axis) := by
  rw [bias,Song.bias,map_add,map_add,map_neg]; rfl
end

namespace Attune
variable {q : X.Attune Y ρ} {ρ' : J' → J} {q' : X.Attune Y ρ'}
variable (o : Voice)

lemma Rise.bias (h : q.Rise q') (σ : State T (o.axes T)) :
    (q.tm o).lin (X.bias σ) ≤ (q'.tm o).lin (X.bias σ) := by
  have pos {x} (hx : Note (o.axes T) T.posLists x) :
      (q.tm o).lin (X.extra hx.axis) ≤ (q'.tm o).lin (X.extra hx.axis) := by
    rw [q.extra,q'.extra]
    exact ((Y.W o).pole _).monotone' (h.pos hx.mem)
  have neg {a} (ha : Note (o.axes T) T.A a) :
      (q.tm o).lin (-X.extra ha.axis) ≤ (q'.tm o).lin (-X.extra ha.axis) := by
    rw [map_neg,map_neg,q.extra,q'.extra]
    exact neg_le_neg (((Y.W o).pole _).monotone' (h.neg ha.mem))
  cases σ <;> simp only [bias_vac,bias_pos,bias_neg,bias_ba,bias_al,bias_tri,map_add,map_zero]
  case vac => exact le_rfl
  case pos hx => exact pos hx
  case neg ha => exact neg ha
  case ba hi ha => exact add_le_add (pos hi.b) (neg ha)
  case al ha hx => exact add_le_add (neg ha) (pos hx.l)
  case tri hi ha hx => exact add_le_add (pos hi.b) (add_le_add (neg ha) (pos hx.l))

lemma Rise.pitch (h : q.Rise q') (σ : State T (o.axes T)) (f) :
    q.tm o (X.pitch σ f) ≤ q'.tm o (X.pitch σ f) := by
  rw [q.bias,q'.bias]
  exact add_le_add le_rfl (h.bias o σ)

lemma Equal.extra (h : q.Equal) (a : ↥(o.axes T)) :
    (q.tm o).lin (X.extra a) = Y.extra a := by
  rw [q.extra,h a (o.sub T a.2),Y.extra_pole]

lemma Equal.bias (h : q.Equal) (σ : State T (o.axes T)) :
    (q.tm o).lin (X.bias σ) = Y.bias σ := by
  cases σ <;> simp only [bias_vac,bias_pos,bias_neg,bias_ba,bias_al,bias_tri,
    map_add,map_neg,map_zero,h.extra]

lemma Equal.pitch (h : q.Equal) (σ : State T (o.axes T)) (f) :
    q.tm o (X.pitch σ f) = Y.pitch σ f := by
  rw [q.bias,h.bias,← Y.pitch_vac]

lemma Equal.slide (h : q.Equal) (l : Live (o.axes T) e) :
    q.slide o l = Y.step o l := by
  rw [Attune.slide,step_eq,map_sub,h.extra,h.extra,Y.step_eq]

end Attune

end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
