module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Has
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Replace

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

abbrev ScaleD (s : Finset ℝ) := Twist ↥s Pole Seam

abbrev solo (h : C.Covers G s) : WX C where
  α := Unit
  I := ↥s
  b := ⟨0,0⟩
  B _ := C.ax s
  allows _ := h.zone.allows

abbrev seat (h : C.Covers G s) : ScaleD s →+o h.solo.T :=
  (LegTwist.constHom (Budget.light_finite _)).comp LegTwist.plain

lemma seat_eval (D : ScaleD s) : (h.seat D).eval () = LegTwist.plain D := rfl

structure Lock (h : C.Covers G s) where
  gate : Gate h.solo.b ↥s
  wf : gate.WF

abbrev openLock (h : C.Covers G s) : h.Lock := ⟨.glob,trivial⟩
abbrev Lock.key (g : h.Lock) := g.gate.key ()
abbrev Lock.ps (g : h.Lock) := g.gate.cuts h.solo.dial

variable {x y z' : Wrd ↥s} {D E F : ScaleD s} {g : h.Lock}

abbrev Lock.book (g : h.Lock) (x : Wrd ↥s) :=
  h.solo.station.slot (fun _ => x) g.ps

abbrev Lock.sec (g : h.Lock) (x : Wrd ↥s) (D : ScaleD s) :=
  (Γ (g.book x)).obj (h.seat D)

lemma validSolo (h : C.Covers G s) (x) :
    h.solo.Valid (fun _ => x) := h.solo.valid_singleton (inferInstanceAs (Subsingleton Unit)) _

lemma Lock.slot (g : h.Lock) (x) : h.solo.station.Slot g.ps (fun _ => x) :=
  have := h.solo.standard
  h.solo.station.gate g.wf (h.validSolo x)

structure Tip (s : Finset ℝ) where
  src : Shape
  tgt : Shape
  m (p : Nat.Primes) (r : ↥s → GQ) : Matrix tgt src ℤ_[p]

abbrev depict (f : WOp x y) : Tip s := ⟨_,_,f.mat⟩

abbrev Tip.one (a : Shape) : Tip s := ⟨a,a,fun _ _ => 1⟩

def Tip.Clear (m : Tip s) := m = Tip.one m.src

lemma Tip.eq {a b c d : Shape} {u v} :
    mk (s := s) a b u = mk c d v ↔ a = c ∧ b = d ∧ ∀ p r, HEq (u p r) (v p r) := by
  constructor
  · rintro ⟨⟩; exact ⟨rfl,rfl,fun _ _ => HEq.rfl⟩
  · rintro ⟨rfl,rfl,h⟩
    rw [show u = v from funext fun p => funext fun r => eq_of_heq (h p r)]

namespace Tip

variable {a b c : Shape} {f : ∀ p : Nat.Primes, (↥s → GQ) → Matrix b a ℤ_[p]}

lemma clear_mk :
    Clear (mk (s := s) a b f) ↔ b = a ∧
      ∀ p r, HEq (f p r) (1 : Matrix a a ℤ_[p]) :=
  eq.trans (and_iff_right rfl)

lemma Clear.before {g : ∀ p : Nat.Primes, (↥s → GQ) → Matrix c b ℤ_[p]} (h : Clear (mk (s := s) a b f)) :
    mk a c (fun p r => g p r * f p r) = mk b c g := by
  obtain ⟨rfl,e⟩ := clear_mk.mp h
  exact eq.mpr ⟨rfl,rfl,fun p r => by rw [eq_of_heq (e p r),Matrix.mul_one]⟩

lemma Clear.after {g : ∀ p : Nat.Primes, (↥s → GQ) → Matrix c b ℤ_[p]} (h : Clear (mk (s := s) b c g)) :
    mk a c (fun p r => g p r * f p r) = mk a b f := by
  obtain ⟨rfl,e⟩ := clear_mk.mp h
  exact eq.mpr ⟨rfl,rfl,fun p r => by rw [eq_of_heq (e p r),Matrix.one_mul]⟩

end Tip

lemma depict_comp (f : WOp x y) (g : WOp y z') :
    depict (f.comp g) = ⟨_,_,fun p r => g.mat p r * f.mat p r⟩ :=
  Tip.eq.mpr ⟨rfl,rfl,fun _ _ => heq_of_eq (WOp.mat_comp ..)⟩

lemma depict_id (x : Wrd ↥s) : depict (WOp.id x) = .one x.ι :=
  Tip.eq.mpr ⟨rfl,rfl,fun _ _ => heq_of_eq (WOp.mat_id ..)⟩

/-- Certified op charged between endpoints. -/
structure Licence (g : h.Lock) (x : Wrd ↥s) (D : h.solo.T) (y : Wrd ↥s) (E : h.solo.T) where
  op : WOp x y
  fee : h.solo.T
  sg : op.Single g.key
  has : h.solo.station.Has g.ps fee (fun _ => op)
  paid : D + fee ≤ E

namespace Licence
section
variable {D E F : h.solo.T}
variable (a : Licence g x D y E) (b : Licence g y E z' F)

abbrev tip := depict a.op

abbrev eval : (Γ (g.book x)).obj D ⟶ (Γ (g.book y)).obj E :=
  (h.solo.station.eval g.ps a.fee (fun _ => a.op)).Γ.app _ _ a.paid

def comp : Licence g x D z' F where
  op := a.op.comp b.op
  fee := a.fee + b.fee
  sg := a.sg.comp b.sg
  has := a.has.comp b.has
  paid := by rw [← add_assoc]; exact (add_le_add a.paid le_rfl).trans b.paid

lemma before (c : a.tip.Clear) : (a.comp b).tip = b.tip :=
  (depict_comp a.op b.op).trans c.before

lemma after (c : b.tip.Clear) : (a.comp b).tip = a.tip :=
  (depict_comp a.op b.op).trans c.after

lemma eval_comp : (a.comp b).eval = a.eval ≫ b.eval := by
  erw [eval,a.has.eval_comp b.has,Sat.Γ_comp]
  exact Sat.comp_app _ _ a.paid b.paid

lemma relaxed (j : h.solo.T) (l : a.fee ≤ j) (e : D + j ≤ E) :
    a.eval = (h.solo.station.eval g.ps j (fun _ => a.op)).Γ.app _ _ e := by
  rw [a.has.eval_relax l,Sat.Γ_relax,Sat.relax_app]

lemma eq (b : Licence g x D y E) (e : a.tip = b.tip) : a.eval = b.eval := by
  let j := E - D
  have t : D + j ≤ E := by simp [j]
  have l : a.fee ≤ j := le_sub_iff_add_le'.mpr a.paid
  have m : b.fee ≤ j := le_sub_iff_add_le'.mpr b.paid
  rw [a.relaxed _ l t,b.relaxed _ m t]
  erw [(a.has.relax l).eval_eq (fun _ => a.sg) g.wf (b.has.relax m) (fun _ => b.sg)
    (fun _ p r _ => eq_of_heq ((Tip.eq.mp e).2.2 p r))]

abbrev climb (g : h.Lock) (x : Wrd ↥s) (l : D ≤ E) : Licence g x D x E where
  op := WOp.id x
  fee := 0
  sg := by simp
  has := (g.slot x).id
  paid := by rw [add_zero]; exact l

lemma clear_climb (l : D ≤ E) : (climb g x l).tip.Clear := depict_id x

lemma eval_climb (l : D ≤ E) :
    (climb g x l).eval = (Γ (g.book x)).map (homOfLE (l)) := by
  erw [eval,(g.slot x).eval_id,Sat.Γ_id,Sat.id_app]

lemma eq_clear (a b : Licence g x D y E)
    (ca : a.tip.Clear) (cb : b.tip.Clear) : a.tip = b.tip :=
  ca.trans cb.symm

lemma clear_comp {F z'} (a : Licence g x D y E) (b : Licence g y E z' F)
    (ca : a.tip.Clear) (cb : b.tip.Clear) :
    (a.comp b).tip.Clear := by
  rw [a.before b ca]
  exact cb

abbrev peep (a : Licence h.openLock x D y E) (g : h.Lock) : Licence g x D y E :=
  ⟨a.op,a.fee,fun z hz => .inl (by
    have t : a.op.Single .glob := a.sg
    simpa using t z hz),a.has.qslot (g.slot _) (g.slot _),a.paid⟩

/-- Same operation, other endpoints at which the same fee is paid. -/
abbrev land {L R : h.solo.T} (e : L + a.fee ≤ R) :
    Licence g x L y R :=
  { a with paid := e }

end
end Licence

abbrev Signal (g : h.Lock) (x : Wrd ↥s) (D : ScaleD s) (y : Wrd ↥s) (E : ScaleD s) :=
  Licence g x (h.seat D) y (h.seat E)

namespace Licence
abbrev up (g : h.Lock) (x : Wrd ↥s) (l : D ≤ E) : Signal g x D x E :=
  climb g x (h.seat.monotone' l)

lemma clear_up (l : D ≤ E) : (up g x l).tip.Clear := depict_id x

lemma eval_up (l : D ≤ E) :
    (up g x l).eval = (Γ (g.book x)).map (homOfLE (h.seat.monotone' l)) := by
  exact eval_climb _

end Licence

/-- A reading in the point fibre. -/
structure Read (g : h.Lock) (x : Wrd ↥s) (D : ScaleD s) where
  obj : h.solo.vp
  rep : RepBy (g.sec x D) obj

namespace Read

variable (A : Read g x D) (B : Read g y E) (Z : Read g z' F)

abbrev out := A.obj.raw ()

abbrev note (f : g.sec x D ⟶ g.sec y E) : A.out ⟶ B.out :=
  (A.rep.send B.rep f).raw ()

lemma note_comp (f : g.sec x D ⟶ g.sec y E) (j : g.sec y E ⟶ g.sec z' F) :
    A.note Z (f ≫ j) = A.note B f ≫ B.note Z j := by
  erw [note,RepBy.send_comp (s := B.rep)]
  rfl

abbrev map (a : Signal g x D y E) := A.note B a.eval

lemma map_comp (a : Signal g x D y E) (b : Signal g y E z' F) :
    A.map Z (a.comp b) = A.map B a ≫ B.map Z b := by
  rw [map,a.eval_comp,A.note_comp B]

lemma map_eq (a b : Signal g x D y E) (e : a.tip = b.tip) :
    A.map B a = A.map B b :=
  congrArg (A.note B) (a.eq b e)

lemma map_id : A.map A (.up g x le_rfl) = 𝟙 _ := by
  erw [map,Licence.eval_up,(Γ (g.book x)).map_id (h.seat D),note,RepBy.send_id]; rfl

lemma exists_read (hc : Concentrated (g.book x) (h.seat D)) :
    Nonempty (Read g x D) := by
  let b : h.solo.Box := ⟨⟨fun _ => x,g.ps⟩,h.seat D⟩
  obtain ⟨v,⟨e⟩⟩ := (show b.Sound from ⟨⟨(g.slot x).valid,(g.slot x).reg⟩,hc⟩).repr
  exact ⟨⟨_,⟨e.symm⟩⟩⟩

end Read

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
