module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel.Leaves

/-!
# Finite and completed tail transfers

Explicit change of coordinates via passing intervals. Composability
is only required (and obtained) when a direct transfer is allowed.
Passing is automatic along elementary moves (same root); otherwise
choose the starts sufficiently large, in order.

Transfers on finite-support tails, in inner ind-pro. And transfers
on products in pro, compatible with the inclusion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open SharedCat Panel Category Filter

/-- Criterion for the transfer, depending only on tail starts. -/
structure Flow (s t : Scene) (a b : ℝ) : Prop extends PassTail s t a b where
  thin : s.root ≠ t.root → Thin s a ∧ Thin t b

section
variable {s t : Scene} {a b c : ℝ} {f : ℝ → ℝ} {I J : Slab}

lemma Pass.flow (p : Pass s t I J) : Flow s t I.lo J.lo :=
  ⟨p.tail, fun ne ↦ ⟨(p.move ne).1,(p.move ne).2.1⟩⟩

lemma PassTail.flow (p : PassTail s t a b) (ha : Clear f s a) (hb : Clear f t b) :
    Flow s t a b :=
  ⟨p,fun _ ↦ ⟨ha.thin,hb.thin⟩⟩

lemma Flow.later (p : Flow s t a b) (bc : b ≤ c) : Flow s t a c :=
  ⟨p.toPassTail.mono le_rfl bc,fun n ↦ ⟨(p.thin n).1,(p.thin n).2.mono bc⟩⟩

lemma Elem.flow (e : Elem s t) (ab : a ≤ b) : Flow s t a b :=
  ⟨e.passTail ab,fun ne ↦ (ne e.root).elim⟩

lemma Flow.self (s : Scene) (ab : a ≤ b) : Flow s s a b :=
  Elem.flow ⟨le_rfl,rfl⟩ ab


lemma Flow.prefix_eventually (p : Flow s t a b) (j : b ≤ J.lo) :
    ∀ᶠ c in atTop, Pass s t ⟨a,c⟩ J := by
  obtain ⟨d,l⟩ := (t.wind s.root ()).compact.bddBelow
  filter_upwards [eventually_ge_atTop J.hi,eventually_gt_atTop (J.hi - d)] with c l₁ l₂
  refine ⟨p.le,fun e ↦ ⟨(p.narrow e).trans j,l₁⟩,
    fun n ↦ ⟨(p.thin n).1,(p.thin n).2.mono j,fun x h ↦ ?_⟩⟩
  exact ⟨(p.move n x h).trans_le (sub_le_sub j le_rfl),
    (sub_le_sub le_rfl (l h)).trans_lt l₂⟩

lemma Flow.lift (p : Flow s t a b) (j : b ≤ J.lo) :
    ∃ I : Slab, a ≤ I.lo ∧ Pass s t I J := by
  obtain ⟨c,h⟩ := (p.prefix_eventually j).exists
  exact ⟨_,le_rfl,h⟩

lemma eventually_space (w : Window) (f : ℝ) :
    ∀ᶠ b in atTop, ∀ x ∈ tsupport (w : ℝ → ℝ), f < b - x := by
  obtain ⟨c,h⟩ := w.compact.bddAbove
  filter_upwards [eventually_gt_atTop (f+c)] with b hb x hx
  linarith [h hx]

lemma eventually_passTail (st : s ≤ t) (a) :
    ∀ᶠ b in atTop, PassTail s t a b := by
  filter_upwards [eventually_ge_atTop a,eventually_space (t.wind s.root ()) a] with b h k
  exact ⟨st, fun _ ↦ h, fun _ ↦ k⟩


lemma eventually_clear (f) (s : Scene) :
    ∀ᶠ a in atTop, Clear f s a := by
  filter_upwards [eventually_ge_atTop (f s.root),
    (eventually_all_finset s.face).mpr (fun i _ ↦ eventually_above (s.wind i ())),
    (eventually_all_finset s.face).mpr (fun i _ ↦ eventually_space (s.wind i ()) (f i))]
    with a ha k l
  exact ⟨ha,fun i h ↦ k i h.1, fun i h ↦ l i h.1⟩

lemma eventually_thin (s : Scene) : ∀ᶠ a in atTop, Thin s a :=
  (eventually_clear 0 s).mono fun _ h ↦ h.thin

lemma eventually_flow (st : s ≤ t) (h : Thin s a) :
    ∀ᶠ b in atTop, Flow s t a b := by
  filter_upwards [eventually_passTail st a,eventually_thin t] with b k l
  exact ⟨k, fun _ ↦ ⟨h,l⟩⟩

end


namespace Valid
universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} (x : Valid X) {s t u : p.Plays} {a b c : ℝ} {I J : Slab}

abbrev panel (s) := x.sight.panel s
abbrev E (s) := (x.panel s).E
abbrev hat (s) := (x.panel s).hat

section
variable {D : Type*} [Category* D] [Abelian D] {F : C ⥤ D} [F.Additive] {Z : D}

variable (h : Flow s t a b) (m : ((x.panel s).post F).Packet a Z)

def driftRow (j : b ≤ J.lo) : Z ⟶ F.obj (X.sight.step t J) :=
  m.row (h.lift j).choose_spec.1 ≫ F.map (X.sight.turn (h.lift j).choose_spec.2)

lemma driftRow_eq (j : b ≤ J.lo) (i : a ≤ I.lo) (g : Pass s t I J) :
    x.driftRow h m j = m.row i ≫ F.map (X.sight.turn g) := by
  unfold driftRow
  let L := (h.lift j).choose
  obtain ⟨c,k,i',l⟩ := ((h.prefix_eventually j).and
    ((eventually_ge_atTop I.hi).and (eventually_ge_atTop L.hi))).exists
  have key {A} (le : (⟨a,c⟩ : Slab) ≤ A) (d : Pass s t A J) :
      m.row le.1 ≫ F.map (X.sight.turn d) =
        m.row le_rfl ≫ F.map (X.sight.turn k) := by
    rw [← x.sight.turn_turn (.self _ le) d k, F.map_comp]
    exact (m.narrow_assoc le_rfl le _).symm
  exact (key ⟨(h.lift j).choose_spec.1,l⟩ _).trans (key ⟨i,i'⟩ _).symm


@[instance_reducible]
def drift : ((x.panel t).post F).Packet b Z where
  row := x.driftRow h m
  narrow j le := by
    obtain ⟨I,i,g⟩ := h.lift j
    rw [x.driftRow_eq h m j i g, x.driftRow_eq h m _ i (g.mono le), assoc]
    change _ ≫ _ ≫ F.map (X.sight.proj _ le) = _
    rw [← F.map_comp, x.sight.turn_proj]

lemma drift_finite {W} (w : W ⟶ Z) (f : (m.pre w).Finite) :
    ((x.drift h m).pre w).Finite := by
  obtain ⟨c,f⟩ := f
  obtain ⟨d,hc,a',k⟩ := ((eventually_ge_atTop c).and
    ((eventually_ge_atTop a).and (eventually_thin s))).exists
  obtain ⟨e,h'⟩ := (eventually_flow h.le k).exists
  refine ⟨e, fun {J} j j' ↦ ?_⟩
  obtain ⟨I,i,g⟩ := h'.lift j'
  change w ≫ x.driftRow h m j = _
  rw [x.driftRow_eq h m _ (a'.trans i) g, ← assoc]
  exact (congrArg (· ≫ F.map (X.sight.turn g))
    (f (a'.trans i) (hc.trans i))).trans zero_comp


/-- Action of the quiver of permitted flows on a family of rolls. -/
structure Course (r : ∀ i, ((x.panel i).post F).Roll) where
  go {s t : p.Plays} {a b} (h : Flow s t a b) : (r s).obj a ⟶ (r t).obj b
  get {s t : p.Plays} {a b} (h : Flow s t a b) {I J : Slab} (j : b ≤ J.lo) (i : a ≤ I.lo)
    (g : Pass s t I J) :
    go h ≫ (r t).get j = (r s).get i ≫ F.map (X.sight.turn g)

namespace Course

attribute [reassoc] get
variable {x} {r : ∀ i, ((x.panel i).post F).Roll} (d : Course x r)

lemma self (ab : a ≤ b) :
    d.go (.self s ab) = (r s).jump a b :=
  (r s).ext (by
    intro J j
    erw [d.get _ j (ab.trans j) (.self _ le_rfl), x.sight.turn_id, F.map_id,
      comp_id, (r s).jump_get j (ab.trans j)])

lemma id (s : p.Plays) (a) : d.go (.self s (le_refl a)) = 𝟙 _ := by
  rw [d.self le_rfl,(r s).jump_self]


@[reassoc] lemma comp (h : Flow s t a b) (k : Flow t u b c) (l : Flow s u a c) :
    d.go h ≫ d.go k = d.go l :=
  (r u).ext (by
    intro J j
    obtain ⟨I,i,g⟩ := k.lift j
    obtain ⟨z,f,w⟩ := ((h.prefix_eventually i).and (l.prefix_eventually j)).exists
    erw [assoc,d.get k j i g,d.get_assoc h i le_rfl f,d.get l j le_rfl w,
      ← F.map_comp,x.sight.turn_turn f g w])

@[reassoc] lemma pad_shift (e : Elem s t) (le : I ≤ J) :
    ((x.panel s).post F).pad le ≫ F.map (X.sight.turn (e.pass le_rfl)) =
      F.map (X.sight.turn (e.pass le_rfl)) ≫ ((x.panel t).post F).pad le :=
  (F.map_comp ..).symm.trans ((congrArg F.map (x.sight.pad_turn_elem e le)).trans (F.map_comp ..))

@[reassoc] lemma move_shift (e : Elem s t) (I J) :
    ((x.panel s).post F).move I J ≫ F.map (X.sight.turn (e.pass le_rfl)) =
      F.map (X.sight.turn (e.pass le_rfl)) ≫ ((x.panel t).post F).move I J := by
  rw [move,move,assoc,pad_shift e]
  have k : X.sight.proj s (show I ≤ I ⊔ J from le_sup_left) ≫
      X.sight.turn (e.pass le_rfl) = X.sight.turn (e.pass le_rfl) ≫ X.sight.proj t le_sup_left :=
    (x.sight.turn_turn _ _ (e.pass le_sup_left)).trans (x.sight.turn_proj ..).symm
  erw [← assoc, ← assoc]
  exact ((F.map_comp ..).symm.trans ((congrArg F.map k).trans (F.map_comp ..))) =≫ _


@[reassoc] lemma put (e : Elem s t) (ab : a ≤ b) (I) :
    (r s).put a I ≫ d.go (e.flow ab) =
      F.map (X.sight.turn (e.pass le_rfl)) ≫ (r t).put b I :=
  (r t).ext (by
    intro J j
    rw [assoc,d.get _ j (ab.trans j) (e.pass le_rfl),(r s).put_get_assoc,
      assoc,(r t).put_get,move_shift e])

@[reassoc] lemma jump (e : Elem s t) (a b) :
    (r s).jump a b ≫ d.go (e.flow le_rfl) =
      d.go (e.flow le_rfl) ≫ (r t).jump a b :=
  (r t).ext (by
    intro J j
    rw [assoc,d.get _ j j (e.pass le_rfl), Roll.jump_eval_assoc,pad_shift e,
      assoc, Roll.jump_eval, d.get_assoc _ _ (le_max_right ..) (e.pass le_rfl)])

end Course
end


def eMove : Course x x.E where
  go {s _ a _} h :=
    let m := (x.E s).packet a
    (x.drift h m).into (fun {_} w ↦ x.drift_finite h m w ((x.panel s).ip.finite_sparse a w))
  get h _ _ j i g := (Packet.into_get ..).trans (x.driftRow_eq h _ j i g)

def hatMove : Course x x.hat where
  go {s t a b} h := ((x.hat t).packet b).lift ((x.panel t).hatLim b)
    (x.drift h ((x.hat s).packet a))
  get h _ _ j i g := (Packet.lift_row ..).trans (x.driftRow_eq h _ j i g)


attribute [local instance_reducible] IP.const
@[reassoc] lemma go_toHat (h : Flow s t a b) :
    x.eMove.go h ≫ (x.panel t).toHat b =
      (x.panel s).toHat a ≫ Ind.yoneda.map (x.hatMove.go h) :=
  (x.panel t).crown_ext (by
    intro J j
    obtain ⟨I,i,g⟩ := h.lift j
    rw [assoc,assoc,Panel.toHat_get,x.eMove.get h j i g,
      ← Ind.yoneda.map_comp,x.hatMove.get h j i g,Ind.yoneda.map_comp,
      Panel.toHat_get_assoc]
    rfl)

/-- Finite tails in the outer pro category. -/
abbrev Ev (s) (a) := (x.panel s).V a

abbrev EvGet (s) (i : a ≤ I.lo) :
    x.Ev s a ⟶ PIP.const.obj (X.sight.step s I) :=
  (x.panel s).vGet i

abbrev EvGo (h : Flow s t a b) :
    x.Ev s a ⟶ x.Ev t b :=
  Pro.const.map (x.eMove.go h)

@[reassoc] lemma EvGet_proj (s) (i : a ≤ I.lo) (ij : I ≤ J) :
    x.EvGet s i ≫ PIP.const.map (X.sight.proj s ij) =
      x.EvGet s (i.trans ij.1) :=
  (Pro.const.map_comp ..).symm.trans (congrArg Pro.const.map ((x.E s).get_proj i ij))

@[reassoc] lemma EvGo_comp (h : Flow s t a b) (k : Flow t u b c) (l : Flow s u a c) :
    x.EvGo h ≫ x.EvGo k = x.EvGo l :=
  (Pro.const.map_comp ..).symm.trans (congrArg Pro.const.map (x.eMove.comp h k l))

lemma EvGo_self (ab : a ≤ b) :
    x.EvGo (.self s ab) = (x.panel s).vJump a b :=
  congrArg Pro.const.map (x.eMove.self ab)


lemma EvGo_id (s : p.Plays) (a) : x.EvGo (.self s (le_refl a)) = 𝟙 _ :=
  (x.EvGo_self le_rfl).trans ((x.panel s).vJump_self a)

@[reassoc] lemma EvGo_get (h : Flow s t a b) (j : b ≤ J.lo) (i : a ≤ I.lo)
    (g : Pass s t I J) :
    x.EvGo h ≫ x.EvGet t j =
      x.EvGet s i ≫ PIP.const.map (X.sight.turn g) :=
  (Pro.const.map_comp ..).symm.trans ((congrArg Pro.const.map
    (x.eMove.get h j i g)).trans (Pro.const.map_comp ..))

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
