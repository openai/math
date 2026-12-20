module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Service
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Shape
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Extend

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}

variable {d : Dial k} {s : Finset ℕ} {v : QRow ℕ} {n : ℕ}
    {F G : Face} {e : Grid.Edge T}

/-- Coordinate domain on s, always allowing real widths. -/
abbrev dom (k : Kinds) (s : Finset ℕ) := (k.coord s).dom true

/-- Nodes belonging to the chart associated to v. -/
def Here (d : Dial k) (s : Finset ℕ) (v : QRow ℕ) (F : Face) :=
  (k.coord s).Point F ∨ ((k.coord s).Curve F ∧ v = d.v s F)

theorem Here.node (h : Here d s v F) : (k.coord s).Node F :=
  h.elim Shape.Point.node fun hf => hf.1.node

theorem Here.forward (h : Here d s v F) (hg : (k.coord s).Node G)
    (r : G.Refines F) : Here d s v G := by
  rcases h with hp | ⟨hc, rfl⟩
  · exact .inl (hp.of_refines hg.face r)
  · rcases hg.cases with hg | hg
    · exact .inl hg
    · exact .inr ⟨hg, (d.refines hc hg r).symm⟩

def chart (d : Dial k) (s : Finset ℕ) (v : QRow ℕ) : GridDom :=
  { dom k s with Node := Here d s v }

theorem chart_le : chart d s v ≤ dom k s :=
  ⟨le_refl (dom k s).toWallDom, id, Here.node⟩

theorem chart_closed : (chart d s v).Closed :=
  let h := (k.coord s).dom_closed true
  ⟨h.wall, h.zero, h.add, h.valid_add⟩

theorem Here.active (h : Here d s v e.srcF) (he : (dom k s).Active e) :
    (chart d s v).Active e := by
  cases he with
  | wall _ ha hp => exact .wall h ha hp
  | mark _ ha hh ht => exact .mark h ha hh ht
  | res _ hg r ha => exact .res h (h.forward hg r) r ha

theorem point_tgt (he : (dom k s).Active e) (h : (k.coord s).Point e.srcF) :
    (k.coord s).Point e.tgtF := by
  cases he with
  | wall => exact h
  | mark => exact h
  | res _ hg r _ => exact h.of_refines (Shape.Node.face hg) r

/-- Raising width. -/
abbrev fee (v : QRow ℕ) (n : ℕ) := (p v n).wt
abbrev first (W : Grid T C) (v : QRow ℕ) (n : ℕ) := W.shift (fee v n)
abbrev second (W : Grid T C) (v : QRow ℕ) (n : ℕ) :=
  W.shift (fee v n + fee v n)

/-- Right legs in the pullback. -/
def u (W : Grid T C) (v : QRow ℕ) (n : ℕ) (F : Face) (A : HMat ℕ) : C.Arr :=
  W.d F (q v n) (fee v n + A)

def z (W : Grid T C) (v : QRow ℕ) (n : ℕ) (F : Face) (A : HMat ℕ) : C.Arr :=
  W.d F (p v n) (fee v n + A)

/-- Modification with pullback data, on every valid chart.
On points, we require literal agreement, even for arrows merely
*sourced* there and for out-of-domain widths. -/
structure Thin (d : Dial k) (s : Finset ℕ) (n : ℕ) (W V : Grid T C) where
  typedW : W.Typed (dom k s)
  typedV : V.Typed (dom k s)
  point_X {F A} : (k.coord s).Point F → V.X F A = W.X F A
  point_arrow {e : Grid.Edge T} : (k.coord s).Point e.srcF → V.arrow e = W.arrow e
  f : QRow ℕ → Face → HMat ℕ → C.Arr
  g : QRow ℕ → Face → HMat ℕ → C.Arr
  point_f {v F A} : (k.coord s).Point F → f v F A = W.d F (p v n) A
  point_g {v F A} : (k.coord s).Point F → g v F A = W.d F (q v n) A
  hom_f {v : QRow ℕ} : (k.coord s).Ray v → V.Hom (chart d s v) (first W v n) (f v)
  hom_g {v : QRow ℕ} : (k.coord s).Ray v → V.Hom (chart d s v) (first W v n) (g v)
  sq {v F A} : (k.coord s).Ray v → Here d s v F → (k.coord s).Valid true A →
    IsPullback (f v F A) (g v F A) (u W v n F A) (z W v n F A)

variable {A : HMat ℕ} {W : Grid T C}

/-! ## Raising facts -/

theorem step_p (r : (k.coord s).Ray v) (n : ℕ) : (k.coord s).Step true (p v n) :=
  ⟨r, trivial, Nat.cast_nonneg _⟩

theorem step_q (r : (k.coord s).Ray v) (n : ℕ) : (k.coord s).Step true (q v n) :=
  ⟨r, trivial, Nat.cast_nonneg _⟩

theorem pq_alt (v : QRow ℕ) (n : ℕ) : (p v n).Alt (q v n) :=
  ⟨rfl, zero_ne_one⟩

theorem fee_valid (r : (k.coord s).Ray v) (n : ℕ) : (k.coord s).Valid true (fee v n) :=
  Shape.Step.valid_wt (step_p r n)

theorem u_on (w : W.Typed (dom k s)) (r : (k.coord s).Ray v) (hf : (k.coord s).Node F)
    (ha : (k.coord s).Valid true A) (n : ℕ) :
    u W v n F A :ₒ (first W v n).X F A ⟶ (second W v n).X F A := by
  rw [second, Grid.shift_X, Grid.shift_X, add_right_comm]
  exact w.d hf ((fee_valid r n).add ha) (step_q r n)

theorem z_on (w : W.Typed (dom k s)) (r : (k.coord s).Ray v) (hf : (k.coord s).Node F)
    (ha : (k.coord s).Valid true A) (n : ℕ) :
    z W v n F A :ₒ (first W v n).X F A ⟶ (second W v n).X F A := by
  rw [second, Grid.shift_X, Grid.shift_X, add_right_comm]
  exact w.d hf ((fee_valid r n).add ha) (step_p r n)

variable [C.Linear KB]

theorem hom_p (w : W.Laws (dom k s)) (r : (k.coord s).Ray v) (n : ℕ) :
    W.Hom (dom k s) (first W v n) (fun F A => W.d F (p v n) A) := by
  simpa using w.cross_d
    (Shape.Valid.dom_shift (s := k.coord s) Shape.Valid.zero) (step_p r n)

theorem hom_q (w : W.Laws (dom k s)) (r : (k.coord s).Ray v) (n : ℕ) :
    W.Hom (dom k s) (first W v n) (fun F A => W.d F (q v n) A) := by
  simpa using! w.cross_d
    (Shape.Valid.dom_shift (s := k.coord s) Shape.Valid.zero) (step_q r n)

theorem hom_u (w : W.Laws (dom k s)) (r : (k.coord s).Ray v) (n : ℕ) :
    (first W v n).Hom (dom k s) (second W v n) (u W v n) := by
  simpa using! w.cross_d (fee_valid r n).dom_shift (step_q r n)

theorem hom_z (w : W.Laws (dom k s)) (r : (k.coord s).Ray v) (n : ℕ) :
    (first W v n).Hom (dom k s) (second W v n) (z W v n) := by
  simpa using! w.cross_d (fee_valid r n).dom_shift (step_p r n)

/-- On a regular grid, or if there are no rays, use the original
grid and wall actions. -/
def Thin.self (w : W.Laws (dom k s))
    (lex : ∀ ⦃v F⦄, (k.coord s).Ray v → (k.coord s).Node F →
      (W.wall F).Lex (dom k s).toWallDom)
    (d : Dial k) (n : ℕ) : Thin d s n W W where
  typedW := w.typed
  typedV := w.typed
  point_X _ := rfl
  point_arrow _ := rfl
  f v F := W.d F (p v n)
  g v F := W.d F (q v n)
  point_f _ := rfl
  point_g _ := rfl
  hom_f r := (hom_p w r n).restrict chart_le
  hom_g r := (hom_q w r n).restrict chart_le
  sq r hf ha := by
    rw [u, z, add_comm]
    exact lex r hf.node ha (step_p r n) (step_q r n) (pq_alt ..)

/-! ## Construction -/

/-- One vertex of the would-be modification. -/
private structure Piece (d : Dial k) (s : Finset ℕ) (n : ℕ) (W : Grid T C) (F : Face) (A : HMat ℕ) where
  X : C.Ob
  f : QRow ℕ → C.Arr
  g : QRow ℕ → C.Arr
  point_X : (k.coord s).Point F → X = W.X F A
  point_f {v : QRow ℕ} : (k.coord s).Point F → f v = W.d F (p v n) A
  point_g {v : QRow ℕ} : (k.coord s).Point F → g v = W.d F (q v n) A
  on_sq {v : QRow ℕ} : (k.coord s).Ray v → Here d s v F → (k.coord s).Valid true A →
    (f v :ₒ X ⟶ (first W v n).X F A) ∧
    (g v :ₒ X ⟶ (first W v n).X F A) ∧
    IsPullback (f v) (g v) (u W v n F A) (z W v n F A)

private theorem Piece.exists [C.Reg] (w : W.Laws (dom k s))
    (lex : ∀ ⦃F⦄, (k.coord s).Point F → (W.wall F).Lex (dom k s).toWallDom)
    (d : Dial k) (n : ℕ) (F : Face) (A : HMat ℕ) :
    Nonempty (Piece d s n W F A) := by
  by_cases h : ¬ (k.coord s).Point F ∧ (k.coord s).Node F ∧ (k.coord s).Valid true A
  · obtain ⟨hn, hf, ha⟩ := h
    have r := d.ray (hf.cases.resolve_left hn)
    have tu := u_on w.typed r hf ha n
    have tz := z_on w.typed r hf ha n
    obtain ⟨f, g, sq⟩ := exists_isPullback (tu.tgt.trans tz.tgt.symm)
    refine ⟨⟨f.src, fun _ => f, fun _ => g, fun hp => (hn hp).elim,
      fun hp => (hn hp).elim, fun hp => (hn hp).elim, ?_⟩⟩
    intro v _ hf _
    obtain ⟨_, rfl⟩ := hf.resolve_left hn
    exact ⟨by wt, by wt, sq⟩
  · refine ⟨⟨W.X F A, fun v => W.d F (p v n) A, fun v => W.d F (q v n) A,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩⟩
    intro v r hf ha
    have hp : (k.coord s).Point F := by_contra fun hn => h ⟨hn, hf.node, ha⟩
    refine ⟨(hom_p w r n).on hp.node ha, (hom_q w r n).on hp.node ha, ?_⟩
    rw [u, z, add_comm]
    exact lex hp ha (step_p r n) (step_q r n) (pq_alt ..)

private theorem Piece.exists_arrow (w : W.Laws (dom k s)) (e : Grid.Edge T)
    (a : Piece d s n W e.srcF e.srcA) (b : Piece d s n W e.tgtF e.tgtA) :
    ∃ h, ((k.coord s).Point e.srcF → h = W.arrow e) ∧
      ((dom k s).Active e → (h :ₒ a.X ⟶ b.X)) ∧
      ∀ ⦃v⦄, (k.coord s).Ray v → (chart d s v).Active e →
        b.f v ⊚ h = (first W v n).arrow e ⊚ a.f v ∧
        b.g v ⊚ h = (first W v n).arrow e ⊚ a.g v := by
  by_cases he : (dom k s).Active e
  swap
  · exact ⟨_, fun _ => rfl, fun h => (he h).elim,
      fun _ _ h => (he (chart_le.active h)).elim⟩
  by_cases hp : (k.coord s).Point e.srcF
  · have hq := point_tgt he hp
    refine ⟨_, fun _ => rfl, ?_, ?_⟩
    · rw [a.point_X hp, b.point_X hq]
      exact fun h => w.typed h
    intro v r _
    rw [a.point_f hp, b.point_f hq, a.point_g hp, b.point_g hq]
    exact ⟨(hom_p w r n).comm he, (hom_q w r n).comm he⟩
  · have hc := (Shape.Node.cases he.srcF).resolve_left hp
    have r := d.ray hc
    have hf : Here d s (d.v s e.srcF) e.srcF := .inr ⟨hc, rfl⟩
    obtain ⟨af, ag, sa⟩ := a.on_sq r hf he.srcA
    obtain ⟨bf, bg, sb⟩ := b.on_sq r (hf.active he).tgtF (he.tgtA ((k.coord s).dom_closed true))
    have tar : (first W (d.v s e.srcF) n).arrow e :ₒ
        (first W (d.v s e.srcF) n).X e.srcF e.srcA ⟶
        (first W (d.v s e.srcF) n).X e.tgtF e.tgtA :=
      w.typed.shift (fee_valid r n).dom_shift he
    obtain ⟨h, th, ef, eg⟩ := sa.lift_square sb (by wt) (by wt)
      ((hom_u w r n).comm he).symm ((hom_z w r n).comm he).symm
    refine ⟨h, fun p => (hp p).elim, fun _ => ?_, ?_⟩
    · rwa [← af.src, ← bf.src]
    intro v _ he'
    obtain ⟨_, rfl⟩ := Or.resolve_left he'.srcF hp
    exact ⟨ef.symm, eg.symm⟩

theorem exists_thin [C.Reg] (w : W.Laws (dom k s))
    (lex : ∀ ⦃F⦄, (k.coord s).Point F → (W.wall F).Lex (dom k s).toWallDom)
    (d : Dial k) (n : ℕ) :
    ∃ V, Nonempty (Thin d s n W V) := by
  let a F A := Classical.choice (Piece.exists w lex d n F A)
  choose h hp ht hm using fun e => Piece.exists_arrow w e (a ..) (a ..)
  refine ⟨Grid.make (fun F A => (a F A).X) h, ⟨{
    typedW := w.typed
    typedV := fun e he => by rw [Grid.make_arrow]; exact ht e he
    point_X := (a ..).point_X
    point_arrow := fun {e} => by rw [Grid.make_arrow]; exact hp e
    f := fun v F A => (a F A).f v
    g := fun v F A => (a F A).g v
    point_f := (a ..).point_f
    point_g := (a ..).point_g
    hom_f := fun r => {
      on := fun hf ha => ((a ..).on_sq r hf ha).1
      comm := fun he => by rw [Grid.make_arrow]; exact (hm _ r he).1
    }
    hom_g := fun r => {
      on := fun hf ha => ((a ..).on_sq r hf ha).2.1
      comm := fun he => by rw [Grid.make_arrow]; exact (hm _ r he).2
    }
    sq := fun r hf ha => ((a ..).on_sq r hf ha).2.2
  }⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Sat
