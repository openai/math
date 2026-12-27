module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Ticket


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.CategoryTheory CategoryTheory SharedCat
variable {I K : Type} [Fintype I] [Fintype K] {z : Ribbon}
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
variable {m : Medium C} (s : Master z I K m)


namespace Master

open MvPolynomial

inductive Letter : Type
  | tag (j : Coord I K) (p : Extent z (slotKind j)) (hp : p.width = 0)
  | reverse (i : I) (k : K) (t : ℝ)
  | law (i : I) (p q : XPole z) (hp : p.width = 0) (hq : q.width = 0) (back : Bool)
  | cell (q : s.Request) (v : q.Packet)

def bead (j : Coord I K) (p : Extent z (slotKind j)) : s.Letter :=
  .tag j p.center (by simp)

def ratio (i : I) (p q : XPole z) (back : Bool) : s.Letter :=
  .law i p.center q.center (by simp) (by simp) back

namespace Letter
variable {s}

def shift : s.Letter → Box (Coord I K)
  | .tag j p _ => Box.only j p.price
  | .reverse i k t => Box.only (i,some k) (NonemptyInterval.pure (-t))
  | .law .. => 0
  | .cell q v => q.shift v

def Soft : s.Letter → Prop
  | .cell .. => False
  | _ => True

def slots : s.Letter → Finset (Coord I K)
  | .tag j .. => {j}
  | .reverse i k _ => {(i,some k)}
  | .law i .. => {(i,none)}
  | .cell q _ => q.D

lemma on (v : s.Letter) : v.shift.On v.slots := by
  cases v with
  | tag => exact Box.on_only (Finset.mem_singleton_self _)
  | reverse => exact Box.on_only (Finset.mem_singleton_self _)
  | law => exact Box.on_zero
  | cell q i => exact q.on_shift i

end Letter

abbrev Request.var {s : Master z I K m} (q : Request s) (v : q.Packet) : MvPolynomial s.Letter ℚ :=
  X (.cell q v)

inductive Equation : Finset (Coord I K) → MvPolynomial s.Letter ℚ → Prop
  | silence (j) (h : s.tick j 0 = 1) : Equation {j} (X (s.bead j 0) - 1)
  | reverse (i k t) : Equation {(i,some k)}
      (X (s.bead (i,some k) (.bar t t)) * X (.reverse i k t) - 1)
  | unit (i p q) : Equation {(i,none)}
      (X (s.ratio i p q false) * X (s.ratio i p q true) - 1)
  | law (i p q) : Equation {(i,none)}
      (X (s.bead (i,none) p) * X (s.bead (i,none) q) -
        X (s.bead (i,none) (p+q)) * X (s.ratio i p q false))
  | link (q : s.Request) (i : q.Pin) (S) (h : q.t.c.Link i S) :
      Equation q.D (q.var (.inl i) - ∑ j ∈ S, q.var (.inl j))
  | head (q : s.Request) : Equation q.D (q.var (.inl .head) - 1)
  | leaf (q : s.Request) (i) : Equation q.D (q.var (.inl (q.leafPin i)) -
      X (s.bead (q.gate i).j (q.gate i).p) * q.var (.inr i))

def riff : Riff (Coord I K) where
  Letter := s.Letter
  shift := Letter.shift
  soft := {v | v.Soft}
  slots := Letter.slots
  card v := by cases v <;> simp [Letter.slots,Take.card]
  slim {v} := by cases v <;> simp [Letter.slots,Letter.Soft]
  on := Letter.on
  eqn := s.Equation
  bound h := by cases h <;> simp [Take.card]
  shape h := by
    cases h with
    | silence => exact .sub (.X₁ subset_rfl) .one
    | reverse | unit =>
      exact .sub (.mul (.X₀ subset_rfl trivial) (.X₁ subset_rfl) le_rfl) .one
    | law =>
      exact .sub (.mul (.X₀ subset_rfl trivial) (.X₁ subset_rfl) le_rfl)
        (.mul (.X₀ subset_rfl trivial) (.X₁ subset_rfl) le_rfl)
    | link => exact .sub (.X₁ subset_rfl) (.sum (fun _ _ => .X₁ subset_rfl))
    | head => exact .sub (.X₁ subset_rfl) .one
    | leaf q i =>
      exact .sub (.X₁ subset_rfl)
        (.mul (.X₀ (Finset.singleton_subset_iff.mpr (q.gate i).hj) trivial)
          (.X₁ subset_rfl) le_rfl)

abbrev script := s.riff.presentation

lemma relates {D} {x y} (h : s.Equation D (x-y)) : s.script.Relates D x y :=
  s.riff.relates h

def signal : Signal z s.script where
  soft := s.riff.soft
  signal := s.bead
  soft_signal _ _ := trivial
  signal_center _ _ := by simp [bead]
  shift_signal j p := by
    change Box.only j p.center.price = _
    simp [Extent.price]
  relates_home i := s.relates (.silence _ (s.tick_zero i))
  relates_addition i p q :=
    ⟨s.ratio i p q false, trivial, s.ratio i p q true, trivial, rfl, rfl,
      s.relates (.unit i p q), s.relates (.law i p q)⟩
  relates_inverse i k t :=
    ⟨Letter.reverse i k t,trivial,rfl,s.relates (.reverse i k t)⟩

lemma silence (j) (h : s.tick j 0 = 1) :
    s.script.Relates {j} (X (s.signal.signal j 0)) 1 :=
  s.relates (.silence _ h)

variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

namespace Request

variable {s} (q : s.Request)

/-- Apply a packet of operators on the receiver, to the small box at the target point. -/
lemma apply_packet (d : Dial z q.D A L) (y : q.Packet → A)
    (bound : ∀ v, d.Bounds (y v) (q.shift v))
    (linked : q.t.c.Linked (fun i => y (.inl i)))
    (head : y (.inl .head) = 1)
    (leaf : ∀ i, y (.inl (q.leafPin i)) = d.tick (q.gate i).j (q.gate i).p * y (.inr i))
    {η} (h : η ≤ q.e) :
    d.W (pointBox q.x + patch q.D η) ≤ d.act q.t (q.e+q.e) ⊔
      q.E.sup (fun C => d.W (C + patch q.D η)) := by
  let B := patch q.D η
  let S := d.W (pointBox q.x + B)
  have pay v : d.push (y v) S ≤ d.W (q.box v + B) := by
    refine (bound v (pointBox q.x + B)).trans_eq (congrArg _ ?_)
    rw [shift,add_comm (q.box v),add_add_add_comm]
    simp [add_comm]
  change S ≤ _
  have : d.push (y (.inl .head)) S = S := by rw [head,d.push_one]
  rw [← this]
  refine d.push_head linked (fun i => ?_) (fun k => pay _)
  change d.push (y (.inl (q.leafPin i))) S ≤ d.step (q.gate i) (q.e+q.e)
  rw [leaf,d.push_mul,d.step_push,← Gate.rail_add _ q.he.le q.he.le]
  exact d.push_mono _ ((pay (.inr i)).trans (d.W_mono (add_le_add le_rfl (patch_mono h))))

lemma apply_model (M : Model s.script q.D A L) {η} (h : η ≤ q.e) :
    let d := s.signal.dial M
    d.W (pointBox q.x + patch q.D η) ≤ d.act q.t (q.e+q.e) ⊔
      q.E.sup (fun C => d.W (C + patch q.D η)) := by
  refine q.apply_packet _ (fun v => M.eval (q.var v)) (fun v => ?_) ?_ ?_ (fun i => ?_) h
  · exact M.bounds_X (l := Letter.cell q v) (q.on_shift v)
  · intro i S hi
    rw [← map_sum]
    exact M.eval_eq (s.relates (.link q i S hi))
  · rw [← map_one M.eval]
    exact M.eval_eq (s.relates (.head q))
  · exact (M.eval_eq (s.relates (.leaf q i))).trans (map_mul M.eval _ _)

end Request

open Classical

variable {D : Finset (Coord I K)}

lemma copies (hd : D.Nonempty) (hc : D.card ≤ 2) (M : Model s.script D A L) :
    (s.stage D).Copies (s.signal.dial M) := by
  refine Dial.copies_of_targets _ _ s.density_stage fun n hn t e he => ?_
  let a : Take z I K := ⟨D,hd,hc,n,hn,t,e,he⟩
  refine ⟨s.targets a,s.lots a,fun x hx η _ h => ?_⟩
  let q : s.Request := ⟨a,x,hx⟩
  exact q.apply_model M h

theorem playback (M : Model s.script D A L) :
    (s.signal.dial M).Meets ∧ (s.signal.dial M).Mirrors s.dial :=
  Dial.finish _ _ s.dial_meets fun _ h k d F => s.copies h k (M.freeze d F)

end Master

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
