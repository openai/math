module

public import OAI.Geometry.PlaneColoring.Band.PreferredFrames.Node
public import OAI.Geometry.PlaneColoring.Band.PruningInvariants
public import OAI.Geometry.PlaneColoring.Angular.GapCells
public import OAI.Geometry.PlaneColoring.Book.Base
public import OAI.Geometry.PlaneColoring.Book.Atlas.Coverage

/-!
# Single-node pressure

Semantic rules used to certify impossibility records. These supplement the
generic Angular rules, in particular letting us exploit context-specific
framing, rotation, and both positive and negative answers in a query tree.

The offline generator organizes negative claims over these predicates. The
solver and certificate generation are untrusted.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Band.NodePressure
open Book Pipes Angular PreferredFrames

variable {H : Cover} {s : Score H} {d : Tree}

/-- Mask membership as ghost predicate: used to obtain positive sparse
joins before trying the dynamic exclusions. -/
def Covered (d : Tree) (k : Tree.MaskId) (p : BitVec 10) : Prop :=
  d.masks.row (k ++ p).toNat

theorem covered (d : Tree) (k : Tree.MaskId) (p : BitVec 10) :
    Covered d k p → (d.masks.row (k ++ p).toNat) :=
  id

variable [d.Good] (p : PreferredFrames d s)

/-! Projection to ancestors (optionally reversing or rotating). -/

theorem has_up (i j) :
    p.node.Has i → (d.anc j i → p.node.Has j) := by
  rw [node_has, node_has]
  rintro ⟨_,h⟩ hj
  exact ⟨_, h.ancestor hj⟩

theorem sym_up (i x j) :
    p.node.Sym i x → (d.anc j i → p.node.Sym j x) := by
  rw [node_sym, node_sym]
  rintro ⟨_,_,h,rfl⟩ hj
  exact ⟨_, _, h.ancestor hj, rfl⟩

theorem pair_up (i x g y j) (rev : Bool) :
    p.node.Pair i x g y →
      (d.anc j i →
        p.node.Pair j (if rev then y else x) (if rev then g.flip else g)
          (if rev then x else y)) := by
  rw [node_pair, node_pair]
  rintro ⟨v,a,b,h,rfl,rfl,rfl⟩ hj
  cases rev
  · exact ⟨_, a, b, h.ancestor hj, rfl, rfl, rfl⟩
  · exact ⟨_, b, a, h.ancestor hj, rfl, v.gap_swap .., rfl⟩

theorem beat_up (i r t z j) (k : SlotId) :
    p.node.Beat i r t z →
      (d.anc j i → k.valid → p.node.Beat j 0 (t.rot k) ⟨0,0⟩) := by
  rw [node_beat, node_beat]
  rintro ⟨-, -, _, _, h, rfl⟩ hj hk
  rw [tune_rot _ _ hk]
  exact ⟨rfl, rfl, _, _, h.ancestor hj, rfl⟩

theorem has_proj (i) :
    p.node.Has i → d.valid i := by
  rw [node_has]
  rintro ⟨_, h⟩
  exact h.valid

theorem sym_ok [Sound] [Census s] (i x) :
    p.node.Sym i x → x.valid ∧ x.ty = d.ty i := by
  rw [node_sym]
  rintro ⟨v, a, h, rfl⟩
  exact ⟨v.pipe_valid a, (v.pipe_ty a).trans h.ty.symm⟩

theorem sym_proj [base.Good s] (i x) :
    p.node.Sym i x → p.node.Has i ∧ base.pairOk ⟨x,0,x⟩ := by
  rw [node_sym, node_has]
  rintro ⟨v, a, h, rfl⟩
  refine ⟨⟨_, h⟩, ?_⟩
  rw [← v.gap_self a]
  exact base.pair v a a

theorem pair_proj [base.Good s] (i x g y) :
    p.node.Pair i x g y →
      g.valid ∧ (g = 0 → x = y) ∧
      p.node.Sym i x ∧ p.node.Sym i y ∧ base.pairOk ⟨x,g,y⟩ := by
  rw [node_pair, node_sym, node_sym]
  rintro ⟨v, a, b, h, rfl,rfl,rfl⟩
  exact ⟨v.valid_gap .., fun e => by rw [(v.gap_eq_zero ..).mp e],
    ⟨_, _, h, rfl⟩, ⟨_, _, h, rfl⟩, base.pair ..⟩

theorem pair_nonempty [base.Good s] (i x g y) :
    p.node.Pair i x g y → Base.gaps x y ≠ 0 := by
  intro h e
  have h' := (pair_proj p _ _ _ _ h).2.2.2.2
  change (_ && (Base.gaps x y).getLsbD g.toNat) = true at h'
  simp [e] at h'

theorem beat_proj (i r t z) :
    p.node.Beat i r t z →
      r = 0 ∧ z = ⟨0,0⟩ := by
  rw [node_beat]
  rintro ⟨rfl,rfl,-⟩
  exact ⟨rfl,rfl⟩

theorem rotate [Sound] [Census s] (i x g y) (h : GI) :
    p.node.Pair i x g y →
      (d.K i h → p.node.Pair i (h.q x) (h.gap g) (h.q y)) := by
  rw [node_pair, node_pair]
  rintro ⟨v, a, b, t, rfl,rfl,rfl⟩ hh
  exact ⟨_, a, b, t.turn hh, v.pipe_turn .., v.gap_turn .., v.pipe_turn ..⟩

/-! Lexicographic exclusions. -/

def μ (_ : Ctx) (j : Mark) (_ : GI) : Nat := j.toNat

section
variable [Sound]
open Band.Tree Tree.Good

/-- Trying this turn fails to retain some positive answer through j. -/
def Deficit (i j : Ctx) (h : GI) : Prop :=
  d.anc j i ∧
    ∃ (v : View s) (hh : h.stab v.ty), p.fits v i ∧
      ∃ m, d.mark j m ∧ ¬ d.Answer (v.turn h hh) m

theorem k_free (i j h) :
    Deficit p i j h →
      ¬ d.K j h := by
  rintro ⟨hj,v,hh,t,m,hm,f⟩ hk
  exact f (((t.ancestor hj).turn hk).mark hm)

variable [d.PriorOK] [Census s]

theorem flip [p.Optimal] (i x g y j) (h : GI) :
    p.node.Pair i x g y →
      (d.anc j i → d.no j → h.stab (d.ty i) →
       d.hit j (h.q x) → d.hit j (h.q y) → (d.twice j → g ≠ 0) →
       Deficit p i (d.prior j) h) := by
  rw [node_pair]
  rintro ⟨v,a,b,t,rfl,rfl,rfl⟩ hj no hh xa yb hn
  rw [t.ty] at hh
  let w := v.turn h hh
  have ans : d.Answer w j := by
    refine ⟨a,b, ?_, ?_, ?_⟩
    · rwa [show w.pipe a = _ from v.pipe_turn h hh a]
    · rwa [show w.pipe b = _ from v.pipe_turn h hh b]
    · rintro ht rfl
      exact hn ht (v.gap_self a)
  have ancw : d.anc j (p.ctx w) := by
    rw [p.ctx_eq (show w.x = v.x from rfl)]
    exact (t.ancestor hj).1
  exact ⟨anc_trans (PriorOK.prior_anc (anc_valid hj)) hj, v, hh, t,
    Optimal.flip (p := p) ancw no ans⟩

theorem credit (i j h m) :
    Deficit p i j h →
      ∃ x, p.node.Sym i x ∧
        (d.mark i m → (d.twice j → d.twice m) →
          Covered d (d.get m).mask x.idx ∧
          (d.hit j (h.q x) →
            μ i (d.prior j) h < μ i j h ∧ Deficit p i (d.prior j) h)) := by
  rintro ⟨hj,v,hh,t,n,hn,f⟩
  have sy (a : Ang) : p.node.Sym i (v.pipe a) := node_sym.mpr ⟨_,_,t,rfl⟩
  by_cases hcase : d.mark i m ∧ (d.twice j → d.twice m)
  · obtain ⟨a,b,ha,hb,hab⟩ := t.mark hcase.1
    by_cases e : n = j
    · subst n
      by_cases x : d.hit j (h.q (v.pipe a))
      · refine ⟨_, sy b, fun _ _ => ⟨hb, fun y => (f ?_).elim⟩⟩
        exact ⟨a,b, by rwa [v.pipe_turn], by rwa [v.pipe_turn], fun ht => hab (hcase.2 ht)⟩
      · exact ⟨_, sy a, fun _ _ => ⟨ha, fun y => (x y).elim⟩⟩
    · obtain ⟨hn', lt⟩ := PriorOK.earlier hn e
      refine ⟨_, sy a, fun _ _ => ⟨ha, fun _ => ⟨lt, ?_⟩⟩⟩
      exact ⟨anc_trans (PriorOK.prior_anc (anc_valid hj)) hj, v, hh, t, n, hn', f⟩
  · exact ⟨_, sy 0, fun hm ht => (hcase ⟨hm,ht⟩).elim⟩

end

/-! Completion at required marks. -/

def solo (d : Tree) (i : Ctx) (m : Mark) (x : Q) : Bool :=
  d.mark i m && (!d.hit m x || d.twice m)

/-- For positive gap, the two endpoints do not yet account for a
required mark. In fact sufficient condition even without positive gap. -/
def short (d : Tree) (i : Ctx) (m : Mark) (x y : Q) : Bool :=
  d.mark i m &&
    (if d.twice m then (!d.hit m x || !d.hit m y)
     else !d.hit m x && !d.hit m y)

omit [d.Good] in
private theorem outside (i m) (v : View s) (a b : Ang)
    (t : p.fits v i) (u : short d i m (v.pipe a) (v.pipe b)) :
    ∃ c : Ang, d.hit m (v.pipe c) ∧ a ≠ c ∧ b ≠ c := by
  rw [short, Bool.and_eq_true] at u
  obtain ⟨hm,u⟩ := u
  obtain ⟨c,d',hc,hd,ne⟩ := t.mark hm
  by_cases ht : d.twice m
  · specialize ne ht
    simp [ht] at u
    by_contra hf
    push Not at hf
    have fc := hf c hc
    have fd := hf d' hd
    have hitA : a = c ∨ a = d' := by
      by_contra! h
      exact ne ((fc h.1).symm.trans (fd h.2))
    rcases hitA with rfl | rfl
    · rw [fd ne] at u
      simp [hc,hd] at u
    · rw [fc ne.symm] at u
      simp [hc,hd] at u
  · simp [ht] at u
    refine ⟨c,hc,?_,?_⟩ <;> rintro rfl <;> simp [hc] at u

theorem presence (i m) :
    p.node.Has i →
      ∃ x, p.node.Sym i x ∧
        (d.mark i m → Covered d (d.get m).mask x.idx) := by
  rw [node_has]
  rintro ⟨v, t⟩
  by_cases h : d.mark i m
  · obtain ⟨a, _, ha, -⟩ := t.mark h
    exact ⟨_, node_sym.mpr ⟨_, a, t, rfl⟩, fun _ => ha⟩
  · exact ⟨_, node_sym.mpr ⟨_, 0, t, rfl⟩, fun hm => (h hm).elim⟩

theorem seek_one (i x m) :
    p.node.Sym i x →
      ∃ z r, p.node.Pair i x r z ∧
        (solo d i m x → Covered d (d.get m).mask z.idx ∧ r ≠ 0) := by
  rw [node_sym]
  rintro ⟨v, a, t, rfl⟩
  by_cases u : solo d i m (v.pipe a)
  · rw [solo, Bool.and_eq_true] at u
    obtain ⟨c,e,hc,he,ne⟩ := t.mark u.1
    obtain ⟨b,hb,n⟩ : ∃ b, d.hit m (v.pipe b) ∧ b ≠ a := by
      by_cases h : c = a
      · subst c
        have ht : d.twice m := by simpa [hc] using u.2
        exact ⟨e, he, (ne ht).symm⟩
      · exact ⟨_, hc, h⟩
    exact ⟨_, _, node_pair.mpr ⟨_, a, b, t, rfl, rfl, rfl⟩,
      fun _ => ⟨hb, mt (v.gap_eq_zero ..).mp n⟩⟩
  · exact ⟨_, _, node_pair.mpr ⟨_, a, a, t, rfl, rfl, rfl⟩, fun h => (u h).elim⟩

theorem seek (i x g y m) :
    p.node.Pair i x g y →
      ∃ z r s', p.node.Pair i x r z ∧ p.node.Pair i z s' y ∧ feasible r s' g ∧
        (short d i m x y → Covered d (d.get m).mask z.idx ∧ r ≠ 0 ∧ s' ≠ 0) := by
  rw [node_pair]
  rintro ⟨v, a, b, t, rfl, rfl, rfl⟩
  obtain ⟨c,h⟩ : ∃ c : Ang, short d i m (v.pipe a) (v.pipe b) →
      d.hit m (v.pipe c) ∧ a ≠ c ∧ b ≠ c := by
    by_cases u : short d i m (v.pipe a) (v.pipe b)
    · obtain ⟨c,h⟩ := outside p _ _ _ _ _ t u
      exact ⟨c, fun _ => h⟩
    · exact ⟨a, fun h => (u h).elim⟩
  refine ⟨_, _, _, node_pair.mpr ⟨_, a, c, t, rfl, rfl, rfl⟩,
    node_pair.mpr ⟨_, c, b, t, rfl, rfl, rfl⟩, diff_feasible v.f a c b, fun u => ?_⟩
  obtain ⟨hh,ha,hb⟩ := h u
  exact ⟨hh, mt (v.gap_eq_zero ..).mp ha.symm, mt (v.gap_eq_zero ..).mp hb⟩

open Band.Tree

def filled (d : Tree) (i m j : Ctx) (x : Q) (g : GapI) (y : Q) : Bool :=
  let k := (d.get j).mask
  let h := complement k
  !(g == 0) && short d i m x y && d.mark i j && charging (d.ty i) k &&
    d.covers h x && d.covers h y

theorem capacity [d.Capacity s] (i x g y m j) :
    p.node.Pair i x g y →
      ∃ z, filled d i m j x g y →
        Covered d (d.get m).mask z ∧
        ¬ d.masks.row (complement (d.get j).mask ++ z).toNat := by
  rw [node_pair]
  rintro ⟨v, a, b, t, rfl, rfl, rfl⟩
  by_cases u : filled d i m j (v.pipe a) (v.gap a b) (v.pipe b)
  · simp [filled, t.ty] at u
    obtain ⟨⟨⟨⟨⟨ab,f⟩,hj⟩,h⟩,ca⟩,cb⟩ := u
    obtain ⟨r, _, hr, -⟩ := t.mark hj
    obtain ⟨c,hc,ac,bc⟩ := outside p _ _ _ _ _ t f
    have ne : a ≠ b := by
      rintro rfl
      exact ab (v.gap_self a)
    exact ⟨_, fun _ => ⟨hc, fun cc =>
      Capacity.excludes (d := d) v _ r a b c h hr ca cb cc ne ac bc⟩⟩
  · exact ⟨0, fun h => (u h).elim⟩

/-! Quiet perturbations. -/

def quietPipe (x : Q) (side : Bool) : Q := hush x.ty (tone x side)

def perturbed (g : GapI) (side : Bool) : GapI :=
  (openGap (cell g.flip side)).flip

def along (g : GapI) (both : Bool) : Bool := both && !isOpenGap g

theorem perturb [SweepHypotheses s] [Sound] [Census s]
    (i x g y) (side both : Bool) :
    p.node.Pair i x g y →
      p.node.Pair i (quietPipe x side)
        (if along g both then g else perturbed g side)
        (if along g both then quietPipe y side else y) := by
  rw [node_pair, node_pair]
  rintro ⟨v, a, b, t, rfl, rfl, rfl⟩
  obtain ⟨e, hp, hgap⟩ := ((SweepHypotheses.padding (fun _ : Unit => v)
    a (side ^^ v.f.rev)).and_eventually (nudge_diff v.f b a side)).exists
  let c := nudge a (side ^^ v.f.rev) e
  have slot (j) : v.pipe (shift v.f c j) = quietPipe (v.pipe (shift v.f a j)) side := by
    have h := hp () j
    rw [pad, Bool.and_eq_true] at h
    have hh := beq_iff_eq.mp h.2
    simpa [quietPipe] using hh
  have zero : v.pipe c = quietPipe (v.pipe a) side := by simpa only [shift_zero] using slot 0
  by_cases h : along (v.gap a b) both
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨j,hj,hex|hop⟩ := gap_cases _ (v.valid_gap a b)
    · refine ⟨_, c, shift v.f c j, t, zero, ?_, ?_⟩
      · rw [hex]
        exact (diff_exact _ _ _ hj).mpr rfl
      · rw [slot, ← (diff_exact v.f a b hj).mp hex]
    · simp [along, hop, isOpen_open] at h
  · rw [ite_eq_right h, ite_eq_right h]
    refine ⟨_, c, b, t, zero, ?_, rfl⟩
    change v.gap b c = openGap (cell (v.gap b a) side) at hgap
    rw [v.gap_swap c b, hgap, v.gap_swap b a]
    rfl

/-! A spark forced by two disjoint blocker challenges. -/

variable [SweepHypotheses s]

def aisle (a b : Mask) (flip : Bool) (m : Mask) : Bool :=
  (m == a || m == b) ^^ flip

def lit (t : Ty) (j : Mask → Bool) (a b c e : Mask) : Prop :=
  blocker t a b ∧ blocker t c e ∧ j a ∧ j b ∧ ¬ j c ∧ ¬ j e

private theorem ignite (v : View s) (j : Mask → Bool) (a b c e)
    (h : lit v.ty j a b c e) :
    ∃ t, j (v.pipe t).l ∧ ¬ j (v.pipe t).r := by
  obtain ⟨hx,hy,ha,hb,hc,he⟩ := h
  obtain ⟨_, hx', _, fx⟩ := SweepHypotheses.challenge v a b hx
  obtain ⟨_, hy', _, fy⟩ := SweepHypotheses.challenge v c e hy
  obtain ⟨x, _, hx'', _⟩ := fx.exists
  obtain ⟨y, hy'', _⟩ := fy.exists
  let f := fun t s => (v.pipe t).letter s
  have rr : RegularKey s v.f.rev f := by
    have h := (SweepHypotheses.regular (s := s) v.f.rev v 0).map Signed.letter
    simp only [shift_zero] at h
    simpa [f, signed] using h
  have jx : j (f x true) := by
    change j (v.pipe x).r = true
    rw [hx'']
    rcases hx' with rfl|rfl <;> assumption
  have jy : ¬ j (f y false) := by
    change ¬ j (v.pipe y).l = true
    rw [hy'']
    rcases hy' with rfl|rfl <;> assumption
  by_contra hf
  have carry (m) (path : Relation.ReflTransGen (KeyArc f) (f x true) m) : j m := by
    induction path with
    | refl => exact jx
    | tail _ step ih =>
      obtain ⟨t,rfl,rfl⟩ := step
      by_contra bad
      exact hf ⟨t, ih, bad⟩
  exact jy (carry _ (rr.recurrent x y))

theorem spark (i a b c e g k flip) :
    p.node.Has i →
      ∃ x, p.node.Sym i x ∧
        (lit (d.ty i) (aisle g k flip) a b c e →
          aisle g k flip x.l ∧ ¬ aisle g k flip x.r) := by
  rw [node_has]
  rintro ⟨v,t⟩
  rw [t.ty]
  by_cases h : lit v.ty (aisle g k flip) a b c e
  · obtain ⟨x, hx⟩ := ignite v _ _ _ _ _ h
    exact ⟨_, node_sym.mpr ⟨_, x, t, rfl⟩, fun _ => hx⟩
  · exact ⟨_, node_sym.mpr ⟨_, 0, t, rfl⟩, fun hh => (h hh).elim⟩

end OAI.Geometry.PlaneColoring.Band.NodePressure
