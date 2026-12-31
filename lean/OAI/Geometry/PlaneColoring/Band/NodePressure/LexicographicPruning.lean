module

public import OAI.Geometry.PlaneColoring.Band.NodePressure.Bounds

/-!
# Lexicographic pruning conditioned on a dyad

A further form of the lexicographic test. To check a putative dyad, one
can use the two putative occurrences as witnesses to retain positive
answers through a turn. Cases where these don't suffice can still use
other positive answers, as in the basic pressure test.

A forced flip (no to yes) produces `Bad`: the two pipes occur in a view
where some earlier positive answer fails to survive. So even the two
pipes together don't witness *that* answer.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Band.NodePressure
open Book Pipes Angular PreferredFrames Band.Tree Tree.Good

variable {H : Cover} {s : Score H} {d : Tree} [Sound]

/-- Some occurrence has a missing answer after turning. -/
def Lost (p : PreferredFrames d s) (i j : Ctx) (h : GI) : Prop :=
  ∃ (v : View s) (hh : h.stab v.ty), p.fits v i ∧ ¬ d.Answer (v.turn h hh) j

/-- Like Deficit, also recording two pipes that occur. No distinctness
or specific relative position needed. -/
def Bad (p : PreferredFrames d s) (i j : Ctx) (h : GI) (x y : Q) : Prop :=
  d.anc j i ∧
    ∃ (v : View s) (a b : Ang) (hh : h.stab v.ty),
      p.fits v i ∧ v.pipe a = x ∧ v.pipe b = y ∧
      ∃ m, d.mark j m ∧ ¬ d.Answer (v.turn h hh) m

def badSize (_ : Ctx) (j : Mark) (_ : GI) (_ _ : Q) : Nat := j.toNat

/-- Witness test using just the two pipes. -/
def keeps (d : Tree) (j : Ctx) (h : GI) (x y : Q) : Bool :=
  if d.twice j then
    d.hit j (h.q x) && d.hit j (h.q y) && (x != y)
  else d.hit j (h.q x) || d.hit j (h.q y)

variable [Census s]

private theorem keeps_answer {j : Ctx} (v : View s) {a b} {h : GI}
    (hh : h.stab v.ty) (keep : keeps d j h (v.pipe a) (v.pipe b)) :
    d.Answer (v.turn h hh) j := by
  by_cases ht : d.twice j
  · have ⟨⟨xa, yb⟩, ne⟩ : (d.hit j (h.q (v.pipe a)) ∧ d.hit j (h.q (v.pipe b))) ∧
        v.pipe a ≠ v.pipe b := by
      simpa [keeps, ht] using keep
    exact ⟨a, b, by rwa [v.pipe_turn], by rwa [v.pipe_turn],
      fun _ => ne ∘ congrArg v.pipe⟩
  · simp [keeps, ht] at keep
    rcases keep with xa | yb
    · exact ⟨a, a, by rwa [v.pipe_turn], by rwa [v.pipe_turn], fun t => (ht t).elim⟩
    · exact ⟨b, b, by rwa [v.pipe_turn], by rwa [v.pipe_turn], fun t => (ht t).elim⟩

variable [d.Good] (p : PreferredFrames d s)

theorem lost_credit (i j h m) :
    Lost p i j h →
      ∃ x, p.node.Sym i x ∧
        (d.mark i m → (d.twice j → d.twice m) →
          Covered d (d.get m).mask x.idx ∧ ¬ d.hit j (h.q x)) := by
  rintro ⟨v, hh, t, f⟩
  have sy (a : Ang) : p.node.Sym i (v.pipe a) := node_sym.mpr ⟨_, _, t, rfl⟩
  by_cases e : d.mark i m ∧ (d.twice j → d.twice m)
  · obtain ⟨a, b, ha, hb, hab⟩ := t.mark e.1
    by_cases x : d.hit j (h.q (v.pipe a))
    · refine ⟨_, sy b, fun _ _ => ⟨hb, fun y => f ?_⟩⟩
      exact ⟨a, b, by rwa [v.pipe_turn], by rwa [v.pipe_turn], fun ht => hab (e.2 ht)⟩
    · exact ⟨_, sy a, fun _ _ => ⟨ha, x⟩⟩
  · exact ⟨_, sy 0, fun hm ht => (e ⟨hm, ht⟩).elim⟩

variable [d.PriorOK]

theorem bad_flip [p.Optimal] (i x g y j) (h : GI) :
    p.node.Pair i x g y →
      (d.anc j i → d.no j → h.stab (d.ty i) →
        keeps d j h x y → Bad p i (d.prior j) h x y) := by
  rw [node_pair]
  rintro ⟨v, a, b, t, rfl, rfl, rfl⟩ hj no hh keep
  rw [t.ty] at hh
  let w := v.turn h hh
  have ancw : d.anc j (p.ctx w) := by
    rw [p.ctx_eq (show w.x = v.x from rfl)]
    exact (t.ancestor hj).1
  exact ⟨anc_trans (PriorOK.prior_anc (anc_valid hj)) hj, v, a, b, hh, t, rfl, rfl,
    Optimal.flip (p := p) ancw no (keeps_answer v hh keep)⟩

theorem bad_walk (i j h x y) :
    Bad p i j h x y →
      ∃ here : Bool,
        (¬ d.K j h) ∧
        (here = true → Lost p i j h ∧ ¬ keeps d j h x y) ∧
        (here = false →
          badSize i (d.prior j) h x y < badSize i j h x y ∧
            Bad p i (d.prior j) h x y) := by
  rintro ⟨hj, v, a, b, hh, t, rfl, rfl, m, hm, f⟩
  have nk : ¬ d.K j h := fun hk => f (((t.ancestor hj).turn hk).mark hm)
  by_cases e : m = j
  · subst m
    exact ⟨true, nk, fun _ => ⟨⟨_, hh, t, f⟩, fun keep => f (keeps_answer v hh keep)⟩, by simp⟩
  · obtain ⟨hm', lt⟩ := PriorOK.earlier hm e
    exact ⟨false, nk, by simp, fun _ =>
      ⟨lt, anc_trans (PriorOK.prior_anc (anc_valid hj)) hj, _, _, _, hh, t, rfl, rfl, _, hm', f⟩⟩

end OAI.Geometry.PlaneColoring.Band.NodePressure
