module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Diff

/-!
# A minimal model through any finite rank

Start with ℚ[u]; inductively improve it in rank n+1, adjoining
letters for a relative homology basis. These have positive degree,
with differential landing in the old letters ideal, by the
hypotheses at degree zero (`Alg.Tip`; see `Chord`).

We extend the alphabet each step (no infinite colimit needed).
`sheetModel` supplies the DGA map with quasi-isomorphism property
through the designated rank.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

open Font

variable {α : Type}

namespace Sheet

/-- A model through rank n. -/
structure Stage (A : Alg α) (n : ℕ) where
  F : Font
  bound (x) : F.rk x ≤ n
  S : Sheet F
  f : F.X → Free α
  pure (x) : A.Pure (f x) (F.rk x) (F.deg x)
  cycle (x) : A.δ (f x) = F.ev A f (S.flaw x)
  qi (r : ℤ) : r ≤ n → S.P.QI A.toD (F.ev A f) 0 r

variable {A : Alg α} {n : ℕ}

theorem Stage.maps (s : Stage A n) : s.S.P.Maps A (s.F.ev A s.f) :=
  s.S.maps A s.f s.pure s.cycle

structure Step (s : Stage A n) where
  tip : A.Tip
  C (d : ℤ) : s.S.P.Chord A.toD (s.F.ev A s.f) (n+1) d

namespace Step

variable {s : Stage A n} (t : Step s)

def G : Font where
  X := s.F.X ⊕ Σ d, (t.C d).J
  rk := Sum.elim s.F.rk fun _ => n + 1
  deg := Sum.elim s.F.deg Sigma.fst
  rp := by
    rintro (x|_)
    · exact s.F.rp x
    · change 0 < (n : ℤ)+1
      omega
  dp := by
    rintro (x|⟨d, j⟩)
    · exact s.F.dp x
    · exact s.maps.chord_pos s.S.tip t.tip (t.C d) j

def e : s.F.Rename t.G where
  ι := Sum.inl
  rk _ := rfl
  deg _ := rfl
  inj := Sum.inl_injective

def new (d : ℤ) (j : (t.C d).J) : t.G.X := Sum.inr ⟨d, j⟩

@[elab_as_elim]
theorem cases {motive : t.G.X → Prop} (y : t.G.X)
    (old : ∀ x, motive (t.e.ι x))
    (add : ∀ d j, motive (t.new d j)) : motive y := by
  rcases y with x|⟨d, j⟩
  · exact old x
  · exact add d j

@[simp] theorem rk_new (d j) : t.G.rk (t.new d j) = n + 1 := rfl
@[simp] theorem deg_new (d j) : t.G.deg (t.new d j) = d := rfl

theorem bound (y) : t.G.rk y ≤ ↑(n+1 : ℕ) := by
  cases y using t.cases with
  | old x =>
    rw [t.e.rk]
    exact (s.bound x).trans (by omega)
  | add => simp

def row : t.G.X → s.F.Page × Free α :=
  Sum.elim (fun x => (s.S.flaw x, s.f x)) fun z => (t.C z.1).rep (dot z.2)

theorem row_cycle (y) :
    s.S.P.ConeCycle A.toD (s.F.ev A s.f) (t.G.rk y) (t.G.deg y) (t.row y) := by
  cases y using t.cases with
  | old x => exact ⟨s.S.pure x, s.pure x, s.S.square x, s.cycle x⟩
  | add d j => exact (t.C d).cycle (dot j)

theorem row_minimal (y) :
    Over (fun w => w.2 ≠ [] ∧ ∀ x ∈ w.2, s.F.rk x < t.G.rk y) (t.row y).1 := by
  cases y using t.cases with
  | old x => exact s.S.minimal x
  | add d j =>
    intro w hw
    refine ⟨?_, fun x _ => (s.bound x).trans_lt (by simp)⟩
    rintro h
    have hg : s.F.g.deg w = 0 := by simp [Font.g, h]
    have hrow := t.row_cycle (t.new d j)
    have hp := (s.maps.cone_positive s.S.tip t.tip hrow
      (fun h => hw (by rw [h]; rfl))).2
    have he : s.F.g.deg w = _ := (hrow.1 w hw).2
    omega

def ink : Ink t.G where
  flaw y := t.e.render (t.row y).1
  pure y := t.e.pure (t.row_cycle y).1

theorem d (a) : t.ink.d (t.e.render a) = t.e.render (s.S.d a) :=
  s.S.rename t.ink t.e (fun _ => rfl) a

def S : Sheet t.G where
  toInk := t.ink
  square y := by
    have hy : s.S.d (t.row y).1 = 0 := (t.row_cycle y).2.2.1
    exact (t.d (t.row y).1).trans (by rw [hy, map_zero])
  minimal y := (t.row_minimal y).map (f := t.e.render) (by
    rintro w ⟨hw, h⟩
    rw [Rename.render_dot]
    apply Over.atom
    refine ⟨by simp [Rename.run, hw], ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    rw [t.e.rk]
    exact h x hx)

theorem maps : s.S.P.toD.Maps t.S.P.toD t.e.render where
  map_pure ha := (t.e.pure ha).change (add_zero _).symm rfl
  map_δ a := (t.d a).symm

def f (y) := (t.row y).2

theorem he (a) : t.G.ev A t.f (t.e.render a) = s.F.ev A s.f a :=
  t.e.ev A s.f t.f (fun _ => rfl) a

theorem cycle (y) : A.δ (t.f y) = t.G.ev A t.f (t.S.flaw y) :=
  (t.row_cycle y).2.2.2.trans (t.he _).symm

def j (d : ℤ) : Free (t.C d).J →ₗ[ℚ] t.G.Page :=
  Free.lift fun z => t.G.letter (t.new d z)

@[simp] theorem j_dot (d z) : t.j d (dot z) = t.G.letter (t.new d z) := Free.lift_dot ..

theorem hj (d c) :
    t.G.g.Pure (t.j d c) (n+1) d ∧
    t.S.d (t.j d c) = t.e.render ((t.C d).rep c).1 ∧
    t.G.ev A t.f (t.j d c) = ((t.C d).rep c).2 := by
  constructor
  · apply (over_support c).map
    intro z _
    rw [j_dot]
    exact t.G.letter_pure (t.new d z)
  induction c using Free.ind with
  | atom =>
    rw [j_dot, Ink.d_letter, ev_letter]
    exact ⟨rfl, rfl⟩
  | _ => simp_all

/-- Up to the current rank, a word is old or is a new letter. -/
theorem words {w : t.G.Mn} (hw : t.G.g.rk w ≤ n + 1) :
    (∃ v, t.e.run v = w) ∨ ∃ d z, w = (0, [t.new d z]) := by
  by_cases h : ∀ y ∈ w.2, y ∈ Set.range t.e.ι
  · exact .inl (t.e.pullback h)
  right
  push Not at h
  obtain ⟨y, hy, h⟩ := h
  cases y using t.cases with
  | old x => exact (h ⟨x, rfl⟩).elim
  | add d z =>
    exact ⟨d, z, (t.G.rk_mem hy).resolve_right (not_lt_of_ge hw)⟩

theorem span {b r d} (hr : r ≤ n + (1 : ℤ)) (hb : t.G.g.Pure b r d) :
    ∃ a c, s.F.g.Pure a r d ∧ t.e.render a + t.j d c = b ∧ (r ≤ n → c = 0) := by
  induction hb using Over.ind with
  | atom w hw =>
    rcases t.words (hw.1.le.trans hr) with ⟨v, rfl⟩|⟨d', z, rfl⟩
    · exact ⟨dot v, 0, .atom (by simpa using hw), by simp, fun _ => rfl⟩
    · simp at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨0, dot z, .zero, by simp [letter], by omega⟩
  | zero => exact ⟨0, 0, .zero, by simp, fun _ => rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a, c, ha, rfl, hc⟩ := hx
    obtain ⟨b, e, hb, rfl, he⟩ := hy
    exact ⟨a+b, c+e, ha.add hb, by rw [map_add, map_add, add_add_add_comm],
      fun h => by rw [hc h, he h, add_zero]⟩
  | smul q _ _ hx =>
    obtain ⟨a, c, ha, rfl, hc⟩ := hx
    exact ⟨q • a, q • c, ha.smul _, by rw [map_smul, map_smul, smul_add],
      fun h => by rw [hc h, smul_zero]⟩

theorem qi (r : ℤ) (hr : r ≤ n + 1) :
    t.S.P.QI A.toD (t.G.ev A t.f) 0 r := by
  rcases hr.eq_or_lt with rfl | h
  · apply D.adjoin_qi t.C t.maps t.e.render_inj t.he t.j t.hj
    intro d y hy
    obtain ⟨a, c, ha, h, _⟩ := t.span hr hy
    exact ⟨a, c, ha, h⟩
  · have h' : r ≤ n := by omega
    apply D.inherit_qi (s.qi r h') t.maps t.e.render_inj t.he
    intro d y hy
    obtain ⟨a, c, ha, rfl, hc⟩ := t.span hr hy
    exact ⟨a, ha, by rw [hc h', map_zero, add_zero]⟩

def next : Stage A (n+1) where
  F := t.G
  bound := t.bound
  S := t.S
  f := t.f
  pure y := (t.row_cycle y).2.1
  cycle := t.cycle
  qi r hr := t.qi r (by omega)

end Step

theorem start (ha : A.Tip) : Nonempty (Stage A 0) := by
  let F : Font := ⟨Empty, Empty.rec, Empty.rec, Empty.rec, Empty.rec⟩
  let S : Sheet F := ⟨⟨Empty.rec, Empty.rec⟩, Empty.rec, Empty.rec⟩
  let f : F.X → Free α := Empty.rec
  refine ⟨⟨F, Empty.rec, S, f, Empty.rec, Empty.rec, fun r hr => ?_⟩⟩
  exact (S.maps A f Empty.rec Empty.rec).initial_qi S.tip ha (by omega)

end Sheet

theorem sheetModel (A : Alg α) (ha : A.Tip) (R : ℕ) :
    Nonempty (Sheet.Stage A R) := by
  induction R with
  | zero => exact Sheet.start ha
  | succ n ih =>
    obtain ⟨s⟩ := ih
    let t : Sheet.Step s := ⟨ha, fun _ => (D.chord ..).some⟩
    exact ⟨t.next⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
