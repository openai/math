module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift.Labels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Model


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter Topology

lemma EntropyLaw.via_iso
    {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
    {ι : Type*} {v : ι → Score L} (h : EntropyLaw v)
    (e : L ≃o K) (size_e : ∀ x, size (e x) = size x) {w : ι → Score K}
    (eq : ∀ i t, e ((v i).level t) = (w i).level t) : EntropyLaw w := by
  have f : w = fun i => (v i).map e (Score.IsMap.of_orderIso e) :=
    funext fun i => Score.level_injective (funext fun t => (eq i t).symm)
  apply EntropyLaw.of_terms
  have meet (A : Finset (Term ι)) (g) : A.inf (fun x => e (g x)) = e (A.inf g) :=
    (map_finset_inf e A g).symm
  simp only [f, ← Term.map_eval _ _ _ _ (map_inf e) (map_sup e),
    Score.level_map, meet, size_e]
  exact h.terms

namespace Lift.Stage

open Grid Ops Purify

variable {K : Type} [Fintype K] (S : Stage K)
  {I : Type} [Fintype I] [DecidableEq (Coord I K)]

abbrev Basic := {d : Pole // 0 < d} ⊕ S.Jet

def level : S.Basic → ℝ → S.Uno
  | .inl d, t => .wire (down S.high d.prop t)
  | .inr j, t => .level S.high (askExpr j) (.weak t)

def query : S.Basic → Query S.pens
  | .inl d => .inr d
  | .inr j => .inl (ask j)

/-- A square is prescribed if it holds uniformly in all the scenes. -/
def squares {D : Type} (x y m j : S.Label D) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq (Coord I K)] (G : S.Scene I) (f : D ↪ I),
    Square (G.full (x.rename f)) (G.full (y.rename f))
      (G.full (m.rename f)) (G.full (j.rename f))

namespace Scene
variable {S} (G : S.Scene I)

def flags : I × S.Basic → Score (UnderRoof (G.grid.roof S.sheet)) :=
  G.almanac.flags G.grid S.page ∘ Prod.map id S.query

lemma level_flags (i b t) :
    (G.flags (i,b)).level t = G.atlas.under G.grid (.one i (S.level b t)) := by
  apply UnderRoof.ext
  change ((G.almanac.flags G.grid S.page (i,S.query b)).level t).cut = _
  rw [Almanac.cut]
  cases b <;> rfl

lemma grid_entropy : EntropyLaw G.flags :=
  G.entropy.reindex _

abbrev roof := G.grid.roof S.sheet

lemma length_under (l) :
    size (G.atlas.under G.grid l) = rsize (G.grid.W S.sheet) * S.fraction l :=
  (G.atlas.full_good l).mass _

lemma length_flags (i b t) :
    size ((G.flags (i,b)).level t) = rsize (G.grid.W S.sheet) * S.one (S.level b t) := by
  rw [G.level_flags]
  exact G.length_under _

lemma length_L (i p e x) :
    size ((G.flag (G.solo i) p e).level x) =
      rsize (G.grid.W S.sheet) * S.levelMass p e x :=
  G.length_under (.one i (.level p e (.weak x)))

lemma bounded_flag (i b) : (G.flags (i,b)).Bounded :=
  G.almanac.bounded G.grid S.page _

end Scene

private lemma left_of_size {L : Type*} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L]
    (w : Score L) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x, size (w.level x) = r * f x) (x) :
    ContinuousWithinAt f (Set.Iio x) x := by
  have : f = fun t => size (w.level t) / r :=
    funext fun t => by rw [h, mul_div_cancel_left₀ _ hr.ne']
  rw [this]
  exact (continuous_size.continuousAt.tendsto.comp (w.tendsto_level_left x)).div_const _

abbrev blueprint : Blueprint where
  U := S.Uno
  B := S.Duo
  K := fun _ => Empty
  rational := True
  many := Empty.elim
  F := S.Basic
  one := S.one
  two := S.two
  sq := S.squares
  level := S.level
  level_left b t := by
    classical
    let G := Classical.ofNonempty (α := S.Scene Unit)
    exact left_of_size _ G.length_pos (G.length_flags () b) t
  level_full b := by
    classical
    let G := Classical.ofNonempty (α := S.Scene Unit)
    obtain ⟨x, _, h, _⟩ := G.bounded_flag () b
    refine ⟨x, mul_left_cancel₀ G.length_pos.ne' ?_⟩
    rw [← G.length_flags () b, (Score.const_le_iff _).mp h, mul_one]
    rfl
  level_empty b := by
    classical
    let G := Classical.ofNonempty (α := S.Scene Unit)
    obtain ⟨_, x, _, h⟩ := G.bounded_flag () b
    obtain ⟨t, ht⟩ := exists_gt x
    have : (G.flags ((),b)).level t = ⊥ :=
      bot_unique ((h t).trans (by rw [Score.level_const, _root_.ite_eq_right ht.not_ge]))
    refine ⟨t, mul_left_cancel₀ G.length_pos.ne' ?_⟩
    rw [← G.length_flags () b, this, mul_zero, size_bot]

omit [Fintype I] [DecidableEq (Coord I K)] in
lemma fraction_eq (l : S.Label I) : S.blueprint.fraction l = S.fraction l := by
  cases l with
  | one | two => rfl
  | many _ x => cases x

namespace Scene

variable {S} (G : S.Scene I)

def model : Purify.Model S.blueprint I G.roof.obj :=
  ⟨G.atlas.label G.grid⟩

lemma free : Free G.roof.obj := by
  have f : Free G.amb := by
    intro n hn
    have u := IsUnit.map (G.grid.eval.comp MvPolynomial.C)
      (isUnit_iff_ne_zero.mpr (show (n : ℚ) ≠ 0 by exact_mod_cast hn))
    rw [map_natCast, ← nsmul_one] at u
    have : IsIso (n • 𝟙 G.amb) := (isUnit_iff_isIso _).mp u
    infer_instance
  intro n hn
  apply (LengthInf.finite G.C).ι.mono_of_mono_map
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact f.mono G.roof.arrow n hn

lemma valid : G.model.Valid where
  lengths l := by
    rw [S.fraction_eq]
    exact G.atlas.size_label G.grid l
  anti i b _ _ h := by
    apply G.roof.equiv.monotone
    rw [← G.level_flags, ← G.level_flags]
    exact (G.flags _).antitone h
  square _ _ f {l m i s} sq := by
    obtain ⟨a,b⟩ := sq I G f
    exact Square.map (show Square (G.atlas.under G.grid (l.rename f))
      (G.atlas.under G.grid (m.rename f)) (G.atlas.under G.grid (i.rename f))
      (G.atlas.under G.grid (s.rename f)) from ⟨UnderRoof.ext a, UnderRoof.ext b⟩)
      G.roof.equiv (map_inf _) (map_sup _)

  spectator l _ _ a dlt := by
    rw [S.fraction_eq]
    apply G.atlas.spectator G.grid G.r.toPoints l (a := a)
    refine ((a.uses_axes _).mpr (Set.Subset.refl _)).mono ?_
    intro m hm
    refine Finset.disjoint_left.mpr ?_
    exact fun _ hx hy => Set.disjoint_left.mp dlt
      ((S.mem_support ..).mp hx) (hm ((S.mem_support ..).mp hy))
  free _ := G.free

lemma legal : G.model.Legal where
  toValid := G.valid
  entropy := by
    apply G.grid_entropy.via_iso G.roof.equiv G.roof.size_equiv
    rintro ⟨i,b⟩ t
    rw [level_flags, G.valid.hasFlags.level]
    rfl

end Scene

theorem finiteModels : FiniteModels S.blueprint := by
  classical
  intro n hn
  have : NeZero n := ⟨by omega⟩
  let G := Classical.ofNonempty (α := S.Scene (Fin n))
  exact ⟨⟨_, _, G.model⟩, G.legal, G.length_pos⟩

/-! ## The decoding criterion

We phrase this separately from being a model, since we will also use it
on an object of the tensor category. No completeness required yet.
-/

variable {R : Type*} [Lattice R] [BoundedOrder R] [MetricSpace R] [LengthLattice R]

/-- Unary decoding criterion: fractions, and preservation of squares
between unary labels at the same axis that hold in all scenes. -/
structure Fit (v : S.Uno → R) : Prop where
  lengths (u) : size (v u) = size (⊤ : R) * S.one u
  square (x y z a) : S.squares (.one () x) (.one () y) (.one () z) (.one () a) →
    Square (v x) (v y) (v z) (v a)

lemma fit_of_laws
    {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {B : Type}
    {M : Purify.Model S.blueprint B X}
    (h : M.Laws) (e : Unit ↪ B) :
    S.Fit (M.one (e ())) where
  lengths u := by rw [size_top]; exact h.lengths _
  square _ _ _ _ sq := h.square e sq

namespace Fit

variable {S} {v : S.Uno → R} (f : S.Fit v)
include f

lemma from_square (x y z a)
    (h : ∀ (I : Type) [Fintype I] [DecidableEq (Coord I K)]
      (G : S.Scene I) (i), Square (G.unary (G.solo i) x) (G.unary (G.solo i) y)
        (G.unary (G.solo i) z) (G.unary (G.solo i) a)) :
    Square (v x) (v y) (v z) (v a) :=
  f.square _ _ _ _ fun I _ _ G g => h I G (g ())

lemma le {x y}
    (h : ∀ (I : Type) [Fintype I] [DecidableEq (Coord I K)]
      (G : S.Scene I) (i), G.unary (G.solo i) x ≤ G.unary (G.solo i) y) :
    v x ≤ v y :=
  square_le.mp (f.from_square _ _ _ _ fun I _ _ G i => square_le.mpr (h I G i))

lemma eq {x y}
    (h : ∀ (I : Type) [Fintype I] [DecidableEq (Coord I K)]
      (G : S.Scene I) (i), G.unary (G.solo i) x = G.unary (G.solo i) y) :
    v x = v y :=
  le_antisymm (f.le fun I _ _ G i => (h I G i).le) (f.le fun I _ _ G i => (h I G i).ge)

def W (_f : S.Fit v) (p) := v (.wire p)
def L (_f : S.Fit v) (p e x) := v (.level p e (.weak x))

lemma size_W (p) : size (f.W p) = size (⊤ : R) * S.wireMass p :=
  f.lengths _

lemma size_L (p e x) : size (f.L p e x) = size (⊤ : R) * S.levelMass p e x :=
  f.lengths _

lemma W_inf (p q) : f.W p ⊓ f.W q = f.W (p ⊓ q) :=
  (f.from_square _ _ _ (.wireJoin p q) fun _ _ _ G _ => ⟨G.W_inf p q, rfl⟩).1

lemma W_mono : Monotone f.W := by
  intro p q hpq
  rw [← inf_eq_left, f.W_inf, inf_of_le_left hpq]

lemma W_low : f.W S.low = ⊥ := by
  simp [← size_eq_zero, f.size_W, wireMass, low]

lemma W_high : f.W S.high = ⊤ := by
  rw [← size_eq_size_top, f.size_W, wireMass]
  change size (⊤ : R) * (max (S.t • Pole.H).width 0 / S.t) = _
  simp [Pole.width_smul, S.pos.le, S.pos.ne']

lemma L_le (p e x) : f.L p e x ≤ f.W p :=
  f.le fun _ _ _ G _ => G.L_le ..

lemma L_square (p e x g y) : Square (f.L p e x) (f.L p g y)
    (f.L p (both e x g y) 0) (v (.levelJoin p e (.weak x) g (.weak y))) :=
  f.from_square _ _ _ _ fun _ _ _ G _ => ⟨G.L_both .., rfl⟩

lemma L_jet_inf {p q : S.Small} (h : q ≤ p) (j x) :
    f.L p (askExpr j) x ⊓ f.W q = f.L q (askExpr j) x :=
  (f.from_square _ _ _ (.jetJoin p q h j (.weak x)) fun _ _ _ G _ => ⟨G.L_jet_inf h .., rfl⟩).1

lemma L_const (p c x) :
    f.L p (.const c) x = if x ≤ c then f.W p else ⊥ := by
  have g : f.L p (.const c) x = f.W (if x ≤ c then p else S.low) :=
    f.eq fun _ _ _ G _ => G.L_const ..
  rw [g]
  split
  · rfl
  · exact f.W_low

lemma L_jet_zero (p j) : f.L p (askExpr j) 0 = f.W p := by
  refine f.eq fun _ _ _ G i => ?_
  exact congrArg UnderRoof.cut ((Score.const_le_iff _).mp
    (G.J.jet_bounds (G.solo i) p j.1 j.2).1)

lemma L_jet_bot (p) (j : S.Jet) {x} (h : (S.a j.1 : ℝ) < x) :
    f.L p (askExpr j) x = ⊥ := by
  rw [← f.W_low]
  refine f.eq fun _ _ _ G i => ?_
  rw [show G.unary (G.solo i) (.wire S.low) = ⊥ from G.W_low _]
  have hx := (G.J.jet_bounds (G.solo i) p j.1 j.2).2 x
  rw [Score.level_const, _root_.ite_eq_right h.not_ge] at hx
  exact congrArg UnderRoof.cut (bot_unique hx)

end Fit

/-! ## Recovering the binary table -/

section

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {B : Type}
    {M : Purify.Model S.blueprint B X}

lemma binary_eval (h : M.Laws) (g : Bool ↪ B) (d : S.Duo) :
    d.eval (fun a => M (.one (g a.1) (.wire a.2))) =
      M (.two (g false) (g true) d) := by
  let L (x : S.Duo) : S.Label Bool := .two false true x
  have sq (x y : S.Duo) := h.square g (l := L x) (m := L y) (i := L (.inf x y))
    (s := L (.sup x y)) (by
      intro I _ _ G e
      have ne : e false ≠ e true := e.injective.ne (by decide)
      dsimp only [L, Lab.rename_two]
      simp only [G.full_two ne]
      exact ⟨rfl,rfl⟩)
  induction d with
  | inf x y ih jh =>
    rw [LatTerm.eval, ih, jh]
    exact (sq x y).1
  | sup x y ih jh =>
    rw [LatTerm.eval, ih, jh]
    exact (sq x y).2

  | atom a =>
    obtain ⟨b,p⟩ := a
    let m : S.Label Bool := .one b (.wire p)
    let l := L (.atom (b,p))
    have t := h.square g (l := m) (m := m) (i := l) (s := l) (by
      intro I _ _ G e
      have ne : e false ≠ e true := e.injective.ne (by decide)
      dsimp only [m, l, L, Lab.rename_one, Lab.rename_two]
      rw [G.full_two ne, G.pair_atom (Finset.subset_univ _) (Finset.subset_univ _), Square,
        inf_idem, sup_idem]
      cases b <;> exact ⟨rfl,rfl⟩)
    exact ((inf_idem _).symm.trans t.1)

lemma binary_size (h : M.Laws) (g : Bool ↪ B) (d : S.Duo) :
    size (d.eval (fun a => M (.one (g a.1) (.wire a.2)))) =
      len X * (S.table S.t d / S.t^2) := by
  rw [S.binary_eval h g d, h.lengths, Blueprint.fraction_two _ (g.injective.ne (by decide))]
  rfl

end
end Lift.Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
