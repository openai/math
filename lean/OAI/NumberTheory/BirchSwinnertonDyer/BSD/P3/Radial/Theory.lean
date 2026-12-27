module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bed.Query
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# Reduce the bounded queries to ranks
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

namespace Bed.Display

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C} [LengthInf C]
variable {ι : Type} {V : Type*} [AddCommGroup V]
variable {R : Bed ι V} {S : Cuts ι L} (D : Display R S)

/-- Rank on zone s. -/
def weight (s : Zone ι) (m : Op V) := D.volume (m '' {x | R.On s x})

variable {s : Zone ι} {m p n : Op V}

lemma weight_rank (hs : s.Bdd) {f} (h : D.Draws f m) :
    D.weight s m = (erk (S.P s ≫ f)).toReal := by
  rw [weight, ((D.record_cut hs).image h).volume, ← Subobject.image_comp, esize_imageSubobject]

/-- Query means: of two images, one contained in the other, take the
subgroups in ker p; these are still nested. Are they equal? -/
lemma query_iff (hs : s.Bdd)
    (hm : m ∈ D.ink) (hp : p ∈ D.ink) (hn : n ∈ D.ink)
    (cn : ∀ x, R.On s x → R.On s (n x)) :
    R.Query s m p n ↔
      D.weight s (m*n) - D.weight s (p*(m*n)) = D.weight s m - D.weight s (p*m) := by
  let A := {x | R.On s x}
  let B (f : Op V) := {y ∈ f '' A | p y = 0}
  have a : D.Small A := (D.record_cut hs).small
  have calcB {f} (h : f ∈ D.ink) :
      D.volume (B f) = D.weight s f - D.weight s (p*f) := by
    rw [eq_sub_iff_add_eq]
    have e : (p*f) '' A = p '' (f '' A) := by rw [Set.image_image]; rfl

    change _ + D.volume ((p*f) '' A) = _
    rw [e]
    exact (a.image h).vol_ker hp
  have b {f} (h : f ∈ D.ink) : D.Small (B f) := (a.image h).ker hp
  have incl : B (m*n) ⊆ B m := by
    rintro _ ⟨⟨x, hx, rfl⟩, k⟩
    exact ⟨⟨_, cn x hx, rfl⟩, k⟩
  have mn := D.ink.mul_mem hm hn
  rw [← calcB mn, ← calcB hm, ((b mn).compare (b hm) incl).2]
  constructor
  · rintro q _ ⟨⟨x, hx, rfl⟩, k⟩
    obtain ⟨y, hy, e⟩ := q x hx k
    exact ⟨⟨y, hy, e.symm⟩, k⟩
  · intro sub x hx k
    obtain ⟨⟨y, hy, e⟩, _⟩ := sub (show m x ∈ B m from ⟨⟨x, hx, rfl⟩, k⟩)
    exact ⟨y, hy, e.symm⟩

variable {κ : Type} [Fintype κ]
variable (r : Rack κ L X)

lemma query_act (hs : s.Bdd) {f} (hf : f ∈ (D.power r).ink) (P N) :
    (R.power κ).Query s f (act P) (act N) ↔
      (D.power r).weight s (f * act N) - (D.power r).weight s (act P * (f * act N))
        = (D.power r).weight s f - (D.power r).weight s (act P * f) := by
  apply (D.power r).query_iff hs hf ⟨_, D.action r _⟩ ⟨_, D.action r _⟩

  intro x hx
  exact (diagonal_act ..).trans (congrArg (act N) hx)

end Bed.Display
end BSD.P3.Radial

/-!
# Representing graded operators simultaneously
-/

namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C} [LengthInf C]
universe v' u'
variable {D : Type u'} [Category.{v'} D] [Abelian D] [LengthInf D]
variable {ι : Type} [Fintype ι]

section
variable {V : Type*} [AddCommGroup V] {B : Bed ι V}
variable (A : Lens C D) (S : Cuts ι L) {T : Cuts ι (A.obj L)}
  (P : B.Display T) (f : Form ι)

/-- Graded operator represented by a total-triangular arrow.
It acts in the bed as the diagonal blocks, and at that level
also respects cuts of a second form f. -/
structure Pitch (m : L ⟶ L) (g : Op V) : Prop where
  triangular : S.Raises m total
  draws : P.Draws (S.diag A m) g
  level (a x) : g (B.P (high f a) x) = B.P (high f a) (g x)

namespace Pitch
variable {A S P f}
variable {m n : L ⟶ L} {g j : Op V}

lemma ink (h : Pitch A S P f m g) : g ∈ P.ink := ⟨_, h.draws⟩

lemma add (h : Pitch A S P f m g) (k : Pitch A S P f n j) :
    Pitch A S P f (m+n) (g+j) where
  triangular := h.triangular.add_pin k.triangular
  draws := by rw [S.diag_add]; exact h.draws.add k.draws
  level a x := by rw [op_add, h.level, k.level, ← map_add, op_add]

lemma mul (h : Pitch A S P f m g) (k : Pitch A S P f n j) :
    Pitch A S P f (n ≫ m) (g*j) where
  triangular := k.triangular.comp_pin h.triangular
  draws := by rw [S.diag_comp A k.triangular h.triangular]; exact h.draws.mul k.draws
  level a x := by rw [op_mul, k.level, h.level, op_mul]

variable (c : ∀ s, (S.grade A).P s = T.P s)
include c

lemma zone (s) : Pitch A S P f (S.P s) (B.P s) where
  triangular := S.raises_cut _
  draws := by rw [S.diag_P, c]; exact P.cuts _
  level a x := B.comm ..

variable {s : Zone ι}

lemma level_pre (h : Pitch A S P f m g) (b : s.Bdd) :
    (S.grade A).Level (S.diag A (S.P s ≫ m)) f := by
  intro u a
  rw [S.diag_comp A (S.raises_cut s) h.triangular, S.diag_P,
    c, c, ap_comp, ap_comp, T.ap_comm]
  obtain ⟨x, e⟩ := P.fill b u
  rw [← e, P.cut, h.draws _, h.draws _, h.level, P.cut]

lemma weight (h : Pitch A S P f m g) (b : s.Bdd) :
    P.weight s g = (erk (S.diag A (S.P s ≫ m))).toReal := by
  rw [S.diag_comp A (S.raises_cut s) h.triangular, S.diag_P, c,
    P.weight_rank b h.draws]

lemma compare (h : Pitch A S P f m g) (b : s.Bdd)
    (U : Cuts ι L) (change_grade : ∀ a, U.P (high total a) = S.P (high f a)) :
    erk (S.diag A (S.P s ≫ m)) ≤ erk (U.diag A (S.P s ≫ m)) :=
  S.erk_diag_compare A U f change_grade
    ((S.raises_cut s).comp_pin h.triangular) (h.level_pre c b)

end Pitch
end

namespace Steps

variable {κ : Type} [Fintype κ]
variable (R : Steps ι L) (A : Lens C D) (hr : R.Regular) (r : Rack κ L X) (f : Form ι)

abbrev tape := (R.screen A hr).power (r.lift A)

/-- Representation on tuples. -/
abbrev Plays :=
  Pitch A (r.cuts R.toCuts) (R.tape A hr r) f

lemma plays_zone (s) :
    R.Plays A hr r f (r.dia (R.P s)) (((R.bed A hr).power κ).P s) :=
  .zone (r.cuts_grade R.toCuts A) s

lemma plays_wr (e I) (h : Edge.Balanced e f) :
    R.Plays A hr r f (r.dia (R.W e I)) (((R.bed A hr).power κ).W e I) where
  triangular := r.raises_dia (R.raises_total ..)
  draws := by
    rw [r.diag_dia]
    exact (R.screen A hr).diagonal_power _ (R.screen_wr hr A e I)
  level a x := ((R.bed A hr).power κ).level _ _ _ h a x

lemma plays_matrix (M) :
    R.Plays A hr r f (r.action M) (act M) where
  triangular := (r.level_action _ _ _).raises
  draws := by rw [r.diag_action]; exact (R.screen A hr).action _ _
  level _ _ := (diagonal_act ..).symm

end Steps

end BSD.P3.Radial

/-!
# Two gradings: same bounded equation theory

An amplified pair of the filtered system has the *same* operators on
the pair and away, up to scaling. On grading the operators may differ,
as the exponent used for grading is different. Operators in the relevant
fragment on graded pieces respect the other total too. We can compare
ranks of expressions on bounded inputs both ways. This gives same theory
in the sense of Query, in particular test transfer, which yields the required
amplification for graded interpolation.

-/

namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

namespace Steps

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C}
variable {ι : Type} [Fintype ι]
variable {R T : Steps ι L} {e : Edge ι} {z : ℝ} {hz : 0 < z}

lemma Rescaled.ker (k : R.Rescaled T e hz) (I) :
    T.K e.rev (I.scale hz) = R.K e.rev I := by
  rw [K_rev, K_rev, FM.ext_iff]
  simp only [mem_K, k.edge]; simp

lemma Rescaled.seam (k : R.Rescaled T e hz) (d : Edge ι) (h : d = e ∨ d = e.rev) (I) :
    T.W d (I.scale hz) = R.W d I := by
  rcases h with rfl|rfl
  · exact k.edge I
  apply ap_ext; intro u
  apply T.unique_rep
  · rw [k.ker]; exact R.sub_mem ..
  · apply (T.band_iff (f := ax e.j)).mpr
    rw [k.zones]
    exact R.zone.mp ((R.output e.rev I u).mono (by simp))

private abbrev second (e : Edge ι) (z : ℝ) : Form ι := total.comp (e.scale z)

private lemma bal {d : Edge ι} (h : d.Balanced e.pair) :
    d.Balanced (second e z) := by
  unfold Edge.Balanced at *
  simp [second, Edge.total_scale, h]

variable [LengthInf C]
universe v' u'
variable {D : Type u'} [Category.{v'} D] [Abelian D] [LengthInf D]
variable {κ : Type} [Fintype κ]
variable {A : Lens C D} {hr : R.Regular} {ht : T.Regular}
  (r : Rack κ L X)
variable {m : Op (κ → (R.grade A).short)} {n : Op (κ → (T.grade A).short)}

private lemma plays (k : R.Rescaled T e hz)
    (echo : (R.bed A hr).Echo (T.bed A ht) e hz κ m n) :
    ∃ d, R.Plays A hr r (second e z) d m ∧ T.Plays A ht r (second e z⁻¹) d n := by
  induction echo with
  | zone s => exact ⟨_, by rw [k.zones]; exact R.plays_zone .., T.plays_zone ..⟩
  | seam d h I =>
    have b : d.Balanced e.pair := by rcases h with rfl|rfl <;> simp [Edge.Balanced]
    exact ⟨_, by rw [k.seam d h]; exact R.plays_wr _ _ _ _ _ _ (bal b),
      T.plays_wr _ _ _ _ _ _ (bal b)⟩
  | apart d h I =>
    exact ⟨_, by rw [k.apart d I h]; exact R.plays_wr _ _ _ _ _ _ (bal h.bal),
      T.plays_wr _ _ _ _ _ _ (bal h.bal)⟩
  | mat _ => exact ⟨_, R.plays_matrix .., T.plays_matrix ..⟩
  | add _ _ i j =>
    obtain ⟨_, a, b⟩ := i
    obtain ⟨_, c, d⟩ := j
    exact ⟨_, a.add c, b.add d⟩
  | mul _ _ i j =>
    obtain ⟨_, a, b⟩ := i
    obtain ⟨_, c, d⟩ := j
    exact ⟨_, a.mul c, b.mul d⟩

lemma weights (k : R.Rescaled T e hz) {s : Zone ι} (hs : s.Bdd)
    (echo : (R.bed A hr).Echo (T.bed A ht) e hz κ m n) :
    (R.tape A hr r).weight (s.pull (e.scale z)) m = (T.tape A ht r).weight s n := by
  obtain ⟨d, a, b⟩ := plays r k echo
  have c := r.cuts_grade R.toCuts A
  have c' := r.cuts_grade T.toCuts A
  have ht' := hs.pull_scale e hz.ne'
  rw [a.weight c ht', b.weight c' hs]
  have eq : (r.cuts T.toCuts).P s = (r.cuts R.toCuts).P (s.pull (e.scale z)) :=
    congrArg r.dia (k.zones s)
  apply congrArg
  apply le_antisymm
  · rw [eq]
    exact a.compare c ht' _ (fun _ => congrArg r.dia (k.zones _))
  · rw [← eq]
    refine b.compare c' hs _ (fun t => ?_)
    rw [Rack.cuts_P, Rack.cuts_P, ← pull_high (e.scale z⁻¹), k.zones,
      Zone.pull_inv_scale _ _ hz.ne']

variable (A hr ht)

/-- The two graded systems answer bounded queries identically. -/
theorem sameTheory (k : R.Rescaled T e hz) :
    (R.bed A hr).SameTheory (T.bed A ht) e hz := by
  intro α _ s hs m n echo P N
  obtain ⟨_, ⟨r⟩⟩ := Rack.exists_obj α L
  obtain ⟨_, a, b⟩ := plays r k echo
  rw [Bed.Display.query_act _ _ (hs.pull_scale _ hz.ne') a.ink,
    Bed.Display.query_act _ _ hs b.ink]
  have e₁ := echo.mul (.mat N)
  rw [weights r k hs e₁, weights r k hs (.mul (.mat P) e₁),
    weights r k hs echo, weights r k hs (.mul (.mat P) echo)]

lemma canAmplify (hs : R.CanScale) : (R.bed A hr).CanAmplify.{max u' v'} := by
  intro e b
  obtain ⟨p, big, hp, i, T, ht, k⟩ := hs e b
  exact ⟨p, hp, big, (R.grade A).short_injective (A.isIso_nsmul p i),
    _, _, _, (sameTheory A hr ht k).amplifies⟩

end Steps

end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
