module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Telegram
import OAI.NumberTheory.Langlands.SbFactor

/-!
Pure algebra for eliminating denominators on movements.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat
open LatticeModifications PIT Emission Supply
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
section
variable (x : Costume E S) (v : x.View)

section
variable {X Y Z : K}

lemma pair_fst (f : x.Msg X Y) (g : x.Msg X Z) :
    x.pair f g ≫ₐ x.B.F.map (x.wire.map bip.fst) = f := by
  simp only [Costume.pair, Mor.add_seq, Mor.seq_assoc, ← AF.map_seq,
    bip.inl_fst, bip.inr_fst, AF.map_aid, AF.map_zero, Mor.seq_aid, Mor.seq_zero, add_zero]

lemma range_pair_fst (f : x.Msg X Y) (g : x.Msg X Z) :
    (bands x v).map bip.fst (x.range v (x.pair f g)) = x.range v f := by
  let F := (x.eye v).view
  let p := x.pair f g
  change (F.map (x.B.F.map (x.wire.map bip.fst))).push (F.map p).range = (F.map f).range
  rw [← Mor.range_seq, ← F.map_seq, pair_fst]

lemma range_aid :
    x.range v (aid (x.B.F (x.wire X))) = ⊤ := by
  change ((x.eye v).view.map (aid _)).range = ⊤
  rw [AF.map_aid, Mor.range_aid]

lemma seq_pair {W : K} (f : x.Msg X Y) (g : x.Msg X Z) (h : x.Msg W X) :
    h ≫ₐ x.pair f g = x.pair (h ≫ₐ f) (h ≫ₐ g) := by
  simp only [Costume.pair, Mor.seq_add, Mor.seq_assoc]

lemma range_of_seq (f : x.Msg X X) (hi : f.IsIso) (g : x.Msg X Y) :
    x.range v (f ≫ₐ g) = x.range v g := by
  let F := (x.eye v).view
  change (F.map (f ≫ₐ g)).range = (F.map g).range
  rw [F.map_seq, (F.map_isIso hi).epic.range_seq]

open Classical in
def denomInv {C : Ac} {X : C} (f : Mor X X) : Mor X X :=
  if h : f.IsIso then h.iso.inv else 0

section
variable (r : Rod K Grade)
variable (c d : Atom K Grade)

def normalize (p : r.peg c) (f : r.entry c d) : r.entry c d :=
  Car.mk (denomInv p ≫ₐ f.arr)

/-- Regrading doesn't affect support. -/
private lemma regrade {u v : Grade} (h : u = v) {X Y : r.B.N}
    (R) (f : Car r.gear r.B.A u X Y) :
    r.B.s.Supports R (f.regrade h).arr ↔ r.B.s.Supports R f.arr := by
  subst v; exact .rfl

lemma supports_pure (R) (p : r.peg c) :
    r.B.s.Supports R (r.pure c p).arr ↔ r.B.s.Supports R p := by
  rw [Rod.pure, Ent.ofEq, regrade]
  let e := r.gear.eta (r.atom c).aux
  change r.B.s.Supports R (p ≫ₐ r.B.F.map e.hom) ↔ _
  refine ⟨fun h => ?_, fun h => h.seq (r.B.s.supports_passive ..)⟩
  have := h.seq (r.B.s.supports_passive R e.inv)
  rwa [Mor.seq_assoc, ← AF.map_seq, e.hom_inv, AF.map_aid, Mor.seq_aid] at this

lemma supports_normalize {R} (p : r.peg c) (f : r.entry c d)
    (hp : r.B.s.Supports R (r.pure c p).arr) (hf : r.B.s.Supports R f.arr) :
    r.B.s.Supports R (normalize r c d p f).arr := by
  rw [supports_pure] at hp
  refine Stored.Supports.seq (show r.B.s.Supports R (denomInv p) from ?_) hf
  unfold denomInv
  split
  · exact Stored.Supports.inv hp
  · exact r.B.s.supports_zero ..

end

variable (a : S.Record) (T : Tray) (c d : Atom K Grade)

lemma lift_normalize (p : x.Msg c.aux c.aux) (f : x.entry a c d) :
    x.lift a T c d (normalize ((x.year v).rod a) c d p f) = denomInv p ≫ₐ x.lift a T c d f :=
  Mor.seq_assoc _ f.arr _

lemma range_normalize (p : x.Msg c.aux c.aux) (f : x.entry a c d) (hp : p.IsIso) :
    x.range v (x.pair p (x.lift a T c d f)) =
    x.range v (x.pair (aid _) (x.lift a T c d (normalize ((x.year v).rod a) c d p f))) := by
  rw [← range_of_seq _ _ p hp (x.pair (aid _) _), seq_pair, Mor.seq_aid,
    lift_normalize, denomInv, dite_eq_left hp]
  have e : p ≫ₐ hp.iso.inv ≫ₐ x.lift a T c d f = x.lift a T c d f :=
    hp.iso.hom_inv_seq _
  rw [e]

end

/-- Seeing full range in the eye implies invertibility already. -/
def DetectsIso : Prop :=
  ∀ {X : K} (f : x.Msg X X), x.range v f = ⊤ → f.IsIso

variable {J : Type}

/-- Stability of a match under elimination. The condition only
sees the one year `i` of the new match. -/
def Stable (i : J) {r : Rod K Grade} {s : J → Rod K Grade}
    (W : Correspondence r s) : Prop :=
  ∀ c d f p g p' g', W c d f p g →
    p' i = aid _ → g' i = normalize (s i) c d (p i) (g i) →
    W c d f p' g'

variable {T : Theme J} {y : Costume.Yearly E T} {w : ∀ j, (y j).View}
variable (Z : Chime x v y w)

/-- Uniqueness at the principal year. -/
lemma principal_eq {i : J} (h : Z.Valid ⟨pure i⟩)
    {X : K} {p : (bands x v).pred X} {f g}
    (hf : Z.rel p f) (hg : Z.rel p g) : f i = g i := by
  have H : Filter.Tendsto (fun j => dist (f j) (g j)) (pure i)
      (nhds (dist (f i) (g i))) := fun t h => show dist (f i) (g i) ∈ t from mem_of_mem_nhds h
  exact dist_eq_zero.mp (tendsto_nhds_unique H (h.same hf hg))

lemma telegram_stable (i : J) (h : Z.Valid ⟨pure i⟩) (d : DetectsIso (y i) (w i))
    (a : S.Record) (b : T.Records) : Stable i (telegram Z a b) := by
  intro c e f p g p' g' m hp hg
  unfold telegram at m ⊢
  have h₁ := h.map bip.fst m
  rw [range_pair_fst, range_aid] at h₁
  have h₂ := principal_eq x v Z h h₁ h.top
  rw [range_pair_fst] at h₂
  have hi := d (p i) h₂
  apply h.congr m
  apply (Filter.eventually_pure (a := i)).mpr
  rw [hp, hg]
  exact range_normalize (y i) _ _ _ _ _ _ _ hi

end

open Filter

variable {I : Type} {x y : Lot K I} {b : x.U.Branch y.U} {W : Correspondences x y}

abbrev idPeg (y : Lot K I) (c) : y.Peg c := fun _ => aid _

def Available (b : x.U.Branch y.U) (W : Correspondences x y) : Prop :=
  ∀ (c d : x.core.V) (f : x.Arrow c.val d.val), ∃ g : Dispatch b W f, g.peg = idPeg y _

variable (hy : y.hedge.guard = Guard.any y.M)
include hy

lemma legal_id (c) : y.hedge.Legal (y.pure (idPeg y c)) where
  width := .of_forall fun _ => le_rfl
  supports := .of_forall fun i =>
    (supports_pure (y.rod i) (c.atom i) _ _).mpr ((y.rod i).B.s.supports_aid ..)
  accepts := by rw [hy]; exact .of_forall fun _ => trivial

def normalizedArrow {c d} (p : y.Peg c) (hp : y.hedge.Legal (y.pure p))
    (f : y.Arrow c d) (h : y.hedge.guard = Guard.any y.M) : y.Arrow c d where
  shoot i := normalize (y.rod i) (c.atom i) (d.atom i) (p i) (f.shoot i)
  legal := {
    width := f.legal.width
    supports := (hp.supports.and f.legal.supports).mono fun i hi =>
      supports_normalize (y.rod i) (c.atom i) (d.atom i) _ _ hi.1 hi.2
    accepts := by rw [h]; exact .of_forall fun _ => trivial
  }

lemma available (hb : ∀ i, b.base i = i)
    (hs : ∀ᶠ i in x.U.f, Stable i (W i)) (h : Enables b W) : Available b W := by
  intro c d f
  obtain ⟨g⟩ := h.supply c d f
  refine ⟨⟨_, legal_id hy _, normalizedArrow g.peg g.legal g.num hy, ?_⟩, rfl⟩
  filter_upwards [hs, g.matchesEntry] with i s m
  have s' : Stable i (W (b.base i)) := by rwa [hb]
  rw [← hb i] at m ⊢
  refine s' _ _ _ _ _ _ _ m ?_ ?_
  · erw [b.slice_base]
    rfl
  · erw [b.slice_base, b.slice_base, b.slice_base]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat
