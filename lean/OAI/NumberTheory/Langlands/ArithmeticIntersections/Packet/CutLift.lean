module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutIvl
public import OAI.NumberTheory.Langlands.PPHom
public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

/-!
# Unary transports and rank

`Cut.lift` defines functions on cuts from a compatible family on
frames. We transport predicates by PP-homs, extend length to cuts,
set up rank for generic values and the ranked lattice interface for ℝ.

Use `X.rk`, `X.gap Y` for rank and gap uniformly (generic or real);
for real values `rk`, `gap` are synonyms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {a b : Mat}

namespace Cut

variable {S T : PP Mat}

theorem exists_joint (X Y : Cut S) :
    ∃ (a : Mat) (e : Frame a), ∃ p q, X = place e p ∧ Y = place e q := by
  classical
  obtain ⟨K, ⟨p, hp⟩, q, hq⟩ := (X.ev_place.and Y.ev_place).exists
  exact ⟨_, _, p, q, hp, hq⟩

section
variable {Z : Type*} (F : ∀ {a}, Frame a → S.pred a → Z)

/-- Function by giving values in every frame. -/
def lift (X : Cut S) : Z :=
  F (Frame.keys X.keys) (shadow (Frame.keys X.keys) X)

/-- Frame-wise function coherent under expansion. -/
def Coherent : Prop :=
  ∀ ⦃a b⦄ (e : Frame a) (f : Frame b), e.range ⊆ f.range → ∀ p,
    F f (S.map (e.change f) p) = F e p

theorem lift_place (h : Coherent F) (e : Frame a) (p : S.pred a) :
    lift F (place e p) = F e p := by
  unfold lift
  let f := Frame.keys (place e p).keys
  have hs : f.range ⊆ e.range := by
    rw [show f.range = _ from Frame.range_keys _]
    exact in_iff.mp (place_in _ _)
  rw [← h f e hs]
  congr 1
  rw [← place_inj (e := e), place_expand hs]
  apply place_shadow
  rw [Frame.range_keys]
  exact in_keys _

end

/-- Transport by a predicate-system hom. -/
def map (F : S.Hom T) : Cut S → Cut T :=
  lift fun e p => place e (F p)

@[simp] theorem map_place (F : S.Hom T) (e : Frame a) (p : S.pred a) :
    map F (place e p) = place e (F p) := by
  rw [map, lift_place]
  intro a b e f h p
  dsimp only
  rw [F.app_map, place_expand h]

@[simp] theorem map_inf (F : S.Hom T) (X Y : Cut S) :
    map F (X ⊓ Y) = map F X ⊓ map F Y := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  simp only [← place_inf, map_place, F.app_inf]

theorem map_mono (F : S.Hom T) : Monotone (map F) :=
  fun _ _ h => inf_eq_left.mp (by rw [← map_inf, inf_eq_left.mpr h])

variable {G : Type} [AddCommGroup G]

/-- Length of a cut. -/
def len (l : S.Length G) : Cut S → G :=
  lift fun _ p => l p

theorem change_pre_bot (S : PP Mat) {e : Frame a} {f : Frame b}
    (h : e.range ⊆ f.range) : S.pre (e.change f) ⊥ = ⊥ := by
  rw [S.eq_iff]
  intro x
  rw [S.model.mem_pre, S.model.mem_bot, S.model.mem_bot,
    ← f.pack_eq_zero, Frame.act_change, Frame.pack_read ((e.pack_in x).mono h),
    Frame.pack_eq_zero]

@[simp] theorem len_place (l : S.Length G) (e : Frame a) (p : S.pred a) :
    len l (place e p) = l p := by
  rw [len, lift_place]
  intro a b e f h p
  exact l.map_of_pre_eq_bot _ p (change_pre_bot S h)

end Cut
namespace Cut

variable {G : Type} [AddCommGroup G] [PartialOrder G] {S : RankPP Mat G}

/-- Rank. -/
protected def rk (X : Cut S) : G := X.len S.len

/-- Rank outside Y. -/
protected def gap (X Y : Cut S) : G := X.rk - (X ⊓ Y).rk

@[simp] theorem rk_place (e : Frame a) (p : S.pred a) :
    (place e p).rk = S.len p :=
  len_place ..

protected theorem rk_strictMono : StrictMono (Cut.rk (S := S)) := by
  intro X Y
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  rw [rk_place, rk_place, lt_iff_le_not_ge, place_le_place,
    place_le_place, ← lt_iff_le_not_ge]
  exact fun h => S.strict h

protected theorem rk_mono : Monotone (Cut.rk (S := S)) :=
  Cut.rk_strictMono.monotone

@[simp] protected theorem rk_bot : (⊥ : Cut S).rk = 0 := by
  rw [← place_bot (.single 0), rk_place, S.len.bot]

protected theorem rk_nonneg (X : Cut S) : 0 ≤ X.rk :=
  Cut.rk_bot.symm.le.trans (Cut.rk_mono bot_le)

protected theorem eq_of_le_of_rk_ge {X Y : Cut S} (h : X ≤ Y) (h' : Y.rk ≤ X.rk) :
    X = Y :=
  h.eq_or_lt.resolve_right fun lt => h'.not_gt (Cut.rk_strictMono lt)

protected theorem rk_sup_add_rk_inf (X Y : Cut S) :
    (X ⊔ Y).rk + (X ⊓ Y).rk = X.rk + Y.rk := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  rw [← place_inf, ← place_sup, rk_place, rk_place, rk_place, rk_place]
  exact S.len.sup_add_inf p q

variable {T : RankPP Mat}

instance : Ranked (Cut T) where
  rk := Cut.rk
  rk_strictMono := Cut.rk_strictMono
  rk_sup_add_rk_inf := Cut.rk_sup_add_rk_inf

instance : MetricSpace (Cut T) := Ranked.metricSpace _

theorem rk_eq (X : Cut T) : rk X = X.rk := rfl

theorem gap_eq_gap (X Y : Cut T) : gap X Y = X.gap Y := rfl

/-- Least upper bound (or bottom if missing). -/
def span {P : PP Mat} {ι : Sort*} (f : ι → Cut P) : Cut P := by
  classical
  exact if h : ∃ X, IsLUB (Set.range f) X then h.choose else ⊥

end Cut

namespace Ivl

/-- Interval under PP hom. -/
def map {S T : PP Mat} (F : S.Hom T) (I : Ivl S) : Ivl T :=
  ⟨I.lo.map F, I.hi.map F, Cut.map_mono F I.le⟩

variable {G : Type} [AddCommGroup G] [PartialOrder G] {S : RankPP Mat G}

/-- Rank of the interval. -/
protected def rk (I : Ivl S) : G := I.hi.rk - I.lo.rk

/-- Relative rank (intended when X in I). -/
def size (I : Ivl S) (X : Cut S) : G := X.rk - I.lo.rk

end Ivl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
