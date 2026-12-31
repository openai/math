module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RepresentLaws
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-!
# Joint views

In a joint denominator, arrows can simply be pictured between
the numerator wires; similarly we evaluate cells as invariant cuts on
these wires. The evaluation realizes the image and inverse image operations
as the ordinary ones in the original wire system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] {S : WireSys C}
variable (r : Render S D) {X Y Z : D}

structure View (t : C) (X : D) extends Easel r.den t X

theorem views (X Y Z W : D) :
    ∃ t, Nonempty (r.View t X) ∧ Nonempty (r.View t Y) ∧
      Nonempty (r.View t Z) ∧ Nonempty (r.View t W) := by
  obtain ⟨t,⟨x⟩,⟨y⟩,⟨z⟩,⟨w⟩⟩ := r.align X Y Z W
  exact ⟨t,⟨⟨x⟩⟩,⟨⟨y⟩⟩,⟨⟨z⟩⟩,⟨⟨w⟩⟩⟩

namespace View
variable {r} {t : C} (x : r.View t X) (y : r.View t Y) (z : r.View t Z)

abbrev panel := r.num x.obj

def move (f : Mor X Y) := x.link.inv ≫ₐ f ≫ₐ y.link.hom

def turn := x.denom.trans y.denom.symm

def look : Mor X Y →+ Mor x.panel y.panel where
  toFun f := r.pic (x.turn y) (x.move y f)
  map_zero' := by rw [move, Mor.zero_seq, Mor.seq_zero, map_zero]
  map_add' := by intros; simp only [move, Mor.add_seq, Mor.seq_add, map_add]

theorem look_id : x.look x (aid X) = aid _ := by
  change r.pic _ _ = _
  rw [turn, IsoA.self_trans_symm, move, Mor.aid_seq, IsoA.inv_hom, r.pic_aid]

theorem seq (f : Mor X Y) (g : Mor Y Z) :
    x.look z (f ≫ₐ g) = x.look y f ≫ₐ y.look z g := by
  change r.pic _ _ = r.pic _ _ ≫ₐ r.pic _ _
  have et : (x.turn y).trans (y.turn z) = x.turn z := by
    unfold turn
    rw [IsoA.trans_assoc, ← IsoA.trans_assoc y.denom.symm,
      IsoA.symm_trans_self, IsoA.refl_trans]
  have em : x.move y f ≫ₐ y.move z g = x.move z (f ≫ₐ g) := by
    unfold move
    rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc y.link.hom,
      IsoA.hom_inv, Mor.aid_seq, Mor.seq_assoc f]
  rw [← r.pic_seq, et, em]

def cut (p : r.Cell X) : S.pred x.panel := (r.equiv x.link p).val

theorem le {p q} : x.cut p ≤ x.cut q ↔ p ≤ q :=
  (r.equiv x.link).le_iff_le

theorem inj : Function.Injective x.cut :=
  fun _ _ h => le_antisymm (x.le.mp h.le) (x.le.mp h.ge)

theorem bot : x.cut ⊥ = ⊥ :=
  congrArg Cell.val (map_bot (r.equiv x.link))

theorem inf (p q) : x.cut (p ⊓ q) = x.cut p ⊓ x.cut q :=
  congrArg Cell.val (map_inf (r.equiv x.link) p q)

theorem sup (p q) : x.cut (p ⊔ q) = x.cut p ⊔ x.cut q :=
  congrArg Cell.val (map_sup (r.equiv x.link) p q)

private theorem shift (f : Mor X Y) (p) :
    r.equiv y.link (r.map f p) = r.map (x.move y f) (r.equiv x.link p) := by
  change r.map _ _ = r.map _ (r.map _ _)
  rw [← r.map_seq, ← r.map_seq, move, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

private theorem shift' (f : Mor X Y) (q) :
    r.equiv x.link (r.pre f q) = r.pre (x.move y f) (r.equiv y.link q) := by
  apply eq_of_forall_le_iff
  intro p
  obtain ⟨p,rfl⟩ := (r.equiv x.link).surjective p
  rw [OrderIso.le_iff_le, ← r.adj f, ← r.adj (x.move y f), ← x.shift y,
    OrderIso.le_iff_le]

theorem image (f : Mor X Y) (p) :
    y.cut (r.map f p) = S.map (x.look y f) (x.cut p) :=
  (congrArg Cell.val (x.shift y f p)).trans (r.pic_map (x.turn y) _ _)

theorem inverse (f : Mor X Y) (q) :
    x.cut (r.pre f q) = S.pre (x.look y f) (y.cut q) :=
  (congrArg Cell.val (x.shift' y f q)).trans (r.pic_pre (x.turn y) _ _)

open bip
variable (w : r.View t (bip X Y))

/-- Pictures of the biproduct diagram identify two panels. -/
def sumIso : IsoA w.panel (bip x.panel y.panel) where
  hom := lift (w.look x fst) (w.look y snd)
  inv := desc (x.look w inl) (y.look w inr)
  hom_inv := by rw [lift_desc, ← seq, ← seq, ← map_add, bip.total, w.look_id]
  inv_hom := by
    apply ext_out <;> apply ext_in <;>
      simp only [inl_desc_seq, inr_desc_seq, Mor.seq_assoc, Mor.aid_seq,
        lift_fst, lift_snd, ← seq, inl_fst, inl_snd, inr_fst, inr_snd, look_id, map_zero]

theorem projL : (x.sumIso y w).hom ≫ₐ fst = w.look x fst := lift_fst _ _
theorem projR : (x.sumIso y w).hom ≫ₐ snd = w.look y snd := lift_snd _ _

end View

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

end
end

/-!
## Predicate-system laws

Check the laws in a joint view. Four objects suffice: the lifting
law uses a binary biproduct.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] {S : WireSys C}
variable (r : Render S D) {X Y Z : D}

open bip

private theorem liftCell (a : Mor X Z) (f : Mor Y Z) (p q) :
    p ⊓ r.pre a (r.map f q) ≤
      r.map fst (r.pre fst p ⊓ r.pre snd q ⊓ r.pre (snd ≫ₐ f - fst ≫ₐ a) ⊥) := by
  obtain ⟨_,⟨x⟩,⟨y⟩,⟨z⟩,⟨w⟩⟩ := r.views X Y Z (bip X Y)
  apply x.le.mp
  rw [x.inf, x.inverse z, y.image z, w.image x, w.inf, w.inf,
    w.inverse x, w.inverse y, w.inverse z, z.bot]
  have e : w.look z (snd ≫ₐ f - fst ≫ₐ a) =
      (x.sumIso y w).hom ≫ₐ (snd ≫ₐ y.look z f - fst ≫ₐ x.look z a) := by
    rw [map_sub, w.seq y z snd, w.seq x z fst, Mor.seq_sub,
        ← Mor.seq_assoc, x.projR y w, ← Mor.seq_assoc, x.projL y w]
  rw [e, ← x.projL y w, ← x.projR y w,
    S.map_seq, S.pre_seq, S.pre_seq, S.pre_seq, ← S.pre_inf, ← S.pre_inf]
  have em (p) : S.map (x.sumIso y w).hom (S.pre (x.sumIso y w).hom p) = p := by
    rw [S.map_pre, S.map_hom_top, top_inf_eq]
  rw [em]
  exact S.laws.lift _ _ _ _

theorem sound : r.raw.Sound := RawPP.Laws.sound {
  adj := r.adj
  id := r.map_id
  seq := r.map_seq
  zero {X Y} p := by
    obtain ⟨_,⟨x⟩,⟨y⟩,_⟩ := r.views X Y X Y
    change r.map _ _ = _
    apply y.inj
    rw [x.image y, map_zero, y.bot, S.map_zero]
  sub {X Y} f g p := by
    obtain ⟨_,⟨x⟩,⟨y⟩,_⟩ := r.views X Y X Y
    change r.map _ _ ≤ r.map _ _ ⊔ r.map _ _
    apply y.le.mp
    rw [y.sup, x.image y, x.image y, x.image y, map_sub]
    exact S.laws.sub _ _ _
  lift := r.liftCell
}

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

end
end

/-!
## Ranked system

Rank additivity is most directly checked along a crossing (rank-one
denominators). Completion is inherited, being defined by a closed
condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] {S : WireSys C}
variable (r : Render S D) {X Y Z : D}

theorem mass_add (f : Mor X Y) (p : r.Cell X) :
    rk p.val = rk (p.val ⊓ (r.pre f ⊥).val) + rk (r.map f p).val := by
  have h : S.pre (r.cross f) ⊥ = S.ten.cyl (r.den Y) (r.pre f ⊥).val := by
    rw [← r.cross_pre, show (⊥ : r.Cell Y).val = ⊥ from rfl, S.ten.cyl_bot]
  have e := S.len.add (r.cross f) (S.ten.cyl (r.den Y) p.val)
  simpa only [← S.rk_eq, h, ← S.ten.cyl_inf, r.cross_map, S.rk_cyl, r.mass, mul_one] using e

def length : r.raw.Length where
  val p := rk (Cell.val p)
  bot := S.rk_bot
  add := r.mass_add

def system : RankPP D where
  toRawPP := r.raw
  sound := r.sound
  len := r.length
  strict {_ p q} h := by
    rw [lt_iff_le_not_ge] at h
    exact S.strict (show Cell.val p < Cell.val q from lt_iff_le_not_ge.mpr h)

/-- The cut evaluation on its numerator. -/
def eval (X) (p : r.system.pred X) : S.pred (r.num X) :=
  Cell.val p

theorem isometry (X) : Isometry (r.eval X) :=
  Isometry.of_dist_eq fun _ _ => rfl

theorem range_eval (X) :
    Set.range (r.eval X) =
      {p | S.map (r.cross (aid X)) (S.ten.cyl (r.den X) p) = S.ten.cyl (r.den X) p} := by
  ext p
  exact ⟨fun ⟨q,h⟩ => h ▸ Cell.fixed q, fun h => ⟨⟨p,h⟩,rfl⟩⟩

instance [S.Complete] : r.system.Complete where
  completeSpace X := by
    apply (r.isometry X).isUniformInducing.completeSpace
    rw [r.range_eval]
    exact (isClosed_eq ((S.continuous_map _).comp (S.continuous_cyl _)) (S.continuous_cyl _)).isComplete

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
