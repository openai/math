module

public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Spectator
public import OAI.NumberTheory.Langlands.Cloud.Widen
public import OAI.NumberTheory.Langlands.Cloud.SpreeSeq
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Standing spectators

Whisker property of a spree with change of spectator wire. Stable
under stacking and narrowing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable {A B D : Cloud} {F : AF A.N B.N} {G : AF B.N D.N}

lemma spread_rcyl [QLinear A.C] {w : {x : ℝ // 0 < x}} {X : A.N}
    (Z : A.N) (p : Sb (A.W.aperture w X)) :
    A.spread w (X ⊗ₒ Z) ((A.armorSocket w).rcyl Z p) =
      A.R.cyl Z (A.spread w X p) := by
  obtain ⟨g,hg⟩ := (A.armor.rich w).columns p p.incl
  have hh : ∃ f : Mor (A.W.aperture w X) (A.W.aperture w X), f.range = p :=
    ⟨g ≫ₐ p.incl,hg.trans p.range_incl⟩
  obtain ⟨f,rfl⟩ := hh
  rw [spread_range, A.R.cyl_range]
  erw [(A.armorSocket w).rcyl_range, spread_range]
  rfl

namespace Spree

variable (s : A.Spree B F)

/-- Spree compatibility with adding a right wire. -/
structure Standing (Z : A.N) where
  T : B.N
  e : AI (F.seq (tRight T)) ((tRight Z).seq F)
  whisk : s.Whisk Z T e.app

omit [Wires.ExtensionKit] in
lemma sp_iso_push {d : ℝ} {X Y : A.N} (i : IsoA X Y)
    (p : Sb (A.W.eval d X)) :
    s.sp (((A.W.eval d).map i.hom).push p) =
      ((B.W.eval d).map (F.map i.hom)).push (s.sp p) := by
  symm
  apply (len_faithful B.C).sb_eq
  · exact s.inc i.hom le_rfl
  · erw [(len _).sb_push_monic ((B.W.eval d).iso (F.iso i)).hom_monic, len_sp,
      len_sp, (len _).sb_push_monic ((A.W.eval d).iso i).hom_monic]

namespace Standing

variable {s} {Z : A.N} (x : s.Standing Z)

lemma rank : B.W.rank x.T = A.W.rank Z := by
  have h := B.W.rank_iso (x.e.app (tUnit A.N))
  erw [B.R.rank_tensor, s.rank, s.rank, A.R.rank_tensor, A.R.rank_unit,
    mul_one, one_mul] at h
  exact mul_left_cancel₀ s.pos.ne' h

@[instance_reducible]
def seq {t : B.Spree D G} (y : t.Standing x.T) :
    (s.seq t).Standing Z where
  T := y.T
  e := (y.e.pre F).trans (x.e.post G)
  whisk _ _ p := by
    rw [seq_sp, seq_sp, x.whisk, sp_iso_push, y.whisk, ← Mor.seq_push, ← AF.map_seq]
    rfl

variable [QLinear A.C] [QLinear B.C]
variable {w : {x : ℝ // 0 < x}} {X : A.N}

lemma tintWash_rcyl (p : Sb (A.W.aperture w X)) :
    s.tintWash w (X ⊗ₒ Z) ((A.armorSocket w).rcyl Z p) =
      ((B.W.aperture w).map (x.e.app X).hom).push
        ((B.armorSocket w).rcyl x.T (s.tintWash w X p)) := by
  apply (B.spread w _).injective
  erw [spread_tintWash, spread_rcyl, x.whisk, spread_push, spread_rcyl, spread_tintWash]
  rfl

end Standing
end Spree

@[instance_reducible]
def Emb.standing (e : A.Emb B) (Z : A.N) : e.spree.Standing Z where
  T := e.F Z
  e := ⟨(fun X => e.F.mul X Z), fun f => e.F.mul_nat_right f Z⟩
  whisk := e.spree_whisk Z

end OAI.NumberTheory.Langlands.Cloud
