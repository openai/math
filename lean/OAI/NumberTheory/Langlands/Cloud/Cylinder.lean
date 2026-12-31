module

public import OAI.NumberTheory.Langlands.Cloud.Zoom
public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
import OAI.NumberTheory.Langlands.SpreeWhisk

/-! Narrow cylinder. Cost comparison after adding a spectator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac
variable [Wires.ExtensionKit.{0,0}]
variable (A : Cloud) {l g : {x : ℝ // 0 < x}}

def pmCyl (Z : A.N) {X} (p : Sb (A.W.aperture g X)) :=
  (A.spread g (X ⊗ₒ Z)).symm (A.R.cyl Z (A.spread g X p))

variable {X Y : A.N}

lemma spread_pmCyl (Z) (p : Sb (A.W.aperture g X)) :
    A.spread g _ (A.pmCyl Z p) = A.R.cyl Z (A.spread g X p) :=
  OrderIso.apply_symm_apply _ _

lemma pmDown_cyl (w : l ≤ g) (Z) (p : Sb (A.W.aperture g X)) :
    A.pmDown w (A.pmCyl Z p) = A.pmCyl Z (A.pmDown w p) := by
  apply (A.spread l _).injective
  rw [spread_pmDown, spread_pmCyl, spread_pmCyl, spread_pmDown, pmSpout, A.R.cyl_push_down]

lemma pmCyl_gap (Z) (p q : Sb (A.W.aperture g X)) :
    gap (A.pmCyl Z p) (A.pmCyl Z q) = A.W.rank Z * gap p q := by
  rw [pmGap, pmGap A p, spread_pmCyl, spread_pmCyl, gap, gap,
    ← A.R.cyl_inf, Sb.rk_eq, A.R.sb_cyl, Sb.rk_eq (A.R.cyl _ _),
    A.R.sb_cyl, ← sub_mul, ← mul_div_assoc, mul_comm (A.W.rank Z)]
  rfl

section
variable [QLinear A.C]
variable {I J : A.armor.B.N}

lemma pmLong_wr (f : A.armor.B.Arr I J) (Z : A.armor.B.N) :
    long (A := A) (X := (I ⊗ₒ Z : A.armor.B.N)) (Y := (J ⊗ₒ Z : A.armor.B.N))
        ((A.armor.eye g).map (A.armor.B.A.wr f Z)) =
      (A.R.activeAt g).wr (X := I) (X' := J) (A.W.coeff f g) Z :=
  A.R.coeff_wr (X := I) (Y := J) f Z g

lemma pmCyl_range (f : A.armor.B.Arr I J) (Z : A.armor.B.N) :
    A.pmCyl Z (X := J) ((A.armor.eye g).map f).range =
      ((A.armor.eye g).map (A.armor.B.A.wr f Z)).range := by
  apply (A.spread g ((J : A.armor.B.N) ⊗ₒ Z)).injective
  erw [spread_pmCyl, spread_range, spread_range, A.R.cyl_range]
  exact congrArg Mor.range (A.pmLong_wr f Z).symm
end

namespace Spree
variable {A} {B : Cloud} {F : AF A.N B.N} {s : A.Spree B F}

structure PMStretch (s : A.Spree B F) (Z : A.N) where
  T : B.N
  e : AI (F.seq (tRight T)) ((tRight Z).seq F)
  rank : B.W.rank T = A.W.rank Z
  whisk : s.Whisk Z T e.app

namespace PMStretch
variable {Z : A.N} (t : s.PMStretch Z)

abbrev mount (X) : IsoA (F X ⊗ₒ t.T) (F (X ⊗ₒ Z)) := t.e.app X

def image (q : Sb (B.W.aperture g (F X))) :=
  ((B.W.aperture g).map (t.mount X).hom).push (B.pmCyl t.T q)

lemma gap_image (p q : Sb (B.W.aperture g (F X))) :
    gap (t.image p) (t.image q) = A.W.rank Z * gap p q := by
  rw [← t.rank, ← B.pmCyl_gap, image, image]
  apply le_antisymm (Mor.gap_push ..)
  have k := ((B.W.aperture g).map (t.mount X).inv).gap_push
    (t.image p) (t.image q)
  simpa only [image, ← Mor.seq_push, ← AF.map_seq, IsoA.hom_inv, AF.map_aid,
    Mor.aid_push] using k

lemma tint (q : Sb (A.W.aperture g X)) :
    s.tintWash g _ (A.pmCyl Z q) = t.image (s.tintWash g X q) := by
  apply (B.spread g _).injective
  rw [image, spread_push, spread_pmCyl, spread_tintWash, spread_tintWash, spread_pmCyl]
  exact t.whisk _

lemma lower (w : l ≤ g) (q : Sb (B.W.aperture g (F X))) :
    B.pmDown w (t.image q) = t.image (B.pmDown w q) := by
  rw [image, image, ← B.pmDown_cyl]
  exact B.pmDown_push w (B.W.down_nat _ (t.mount X).hom) _

lemma push
    {f : Mor (A.W.eval g X) (A.W.eval g Y)}
    {u : Mor (B.W.aperture g (F X)) (B.W.aperture g (F Y))}
    {v : Mor (B.W.aperture g (F (X ⊗ₒ Z))) (B.W.aperture g (F (Y ⊗ₒ Z)))}
    (h : s.Rel g f (long u))
    (k : s.Rel g ((A.R.activeAt g).wr f Z) (long v))
    (p) : v.push (t.image p) = t.image (u.push p) := by
  have eq : long v =
      (B.W.eval g).map (t.mount X).inv ≫ₐ
        (B.R.activeAt g).wr (long u) t.T ≫ₐ (B.W.eval g).map (t.mount Y).hom :=
    k.unique (h.wr t.whisk)
  apply (B.spread g _).injective
  simp only [image, spread_push, spread_pmCyl]
  have lem X : long ((B.W.aperture g).map (t.mount X).hom) =
      (B.W.eval g).map (t.mount X).hom := rfl
  rw [lem, lem, B.R.cyl_push, ← Mor.seq_push, ← Mor.seq_push, eq, ← Mor.seq_assoc,
    ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq]

end PMStretch
end Spree
end OAI.NumberTheory.Langlands.Cloud
