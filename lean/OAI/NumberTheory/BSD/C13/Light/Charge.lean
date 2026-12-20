module

public import OAI.NumberTheory.BSD.C13.Light.Walk
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.FMat.GramOrder
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# Charge via meshes

Given light data in a split scope and blindness of ambient rank.
For any global compatible rational cut, the degree increment along an
unrestricted twist is given by charge (= the increment calculated just on
the marker block). It equals the limit of the mesh moments.
-/

public section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR Filter
open scoped Topology ComplexOrder

variable [LexLength]
variable {E : Geo} {J : Scope} {A : AC} {S : Split J}
variable {F : BLex (widthChart E J) A}
variable {x y p q : Width}

namespace BLex.RCut

lemma blind_length (X : F.RCut) (hb : F.gen.Blind S) : S.Blind X.len :=
  X.toCut.blind_len hb

lemma length_eq_of_blind (X : F.RCut) (hb : F.gen.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y) :
    X.len x = X.len y :=
  X.blind_length hb hx hy e

lemma walks (X : F.RCut) (hb : F.gen.Blind S) (hx : GoodWidthIn J x) :
    S.Walks F x X.eval where
  good _ _ := X.rational_eval _
  rank _ hp := X.blind_length hb (hx.add (hp.mono S.u_sub)) hx
    (by rw [_root_.map_add, S.mm_of_u hp.2, add_zero])
  shift _ _ _ _ _ _ := X.act_map_le ..

end BLex.RCut

namespace C13

namespace Mesh
variable (M : Mesh F) (i : Fin M.n)

lemma blind_portion (X : F.gen.Cut) (hb : F.gen.Blind S) : S.Blind (M.portion i X) := by
  intro x y hx hy e
  rw [M.portion_eq, M.portion_eq]
  exact congrArg₂ _ (LexMod.Cut.len_eq_of_blind _ hb hx hy e)
    (LexMod.Cut.len_eq_of_blind _ hb hx hy e)

lemma moment_eq_of_blind (l : Lamp) (X : F.gen.Cut) (hb : F.gen.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y) (p : Width) :
    M.moment l X x p = M.moment l X y p :=
  Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (M.blind_portion j X hb hx hy e)

end Mesh

namespace Light

variable [ChargeAPI]
variable (L : Light S F) (hb : F.gen.Blind S)
include L hb

lemma tendsto_moment_degree (X : F.RCut) (hx : GoodWidthIn J x) (hp : GoodWidthIn J p) :
    Tendsto (fun n => (L.mesh n).moment L.lamp X.toCut x p)
      atTop (𝓝 (X.degree (x + S.uu p) - X.degree x)) :=
  (L.tendsto_momentAt hb hx (X.walks hb hx) (hp.uu S)).congr
    (fun n => (L.mesh n).momentAt_uu L x (X.eval x) p)

lemma tendsto_moment (X : F.RCut) (hx : GoodWidthIn J x) (hp : GoodWidthIn J p) :
    Tendsto (fun n => (L.mesh n).moment L.lamp X.toCut x p)
      atTop (𝓝 (S.charge X.degree x p)) :=
  (L.tendsto_moment_degree hb X (hx.mm' S) hp).congr fun n =>
    (L.mesh n).moment_eq_of_blind L.lamp X.toCut hb (hx.mm' S) hx (S.mm_mm x) p

lemma charge_limit (X : F.RCut) (hx : GoodWidthIn J x) (hp : GoodWidthIn J p) :
    Tendsto (fun n => ∑ i,
      L.lamp.g ((L.mesh n).point i) p * (L.mesh n).portion i X.toCut x)
      atTop (𝓝 (S.charge X.degree x p)) :=
  L.tendsto_moment hb X hx hp

lemma charge_eq (X : F.RCut) (hx : GoodWidthIn J x) (hp : GoodWidthIn J p) :
    S.charge X.degree x p = X.degree (x + S.uu p) - X.degree x :=
  tendsto_nhds_unique (L.tendsto_moment hb X hx hp) (L.tendsto_moment_degree hb X hx hp)

lemma charge_eq_of_u (X : F.RCut) (hx : GoodWidthIn J x) (hp : GoodWidthIn S.u p) :
    S.charge X.degree x p = X.degree (x + p) - X.degree x := by
  rw [L.charge_eq hb X hx (hp.mono S.u_sub), S.uu_of_u hp.2]

lemma charge_add (X : F.RCut) (hx : GoodWidthIn J x)
    (hp : GoodWidthIn J p) (hq : GoodWidthIn J q) :
    S.charge X.degree x (p+q) = S.charge X.degree x p + S.charge X.degree x q := by
  apply tendsto_nhds_unique (L.tendsto_moment hb X hx (hp.add hq))
  refine ((L.tendsto_moment hb X hx hp).add (L.tendsto_moment hb X hx hq)).congr fun n => ?_
  exact (map_add ((L.mesh n).momentAt L.lamp x (X.eval x)) p q).symm

lemma charge_sub (X : F.RCut) (hx : GoodWidthIn J x)
    (hp : GoodWidthIn J p) (hq : GoodWidthIn J q) :
    S.charge X.degree x (p-q) = S.charge X.degree x p - S.charge X.degree x q := by
  rw [eq_sub_iff_add_eq, ← L.charge_add hb X hx (hp.sub hq) hq, sub_add_cancel]

lemma charge_qsmul (X : F.RCut) (hx : GoodWidthIn J x) (hp : GoodWidthIn J p) (r : ℚ) :
    S.charge X.degree x (r • p) = (r : ℝ) * S.charge X.degree x p := by
  apply tendsto_nhds_unique (L.tendsto_moment hb X hx (hp.qsmul S.allDiv r))
  refine ((L.tendsto_moment hb X hx hp).const_mul _).congr fun n => ?_
  rw [Mesh.moment_eq, Mesh.moment_eq, map_rat_smul, Rat.smul_def]

lemma le_charge_sub_of_eval {X Y : F.RCut} (hx : GoodWidthIn J x)
    (h : X.eval x ≤ Y.eval x)
    (hp : GoodWidthIn J p) {c : ℝ} (hc : ∀ n i, c ≤ L.lamp.g ((L.mesh n).point i) p) :
    c * (Y.len x - X.len x) ≤ S.charge Y.degree x p - S.charge X.degree x p :=
  ge_of_tendsto
    ((L.tendsto_moment hb Y hx hp).sub (L.tendsto_moment hb X hx hp)) (.of_forall fun n =>
      (L.mesh n).le_momentAt_sub L.lamp x (X.eval x) h (hc n))

lemma le_charge_sub {X Y : F.RCut} (h : X ≤ Y) (hx : GoodWidthIn J x)
    (hp : GoodWidthIn J p) {c : ℝ} (hc : ∀ n i, c ≤ L.lamp.g ((L.mesh n).point i) p) :
    c * (Y.len x - X.len x) ≤ S.charge Y.degree x p - S.charge X.degree x p :=
  L.le_charge_sub_of_eval hb hx (h _) hp hc

lemma le_charge (X : F.RCut) (hx : GoodWidthIn J x)
    (hp : GoodWidthIn J p) {c : ℝ} (hc : ∀ n i, c ≤ L.lamp.g ((L.mesh n).point i) p) :
    c * X.len x ≤ S.charge X.degree x p := by
  simpa [Split.charge] using L.le_charge_sub hb (bot_le (a := X)) hx hp hc

lemma charge_sub_nonneg {X Y : F.RCut} (h : X ≤ Y) (hx : GoodWidthIn J x)
    (hp : GoodWidthIn J p) (hp0 : 0 ≤ p) :
    0 ≤ S.charge Y.degree x p - S.charge X.degree x p := by
  simpa only [zero_mul] using
    L.le_charge_sub hb h hx hp (c := 0) (fun _ _ => gram_nonneg _ hp0)

lemma charge_nonneg (X : F.RCut) (hx : GoodWidthIn J x)
    (hp : GoodWidthIn J p) (hp0 : 0 ≤ p) :
    0 ≤ S.charge X.degree x p := by
  simpa only [zero_mul] using
    L.le_charge hb X hx hp (c := 0) (fun _ _ => gram_nonneg _ hp0)

lemma charge_mono_right (X : F.RCut) (hx : GoodWidthIn J x)
    (hp : GoodWidthIn J p) (hq : GoodWidthIn J q) (h : p ≤ q) :
    S.charge X.degree x p ≤ S.charge X.degree x q := by
  rw [← sub_nonneg, ← L.charge_sub hb X hx hq hp]
  exact L.charge_nonneg hb X hx (hq.sub hp) (sub_nonneg.mpr h)

end Light
end C13
end OAI.NumberTheory.BSD
