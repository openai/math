module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.PulseEnd
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Transfer of scores -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac


section

variable {A B D : Ac.{0}} [Tensor A] [Tensor B] [Tensor D]
    {F : TFun A B} {T : TFun B D} {L : TFun A D}
    (i : TI L (F.seq T)) (o : B)

def strap (X : A) : IsoA (T o ⊗ₒ L X) (T (o ⊗ₒ F X)) :=
  ((IsoA.refl _).tensor (i.app X)).trans (T.mul o (F X))


private lemma strap_hom (X : A) : (strap i o X).hom =
    aid (T o) ⊗ₐ (i.app X).hom ≫ₐ (T.mul o (F X)).hom := rfl

lemma elbow_hom (F : TFun A B) (o : B) (X Y : A) :
    (elbow F o X Y).hom = (tAssoc ..).hom ≫ₐ aid _ ⊗ₐ (F.mul X Y).hom := rfl

lemma strap_nat {X Y : A} (f : Mor X Y) :
    aid (T o) ⊗ₐ L.map f ≫ₐ (strap i o Y).hom =
      (strap i o X).hom ≫ₐ T.map (aid o ⊗ₐ F.map f) := by
  rw [strap_hom, strap_hom, ← raₐ% wl_seq, i.natural, raₐ% wl_seq, Mor.seq_assoc,
    ← T.mul_nat, T.map_aid]
  rfl

lemma strap_mul (X Y : A) :
    (elbow L (T o) X Y).hom ≫ₐ (strap i o (X ⊗ₒ Y)).hom =
      (strap i o X).hom ⊗ₐ (i.app Y).hom ≫ₐ
        (T.mul (o ⊗ₒ F X) (F Y)).hom ≫ₐ T.map (elbow F o X Y).hom := by
  have h : (L.mul X Y).hom ≫ₐ (i.app _).hom =
      (i.app X).hom ⊗ₐ (i.app Y).hom ≫ₐ (T.mul (F X) (F Y)).hom ≫ₐ T.map (F.mul X Y).hom :=
    i.mul X Y
  have n := T.mul_nat (aid o) (F.mul X Y).hom
  rw [T.map_aid] at n
  rw [elbow_hom, elbow_hom, T.map_seq, strap_hom, strap_hom, Mor.seq_assoc,
    ← raₐ% wl_seq, h, raₐ% wl_seq, raₐ% wl_seq, ← raₐ% tAssoc_nat,
    n]
  erw [← raₐ% T.assoc o (F X) (F Y), ← raₐ% tMap_seq, Mor.seq_aid]

end

lemma Horizon.ge_mul_zero {B : Ac.{0}} [Tensor B] [Rows B] {M : LMS B} (T : Horizon M)
    {X : Row B} (x : Tits (M X)) (Y : Row B) (r : ℝ) :
    (T.score (M.mulEnd x (0 : Tits (M Y)))).ge r =
      (T.F.mul X.obj Y.obj).hom.push (((T.score x).ge r).tensor ⊤) := by
  rw [T.score_mul, T.score_zero, Sb.tensor_top]
  change ((T.F.mul _ _).score
    ((Sb.pair _ _).tensor (T.score x).toScore 0)).ge _ = _
  rw [IndepPair.tensor_zero]
  rfl

section

variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D]

lemma gap_carry {X Y : D} (e : IsoA X Y) (x y : Score2 (Sb X)) :
    gap (e.rankHom.mapScore2 x) (e.rankHom.mapScore2 y) = gap x y := by
  unfold gap
  refine congrArg₂ (· - ·) (e.mean_score _) ?_
  change (e.rankHom.mapScore x.toScore ⊓ e.rankHom.mapScore y.toScore).mean = _
  rw [← RankHom.mapScore_inf]
  exact e.mean_score _

variable [Tensor D] [TensorMeasured D] {A : Ac.{0}} [Tensor A]

lemma ge_cyl (H : D) (h) (G : TFun A D)
    {X : A} (x : Score2 (Sb (H ⊗ₒ G X))) (Y : A) (r : ℝ) :
    (((((WireSys.ofCategory D).spectate H h).pull G).rankCyl Y (X := X)).mapScore2 x).ge r =
      (elbow G H X Y).hom.push ((x.ge r).tensor ⊤) := by
  rw [elbow_hom, Mor.seq_push, Sb.tensor_top]
  rfl

end


private lemma lift_lcyl {A : Ac.{0}} [Tensor A] (W : WireSys A) [W.Complete]
    (X Y : A) (x : Score2 (W.pred Y)) (z : Score2 (W.pred (Y ⊗ₒ X)))
    (h : (W.rankCyl X).mapScore2 x = z) :
    (W.rankLCyl X).mapScore2 x = (W.rankIso (tBraid Y X)).mapScore2 z := by
  subst z
  exact Score2.toScore_injective (Score.ext (funext fun _ => rfl))

namespace Station

variable [LMS.RevalueAPI.{0}]
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {R : Arith} [R.Full] {v : R.Place} {e : v.Eval}
    {s : Loom U V C e}

variable [Serre.Available.{0}] (t : Station s) (p : Pack s) {a b : Bean U C}

local notation "T" => t.w.H
local notation "q" => Spool.q U C

@[instance_reducible] def obj : (T).D := (T).F p.bat.obj

lemma mass : (WireSys.ofCategory (T).D).mass (t.obj p) = 1 := by
  rw [WireSys.mass_ofCategory, obj, (T).len_eq, p.dim]

abbrev sys := ((WireSys.ofCategory (T).D).spectate (t.obj p) (t.mass p)).pull t.G

def belt (a : Bean U C) :
    IsoA (t.obj p ⊗ₒ t.G ((q) a.X)) ((T).F (p.row a).obj) :=
  strap t.iso p.bat.obj a.X

def give (x : Tits (t.w.M (p.row a))) : Score2 ((t.sys p).pred ((q) a.X)) :=
  (t.belt p a).symm.rankHom.mapScore2 ((T).score x)

lemma give_zero (a : Bean U C) : t.give p (a := a) 0 = 0 := by
  rw [give, (T).score_zero]
  exact Score2.toScore_injective (RankHom.mapScore_zero _)

lemma give_dist (x y : Tits (t.w.M (p.row a))) :
    dist (t.give p x) (t.give p y) = dist x y := by
  refine ((t.belt p a).symm.rankHom.dist_mapScore2 _ _).trans ?_
  rw [show (t.belt p a).symm.rankHom.scale = 1 from rfl, Real.sqrt_one, one_mul]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [(T).dist_score, Pack.row_dim, one_mul]

lemma give_gap (x y : Tits (t.w.M (p.row a))) :
    gap (t.give p x) (t.give p y) = gap x y :=
  (gap_carry (t.belt p a).symm _ _).trans (by rw [(T).gap_score, Pack.row_dim, one_mul])

lemma give_shift (x : Tits (t.w.M (p.row a))) (r : ℝ) :
    t.give p (shift x r) = shift (t.give p x) r := by
  rw [give, (T).score_shift]
  exact Score2.toScore_injective ((t.belt p a).symm.rankHom.mapScore_addConst _ _)

lemma give_ge (x : Tits (t.w.M (p.row a))) (r : ℝ) :
    (t.belt p a).hom.push ((t.give p x).ge r) = ((T).score x).ge r := by
  change (t.belt p a).hom.push ((t.belt p a).inv.push _) = _
  rw [← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

lemma spin_ge (g : Switch s a b) (x : Tits (t.w.M (p.row a))) (r : ℝ) :
    (t.sys p).map ((q).map g.f) ((t.give p x).ge r) =
      (t.give p (t.w.M.actEnd (p.spin g) x)).ge r := by
  have h : aid (t.obj p) ⊗ₐ t.G.map ((q).map g.f) ≫ₐ (t.belt p b).hom =
      (t.belt p a).hom ≫ₐ (T).F.map (p.spin g).hom :=
    strap_nat t.iso p.bat.obj g.f
  apply (t.belt p b).hom_monic.push_injective
  rw [t.give_ge]
  change (t.belt p b).hom.push
    ((aid (t.obj p) ⊗ₐ t.G.map ((q).map g.f)).push _) = _
  rw [← Mor.seq_push, h, Mor.seq_push, t.give_ge, (T).score_act]
  rfl

lemma give_spin (g : Switch s a b) (e : IsoA ((q) a.X) ((q) b.X)) (he : (q).map g.f = e.hom)
    (x : Tits (t.w.M (p.row a))) :
    ((t.sys p).rankIso e).mapScore2 (t.give p x) = t.give p (t.w.M.actEnd (p.spin g) x) := by
  refine Score2.toScore_injective (Score.ext (funext fun r => ?_))
  rw [← t.spin_ge, he]
  rfl

def nu (b : Bean U C) : IsoA (t.G ((q) b.X)) ((T).F (b.wire s).obj) := t.iso.app b.X

lemma belt_cyl (a b : Bean U C) :
    (elbow t.G (t.obj p) ((q) a.X) ((q) b.X)).hom ≫ₐ (t.belt p (a*b)).hom =
      (t.belt p a).hom ⊗ₐ (t.nu b).hom ≫ₐ
        ((T).F.mul (p.row a).obj (b.wire s).obj).hom ≫ₐ (T).F.map (p.bend a b).hom := by
  refine Eq.trans ?_ (strap_mul t.iso p.bat.obj a.X b.X)
  suffices h : (elbow t.G (t.obj p) ((q) a.X) ((q) b.X)).hom =
      (elbow ((q).seq t.G) (t.obj p) a.X b.X).hom by
    exact congrArg (· ≫ₐ (t.belt p (a*b)).hom) h
  rw [elbow_hom, elbow_hom]
  have h : (((q).seq t.G).mul a.X b.X).hom = (t.G.mul ((q) a.X) ((q) b.X)).hom := by
    change _ ≫ₐ t.G.map ((q).mul a.X b.X).hom = _
    rw [Spool.q_mul, t.G.map_aid, Mor.seq_aid]
  rw [h]
  rfl

lemma give_cyl (x : Tits (t.w.M (p.row a))) (b : Bean U C) :
    ((t.sys p).rankCyl ((q) b.X)).mapScore2 (t.give p x) =
      t.give p (p.cylEnd t.w x b) := by
  refine Score2.toScore_injective (Score.ext (funext fun r => ?_))
  refine (ge_cyl (t.obj p) (t.mass p) t.G (t.give p x) ((q) b.X) r).trans ?_
  apply (t.belt p (a*b)).hom_monic.push_injective
  rw [t.give_ge, ← Mor.seq_push, belt_cyl, Mor.seq_push, Sb.push_tensor,
    t.give_ge, Mor.push_top, (t.nu b).hom_epic.range, Mor.seq_push,
    ← (T).ge_mul_zero, Pack.cylEnd, (T).score_act]
  rfl

lemma give_lcyl (a : Bean U C) (x : Tits (t.w.M (p.row b))) :
    ((t.sys p).rankLCyl ((q) a.X)).mapScore2 (t.give p x) =
      t.give p (p.lcylEnd t.w a x) := by
  unfold Pack.lcylEnd
  refine Eq.trans ?_ (t.give_spin p (Switch.braid s b a) (tBraid ((q) b.X) ((q) a.X))
    ?_ (p.cylEnd t.w x a))
  · exact lift_lcyl (t.sys p) _ _ _ _ (t.give_cyl p x a)
  · have h := (q).braid b.X a.X
    rw [Spool.q_mul, Spool.q_mul, Mor.aid_seq, Mor.seq_aid] at h
    exact h

end Station
end OAI.ArithmeticGeometry.Langlands.LAND.Local
