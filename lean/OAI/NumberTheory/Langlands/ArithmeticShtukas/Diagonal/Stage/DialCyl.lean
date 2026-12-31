module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Pocket
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Whiskering on slots
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    {P : WireSys K} {B : ChartBook S} {M : PackOn B K}
    {g : Console M P G}
    {X Y Z : K} [Wires.ExtensionKit.{0,0}]

theorem cyl_root (L : s.D.N) (f : s.Ray X Y) (t : ℝ) :
    s.D.R.cyl L ((s.road t).graphSb (s.D.W.coeff f t)) =
      (s.reel t L).graphSb (s.D.W.coeff (s.D.R.active.wr f L) t) := by
  rw [s.D.R.coeff_wr, ← s.D.R.tpp_wr]
  exact rcyl_graph _ s.root.toAF _ (s.D.R.tpp _) L

private theorem lcyl_root (Z : K) (f : s.Ray X Y) (t : ℝ) :
    (s.D.R.tpp t).lcyl (s.root Z) ((s.road t).graphSb (s.D.W.coeff f t)) =
      ((tLeft Z).seq (s.road t)).graphSb
        (s.D.W.coeff (s.D.R.active.wl (s.root Z) f) t) := by
  rw [s.D.R.coeff_wl, ← s.D.R.tpp_wl]
  exact lcyl_graph _ s.root.toAF _ (s.D.R.tpp _) (s.root Z)

omit [Wires.ExtensionKit] in
private theorem extendRay_slide (Z : K) {L : s.D.N} (g : s.SunRay L X Y) :
    s.extendRay Z g ≫ₐ s.D.W.wire.map (tAssoc (s.root Z) (s.root Y) L).hom =
      s.D.W.wire.map (tAssoc (s.root Z) (s.root X) L).hom ≫ₐ
        s.D.R.active.wl (s.root Z) g := by
  rw [extendRay,Mor.seq_assoc,Mor.seq_assoc,
    ← s.D.W.wire.map_seq,IsoA.inv_hom,AF.map_aid,Mor.seq_aid]

private theorem lcyl_slot (Z : K) {L : s.D.N} (g : s.SunRay L X Y) (t : ℝ) :
    ((s.D.W.eval t).map (tAssoc (s.root Z) (s.root (bip X Y)) L).hom).push
      (((tLeft Z).seq (s.reel t L)).graphSb (s.D.W.coeff (s.extendRay Z g) t)) =
    (s.D.R.tpp t).lcyl (s.root Z) ((s.reel t L).graphSb (s.D.W.coeff g t)) := by
  let a : AT ((tLeft Z).seq (s.reel t L))
      ((s.railF L).seq ((tLeft (s.root Z)).seq (s.D.W.eval t))) :=
    { app := fun W => (s.D.W.eval t).map (tAssoc (s.root Z) (s.root W) L).hom
      natural := fun {W V} f => by
        change (s.D.W.eval t).map ((s.root Z ◁ₐ s.root.map f) ▷ₐ L) ≫ₐ _ =
          _ ≫ₐ (s.D.W.eval t).map (s.root Z ◁ₐ (s.root.map f ▷ₐ L))
        rw [← AF.map_seq, ← AF.map_seq]
        exact congrArg _ (tAssoc_nat ..) }
  refine Eq.trans ?_ (lcyl_graph _ (s.railF L) (s.D.W.coeff g t) (s.D.R.tpp t) (s.root Z)).symm
  apply a.graphSb_eq _ _ ((s.D.W.eval t).iso _).hom_epic
  have e := congrArg (fun f => s.D.W.coeff f t) (extendRay_slide Z g)
  simp only [Wires.coeff_seq,Wires.coeff_wire,s.D.R.coeff_wl, ← s.D.R.tpp_wl] at e
  exact e.symm

omit [Wires.ExtensionKit] in
theorem extendRay_square {A B : s.D.N} (m : s.D.W.Mat A B) (Z : K)
    {u : s.SunRay A X Y} {v : s.SunRay B X Y}
    (h : s.D.R.active.wl (s.root X) m ≫ₐ v = u ≫ₐ s.D.R.active.wl (s.root Y) m) :
    s.D.R.active.wl (s.root Z ⊗ₒ s.root X) m ≫ₐ s.extendRay Z v =
      s.extendRay Z u ≫ₐ s.D.R.active.wl (s.root Z ⊗ₒ s.root Y) m := by
  have eq :
      (s.D.R.active.wl (s.root Z ⊗ₒ s.root X) m ≫ₐ s.extendRay Z v) ≫ₐ
        s.D.W.wire.map (tAssoc (s.root Z) (s.root Y) B).hom =
      (s.extendRay Z u ≫ₐ s.D.R.active.wl (s.root Z ⊗ₒ s.root Y) m) ≫ₐ
        s.D.W.wire.map (tAssoc (s.root Z) (s.root Y) B).hom := by
    rw [Mor.seq_assoc,extendRay_slide, ← Mor.seq_assoc,Active.wl_assoc,
        Mor.seq_assoc, ← Active.wl_seq,h,Active.wl_seq,Mor.seq_assoc,Active.wl_assoc,
        ← Mor.seq_assoc, ← Mor.seq_assoc (s.extendRay Z u),extendRay_slide]
  apply_fun (· ≫ₐ s.D.W.wire.map (tAssoc (s.root Z) (s.root Y) B).inv) at eq
  simp only [Mor.seq_assoc, ← AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.seq_aid] at eq
  exact eq

omit [Wires.ExtensionKit] in
private theorem sp_left {V U : WireSys K} (f : V.Spec U) (Z : K) (p : V.pred X) :
    f.sp (V.ten.lcyl Z p) = U.ten.lcyl Z (f.sp p) := by
  rw [TensorPP.lcyl, TensorPP.lcyl, f.sp_map_iso, f.sp_cyl]

variable [Serre.Available.{0}] [Brew] {k : Sky s G H}

theorem bare_left (k : Sky s G H) (g : Console M P G) (ht : 0 < t)
    (Z : K) (p : P.pred X) :
    bare k g t (P.ten.lcyl Z p) =
      (s.D.R.tpp t).lcyl (s.root Z) (bare k g t p) := by
  unfold bare
  rw [g.amp.base.compat.lcyl, Weather.cut_eq _ ht, Weather.cut_eq _ ht]
  refine (sp_left (k.w.sp ht) Z _).trans ?_
  refine ((s.D.R.tpp t).pull_lcyl s.root Z _).trans ?_
  change ((s.D.W.eval t).map (aid _)).push _ = _
  rw [AF.map_aid, Mor.aid_push]
  rfl

theorem Pocket.couple_ray_left {r : Rail s} {e : Pocket P r t}
    {ht : 0 < t} (hc : e.Cyl ht t) (d : ℝ)
    {f : s.Ray X Y} {u : s.SunRay (r.T t) X Y}
    {p : P.pred (bip X Y)}
    (hf : bare k g t p = (s.road t).graphSb (s.D.W.coeff f t))
    (hu : e.projected t p = (s.reel t (r.T t)).graphSb (s.D.W.coeff u t)) (Z : K) :
    (e.couple k g t d).Ray (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y)
      (s.D.W.coeff (s.D.R.active.wl (s.root Z) f) t)
      (s.D.W.coeff (s.extendRay Z u) t) := by
  unfold Coupling.Ray
  rw [← bip_push_graph (s.road t) (tLeft Z),
    ← bip_push_graph (s.reel t (r.T t)) (tLeft Z)]
  apply Coupling.map
  rw [← lcyl_root, ← hf, ← bare_left k g ht]
  have E : e.projected t (P.ten.lcyl Z p) =
      ((tLeft Z).seq (s.reel t (r.T t))).graphSb (s.D.W.coeff (s.extendRay Z u) t) := by
    have H : ((s.D.W.eval t).map (tAssoc (s.root Z) (s.root (bip X Y)) (r.T t)).hom).Monic :=
      ((s.D.W.eval t).iso _).hom_monic
    apply H.push_injective
    rw [hc Z p, hu, lcyl_slot]
    rfl
  rw [← E]
  exact e.couple_cut _ _ _ _ _

end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
