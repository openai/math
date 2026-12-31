module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Contact
import OAI.NumberTheory.Langlands.LatticeModifications.Test.High
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.TwNatural
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Clew

/-!
# Lifting the mast to the dg tester

Packet-level incline to enhanced gradient. Lifting the cube to an ordinary
diagram on enhanced objects. Then lifting to an enhanced diagram.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Cube Collapse

variable {ι κ γ : Type} {V : Test ι} {U : Test κ} {T : Test γ}

variable [Test.PushLaw] [MoritaLaw]

namespace Warp

structure Loft (w : Warp V) (G : Gradient V.T) where
  eye (r : ℚ) : Clew (G.act r) (w.act r).f
  sew ⦃a b⦄ (s : a ≤ b) : (eye a).Sew (eye b) (G.step s) (w.step s)

theorem loft (w : Warp V) (z : Still V) : ∃ G, Nonempty (w.Loft G) := by
  let e a := Clew.up (w.act a)
  choose k h using fun a b (s : a ≤ b) => (e a).lift (e b) z (w.step s)
  obtain ⟨i,-⟩ := (e 0).lift_iso (Clew.one V) z w.zero.some
  let g : Gradient V.T := {
    act a := (w.act a).lift
    step := k
    refl _ := (h _ _ le_rfl).eq z (by rw [w.refl]; exact Clew.unit _)
    trans _ _ _ s t := ((h _ _ s).comp (h _ _ t)).eq z (by rw [w.trans]; exact h _ _ _)
    zero := ⟨i⟩
  }
  exact ⟨g, ⟨⟨e,h⟩⟩⟩

variable {w : Warp V} {G : Gradient V.T}
    (l : w.Loft G) (z : Still V)
    {m : V.Push} {d : ℚ}

include l z

lemma Loft.before (s : w.Before m d) : G.Before m.core d := by
  obtain ⟨h,i,u,v⟩ := s
  choose j k using fun a =>
    ((Clew.core m).pair (l.eye a)).lift_iso (l.eye (a+d)) z (i a)
  exact ⟨h,j,
    fun a => (((l.eye a).before m).comp (k a)).identify z (l.sew _) (u a),
    fun a b s =>
      (((l.sew s).pre _).comp (k b)).identify z ((k a).comp (l.sew _)) (v a b s)⟩

lemma Loft.after (s : w.After m d) : G.After m.core d := by
  obtain ⟨h,i,u,v⟩ := s
  choose j k using fun a =>
    ((l.eye a).pair (Clew.core m)).lift_iso (l.eye (a+d)) z (i a)
  exact ⟨h,j,
    fun a => (((l.eye a).on m).comp (k a)).identify z (l.sew _) (u a),
    fun a b s =>
      (((l.sew s).post _).comp (k b)).identify z ((k a).comp (l.sew _)) (v a b s)⟩

end Warp

namespace Mast

variable {n : ℕ} (m : Mast n V U)

structure Tops (r : Vtx n ⥤ Enh V.T U.T) where
  eye s : Clew (r.obj s) (m.rise.obj s)
  sew {s t} (f : s ⟶ t) : (eye s).Sew (eye t) (r.map f) (m.rise.map f)

theorem tops (z : Still U) :
    ∃ F : Footage (Vtx n) V.T U.T, Nonempty (m.Tops (frames F)) := by
  let e (s) : Clew _ (m.rise.obj s) := Clew.up (m.up s)
  choose k h using fun s t f => (e s).lift (e t) z (m.rise.map f)
  let r : Vtx n ⥤ Enh V.T U.T := {
    obj s := (m.up s).lift
    map {s t} := k s t
    map_id _ := (h _ _ (𝟙 _)).eq z (by rw [m.rise.map_id]; exact Clew.unit _)
    map_comp f g := (h _ _ (f ≫ g)).eq z
      (by rw [m.rise.map_comp]; exact (h _ _ f).comp (h _ _ g))
  }
  obtain ⟨F,hF⟩ := spool_up r (fun s t => (e s).silent (e t) z)
  exact ⟨F,hF.symm ▸ ⟨⟨e, fun f => h _ _ f⟩⟩⟩

end Mast

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Cube Collapse

variable {ι κ γ : Type} {V : Test ι} {U : Test κ} {T : Test γ}

open Limits

variable [RoofLaw] {n : ℕ}

private lemma packet_free (X : Enh (Reel (Vtx n)) U.T)
    (F : Vtx n ⥤ U.Packet) (z : Still U)
    (i : frames X ≅ F ⋙ U.gen) (p : U.null (tot F)) :
    IsZero (X.ob (tot QFree.inclusion)) := by
  have e : QFree.inclusion ⋙ QFree.lift F = F := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    exact QFree.lift_gen F (x := ⟨x⟩) (y := ⟨y⟩) f
  let Y := U.q.comp (cpx.map (QFree.lift F)).enh
  have g : frames Y = F ⋙ U.gen := by
    unfold Y
    rw [frames,frame]
    rw [DGCat.Obj.comp_h,Strict.enh_h,Functor.assoc,← Functor.assoc (cpx.ι _),
      cpx.ι_map,Functor.assoc,← Functor.assoc,e]
    rfl
  let j := eqToIso g
  obtain ⟨k,-⟩ := reel_control.lift_iso (F := X) (G := Y)
    (fun x y => (z _ _).of_iso (i.app x).symm (j.app y).symm)
    (i ≪≫ j.symm)
  refine IsZero.of_iso ?_ (isoV k _)
  change IsZero (U.q.ob ((cpx.map _).obj (tot QFree.inclusion)))
  rw [map_tot,e]
  exact U.null_iff.mp p

namespace Mast.Tops

variable {m : Mast n V U} {F : Footage (Vtx n) V.T U.T} (t : m.Tops (frames F))

include t

theorem free (z : Still U) : IsZero (F.ob (Die.weight n)) := by
  let W := tot QFree.inclusion (n := n)
  have cells (x) : IsZero ((F.ob W).ob (V.gen.obj x)) := by
    apply packet_free ((vert _ (V.gen.obj x)).enh.comp F)
      (m.rise.flip.obj x) z _ (m.free x)
    refine NatIso.ofComponents (fun s => (t.eye s).app x) (fun u => ?_)
    change ((vert _ _).enh.comp F).h.map _ ≫ _ = _
    rw [DGCat.Obj.comp_h_map,Strict.enh_h_map]
    exact t.sew u x
  have k : IsZero (F.ob W) := by
    rw [IsZero.iff_id_eq_zero]
    apply (V.presented _).toControl.ext
    · intro x y
      rw [DGCat.noNeg_shift]
      exact fun _ _ => ⟨fun _ _ => (cells x).eq_of_src _ _⟩
    · exact fun x => (cells x).eq_of_src _ _
  suffices ∀ j, IsZero (F.ob (tw.sh W j)) from this _
  refine TriCat.shift_ind ?_ (fun j =>
    (((tw.shift W j).step (tw.shift W _)).map F.exact).isZero_iff.symm)
  exact k.of_iso (F.h.mapIso (tw.shift W 0).isoZero.symm)

variable {w : Warp V} {G : Gradient V.T}
    (l : w.Loft G)
include l

lemma clear (z : Still U) : (G.left U.T).Clear F :=
  fun x y r s => ((l.eye r).pair (t.eye x.obj)).silent
    ((l.eye s).pair (t.eye y.obj)) z

end Mast.Tops
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Reading a sloping profile
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Cube Collapse

variable {n : ℕ} {d : ℚ} {C : DGCat.{0}} {F : Enh (cpx (Die n)) C} {R : Incline C}

private theorem bend
    (r : R.Roll Die.depth F) (h : 0 ≤ d)
    (p : Vtx n → ℚ) (e : (fun s => Die.slope d h (Die.depth ⟨s⟩)) = p)
    (inc : ∀ ⦃s t⦄ (_ : s ⟶ t), p s ≤ p t) :
    ∃ i : ∀ s, (frames (r.diag (Die.slope d h))).obj s ≅
      R.ob (p s) ((frames F).obj s),
      ∀ ⦃s t⦄ (f : s ⟶ t),
        (frames (r.diag (Die.slope d h))).map f ≫ (i t).hom =
        (i s).hom ≫ (R.step (inc f)).app _ ≫
          (R.act (p t)).h.map ((frames F).map f) := by
  subst p
  have w {s t : Vtx n} (f : s ⟶ t) : Die.depth ⟨s⟩ ≤ Die.depth ⟨t⟩ := by
    unfold Die.depth
    exact_mod_cast Die.level_mono (Cube.le f)
  refine ⟨fun _ => r.vertex _ _, fun s t f => ?_⟩
  rw [← (R.step _).naturality]
  exact r.natural _ _ (w f)

variable {ι κ : Type} {V : Test ι} {U : Test κ}

structure Mast.Sea (m : Mast n V U) (w : Warp V)
    {G : Gradient V.T} (j : Jump U.T G d n) where
  eye (s : Vtx n) : Clew ((frames j.flat).obj s) (m.heel w d s)
  sew {s t} (f : s ⟶ t) :
    (eye s).Sew (eye t) ((frames j.flat).map f) (m.bend w j.h f)

variable {w : Warp V} {G : Gradient V.T}

set_option backward.isDefEq.lazyProjDelta false in
private lemma steer (r : ℚ) {a b : Enh V.T U.T} (f : a ⟶ b) :
    ((G.left U.T).act r).h.map f = preMap (G.act r) f := by
  apply Aligned.eq
  exact (Aligned.of_eq (Strict.enh_h_map ((G.act r).pre U.T) _)).trans
    (preMap_aligned ..).symm

set_option backward.isDefEq.lazyProjDelta false in
private lemma at_sea
    (l : w.Loft G) (j : Jump U.T G d n)
    {m : Mast n V U} (u : m.Tops (frames j.F)) :
    Nonempty (m.Sea w j) := by
  obtain ⟨i,e⟩ := bend j.roll j.h (fun s => pay s d)
    (funext fun _ => Die.slope_level ..) (fun _ _ f => pay_mono f j.h)
  refine ⟨⟨fun s => ((l.eye _).pair (u.eye s)).via (i s), fun {s t} f => ?_⟩⟩
  refine (((l.sew (pay_mono f j.h)).post (u.eye s)).comp
    ((u.sew f).pre (l.eye _))).via ?_
  have z := e f
  rw [Gradient.left_apply,steer] at z
  exact z

theorem Mast.jump [RoofLaw] [Test.PushLaw] (m : Mast n V U)
    (l : w.Loft G) (z : Still U) (h : 0 ≤ d) :
    ∃ j : Jump U.T G d n, Nonempty (m.Sea w j) := by
  obtain ⟨F,⟨t⟩⟩ := m.tops z
  obtain ⟨r⟩ := (G.left U.T).roll _ _ (Die.rises n) (t.clear l z)
  exact ⟨⟨h,F,t.free z,r⟩,at_sea l _ t⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
