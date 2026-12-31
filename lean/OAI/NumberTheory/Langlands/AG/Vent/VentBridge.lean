module

public import OAI.NumberTheory.Langlands.AG.Vent
public import OAI.NumberTheory.Langlands.AG.Cancel

/-! # Comparing frame integrals through a proper joint support -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Vent
open Space

variable {k : Type} [CommRing k] {L A B C D M T X : Space k}
  {z : pt k ⟶ L} {c : C ⟶ L} {a : A ⟶ L} {f : A ⟶ C}
  {d : D ⟶ L} {b : B ⟶ L} {g : B ⟶ D}
  {i : C ⟶ M} {j : D ⟶ M} {u : A ⟶ T} {v : B ⟶ T} {m : T ⟶ M}

private lemma cart (s : IsPullback u f m i) (r : IsPullback v g m j) :
    ∃ h : pb u v ⟶ pb i j, IsPullback (pb.fst ..) h f (pb.fst ..) ∧
      IsPullback (pb.snd ..) h g (pb.snd ..) := by
  have p := pb.isPullback u v
  have q := pb.isPullback i j
  let h : pb u v ⟶ pb i j :=
    pb.lift (pb.fst u v ≫ f) (pb.snd u v ≫ g) (by
      rw [Category.assoc,Category.assoc,← s.w,← r.w,p.w_assoc])
  refine ⟨h,.of_bot ?_ (by simp [h]) q,.of_bot ?_ (by simp [h]) q.flip⟩
  · rw [← s.w]
    -- want PB pb.fst, h≫snd, u≫m, j from p paste vert r
    simpa [h] using p.paste_vert r
  · rw [← r.w]
    simpa [h] using p.flip.paste_vert s

variable [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)]

lemma bridge (s : IsPullback u f m i) (r : IsPullback v g m j) {ω : Op m}
    (ha : Vent z c a (ω.base s)) (hb : Vent z d b (ω.base r))
    (e : pb.fst i j ≫ c = pb.snd i j ≫ d)
    (pf : BProper (pb.fst i j)) (pg : BProper (pb.snd i j))
    {x : X ⟶ A} {y : X ⟶ B} {k : X ⟶ L} (px : BProper x)
    (w : x ≫ u = y ≫ v) (xa : x ≫ a = k) (yb : y ≫ b = k) (β : Op k) :
    mass z c (ω.base s) (β.post x xa) = mass z d (ω.base r) (β.post y yb) := by
  obtain ⟨h,p,q⟩ := cart s r
  have e' : pb.fst u v ≫ a = pb.snd u v ≫ b := by
    rw [←ha.over,←hb.over,p.w_assoc,q.w_assoc,e]
  have hh := ha.base p rfl rfl pf
  have hp := pf.base p.flip
  have hq := pg.base q.flip
  have match_eq : (ω.base r).base q = (ω.base s).base p := by
    rw [Op.base_base,Op.base_base]; congr 1 <;> exact (pb.condition ..).symm
  let t := pb.lift x y w
  have tx : t ≫ pb.fst .. = x := pb.lift_fst ..
  have ty : t ≫ pb.snd .. = y := pb.lift_snd ..
  have ta : t ≫ pb.fst .. ≫ a = k := by rw [←Category.assoc,tx,xa]
  have pt := BProper.of_comp (tx.symm ▸ px) hp.rep
  have eq := (ha.mass_post hh p rfl rfl pf rfl (β.post t ta)).trans
    (hb.mass_post hh q e.symm e'.symm pg match_eq _).symm
  rw [Op.post_post _ pt hp ha.top _ _ ((by rw [tx,xa])),
    Op.post_post _ pt hq hb.top _ _ ((by rw [ty,yb]))] at eq
  simpa only [tx,ty] using eq

end OAI.NumberTheory.Langlands.AG.Vent
