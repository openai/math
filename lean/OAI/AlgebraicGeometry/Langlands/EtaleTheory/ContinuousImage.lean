module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Continuity
public import OAI.NumberTheory.Langlands.AG.QcqsMap

/-! # Continuity of the image presheaf -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {S : Site} {X Y : Spc} (A : Sh S X) (f : X ⟶ Y)

variable {U V : Spc} {u : U ⟶ Y} {v : V ⟶ Y}

private def mapPB (a : V ⟶ U) (h : a ≫ u = v) : pb f v ⟶ pb f u :=
  pb.lift (pb.fst _ _) (pb.snd _ _ ≫ a) (by rw [Category.assoc, h, pb.condition])

private lemma res_pb (a : V ⟶ U) (h : a ≫ u = v) (n) :
    (A.preImage f n).res a h =
      (A.resolved.H n).res (mapPB f a h) (u := pb.fst _ _) rfl := by subst v; rfl

private lemma base_pb (a : V ⟶ U) (h : a ≫ u = v) :
    IsPullback (pb.snd f v) (mapPB f a h) a (pb.snd f u) := by
  refine IsPullback.of_bot ?_ rfl (pb.isPullback f u).flip
  subst v
  exact (pb.isPullback ..).flip

private lemma mapPB_comp {W} {z : W ⟶ Y} (a : V ⟶ U) (b : W ⟶ V) (c : W ⟶ U)
    (ha : a ≫ u = v) (hb : b ≫ v = z) (hc : c ≫ u = z) (e : b ≫ a = c) :
    mapPB f b hb ≫ mapPB f a ha = mapPB f c hc := by subst c; rfl

public theorem Sh.continuous_preImage [S.Spreading] [AffineSpreadLaw]
    (hf : QcqsMap f) (n : ℕ) :
    (A.preImage f n).Continuous := by
  intro ι _ _ _ s L π h b l w e
  simp only [res_pb]
  let t : InvSystem ℤ ι := {
    obj i := pb f (b i)
    map a := mapPB f _ (w a)
    map_refl i := by
      refine pb.hom_ext rfl ?_
      exact congrArg (pb.snd f (b i) ≫ ·) (s.map_refl _)
    map_trans a b := mapPB_comp f _ _ _ _ _ _ (s.map_trans a b)
  }
  let σ (i) : pb f l ⟶ t.obj i := mapPB f (π i) (e i)
  suffices hs : t.IsAffineLimit σ from
    A.continuous_H n hs (fun _ => pb.fst _ _) (pb.fst _ _) (fun _ => rfl) (fun _ => rfl)
  refine {
    comm a := mapPB_comp f _ _ _ (w a) (e _) (e _) (h.comm a)
    stage i := have := h.stage i; (hf.pb_snd _).scheme
    transition a := (h.transition a).base (base_pb f _ (w a))
    lift := ?_
    uniq := ?_
  }
  · intro R x hx
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨z, hz⟩ := h.lift (fun j => (x j).1.2) (fun a => congrArg (·.1.2) (hx a))
    have hz' : f.app (x i).1.1 = l.app z := by
      calc
        _ = (b i).app (x i).1.2 := (x i).2
        _ = (b i).app ((π i).app z) := by rw [hz]
        _ = _ := congrArg (fun g => g.app z) (e i)
    refine ⟨⟨((x i).1.1,z),hz'⟩, fun j => Subtype.ext (Prod.ext ?_ (hz j))⟩
    change (x i).1.1 = (x j).1.1
    obtain ⟨k, a, d⟩ := exists_ge_ge i j
    rw [← hx a, ← hx d]
    rfl
  · intro R x y E
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Subtype.ext (Prod.ext (congrArg (·.1.1) (E i))
      (h.uniq _ _ (fun j => congrArg (·.1.2) (E j))))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
