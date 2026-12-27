module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BaseBQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Spectrum

/-!
# Specialization to fibers and lifting by weight
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate

open scoped Common.Analytic
open CategoryTheory Mesh Cord

abbrev only {R : Type} [CommRing R] (x : R →+* Qbar) : Unit → R →+* Qbar := fun _ => x

variable {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {D E F : Dia (QP R)} (x : R →+* Qbar)

abbrev fiber (x : R →+* Qbar) (D : Dia (QP R)) := (D.pt (arch x)).B ℚ

abbrev side {i} (f : D.Hom E i) : (fiber x E).Hom (fiber x D) i := (f.pt (arch x)).B ℚ

abbrev loomPoint : (QP.spec a ha).pt archQ :=
  ⟨arch x, Subsingleton.elim _ _⟩

abbrev lower (D : Dia (QP R)) : (D.restrict a ha).BQ.Hom (fiber x D) :=
  D.bqToFiber a ha (loomPoint a ha x)

lemma side_lower {i} (f : D.Hom E i) (y) :
    side x f (lower a ha x E y) = lower a ha x D ((f.restrict a ha).BQ y) :=
  f.bqToFiber a ha (loomPoint a ha x) _

lemma side_pre {i} (f : E.Hom F i) (g : D ⟶ᵈ E) (y) :
    side x (f.pre g) y = side x g (side x f y) :=
  DFunLike.congr_fun (Dia.Hom.ev_pre f g ((Sing ℚ).pre (QP.ptFunctor (arch x)))) y

lemma side_post {i} (f : D.Hom E i) (g : E ⟶ᵈ F) (y) :
    side x (f ≫ᵈ g) y = side x f (side x g y) :=
  DFunLike.congr_fun (Dia.Hom.ev_post f g ((Sing ℚ).pre (QP.ptFunctor (arch x)))) y

lemma incl_seam (D : Dia (QP R)) {b} (h : x.comp a = b) :
    (D.restrictIncl a ha).pt (arch x) ≫ᵈ ((D.restrict a ha).seam a h).hom =
      D.ptIncl (.spec a (arch b)) ⟨arch x,congrArg arch h⟩ := by
  subst b
  rw [Dia.seam_rfl]
  exact Dia.Hom.post_id _

lemma lower_hom (D : Dia (QP R)) (n) :
    (((D.restrict a ha).cordNQ n).restrict (toQ (only x))).Hom (D.cordN (only x) n)
      (fun _ => (lower a ha x D).sliceQ n) := by
  refine (((D.restrictIncl a ha).cord_B_slice (only x) n).comp
    ((D.restrict a ha).cordN_toQ a (only x) n)).congr_apply (fun i y => Subtype.ext ?_)
  have e := congrArg (fun f => f.ev (Sing ℚ) y.val)
    (incl_seam a ha x D (toQ_label a (only x) i))
  rw [Dia.Hom.ev_post] at e
  exact e

private lemma res_twist {G H : Mesh} (m : H.Map G)
    {r} {C : Cord G} {f} (h : (tate G r).Hom C f) :
    (tate H r).Hom (C.restrict m) (fun i => f (m.vert i)) := by
  have t := (h.restrict m).comp (over_restrict_twist (unit G) m r).symm
  exact t

lemma ses_lift {i : D ⟶ᵈ E} {p : E ⟶ᵈ F} (s : Dia.SES i p) {n r}
    (h : NoRay (F.cordN (only x) (n+1)) () r)
    {f} (hf : (tate meshQ (-r)).HomQ ((D.restrict a ha).cordNQ n) f) :
    ∃ y, (fiber x E).Deg n y ∧ side x i y = lower a ha x D (f (1 : ℚ)).val := by
  have g := res_twist (toQ (only x)) hf
  have j := h.blocks ((s.connecting.cord_B_sliceMap (only x) n _ rfl).comp
    ((lower_hom a ha x D n).comp g))
  have l := s.les ((Sing ℚ).pre (QP.ptFunctor (arch x)))
  obtain ⟨y,d,e⟩ := (side x i).lift_deg ((lower a ha x D).deg₀ (f (1:ℚ)).2)
    ((l.right _).mp (congrArg Subtype.val j))
  exact ⟨y,d.cast (sub_zero _),e⟩

abbrev seam (P : Dia (QP ℚ)) : P.BQ.Hom (fiber x (P.bc a)) :=
  (P.seamQ a (only x) ()).hom.B ℚ

lemma seam_bij (P : Dia (QP ℚ)) : Function.Bijective (seam a x P) :=
  (P.seamQ a (only x) ()).ribbon.bijective

private lemma seam_fac (P : Dia (QP ℚ)) {b} (h : x.comp a = b) :
    (P.seam a h).hom =
      (P.bc a).ptIncl (.spec a (arch b)) ⟨arch x,congrArg arch h⟩
        ≫ᵈ (P.restrictCounit a ha).pt (arch b) := by
  subst b
  rw [Dia.seam_rfl]
  apply Dia.Hom.ext
  funext i
  apply congrArg (fun f => Word.single (⟨i,f⟩ : Σ j,
    (P.X i).pt (arch (x.comp a)) ⟶ (P.X j).pt (arch (x.comp a))))
  ext y
  exact ((P.X i).space.map_id y).symm

lemma seam_lower (P : Dia (QP ℚ)) (y) :
    seam a x P y = lower a ha x (P.bc a) ((P.restrictCounit a ha).BQ y) := by
  have e := congrArg (fun f => f.ev (Sing ℚ) y)
    (seam_fac a ha x P (toQ_label a (only x) ()))
  rw [Dia.Hom.ev_post] at e
  exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
