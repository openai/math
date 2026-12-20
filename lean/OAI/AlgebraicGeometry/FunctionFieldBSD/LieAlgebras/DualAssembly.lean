module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Assembly

/-!
# Assembling dual-number points

A family of points over the dual numbers of the stalks is
representable over the dual numbers iff it is regular.
-/

@[expose] public section
noncomputable section
open CategoryTheory DualNumber Filter Topology

namespace AlgebraicGeometry.Sp

variable {R : Type} [CommRing R]

abbrev dualProj (R : Type) [CommRing R] : Sp R[ε] ⟶ Sp R :=
  Sp.map (algebraMap R (DualNumber R))

abbrev stalkPt (p : Sp R) : R →+* (Sp R).Os p := ((Sp R).ptOs p).toRingHom

abbrev dualOs (p : Sp R) := Sp.pt (mapCoeff (stalkPt p))

lemma dualOs_red (p : Sp R) :
    (dualOs p).map (red _) = (Sp.map (red R)).pt ((Sp R).ptOs p) := by
  rw [dualOs, pt_map, red_comp_mapCoeff, map_pt]

lemma support_dualOs (p : Sp R) : (dualOs p).support = Sp.map (red R) p := by
  rw [← Scheme.pt.support_map _ (red _), dualOs_red]
  rw [Scheme.pt.support_pt, Scheme.pt.support_ptOs]

lemma dualProj_red (p : Sp R) : dualProj R (Sp.map (red R) p) = p := by
  change (Sp.map (red R) ≫ dualProj R) p = _
  rw [dualProj, ← map_comp, show (red R).comp (algebraMap R R[ε]) = .id _ from RingHom.ext red_algebraMap, map_id]
  rfl


def dualLift (q : Sp R[ε]) :
    DualNumber ((Sp R).Os (dualProj R q)) →+* (Sp R[ε]).Os q :=
  (DualNumber.lift ⟨(((dualProj R).mapOs q).toIntAlgHom, stalkPt q ε),
    by rw [← map_mul, eps_mul_eps, map_zero], fun _ => Commute.all ..⟩).toRingHom

lemma dualLift_apply (q : Sp R[ε]) (z) :
    dualLift q z =
      (dualProj R).mapOs q z.fst + (dualProj R).mapOs q z.snd * stalkPt q ε := rfl

instance (q : Sp R[ε]) : IsLocalHom (dualLift q) where
  map_nonunit z h := by
    rw [dualLift_apply] at h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h|h
    · exact isUnit_of_map_unit (red _) z (isUnit_of_map_unit _ _ h)
    · have u := isUnit_of_mul_isUnit_right h
      exact ((u.mul u).ne_zero (by rw [← map_mul, eps_mul_eps, map_zero])).elim

lemma dualOs_dualLift (q : Sp R[ε]) :
    (dualOs (dualProj R q)).map (dualLift q) = (Sp R[ε]).ptOs q := by
  rw [dualOs, pt_map]
  suffices (dualLift q).comp (mapCoeff (stalkPt (dualProj R q))) = stalkPt q by
    rw [this, stalkPt, pt_toRingHom]
  apply DualNumber.ringHom_ext
  · have h := congrArg Scheme.pt.toRingHom (Scheme.pt_ptOs (dualProj R) q)
    rw [toRingHom_map] at h
    have h' : _ := map_pt (algebraMap R R[ε]) ((Sp R[ε]).ptOs q)
    rw [dualProj, h', toRingHom_pt] at h
    ext a
    change dualLift q (mapCoeff _ (algebraMap R R[ε] a)) = _
    rw [dualLift_apply]
    simpa using (DFunLike.congr_fun h a).symm
  · rw [RingHom.comp_apply, dualLift_apply]
    simp

lemma red_dualProj (q : Sp R[ε]) : Sp.map (red R) (dualProj R q) = q := by
  rw [← support_dualOs, ← Scheme.pt.support_map _ (dualLift q), dualOs_dualLift,
    Scheme.pt.support_ptOs]

lemma dualLift_eval (q : Sp R[ε]) (s : (Sp R[ε]).Raw) :
    dualLift q ((dualOs (dualProj R q)).eval s) = s q := by
  rw [← Scheme.pt.eval_map, dualOs_dualLift, Scheme.pt.eval_ptOs]

def dualRaw (a b : (Sp R).Raw) : (Sp R[ε]).Raw :=
  (dualProj R).rawMap a + (dualProj R).rawMap b * raw ε

lemma regAt_dualRaw {a b : (Sp R).Raw} (q : Sp R[ε])
    (ha : (Sp R).RegAt (dualProj R q) a)
    (hb : (Sp R).RegAt (dualProj R q) b) :
    (Sp R[ε]).RegAt q (dualRaw a b) :=
  (ha.map _ _).add ((hb.map _ _).mul (regAt_raw _ _))

lemma dualProj_dualOs (p : Sp R) :
    (dualProj R).pt (dualOs p) =
      ((Sp R).ptOs p).map (algebraMap _ (DualNumber _)) := by
  rw [dualProj, dualOs, map_pt, toRingHom_pt, mapCoeff_comp_algebraMap, ← pt_map,
    stalkPt, pt_toRingHom]

lemma eval_dualRaw (p : Sp R) (a b : (Sp R).Raw) :
    (dualOs p).eval (dualRaw a b) = ⟨a p, b p⟩ := by
  have : IsLocalHom (algebraMap ((Sp R).Os p) ((Sp R).Os p)[ε]) :=
    ⟨fun x h => by simpa using h.map (red _)⟩
  rw [dualRaw, map_add, map_mul, eval_raw, ← Scheme.pt.eval_pt,
    ← Scheme.pt.eval_pt, dualProj_dualOs,
    Scheme.pt.eval_map, Scheme.pt.eval_map, Scheme.pt.eval_ptOs, Scheme.pt.eval_ptOs,
    dualOs, toRingHom_pt]
  ext <;> simp


lemma regAt_snd {p : Sp R} {s : (Sp R[ε]).Raw}
    (h : (Sp R[ε]).RegAt (Sp.map (red R) p) s) :
    (Sp R).RegAt p (fun z => ((dualOs z).eval s).snd) := by
  obtain ⟨a,ha,ea⟩ := (Sp R).exists_regAt ((dualOs p).eval s).fst
  obtain ⟨b,hb,eb⟩ := (Sp R).exists_regAt ((dualOs p).eval s).snd
  have e := (regAt_dualRaw (Sp.map (red R) p)
    (by simpa [dualProj_red] using ha) (by simpa [dualProj_red] using hb)).eventuallyEq h (by
      rw [← dualLift_eval _ (dualRaw a b), ← dualLift_eval _ s]
      exact congrArg _ (by rw [dualProj_red, eval_dualRaw, ea, eb]; rfl))
  apply hb.congr
  filter_upwards [((Sp.map (red R)).continuous.tendsto p).eventually e] with z ez
  have g := (dualOs z).eval_congr (s := dualRaw a b) (t := s)
    (by rw [support_dualOs]; exact ez)
  rw [← g, eval_dualRaw]

  rfl

variable {X : Scheme.{0}}

/-- Assemble a dual-number point from stalkwise regular data. -/
lemma assemble_dual (x : ∀ p : Sp R, X.pt (((Sp R).Os p)[ε]))
    (c : Continuous fun p => (x p).support)
    (rf : ∀ p s, X.RegAt (x p).support s →
      (Sp R).RegAt p (fun z => ((x z).eval s).fst))
    (rs : ∀ p s, X.RegAt (x p).support s →
      (Sp R).RegAt p (fun z => ((x z).eval s).snd)) :
    ∃ f : Sp R[ε] ⟶ X, ∀ p, f.pt (dualOs p) = x p := by
  let t (q : Sp R[ε]) := (x (dualProj R q)).map (dualLift q)
  have supp q : (t q).support = (x (dualProj R q)).support :=
    Scheme.pt.support_map ..
  have raw (s : X.Raw) : (fun z => (t z).eval s) = dualRaw
      (fun p => ((x p).eval s).fst) (fun p => ((x p).eval s).snd) := by
    funext q
    unfold t
    rw [Scheme.pt.eval_map]
    rfl
  obtain ⟨f,h⟩ := Scheme.assemble_ptOs t
    (by simp only [supp]; exact c.comp (dualProj R).continuous)
    (by
      intro q s hr
      rw [supp] at hr
      rw [raw]
      exact regAt_dualRaw q (rf _ s hr) (rs _ s hr))
  refine ⟨f, fun p => Scheme.pt.eq_of_eval _ _ ?_ ?_⟩

  · have e := congrArg Scheme.pt.support (h (Sp.map (red R) p))
    rw [Scheme.pt.support_pt, Scheme.pt.support_ptOs, supp, dualProj_red] at e
    rw [Scheme.pt.support_pt, support_dualOs]
    exact e
  · intro s
    have e : f.rawMap s = fun z => (t z).eval s := by
      funext z
      rw [← h, Scheme.pt.eval_pt, Scheme.pt.eval_ptOs]
    rw [Scheme.pt.eval_pt, e, raw, eval_dualRaw]
    rfl

lemma ext_dual (f g : Sp R[ε] ⟶ X)
    (h : ∀ p, f.pt (dualOs p) = g.pt (dualOs p)) : f = g := by
  apply Scheme.Hom.ext_ptOs
  intro q
  rw [← dualOs_dualLift, Scheme.pt.pt_map, Scheme.pt.pt_map, h]

end AlgebraicGeometry.Sp
