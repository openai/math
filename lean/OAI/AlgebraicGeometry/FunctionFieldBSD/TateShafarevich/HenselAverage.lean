module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CommonAffine
public import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference
import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-!
# Henselian averages

A small lemma for descending smooth points in residue characteristic p.
Let bⱼ be points in a smooth group reducing to zero,
and wⱼ scalars with ∑ wⱼ = 1. In smooth coordinates h there is a unique
"average" point a reducing to zero satisfying ∑ wⱼ h(a-bⱼ) = h(0).
This is just the étale inverse function theorem as the weighted coordinates
still form a chart.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom.Chart

variable {R k : Type} [CommRing R] [HenselianLocalRing R] [Field k]
    {p : R →+* k} [IsLocalHom p]
    {X S : Scheme.{0}} {f : X ⟶ S} {ι : Type}

-- Proof adapted from OAI.NumberTheory.Transcendence.MumfordTate.H.FT.Model (Chart.lift).

private lemma henselAux (hp : Function.Surjective p) {x : X.pt k} {s : S.pt R}
    (hs : f.pt x = s.map p)
    (h : ι → X.Raw) (hc : f.Chart x.support (fun i => h i x.support))
    (reg : ∀ i, X.RegAt x.support (h i))
    {u : ι → R} (hu : ∀ i, p (u i) = x.eval (h i)) :
    ∃ y : X.pt R, y.map p = x ∧ f.pt y = s ∧ ∀ i, y.eval (h i) = u i := by
  have := hc.coord.finite
  obtain ⟨U,hx,a,_,ha,e⟩ := hc.exists_affineSpace_raw h reg
  obtain ⟨x,rfl⟩ : ∃ x', U.ι.pt x' = x :=
    ⟨_, x.pt_lift U.ι ⟨⟨_,hx⟩, rfl⟩⟩
  have he : a.pt x = (AffineSpace.pt s u).map p := by
    rw [AffineSpace.pt_map]
    apply AffineSpace.pt_ext_raw
    · rw [← pt.pt_comp, ha, pt.pt_comp, hs]
      simp
    intro i
    rw [pt.eval_pt, e, ← pt.eval_pt, ← hu,
      AffineSpace.eval_raw, AffineSpace.ptCoord_pt]
    rfl
  obtain ⟨y,hy,eq⟩ := (a.smoothAt _).exists_lift_henselian hp he
  refine ⟨U.ι.pt y, by rw [← pt.pt_map, hy], ?_, fun i => ?_⟩
  · rw [← pt.pt_comp, ← ha, pt.pt_comp, eq]
    simp
  rw [pt.eval_pt, ← e, ← pt.eval_pt, eq,
    AffineSpace.eval_raw, AffineSpace.ptCoord_pt]

public lemma henselianCoordinates (hp : Function.Surjective p) {x : X.pt k} {s : S.pt R}
    (hs : f.pt x = s.map p)
    (h : ι → X.Raw) (hc : f.Chart x.support (fun i => h i x.support))
    {u : ι → R} (hu : ∀ i, p (u i) = x.eval (h i)) :
    ∃! y : X.pt R, y.map p = x ∧ f.pt y = s ∧ ∀ i, y.eval (h i) = u i := by
  choose z reg e using fun i => X.exists_regAt (h i x.support)
  obtain ⟨y,hy,fy,uy⟩ := henselAux hp hs z (by simpa only [e]) reg
    (fun i => (hu i).trans (x.eval_congr (e i)).symm)
  have sy : y.support = x.support := by rw [← hy, pt.support_map]
  have ey (i) : y.eval (h i) = u i :=
    (y.eval_congr (by rw [sy, e])).trans (uy i)
  exact ⟨y, ⟨hy,fy,ey⟩, fun _ ⟨he,fe,ue⟩ => (hc.ext_local h sy
    (hy.trans he.symm) (fy.trans fe.symm) (fun i => (ey i).trans (ue i).symm)).symm⟩

end AlgebraicGeometry.Scheme.Hom.Chart

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {R k : Type} [CommRing R] [Field k] {ι : Type}
    {p : R →+* k}

private lemma averageAux [HenselianLocalRing R] [IsLocalHom p]
    (hp : Function.Surjective p)
    {G : AGp (Sp R)} (h : ι → G.alg.X.Raw)
    (hc : G.alg.π.Chart (0 : G.pt ((Sp.pt (.id R)).map p)).val.support (fun i => h i _))
    {d : ℕ} (w : ℕ → R) (hw : ∑ j ∈ Finset.range d, w j = 1)
    (b : ℕ → G.ratPt) (hb : ∀ j, G.map p rfl (b j) = 0) :
    ∃! a : G.ratPt, G.map p rfl a = 0 ∧
      ∀ i, ∑ j ∈ Finset.range d, w j * (a - b j).val.eval (h i)
        = (0 : G.ratPt).val.eval (h i) := by
  let z (i : ι) := ∑ j ∈ Finset.range d, G.alg.π.rawMap (Sp.raw (w j)) *
    (G.ratTranslation (-b j)).hom.rawMap (h i)
  have eval {A} [CommRing A] [IsLocalRing A] {t : (Sp R).pt A} (x : G.pt t) (i) :
      x.val.eval (z i) = ∑ j ∈ Finset.range d, t.toRingHom (w j) *
        (x - G.ratMap t (b j)).val.eval (h i) := by
    simp only [z, map_sum, map_mul, ← Scheme.pt.eval_pt, pt.property, Sp.eval_raw,
      pt_ratTranslation, map_neg, sub_eq_add_neg]
  let r := (Sp.pt (.id R)).map p
  have er (j) : G.ratMap r (b j) = 0 := by
    rw [← map_ratMap p rfl, ratMap_id, hb]

  have special {A} [CommRing A] [IsLocalRing A] {t : (Sp R).pt A} (x : G.pt t)
      (e : ∀ j, G.ratMap t (b j) = 0) (i) : x.val.eval (z i) = x.val.eval (h i) := by
    rw [eval]
    simp only [e, sub_zero, ← Finset.sum_mul, ← map_sum, hw, map_one, one_mul]
  have chart : G.alg.π.Chart (0 : G.pt r).val.support (fun i => z i _) := by
    rw [Scheme.Hom.chart_iff_bijective_tangentEval _ hc.smoothAt]
    suffices G.alg.π.tangentEval (0 : G.pt r).val (fun i => z i _) =
        G.alg.π.tangentEval _ (fun i => h i _) from this.symm ▸ hc.bijective_tangentEval
    ext v i
    let t := r.map (algebraMap k (DualNumber k))
    let x : G.pt t := G.mkPt v.dualPt (by rw [v.pt_dualPt, pt.property])
    have e : v.dualPt.eval (z i) = v.dualPt.eval (h i) :=
      special x (fun j => by rw [← map_ratMap _ rfl, er, map_zero]) i
    rw [v.eval_dualPt, v.eval_dualPt] at e
    exact congrArg TrivSqZeroExt.snd e
  obtain ⟨a,⟨ha,fa,ea⟩,ua⟩ := chart.henselianCoordinates hp (pt.property _) z
    (u := fun i => (0 : G.ratPt).val.eval (h i)) (fun i => by
      rw [special _ er, ← Scheme.pt.eval_map, ← val_map p rfl, map_zero])

  have eq (y : G.ratPt) (i) : y.val.eval (z i) =
      ∑ j ∈ Finset.range d, w j * (y - b j).val.eval (h i) := by simp [eval]
  refine ⟨G.mkPt a fa, ⟨pt.ext ?_, fun i => (eq _ _).symm.trans (ea i)⟩,
    fun y ⟨hy,ey⟩ => pt.ext (ua y.val
      ⟨by rw [← val_map p rfl, hy], y.property, fun i => (eq _ _).trans (ey i)⟩)⟩
  rw [val_map]; exact ha

public lemma henselianAverage [HenselianLocalRing R] [IsLocalHom p]
    (hp : Function.Surjective p)
    {G : AGp S} {s : S.pt R} (h : ι → G.alg.X.Raw)
    (hc : G.alg.π.Chart (0 : G.pt (s.map p)).val.support (fun i => h i _))
    {d : ℕ} (w : ℕ → R) (hw : ∑ j ∈ Finset.range d, w j = 1)
    (b : ℕ → G.pt s) (hb : ∀ j, G.map p rfl (b j) = 0) :
    ∃! a : G.pt s, G.map p rfl a = 0 ∧
      ∀ i, ∑ j ∈ Finset.range d, w j * (a - b j).val.eval (h i)
        = (0 : G.pt s).val.eval (h i) := by
  let H := G.baseChange s.hom
  let c : Cart _ H G := G.cart _
  have e : s.hom.pt (Sp.pt (.id R)) = s := Scheme.pt.ext (by
    rw [Scheme.pt.hom_pt]; change Sp.map _ ≫ _ = _; rw [Sp.map_id, Category.id_comp])
  have e' : s.hom.pt ((Sp.pt (.id R)).map p) = s.map p := by rw [Scheme.pt.pt_map, e]
  have red (a) : H.map p rfl a = 0 ↔ G.map p rfl (c.pt e a) = 0 := by
    rw [← c.pt_map e e' p rfl rfl, AddEquiv.map_eq_zero_iff]
  let z (i) := c.alg.hom.rawMap (h i)
  let β (j) := (c.pt e).symm (b j)
  have βr (j) : H.map p rfl (β j) = 0 := (red _).mpr (by simp [β, hb])

  refine ((c.pt e).toEquiv.existsUnique_congr ?_).mp (averageAux hp z ?_ w hw β βr)
  · intro a
    simp only [red, z, β, ← Scheme.pt.eval_pt, ← c.pt_val e, map_sub,
      AddEquiv.apply_symm_apply, map_zero, AddEquiv.toEquiv_eq_coe]
    rfl
  · apply Scheme.Hom.Chart.baseChange_raw h c.alg.pb
    rw [← Scheme.pt.support_pt, ← c.pt_val e', map_zero]
    exact hc

private lemma sum_range_shift {d : ℕ} (f : ℕ → R) (h : f d = f 0) :
    ∑ j ∈ Finset.range d, f j = ∑ j ∈ Finset.range d, f (j+1) := by
  apply add_right_cancel (b := f d)
  rw [← Finset.sum_range_succ, Finset.sum_range_succ', h]

public lemma fixed_average [HenselianLocalRing R] [IsLocalHom p]
    (hp : Function.Surjective p)
    (F : R →+* R) [IsLocalHom F]
    {G : AGp S} [Smooth G.alg.π] {s : S.pt R} (e : s.map F = s)
    (u : G.pt s)
    (τ : G.pt s → G.pt s)
    (eq : ∀ a, τ a = G.map F e a + u)
    (red : ∀ a, G.map p rfl a = 0 → G.map p rfl (τ a) = 0)
    {d : ℕ} (hd : τ^[d] 0 = 0)
    (w : ℕ → R) (hw : ∑ j ∈ Finset.range d, w j = 1) (wf : ∀ j, F (w j) = w (j+1))
    (wd : w d = w 0) :
    ∃ a, G.map p rfl a = 0 ∧ τ a = a := by
  obtain ⟨h, -, hc⟩ := (G.alg.π.smoothAt (0 : G.pt (s.map p)).val.support).exists_chart_raw
  let b (j : ℕ) := τ^[j] 0
  have bs (j) : b (j+1) = τ (b j) := Function.iterate_succ_apply' ..
  obtain ⟨a, ⟨ha, he⟩, ua⟩ := henselianAverage hp h hc w hw b (by
    intro j
    induction j with
    | zero => exact map_zero _
    | succ j ih => rw [bs]; exact red _ ih)
  refine ⟨a, ha, ua _ ⟨red _ ha, fun i => ?_⟩⟩
  have eval (z : G.pt s) : F (z.val.eval (h i)) = (G.map F e z).val.eval (h i) := by
    rw [val_map, Scheme.pt.eval_map]
  have sub (j) : τ a - b (j+1) = G.map F e (a - b j) := by
    rw [bs, eq a, eq (b j), add_sub_add_right_eq_sub, map_sub]
  have E := congrArg F (he i)
  simp only [map_sum, map_mul, wf, eval, map_zero] at E
  rw [sum_range_shift _ (by rw [wd, show b d = b 0 from hd])]
  simp_rw [sub]
  exact E

end OAI.NumberTheory.Transcendence.AGp
