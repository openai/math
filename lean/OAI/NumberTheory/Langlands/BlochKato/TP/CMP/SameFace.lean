module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Scale

/-!
# Same-face readings

A section on a full face is determined by readings on fans of **exactly**
that face. Compatibility along arrows there suffices to glue to a section.
We also allow reducing the horizon to any positive value.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
noncomputable section

open Filter

namespace Fan

variable {δ : ℝ} {s : Finset ℕ}

private lemma common (dp : 0 < δ) (ns : s.Nonempty)
    (D E : Fan) (sd : s ⊆ D.face) (se : s ⊆ E.face)
    (hd : D.Short (δ/10)) (he : E.Short (δ/10))
    (x : Box) (xd : x ∈ D.mask) (xe : x ∈ E.mask) :
    ∃ F : Fan, F.face = s ∧ F.Short δ ∧ D ≤ F ∧ E ≤ F := by
  obtain ⟨r,hr⟩ := ns
  obtain ⟨n,nD,nE⟩ := ((star_scale_cofinal hr sd).and (star_scale_cofinal hr se)).exists
  have pos : 0 < δ/10 := by positivity
  let F : Fan := ⟨s,r,hr,fun i => Win.plateau
    (x.lag i r - δ/4) (x.lag i r + δ/4) n pos⟩

  have z (A : Fan) (sn : A ≤ star s r hr (Win.scale n))
      (hx : x ∈ A.mask) (sh : A.Short (δ/10)) : A ≤ F := by
    refine ⟨sn.1, fun y hy i hi => ?_⟩
    have t := sh.lag pos hy hx (sn.1 (Finset.mem_of_mem_erase hi)) (sn.1 hr)
    rw [Real.dist_eq, abs_lt] at t
    have w : F.win i (y.lag i F.root) = n :=
      Win.plateau_eq pos (by positivity) (by change x.lag i r - _ ≤ y.lag i r; linarith)
        (by change y.lag i r ≤ x.lag i r + _; linarith)
    rw [w]
    exact (sn.2 hy i hi).trans_le ((Win.scale_bounds n).high _)
  exact ⟨F, rfl, fun _ _ => Win.short_plateau pos (by linarith),
    z D nD xd hd, z E nE xe he⟩

private lemma dark (dp : 0 < δ) (ns : s.Nonempty) :
    ∃ F : Fan, F.face = s ∧ F.Short δ ∧ ∀ D : Fan, D.face = s → F ≤ D := by
  obtain ⟨r,hr⟩ := ns
  let F := star s r hr 0
  refine ⟨F,rfl,fun _ _ => ⟨0,0,by linarith, fun _ p => (lt_irrefl _ p).elim⟩,
    fun D h => ⟨h.le,fun x hx i hi => ?_⟩⟩

  obtain ⟨ne,j⟩ := Finset.mem_erase.mp hi
  by_cases ir : i = r
  · have q : D.root ∈ F.leaves :=
      Finset.mem_erase.mpr ⟨(show D.root ≠ r from ir ▸ Ne.symm ne), h.le D.rooted⟩
    exact False.elim (lt_irrefl _ (pos hx q))
  · have q : i ∈ F.leaves := Finset.mem_erase.mpr ⟨ir,h.le j⟩
    exact False.elim (lt_irrefl _ (pos hx q))

lemma Short.project (dp : 0 < δ) (ns : s.Nonempty) (D : Fan)
    (sd : s ⊆ D.face) (hd : D.Short (δ/10)) :
    ∃ F : Fan, F.face = s ∧ F.Short δ ∧ D ≤ F := by
  by_cases m : D.mask.Nonempty
  · obtain ⟨x,hx⟩ := m
    obtain ⟨F, p, q, r, -⟩ := common dp ns D D sd sd hd hd x hx hx
    exact ⟨F,p,q,r⟩
  · obtain ⟨F,p,q,-⟩ := dark dp ns
    exact ⟨F,p,q, p.le.trans sd, fun _ hx => (m ⟨_,hx⟩).elim⟩

private lemma matchPair (dp : 0 < δ) (ns : s.Nonempty)
    (D E : Fan) (ds : D.face = s) (es : E.face = s)
    (hd : D.Short (δ/10)) (he : E.Short (δ/10)) :
    ∃ F : Fan, F.face = s ∧ F.Short δ ∧
      ((D ≤ F ∧ E ≤ F) ∨ (F ≤ D ∧ F ≤ E ∧ D.area ⊓ E.area ≤ F.area)) := by
  by_cases b : (D.mask ∩ E.mask).Nonempty
  · obtain ⟨x,xd,xe⟩ := b
    obtain ⟨F,p,q,r⟩ := common dp ns D E ds.ge es.ge hd he x xd xe
    exact ⟨F,p,q,.inl r⟩
  · obtain ⟨F,p,q,r⟩ := dark dp ns
    refine ⟨F,p,q,.inr ⟨r D ds, r E es, ?_⟩⟩
    intro Z hm
    have zd : Z ≤ D := hm.1
    have ze : Z ≤ E := hm.2
    exact ⟨(p.le.trans ds.ge).trans zd.1,
      fun _ hx => (b ⟨_,zd.2 hx,ze.2 hx⟩).elim⟩

end Fan

namespace Sys

variable {R : Type} [Ring R] {s : Finset ℕ} {δ h : ℝ}

section AreaSheaf

variable {X : Sys R Area}

private lemma cover (dp : 0 < δ) (ns : s.Nonempty) :
    Area.full s ≤ ⨆ D : {D : Fan // D.face = s ∧ D.Short δ}, D.val.area := by
  intro Y m
  apply (Area.mem_iSup _).mpr
  have mm : s ⊆ Y.face := m
  refine ⟨δ/10,by positivity,fun D d hd => ?_⟩
  obtain ⟨F,p,q,r⟩ := hd.project dp ns D (mm.trans d.1)
  exact ⟨⟨F,p,q⟩,r⟩

lemma Sheaf.shrink_ext (xs : X.Sheaf) (dp : 0 < δ) (D : Fan) (x y : X.val D.area)
    (test : ∀ E : Fan, ∀ ed : E.Shrink D, E.Short δ →
      X.res (Fan.area_mono ed.le) x = X.res (Fan.area_mono ed.le) y) :
    x = y := by
  let I := {E : Fan // E.Shrink D ∧ E.Short δ}
  let ar (i : I) := i.val.area
  refine xs.unique (B := ar) (fun i => Fan.area_mono i.property.1.le)
    ?_ _ _ (fun i => test i i.property.1 i.property.2)
  apply Fan.area_le.mpr
  exact (iSup ar).tiny dp fun E p q =>
    le_iSup ar ⟨E,p,q⟩ (show E ≤ E from le_rfl)

lemma Sheaf.face_ext (xs : X.Sheaf) (dp : 0 < δ) (ns : s.Nonempty)
    (x y : X.val (Area.full s))
    (test : ∀ D : Fan, ∀ e : D.face = s, D.Short δ →
      X.res (Fan.area_le_full.mpr e.ge) x =
        X.res (Fan.area_le_full.mpr e.ge) y) : x = y :=
  xs.unique _ (cover dp ns) _ _ (fun i => test i i.property.1 i.property.2)


lemma Sheaf.face_glue (xs : X.Sheaf) (dp : 0 < δ) (ns : s.Nonempty)
    (parts : (D : Fan) → D.face = s → D.Short δ → X.val D.area)
    (compat : ∀ (D E : Fan) (p : D ≤ E) d e hd he,
      X.res (Fan.area_mono p) (parts E e he) = parts D d hd) :
    ∃ x : X.val (Area.full s), ∀ D e h,
      X.res (Fan.area_le_full.mpr e.ge) x = parts D e h := by
  have dz : 0 < δ/10 := by positivity
  have dz' : δ/10 ≤ δ := by linarith
  let I := {D : Fan // D.face = s ∧ D.Short (δ/10)}
  let y (i : I) := parts i i.property.1 (i.property.2.mono dz')
  have agree : X.Matches y := by
    rintro ⟨D,d,hd⟩ ⟨E,e,he⟩
    change X.res inf_le_left (parts D _ _) = X.res inf_le_right (parts E _ _)
    obtain ⟨F,f,hf,r⟩ := Fan.matchPair dp ns D E d e hd he
    rcases r with ⟨p,q⟩ | ⟨p,q,b⟩
    · rw [← compat _ _ p _ f _ hf, ← compat _ _ q _ f _ hf, res_res, res_res]
    · calc
        _ = X.res b (parts F f hf) := by rw [← compat _ _ p _ d _ (hd.mono dz'), res_res]
        _ = _ := by rw [← compat _ _ q _ e _ (he.mono dz'), res_res]

  obtain ⟨x,hx⟩ := xs.glue (fun i => Fan.area_le_full.mpr i.property.1.ge)
    (cover dz ns) y agree
  refine ⟨x,fun D d hd => xs.shrink_ext dz D _ _ ?_⟩
  intro E ed he
  have e := ed.face.trans d
  rw [res_res, compat _ _ ed.le e d (he.mono dz')]
  exact hx ⟨E,e,he⟩

end AreaSheaf

/-- Section readings on exactly the given face suffice to determine
sections on the full face. -/
lemma Local.face_ext [SysAPI] {G : Germ R h} (g : G.Local)
    (dp : 0 < δ) (dh : δ ≤ h) (ns : s.Nonempty)
    (x y : G.extend.val (Area.full s))
    (test : ∀ (D : ShortFan h), ∀ d : D.val.face = s, D.val.Short δ →
      G.evalShort D (Fan.area_le_full.mpr d.ge) x =
        G.evalShort D (Fan.area_le_full.mpr d.ge) y) : x = y := by
  apply (SysAPI.extend_sheaf G g).face_ext dp ns
  intro D d hd
  exact (G.counit_bijective ⟨D,hd.mono dh⟩).1 (test ⟨D,hd.mono dh⟩ d hd)

/-- Constructing sections on a full face. -/
lemma Local.face_glue [SysAPI] {G : Germ R h} (g : G.Local)
    (dp : 0 < δ) (dh : δ ≤ h) (ns : s.Nonempty)
    (parts : (D : ShortFan h) → D.val.face = s → D.val.Short δ → G.val D)
    (compat : ∀ (D E : ShortFan h) (p : D ≤ E) d e hd he,
      G.res p (parts E e he) = parts D d hd) :
    ∃ x : G.extend.val (Area.full s), ∀ D d hd,
      G.evalShort D (Fan.area_le_full.mpr d.ge) x = parts D d hd := by
  let f := G.counit.symm G.counit_bijective
  let y (D : Fan) (d : D.face = s) (hd : D.Short δ) :=
    f.app ⟨D,hd.mono dh⟩ (parts _ d hd)
  have agree (D E : Fan) (p : D ≤ E) d e hd he :
      G.extend.res (Fan.area_mono p) (y E e he) = y D d hd := by
    dsimp only [y]
    rw [← compat _ _ (show (⟨D,hd.mono dh⟩ : ShortFan h) ≤ ⟨E,he.mono dh⟩ from p)
      d e hd he, f.map_res]
  obtain ⟨x,hx⟩ := (SysAPI.extend_sheaf G g).face_glue dp ns y agree
  refine ⟨x,fun D d hd => ?_⟩
  change G.counit.app D (G.extend.res (Fan.area_le_full.mpr d.ge) x) = _
  rw [hx D.val d hd]
  exact G.counit.app_symm ..

end Sys

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
