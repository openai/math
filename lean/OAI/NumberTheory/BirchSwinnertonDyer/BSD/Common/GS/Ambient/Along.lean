module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Weight


@[expose] public section
noncomputable section

/-! ## Arithmetic transport between arbitrary ambient presentations -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient

open P4 Pool Log Module

variable {K : Type} [Field K] [NumberField K]
  {G : GS K} [G.IsSplitSemiAV] {a b : Ambient ℚ G}
  {C : Context} {P : Pool C} {j : K →ₐ[ℚ] AlgebraicClosure ℚ}

section
variable {d q}

/-- A left inverse already carries the reverse. -/
lemma Carries.reverse (c : a.Carries b P j (𝟙 _) d q)
    {s} (e : d ≫ s = 𝟙 _) :
    b.Carries a P j (𝟙 _) s (b.sec P j ≫ s ≫ a.proj P j) := by
  have e' : s ≫ d = 𝟙 _ := by
    apply arch_detect
    intro σ x
    have col : _ = ((complex P j).bell b σ).col x :=
      (c.arch σ x).trans (congrArg _ (betti.id _ x))
    rw [← col, Category.assoc, Category.assoc]
    congr 1
    unfold Proj.Hom.real Proj.Hom.toReal Proj.Hom.rational
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, e, Category.id_comp,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have lie x : (a.window P j).col x ≫ q.rational = (b.window P j).col x := c.lie x
  obtain ⟨u, w⟩ := (b.window_full P j).free (fun _ => a.window P j)
  have uq : q.rational ≫ u = 𝟙 _ := by
    apply (a.window_full P j).ext
    intro x
    rw [← Category.assoc, lie, Category.comp_id]
    exact w () x
  have qm : Mono q.rational :=
    ⟨fun _ _ h => by simpa [Category.assoc, uq] using h =≫ u⟩
  have m : Mono q := by
    constructor
    intro T X Y h
    apply (Raw.faithful_baseChange _ C.R.W.aAQ_injective).map_injective
    change X.rational = Y.rational
    rw [← cancel_mono q.rational, ← rat_comp, ← rat_comp, h]
  have k : (b.sec P j ≫ s ≫ a.proj P j) ≫ q = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← c.proj, ← Category.assoc s, e', Category.id_comp, sec_proj]
  constructor
  · rw [← cancel_mono q, Category.assoc, Category.assoc _ _ q, k, ← c.proj,
      ← Category.assoc s, e', Category.id_comp, Category.comp_id]
  · intro x
    rw [← cancel_mono q.rational, lie, Category.assoc, ← rat_comp, k]
    unfold Proj.Hom.rational
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  · intro σ x
    have col : _ = ((complex P j).bell b σ).col x :=
      (c.arch σ x).trans (congrArg _ (betti.id _ x))
    rw [← col, Category.assoc]
    unfold Proj.Hom.real Proj.Hom.toReal
    rw [← Functor.map_comp, ← rat_comp, e]
    unfold Proj.Hom.rational
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    exact congrArg _ (betti.id _ x).symm
  · intro p L σ x
    have col : _ = ((ice L P j).bell b σ).col x :=
      (c.finite L σ x).trans (congrArg _ ((deRham L).id _ x))
    rw [← col, Category.assoc, ← Functor.map_comp, ← rat_comp, e]
    unfold Proj.Hom.rational
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    exact congrArg _ ((deRham L).id _ x).symm
end

private lemma adjust {D : Type*} [Category* D] [Preadditive D]
    {X T Y A Z : D} {t : T ⟶ Y} {π : Y ⟶ A}
    (s : Wide.Splitting t π)
    (i : X ⟶ Y) (g : Y ⟶ Z) (r v : Z ⟶ Y)
    (hr : i ≫ g ≫ r ≫ π = i ≫ π)
    (hv : t ≫ g ≫ v = t) :
    i ≫ g ≫ (r + v - r ≫ g ≫ v) = i := by
  let e := i ≫ g ≫ r - i
  have et : e ≫ s.r ≫ t = e :=
    s.factor_i e (by simp [e, hr])
  have ee : e ≫ g ≫ v = e := by
    calc
      _ = (e ≫ s.r ≫ t) ≫ g ≫ v := by rw [et]
      _ = e := by rw [Category.assoc, Category.assoc, hv, et]
  simp only [e, Preadditive.sub_comp, Category.assoc] at ee
  simp only [Preadditive.comp_sub, Preadditive.comp_add]
  exact sub_eq_iff_eq_add.mp ee ▸ (by abel)

variable (a b P j)

section
variable (A : AbQuot G) (g : a.Y.HomOver b.Y K)

private def retreat : P.D b.Y.primary ⟶ P.D a.Y.primary :=
  geoD P j (b.πK ≫ b.compareA a A A (𝟙 G)) ≫ a.sD P

private lemma retreat_spec (h : a.u ≫ g = b.u) :
    (a.dKer P j).i ≫ geoD P j g ≫ retreat a b P j A ≫ geoD P j a.πK =
      (a.dKer P j).i ≫ geoD P j a.πK := by
  have k : a.u ≫ g ≫ b.πK ≫ b.compareA a A A (𝟙 G) = 𝟙 G ≫ a.u ≫ a.πK := by
    rw [← Category.assoc, h, u_compareA]
  rw [retreat, Category.assoc, sD_π, Category.comp_id, ← geoD_comp,
    (a.carries_id P j).bridge _ _ k, Category.id_comp]

variable (z : a.T.HomOver b.T K) [IsIso z]

private def returnT : P.D b.Y.primary ⟶ P.D a.Y.primary :=
  (b.splitπ P).r ≫ geoD P j (inv z ≫ a.iK)

omit [G.IsSplitSemiAV] in
private lemma returnT_spec (hz : a.iK ≫ g = z ≫ b.iK) :
    geoD P j a.iK ≫ geoD P j g ≫ returnT a b P j z = geoD P j a.iK := by
  have k : geoD P j b.iK ≫ (b.splitπ P).r = 𝟙 _ := by
    rw [iK, geoD_base]
    exact (b.splitπ P).i_r
  rw [← Category.assoc, ← geoD_comp, hz, geoD_comp, returnT, Category.assoc,
    ← Category.assoc _ (b.splitπ P).r, k, Category.id_comp, ← geoD_comp,
    IsIso.hom_inv_id_assoc]

private def retractD : P.D b.Y.primary ⟶ P.D a.Y.primary :=
  retreat a b P j A + returnT a b P j z - retreat a b P j A ≫ geoD P j g ≫ returnT a b P j z

private lemma retractD_spec (h : a.u ≫ g = b.u) (hz : a.iK ≫ g = z ≫ b.iK) :
    (a.dKer P j).i ≫ geoD P j g ≫ retractD a b P j A g z = (a.dKer P j).i := by
  refine adjust ?_ _ _ _ _ (retreat_spec a b P j A g h) (returnT_spec a b P j g z hz)
  rw [πK, iK, geoD_base, geoD_base]
  exact (a.splitπ P).toSplitting

variable (C)

omit [G.IsSplitSemiAV] in
private lemma retractD_shows : Shows C (fun P => retractD a b P j A g z) := by
  have r : Shows C (fun P => retreat a b P j A) :=
    (shows_dmap C _ _ _).comp a.s_shows
  have t : Shows C (fun P => returnT a b P j z) :=
    (desplitFamily C (⟨b.i.cof⟩ : b.T.primary ⟶ b.Y.primary)
      (⟨b.π.cof⟩ : b.Y.primary ⟶ b.A.toGS.primary) b.designated).shows_r.comp
        (shows_dmap C _ _ _)
  exact (r.add t).sub (r.comp ((shows_dmap C _ _ _).comp t))

end

variable (C)
variable {H J : GS K} [H.IsSplitSemiAV] [J.IsSplitSemiAV]
    (c : Ambient ℚ H) (k : Ambient ℚ J)

/-- Existence of compatible arrows even jointly across pools. -/
def Reaches (a : Ambient ℚ G) (c : Ambient ℚ H)
    (C : Context) (j : K →ₐ[ℚ] AlgebraicClosure ℚ) (f : G ⟶ H) : Prop :=
  ∃ d q, Shows C d ∧ Shows C q ∧ ∀ P, a.Carries c P j f (d P) (q P)

lemma reaches_of_lift {f : G ⟶ H} (g : a.Y.HomOver c.Y K)
    (h : a.u ≫ g = f ≫ c.u) : a.Reaches c C j f :=
  ⟨_, _, a.shows_resD c C j g, a.shows_resJ c C j g, fun P => a.carries_res c P j h⟩

lemma reaches_reverse (g : a.Y.HomOver b.Y K) (h : a.u ≫ g = b.u) :
    b.Reaches a C j (𝟙 G) := by
  obtain ⟨A⟩ := (inferInstance : Nonempty (AbQuot G))
  obtain ⟨z, _, hz⟩ := a.lift_torus b g h
  let s (P : Pool C) := (b.dKer P j).i ≫ retractD a b P j A g z ≫ (a.dKer P j).p
  have hs : Shows C s :=
    (b.shown_dKer C j).i.comp ((retractD_shows a b C j A g z).comp (a.shown_dKer C j).p)
  have l : a.u ≫ g = 𝟙 G ≫ b.u := by rw [h, Category.id_comp]
  refine ⟨_, _, hs, (b.shows_sec C j).comp (hs.comp (a.shows_proj C j)),
    fun P => (a.carries_res b P j l).reverse ?_⟩
  rw [show s P = _ ≫ _ from rfl, ← Category.assoc, a.res_factors b P j l,
    ← Category.assoc, Category.assoc _ _ (retractD ..), retractD_spec a b P j A g z h hz, SplitK.ip]

variable {a b C j c k}

lemma Reaches.comp {f : G ⟶ H} {g : H ⟶ J} (hf : a.Reaches c C j f) (hg : c.Reaches k C j g) :
    a.Reaches k C j (f ≫ g) := by
  obtain ⟨d, q, r, s, t⟩ := hf
  obtain ⟨d', q', r', s', t'⟩ := hg
  exact ⟨_, _, r.comp r', s.comp s', fun P => (t P).comp (t' P)⟩

/-- Integral maps, even changing ambient. -/
lemma reaches (a : Ambient ℚ G) (c : Ambient ℚ H) (C : Context)
    (j : K →ₐ[ℚ] AlgebraicClosure ℚ) (f : G ⟶ H) : a.Reaches c C j f := by
  let b := G.ambient ℚ
  obtain ⟨s, r⟩ := (ambient_universal ℚ a.u).exists
  obtain ⟨t, u⟩ := (ambient_universal ℚ (f ≫ c.u)).exists
  rw [← Category.id_comp f]
  exact (b.reaches_reverse a C j (s.bc _) r).comp (reaches_of_lift _ _ _ _ (t.bc _) u)

end Ambient
end BSD.Common.GS

/-! ## Arithmetic transport and extending the field of definition -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient

open P4 Pool Log Module

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {G H J : GS K}
  (a : Ambient ℚ G) (b : Ambient ℚ H) (c : Ambient ℚ J)
  {C : Context} (P : Pool C)

section
variable [G.IsSplitSemiAV] [H.IsSplitSemiAV] [J.IsSplitSemiAV]
  (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

/-- Integral action on ambient-kernel homology for any map and presentations. -/
def walkD (f : G ⟶ H) : a.homology P j ⟶ b.homology P j :=
  (a.reaches b C j f).choose P

/-- Induced map on quotient by filtration. -/
def walkJ (f : G ⟶ H) : a.quotient P j ⟶ b.quotient P j :=
  (a.reaches b C j f).choose_spec.choose P

/-- Induced map on Fil. -/
def walkF (f : G ⟶ H) : (a.filtration P j).X ⟶ (b.filtration P j).X :=
  filMap (a.walkD b P j f)

lemma walks (f : G ⟶ H) : Carries a b P j f (a.walkD b P j f) (a.walkJ b P j f) :=
  (a.reaches b C j f).choose_spec.choose_spec.2.2 P

variable (C)

lemma shows_walkD (f : G ⟶ H) : Shows C (fun P => a.walkD b P j f) :=
  (a.reaches b C j f).choose_spec.choose_spec.1

lemma shows_walkJ (f : G ⟶ H) : Shows C (fun P => a.walkJ b P j f) :=
  (a.reaches b C j f).choose_spec.choose_spec.2.1

variable {C}

lemma walkD_id : a.walkD a P j (𝟙 G) = 𝟙 _ :=
  ((a.walks a P j _).unique (a.carries_id P j)).1

lemma walkD_comp (f : G ⟶ H) (g : H ⟶ J) :
    a.walkD b P j f ≫ b.walkD c P j g = a.walkD c P j (f ≫ g) :=
  (((a.walks b P j f).comp (b.walks c P j g)).unique (a.walks c P j _)).1

instance (f : G ⟶ H) [IsIso f] : IsIso (a.walkD b P j f) :=
  ⟨b.walkD a P j (inv f),
    by rw [walkD_comp, IsIso.hom_inv_id, walkD_id],
    by rw [walkD_comp, IsIso.inv_hom_id, walkD_id]⟩

@[reassoc]
lemma walkD_lift {f : G ⟶ H} {g : a.Y.HomOver b.Y K} (h : a.u ≫ g = f ≫ b.u) :
    a.walkD b P j f ≫ (b.dKer P j).i = (a.dKer P j).i ≫ geoD P j g := by
  rw [((a.walks b P j _).unique (a.carries_res b P j h)).1]
  exact a.res_factors b P j h

end

variable (σ : K →ₐ[ℚ] L) (j : L →ₐ[ℚ] AlgebraicClosure ℚ)

lemma q_mapOver : a.q.mapOver σ = a.π.baseChange L ≫ a.e.mapOver σ := by
  rw [q, NatHom.comp_mapOver, NatHom.baseChange_mapOver]

lemma kernel_enter : IsKernel (a.enter σ) (a.π.baseChange L ≫ a.e.mapOver σ) := by
  rw [← q_mapOver]
  exact a.uConj_kernel _ _

/-- Re-use the ambient after extending the field. -/
abbrev enlarge : Ambient ℚ (G.bc σ.toRingHom) :=
  { a with
    e := a.e.mapOver σ
    idem := by rw [← NatHom.comp_mapOver, idem]
    u := a.enter σ
    injective := fun f => (a.kernel_enter σ f).1
    exact := fun f => (a.kernel_enter σ f).2 }

lemma enlarge_lift {f : G ⟶ H} {g : a.Y.HomOver b.Y K} (h : a.u ≫ g = f ≫ b.u) :
    (a.enlarge σ).u ≫ g.mapOver σ = f.bc _ ≫ (b.enlarge σ).u :=
  a.uConj_square b _ _ h

lemma geoD_mapOver {X Y : GS ℚ} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] (f : X.HomOver Y K) :
    geoD P j (f.mapOver σ) = geoD P (j.comp σ) f := by
  rw [geoD, NatHom.mapOver_mapOver, geoD]

lemma geoD_enlarge :
    geoD P j (a.enlarge σ).q = geoD P (j.comp σ) a.q := by
  change geoD P j (a.π.baseChange L ≫ a.e.mapOver σ) = _
  rw [← q_mapOver, geoD_mapOver]

lemma geoJ_enlarge : geoJ P j (a.enlarge σ).q = geoJ P (j.comp σ) a.q :=
  congrArg P.onJ (a.geoD_enlarge P σ j)

section
variable {D : Type*} [Category* D] [Preadditive D]
    {X Y : D} {f g : X ⟶ Y}

def across (k : SplitK f) (l : SplitK g) (h : g = f) : k.X ≅ l.X where
  hom := k.i ≫ l.p
  inv := l.i ≫ k.p
  hom_inv_id := by rw [Category.assoc, l.factor_assoc (by rw [h, k.zero]), k.ip]
  inv_hom_id := by
    subst g
    rw [Category.assoc, k.factor_assoc l.zero, l.ip]

lemma across_i (k : SplitK f) (l : SplitK g) (h : g = f) :
    (across k l h).hom ≫ l.i = k.i := by
  subst g
  change (k.i ≫ l.p) ≫ _ = _
  rw [Category.assoc, l.factor k.zero]

end

/-- Identification on integral filtered homology after enlarging the field. -/
def joinD : a.homology P (j.comp σ) ≅ (a.enlarge σ).homology P j :=
  across _ _ (a.geoD_enlarge P σ j)

def joinJ : a.quotient P (j.comp σ) ≅ (a.enlarge σ).quotient P j :=
  across _ _ (a.geoJ_enlarge P σ j)

@[reassoc]
lemma joinD_i :
    (a.joinD P σ j).hom ≫ ((a.enlarge σ).dKer P j).i = (a.dKer P (j.comp σ)).i :=
  across_i _ _ _

@[reassoc]
lemma joinJ_i :
    (a.joinJ P σ j).hom ≫ ((a.enlarge σ).jKer P j).i = (a.jKer P (j.comp σ)).i :=
  across_i _ _ _

@[reassoc]
lemma joinD_proj :
    (a.joinD P σ j).hom ≫ (a.enlarge σ).proj P j =
      a.proj P (j.comp σ) ≫ (a.joinJ P σ j).hom := by
  rw [← cancel_mono ((a.enlarge σ).jKer P j).i, Category.assoc, Category.assoc,
    joinJ_i, proj_i, proj_i, joinD_i_assoc]

/-- Its restriction on Fil. -/
def joinF : (a.filtration P (j.comp σ)).X ⟶ ((a.enlarge σ).filtration P j).X :=
  (a.filtration P (j.comp σ)).i ≫
    (a.joinD P σ j).hom ≫ ((a.enlarge σ).filtration P j).p

@[reassoc]
lemma joinF_i :
    a.joinF P σ j ≫ ((a.enlarge σ).filtration P j).i =
      (a.filtration P (j.comp σ)).i ≫ (a.joinD P σ j).hom := by
  rw [joinF, ← Category.assoc, Category.assoc]
  exact SplitK.factor _ (by rw [Category.assoc, joinD_proj, SplitK.zero_assoc, Limits.zero_comp])

@[reassoc]
lemma joinF_wing :
    a.joinF P σ j ≫ (a.enlarge σ).wing P j = a.wing P (j.comp σ) := by
  rw [← cancel_mono (P.incF _), Category.assoc, wing_inc, wing_inc, joinF_i_assoc, joinD_i_assoc]
  rw [πK, geoD_base, πK, geoD_base]

lemma sky_enlarge (V : GS ℚ) [V.IsSplitSemiAV] (x : V.LieOver K) :
    (sky P j V).col (V.lieMapOver σ x) = (sky P (j.comp σ) V).col x := by
  induction x using lie_induction with
  | extend x => rw [lieMapOver_lieExtend, sky_extend, sky_extend]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul t x ih => rw [lieMapOver_smul, ← Inlet.smul, ← Inlet.smul, ih]; rfl

lemma window_enlarge (x) :
    (a.window P (j.comp σ)).col x ≫ (a.joinJ P σ j).hom.rational =
      ((a.enlarge σ).window P j).col (G.lieBaseChange σ.toRingHom x) := by
  have h : ((a.enlarge σ).u).lie (G.lieBaseChange σ.toRingHom x) =
      a.Y.lieMapOver σ (a.u.lie x) :=
    a.uConj_lie _ _ x
  have hm : Mono ((a.enlarge σ).jKer P j).i.rational :=
    inferInstanceAs (Mono ((a.enlarge σ).jk P j).i)
  rw [← cancel_mono ((a.enlarge σ).jKer P j).i.rational, Category.assoc, ← rat_comp,
    joinJ_i, window_i, window_i, h, sky_enlarge]

variable [G.IsSplitSemiAV] [H.IsSplitSemiAV]

private lemma join_walk_lift {f : G ⟶ H} {g : a.Y.HomOver b.Y K}
    (h : a.u ≫ g = f ≫ b.u) :
    (a.joinD P σ j).hom ≫
        (a.enlarge σ).walkD (b.enlarge σ) P j (f.bc σ.toRingHom) =
      a.walkD b P (j.comp σ) f ≫ (b.joinD P σ j).hom := by
  rw [← cancel_mono ((b.enlarge σ).dKer P j).i, Category.assoc, Category.assoc,
    walkD_lift _ _ _ _ (enlarge_lift _ _ _ h), joinD_i_assoc, joinD_i,
    walkD_lift _ _ _ _ h, geoD_mapOver]

lemma join_walk (f : G ⟶ H) :
    (a.joinD P σ j).hom ≫
        (a.enlarge σ).walkD (b.enlarge σ) P j (f.bc σ.toRingHom) =
      a.walkD b P (j.comp σ) f ≫ (b.joinD P σ j).hom := by
  let c := G.ambient ℚ
  obtain ⟨s, hs⟩ := (ambient_universal ℚ (𝟙 G ≫ a.u)).exists
  obtain ⟨t, ht⟩ := (ambient_universal ℚ (f ≫ b.u)).exists
  rw [← cancel_epi (c.walkD a P (j.comp σ) (𝟙 G)), ← Category.assoc,
    ← join_walk_lift c a P σ j hs, Category.assoc, walkD_comp]
  rw [← Category.assoc (c.walkD ..), walkD_comp, Category.id_comp]
  change _ ≫ (c.enlarge σ).walkD (b.enlarge σ) P j (f.bc σ.toRingHom) = _
  exact join_walk_lift c b P σ j ht

end Ambient
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
