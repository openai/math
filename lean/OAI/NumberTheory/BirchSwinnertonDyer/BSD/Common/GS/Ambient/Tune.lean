module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Echo


@[expose] public section
noncomputable section

/-! ## Direct ambient and a Fil detection test -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open P4 Pool Log Module

variable (K : Type) [Field K] [NumberField K]
  {Y : GS ℚ} [Y.IsSplitSemiAV]

lemma exists_split_abQuot (Y : GS ℚ) [h : Y.IsSplitSemiAV] :
    ∃ A : AbQuot Y, A.T.IsSplitTorus := by
  obtain ⟨T, A, i, π, s, e⟩ := h.exists_split_extension
  exact ⟨⟨T, A, i, π, e⟩, s⟩

/-- Trivial ambient for a group defined over ℚ. -/
abbrev flat (A : AbQuot Y) [A.T.IsSplitTorus] :
    Ambient ℚ (Y.bc (algebraMap ℚ K)) where
  T := A.T
  A := A.A
  Y := Y
  i := A.i
  π := A.π
  smoothExact := A.seq
  e := 0
  idem := Limits.comp_zero
  u := 𝟙 _
  injective _ := fun _ _ h => h
  exact _ _ := ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩

variable {K} {C : Context} (P : Pool C)
    (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

lemma geoD_zero {V : GS ℚ} [V.IsSplitSemiAV] :
    geoD P j (0 : Y.HomOver V K) = 0 := by
  change geoD P j ((0 : Y ⟶ V).baseChange K) = _
  rw [geoD_base, NatHom.zero_cof]
  exact P.funD.map_zero _ _

private lemma iso_K {D : Type*} [Category* D] [Preadditive D]
    {X Y : D} {f : X ⟶ Y} (k : SplitK f) (h : f = 0) :
    IsIso k.i := by
  subst f
  exact ⟨k.p, k.ip, by rw [k.proj, Limits.zero_comp, sub_zero]⟩

section
variable {G : GS K} (a : Ambient ℚ G)

lemma iso_horizontal (h : a.e = 0) :
    IsIso (a.dKer P j).i ∧ IsIso (a.jKer P j).i ∧ IsIso (a.startF P j) := by
  have d : geoD P j a.q = 0 := by rw [q, h, Limits.comp_zero, geoD_zero]
  refine ⟨iso_K _ d, iso_K _ (by rw [geoJ, d, onJ_zero]), ?_⟩
  have w : IsIso (a.wing P j) :=
    iso_K (a.wingK P j) (by rw [h, geoF, geoD_zero, onF_zero])
  have := a.iso_Fπ P j
  unfold wing at w
  exact IsIso.of_isIso_comp_right _ (geoF P j a.πK)

end

namespace Playback
variable {P j} {L : Type} [Field L] [Algebra ℚ L]
  {D : Type*} [Category* D] [Preadditive D]
  {S : Sound L} {F : Raw C.R.W.AQ ⥤ D}
  (r : Playback P j S F) (σ : K →ₐ[ℚ] L)

/-- A test column on Fil: Betti / de Rham vector with zero projection to
Lie, and realizing column factoring the local column through Fil. -/
structure Flute (Y : GS ℚ) [Y.IsSplitSemiAV] where
  x : S.space (Y.bc (algebraMap ℚ L))
  col : F.obj (Raw.unit C.R.A).rational ⟶ F.obj (P.F Y.primary).rational
  zero : S.period _ x = 0
  inc : col ≫ F.map (P.incF _).rational = (r.input Y σ).col x

def fluteMap {V : GS ℚ} [V.IsSplitSemiAV] (f : Y.HomOver V K)
    (X : r.Flute σ Y) : r.Flute σ V where
  x := S.map (f.mapOver σ) X.x
  col := X.col ≫ F.map (geoF P j f).rational
  zero := by rw [S.natural, X.zero, map_zero]
  inc := by
    rw [Category.assoc, ← F.map_comp, ← rat_comp, geoF_inc,
      rat_comp, F.map_comp, ← Category.assoc, X.inc, r.geo]

variable [F.Additive] {G : GS K} [G.IsSplitSemiAV]

attribute [local instance_reducible] SplitK.map
def fluteFrom (a : Ambient ℚ G) (x : (S.period (G.bc σ.toRingHom)).ker) :
    r.Flute σ a.Y where
  x := S.map (a.enter σ) x.val
  col := (r.hush a σ).col x ≫ F.map (a.startF P j).rational
  zero := by rw [S.natural, show S.period _ x.val = 0 from x.property, map_zero]
  inc := by
    rw [Category.assoc, ← F.map_comp, ← rat_comp, startF_inc,
      rat_comp, F.map_comp, ← Category.assoc, hush_i, bell_i]

lemma flute_ext
    (span : ∀ {G : GS K} [G.IsSplitSemiAV] (a : Ambient ℚ G), Inlet.Spans (r.hush a))
    {T} {f g : F.obj (P.F Y.primary).rational ⟶ T}
    (h : ∀ σ (X : r.Flute σ Y), X.col ≫ f = X.col ≫ g) : f = g := by
  obtain ⟨A, _⟩ := exists_split_abQuot Y
  let a := flat K A
  have := (a.iso_horizontal P j rfl).2.2
  have : IsIso (a.startF P j).rational := by unfold Proj.Hom.rational; infer_instance
  refine (cancel_epi (F.map (a.startF P j).rational)).mp (span a fun σ x => ?_)
  rw [← Category.assoc, ← Category.assoc]
  exact h _ (r.fluteFrom σ a x)

end Playback
end Ambient
end BSD.Common.GS

/-! ## Naturality of a local pairing -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open AV

variable {L : Type} [Field L] {S : Sound L}

/-- A natural local pairing (dual, original) on abelian varieties. -/
structure Roof (S : Sound L) where
  pair (A : AV L) : S.space A.dual.toGS →ₗ[L] S.space A.toGS →ₗ[L] L
  adj {A B : AV L} (f : A.Hom B) (y x) :
    pair B y (S.map f x) = pair A (S.map (dualHom f) y) x

namespace Roof

variable (e : Roof S) {K : Type} [Field K]

/-- Convention for the local pairing on groups not defined over L.
The dual abelian variety is brought along using the canonical base-change map. -/
def over (A : AV K) (σ : K →+* L) :
    S.space (A.dual.toGS.bc σ) →ₗ[L] S.space (A.toGS.bc σ) →ₗ[L] L :=
  (e.pair (A.bc σ)).comp (S.map (A.dualBC σ).hom)

private lemma over_apply (A : AV K) (σ : K →+* L) (y x) :
    e.over A σ y x = e.pair (A.bc σ) (S.map (A.dualBC σ).hom y) x := rfl

lemma over_adj [Algebra K L] {A B : AV K} (f : A.toGS.HomOver B.toGS L)
    (y x) : e.over B (algebraMap K L) y (S.map f x) =
      e.over A (algebraMap K L) (S.map (dualOver f) y) x := by
  rw [e.over_apply, e.over_apply]
  erw [e.adj (A := A.bc _) (B := B.bc _) f, ← Sound.comp, ← Sound.comp,
    dualOver, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

variable [NumberField K] {G : GS K} [G.IsSplitSemiAV]
    (a : Ambient ℚ G) (A : AbQuot G)

/-- Transfer a tester v (and local y of period v) to the ambient AV. -/
lemma tester (σ : K →+* L) {d : ℚ →+* L} (h : σ.comp (algebraMap ℚ K) = d)
    (v : A.A.dual.toGS.Lie) (y)
    (hy : S.period _ y = A.A.dual.toGS.lieBaseChange σ v) :
    ∃ w z, (a.lipMap A).lie w = v ∧
      S.period _ z = a.A.dual.toGS.lieMap σ h w ∧
      ∀ x, e.over A.A σ y (S.map (A.π.bc σ) x) =
        e.over a.A d z (S.map (a.π.bc d) (S.map (a.uConj σ h) x)) := by
  subst d
  have u : a.uConj σ rfl ≫ a.π.bc _ = A.π.bc σ ≫ (a.toA A).bc σ :=
    congrArg (fun g => g.bc σ) (a.π_toA A).symm
  have k : (a.liftLip A).bc σ ≫ (a.A.dualBC (σ.comp (algebraMap ℚ K))).hom ≫
      dualHom (B := a.A.bc (σ.comp (algebraMap ℚ K))) ((a.toA A).bc σ) =
      (A.A.dualBC σ).hom := by
    erw [← dualBC_comp, Category.assoc, dualBC_naturality]
    change ((a.liftLip A) ≫ a.lipMap A).bc σ ≫ _ = _
    rw [lift_lip]; rfl
  refine ⟨(a.liftLip A).lie v, S.map ((a.liftLip A).bc σ) y, ?_, ?_, ?_⟩
  · change ((a.liftLip A) ≫ a.lipMap A).lie v = v
    rw [lift_lip]; rfl
  · exact (S.natural ((a.liftLip A).bc σ) y).trans (by
      erw [hy, NatHom.lie_baseChange]
      rfl)
  · intro x
    rw [← Sound.comp, u, Sound.comp]
    rw [e.over_apply, e.over_apply]
    erw [e.adj (A := A.A.bc _) (B := a.A.bc (σ.comp (algebraMap ℚ K))) ((a.toA A).bc σ),
      ← Sound.comp, ← Sound.comp, k]
    rfl

end Roof
end Ambient
end BSD.Common.GS

/-! ## Absolute Chern reading in a local playback -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient.Playback
open P4 Pool Log Module AV

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra ℚ L]
  {C : Context} {P : Pool C} {j : K →ₐ[ℚ] AlgebraicClosure ℚ}
  {D : Type*} [Category* D] [Preadditive D]

variable {S : Sound L} {F : Raw C.R.W.AQ ⥤ D}
  (r : Playback P j S F) (A : AV ℚ)

/-- Basic local reading by pairing (direct AV); tests at rational Lie vectors. -/
structure Tune (e : Roof S) : Prop where
  onto : Function.Surjective (S.period (A.dual.toGS.bc (algebraMap ℚ L)))
  basic (σ : K →ₐ[ℚ] L) (v : A.dual.toGS.Lie) (y)
    (hy : S.period _ y = A.dual.toGS.lieExtend L v) (X : r.Flute σ A.toGS) :
    X.col ≫ F.map ((P.treble A).row (Dual.eval ℚ _ v)) =
      (r.tone σ).scalar (e.over A (algebraMap ℚ L) y X.x)

variable {A r} [F.Additive] {e : Roof S} (h : r.Tune A e)
  {σ : K →ₐ[ℚ] L} (X : r.Flute σ A.toGS)

include h

/-- This forces the reading with K-valued tests too. -/
theorem Tune.read (v : A.dual.toGS.LieOver K) (y)
    (hy : S.period _ y = A.dual.toGS.lieMapOver σ v) :
    X.col ≫ F.map (peal P j A v) = (r.tone σ).scalar (e.over A (algebraMap ℚ L) y X.x) := by
  suffices hh : ∃ z, S.period _ z = A.dual.toGS.lieMapOver σ v ∧
      X.col ≫ F.map (peal P j A v) = (r.tone σ).scalar (e.over A (algebraMap ℚ L) z X.x) by
    obtain ⟨z, hz, c⟩ := hh
    rw [c, ← sub_eq_zero, ← map_sub, ← LinearMap.sub_apply, ← map_sub,
      ← h.basic σ 0 _ (by rw [map_sub, hz, hy, map_zero, sub_self])]
    simp
  clear hy y
  induction v using lie_induction with
  | extend u =>
    obtain ⟨z, hz⟩ := h.onto (A.dual.toGS.lieExtend L u)
    rw [lieMapOver_lieExtend, peal_extend]
    exact ⟨z, hz, h.basic σ u z hz X⟩
  | add x y hx hy =>
    obtain ⟨z, p, c⟩ := hx
    obtain ⟨w, q, d⟩ := hy
    refine ⟨z+w, by rw [map_add, p, q, map_add], ?_⟩
    rw [peal_add, F.map_add, Preadditive.comp_add, c, d, map_add, LinearMap.add_apply, map_add]
  | smul t x hx =>
    obtain ⟨z, p, c⟩ := hx
    refine ⟨σ t • z, by rw [map_smul, p, lieMapOver_smul], ?_⟩
    rw [peal_smul, F.map_comp, ← Category.assoc, c, r.scale,
      map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]

variable {B : AV ℚ}

/-- Reading gives simulation of K-map action: pull rows back via dual Lie. -/
theorem Tune.natural (h' : r.Tune B e)
    (span : ∀ {G : GS K} [G.IsSplitSemiAV] (b : Ambient ℚ G), Inlet.Spans (r.hush b))
    (f : A.toGS.HomOver B.toGS K) (v) :
    F.map ((geoF P j f).rational ≫ peal P j B v) =
      F.map (peal P j A ((dualOver f).lie v)) := by
  refine r.flute_ext span fun τ Z => ?_
  obtain ⟨y, hy⟩ := h'.onto (B.dual.toGS.lieMapOver τ v)
  rw [F.map_comp, ← Category.assoc]
  change (r.fluteMap τ f Z).col ≫ _ = _
  rw [h'.read _ _ y hy,
    h.read Z _ (S.map (dualOver (f.mapOver τ)) y)
      (by rw [S.natural, hy, dualOver_mapOver, NatHom.mapOver_lie])]
  exact congrArg _ (e.over_adj _ _ _)

end Ambient.Playback
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
