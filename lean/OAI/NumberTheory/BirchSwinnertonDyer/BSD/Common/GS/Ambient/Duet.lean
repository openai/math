module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Tine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.ChimeK
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Fine


@[expose] public section
noncomputable section

/-! ## Ambient Fil coordinates -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open P4 Pool Log Module

variable {K : Type} [Field K] [NumberField K]
    {G H : GS K} (a : Ambient ℚ G) (b : Ambient ℚ H)
    (A : AbQuot G) (B : AbQuot H)
    {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

abbrev wk := (a.wingK P j).map (Raw.baseChange C.R.W.aAQ)

/-- Arithmetic columns for Fil of the kernel. -/
def kite : Inlet (color P j) A.Crest (a.filtration P j).X.rational :=
  (a.wk P j).inlet (echo P j a.A) (a.crest A)

@[reassoc]
lemma kite_wing (x) :
    (a.kite A P j).col x ≫ (a.wing P j).rational = (echo P j a.A).col (a.crest A x) :=
  (a.wk P j).inlet_i (echo_geo P j a.e) (a.crest_exact A).apply_apply_eq_zero x

lemma kite_full : (a.kite A P j).Full := by
  have y := echo_full P j a.A
  have s := (a.wk P j).coordinates (F := fun _ => a.kite A P j)
    y.free y.spans y.free _ _ (fun _ => a.kite_wing A P j)
    (fun _ => echo_geo P j a.e) (fun _ => a.crest_inj A) (fun _ => a.crest_exact A)
  exact ⟨s.1, s.2⟩

instance : Mono (a.wing P j).rational :=
  inferInstanceAs (Mono (a.wk P j).i)

lemma Carries.kite_nat [G.IsSplitSemiAV] [H.IsSplitSemiAV] {f : G ⟶ H} {d q}
    (h : a.Carries b P j f d q) (x) :
    (a.kite A P j).col x ≫ (filMap d).rational =
      (b.kite B P j).col (A.crestMap B f x) := by
  rw [← cancel_mono (b.wing P j).rational, Category.assoc, ← rat_comp, h.wing_nat A B,
    rat_comp, kite_wing_assoc, kite_wing, echo_geo, crest_compare]

/-- Rows for `kite`; test at Lie vectors for the dual of the abelian quotient. -/
def tug (v : A.A.dual.toGS.Lie) := (a.kite_full A P j).row (Dual.eval K _ v)

@[reassoc]
lemma kite_tug (x v) :
    (a.kite A P j).col x ≫ a.tug A P j v = (color P j).scalar (x v) :=
  (a.kite_full A P j).col_row ..

lemma tug_lip (v) :
    a.tug A P j ((a.lipMap A).lie v) = (a.wing P j).rational ≫ peal P j a.A v := by
  refine (a.kite_full A P j).ext fun x => ?_
  rw [kite_tug, kite_wing_assoc, echo_peal]; rfl

section
variable (C)

lemma shows_kite (x) : refines C (fun P => (a.kite A P j).col x) :=
  (shows_echo C j a.A (a.crest A x)).comp (a.shows_returnF C j).rational

lemma shows_tug (v) : refines C (fun P => a.tug A P j v) := by
  obtain ⟨w, rfl⟩ := a.lip_surj A v
  simp only [tug_lip]
  exact (a.shows_wing C j).rational.comp (shows_peal C j a.A w)

end

/-- Column compatibility under field enlargement. -/
lemma kite_enlarge {L : Type} [Field L] [NumberField L]
    (σ : K →ₐ[ℚ] L) (j : L →ₐ[ℚ] AlgebraicClosure ℚ) (x) :
    (a.kite A P (j.comp σ)).col x ≫ (a.joinF P σ j).rational =
      ((a.enlarge σ).kite (A.bc _) P j).col (A.crestBC _ x) := by
  rw [← cancel_mono ((a.enlarge σ).wing P j).rational, Category.assoc, ← rat_comp,
    joinF_wing, kite_wing, kite_wing, echo_col, echo_col]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← lieMapOver_lieExtend _ σ, crest_enlarge]
  rfl

namespace Playback
variable {P j} [G.IsSplitSemiAV] {L : Type} [Field L] [Algebra ℚ L]
  {D : Type*} [Category* D] [Preadditive D]
  {S : Sound L} {F : Raw C.R.W.AQ ⥤ D} [F.Additive]
  (r : Playback P j S F) (e : Roof S)

/-- Local reading. The row for v can be tested on any local column in the filtration.
Result: label action by the scalar from pairing a lift of v against the image in the AV.
Here v is a Lie vector of the dual abelian variety, and the local
column has period zero. -/
def KiteReading : Prop :=
  ∀ (σ : K →ₐ[ℚ] L) (v : A.A.dual.toGS.Lie) (y)
    (_ : S.period _ y = A.A.dual.toGS.lieBaseChange σ.toRingHom v)
    (x : (S.period (G.bc σ.toRingHom)).ker),
    (r.hush a σ).col x ≫ F.map (a.tug A P j v) =
      (r.tone σ).scalar (e.over A.A σ.toRingHom y (S.map (A.π.bc σ.toRingHom) x.val))

attribute [local instance_reducible] SplitK.map

lemma kiteReading (h : r.Tune a.A e) : r.KiteReading a A e := by
  intro σ v y hy x
  obtain ⟨w, z, rfl, hz, c⟩ := e.tester a A σ.toRingHom σ.comp_algebraMap _ _ hy
  rw [c]
  rw [tug_lip, wing, rat_comp, F.map_comp, F.map_comp, ← Category.assoc,
    ← Category.assoc]
  have g : a.πK.mapOver σ = a.π.bc (algebraMap ℚ L) := NatHom.baseChange_mapOver a.π σ
  rw [← g]
  exact h.read (r.fluteMap σ a.πK (r.fluteFrom σ a x)) w z hz

variable {r a} [F.Faithful] {complete : Prop}

/-- Uniqueness by the one-place prescription at any complete faithful reading. -/
lemma Strict.pane_eq (h : r.Strict a complete) (hc : complete) (u)
    {row : (a.quotient P j).rational ⟶ (Raw.unit C.R.A).rational}
    (test : ∀ σ x,
      (r.bell a σ).col x ≫ F.map (a.proj P j).rational ≫ F.map row =
        (r.tone σ).scalar (G.lieDualBC σ.toRingHom u (S.period _ x))) :
    row = a.pane P j u := by
  refine F.map_injective (h.key_spans hc fun σ z => ?_)
  obtain ⟨x, rfl⟩ := h.onto σ z
  rw [← h.proj, Category.assoc, Category.assoc, test, h.lie]

lemma Strict.tug_eq (h : r.Strict a complete) (hc : complete)
    (onto : ∀ σ : K →ₐ[ℚ] L,
      Function.Surjective (S.period (A.A.dual.toGS.bc σ.toRingHom)))
    (k : r.KiteReading a A e) (v)
    {row : (a.filtration P j).X.rational ⟶ (Raw.unit C.R.A).rational}
    (test : ∀ (σ : K →ₐ[ℚ] L) y, S.period _ y = A.A.dual.toGS.lieBaseChange σ.toRingHom v →
      ∀ x, (r.hush a σ).col x ≫ F.map row =
        (r.tone σ).scalar (e.over A.A σ.toRingHom y (S.map (A.π.bc _) x.val))) :
    row = a.tug A P j v := by
  refine F.map_injective (h.fil_spans hc fun σ x => ?_)
  obtain ⟨y, hy⟩ := onto σ (A.A.dual.toGS.lieBaseChange σ.toRingHom v)
  exact (test σ y hy x).trans (k σ v y hy x).symm

end Playback
end Ambient
end BSD.Common.GS

/-! ## Graded coordinates for semiabelian varieties -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open P4 Pool Log Module

variable {C : Context} (P : Pool C)
    {K : Type} [Field K] [NumberField K] (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

section Direct

variable {Y : GS ℚ} [Y.IsSplitSemiAV] (A : AbQuot Y) [A.T.IsSplitTorus]

lemma flat_lie (x) :
    ((flat K A).window P j).col (Y.lieExtend K x) ≫ ((flat K A).jKer P j).i.rational =
      (P.lie Y.emptyMotive).col x := by
  rw [window_i]
  exact sky_extend ..

lemma flat_lip :
    (flat K A).lipMap (A.bc _) = (A.A.dualBC _).hom := by
  have e : (flat K A).toA (A.bc _) = 𝟙 _ :=
    (A.bc (algebraMap ℚ K)).avMap_id
  erw [lipMap, e, AV.dualHom_id, Category.comp_id]

lemma flat_crest (x) :
    (flat K A).crest (A.bc _) (A.crestBC _ x) =
      A.A.dual.toGS.lieDualOver K x := by
  ext v
  have j' : (flat K A).lipMap (A.bc _) ≫ (A.A.dualBC _).inv = 𝟙 _ :=
    by rw [flat_lip]; exact Iso.hom_inv_id _
  change A.A.dual.toGS.lieDualOver K x
    (((flat K A).lipMap (A.bc _) ≫ (A.A.dualBC _).inv).lie v) = _
  rw [j', id_lie]; rfl

lemma flat_fil (x) :
    ((flat K A).kite (A.bc _) P j).col (A.crestBC _ x) ≫
      ((flat K A).wing P j).rational = (P.treble A.A).col x := by
  rw [kite_wing, flat_crest]
  exact echo_extend ..

end Direct

open Hodge

variable {G : GS K} [G.IsSplitSemiAV] (a : Ambient ℚ G) (A : AbQuot G)

/-- Both grades. The local Poincaré pairings determine the rows on the
filtration. Both coordinate maps are natural under homomorphisms,
including changes of presentation. For a finite list of rows and columns
a single denominator clears them simultaneously in all pools. -/
structure Duet (C : Context) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)
    (a : Ambient ℚ G) (A : AbQuot G) : Prop where
  lie (P : Pool C) : (a.window P j).Full
  fil (P : Pool C) : (a.kite A P j).Full
  complex_strict (P : Pool C) : (complex P j).Strict a True
  finite_strict (P : Pool C) {p : Nat.Primes} (L : Base p) : (ice L P j).Strict a (Split K L)
  complex_pair (P : Pool C) : (complex P j).KiteReading a A roofBetti
  finite_pair (P : Pool C) {p : Nat.Primes} (L : Base p) :
    (ice L P j).KiteReading a A (roofDR L)
  natural_lie {H : GS K} [H.IsSplitSemiAV] (b : Ambient ℚ H) (P : Pool C) (f : G ⟶ H) :
    a.Carries b P j f (a.walkD b P j f) (a.walkJ b P j f)
  natural_fil {H : GS K} [H.IsSplitSemiAV] (b : Ambient ℚ H) (B : AbQuot H)
      (P : Pool C) (f : G ⟶ H) (x) :
    (a.kite A P j).col x ≫ (a.walkF b P j f).rational =
      (b.kite B P j).col (A.crestMap B f x)
  lie_col x : refines C (fun P => (a.window P j).col x)
  lie_row u : refines C (fun P => a.pane P j u)
  fil_col x : refines C (fun P => (a.kite A P j).col x)
  fil_row v : refines C (fun P => a.tug A P j v)

variable (C)

theorem gradedCoordinates : Duet C j a A where
  lie P := a.window_full P j
  fil P := a.kite_full A P j
  complex_strict P := a.arch_strict P j
  finite_strict P _ L := a.ice_strict P j L
  complex_pair P := Playback.kiteReading _ _ _ _ (tune_betti P j _)
  finite_pair P _ L := Playback.kiteReading _ _ _ _ (tune_ice L P j _)
  natural_lie := fun _ _ => a.walks _ _ _
  natural_fil b _ P f _ := Carries.kite_nat _ _ _ _ _ _ (a.walks b P j f) _
  lie_col := a.shows_window C j
  lie_row := a.shows_pane C j
  fil_col := a.shows_kite A C j
  fil_row := a.shows_tug A C j

end Ambient
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
