module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AmbientDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.RealizationTorus


@[expose] public section
noncomputable section

/-! ## Abelian quotient and ambient paths -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

variable {K L : Type} [Field K] [Field L] {G H J : GS K}

/-- Presentation with abelian quotient. -/
structure AbQuot (G : GS K) where
  T : GS K
  [tor : T.IsTorus]
  A : AV K
  i : T ⟶ G
  π : G ⟶ A.toGS
  seq : SmoothExact i π

attribute [instance] AbQuot.tor

namespace AbQuot
variable (P : AbQuot G) (Q : AbQuot H) (R : AbQuot J)

instance : Mono P.i := P.seq.mono
instance : Epi P.π := P.seq.epi

def bc (σ : K →+* L) : AbQuot (G.bc σ) where
  T := P.T.bc σ
  A := P.A.bc σ
  i := P.i.bc σ
  π := P.π.bc σ
  seq := P.seq.bc σ

def avMap (f : G ⟶ H) : P.A.toGS ⟶ Q.A.toGS := P.seq.avMap Q.seq f

def torMap (f : G ⟶ H) : P.T ⟶ Q.T := P.seq.torusMap Q.seq f

@[reassoc]
lemma π_avMap (f : G ⟶ H) : P.π ≫ P.avMap Q f = f ≫ Q.π :=
  P.seq.comp_avMap Q.seq f

@[reassoc]
lemma torMap_i (f : G ⟶ H) : P.torMap Q f ≫ Q.i = P.i ≫ f :=
  P.seq.torusMap_comp_i Q.seq f

lemma avMap_comp (f : G ⟶ H) (g : H ⟶ J) :
    P.avMap R (f ≫ g) = P.avMap Q f ≫ Q.avMap R g :=
  P.seq.avMap_comp Q.seq R.seq f g

lemma avMap_id : P.avMap P (𝟙 _) = 𝟙 _ := P.seq.avMap_id

instance [h : G.IsSemiAV] : Nonempty (AbQuot G) := by
  obtain ⟨T, A, i, π, _, s⟩ := h.exists_extension
  exact ⟨⟨T, A, i, π, s⟩⟩

end AbQuot

namespace Ambient

variable {k : Type} [Field k] [Algebra k K]
  (a : Ambient k G) (P : AbQuot G)

abbrev aq : AbQuot a.Y := ⟨a.T, a.A, a.i, a.π, a.smoothExact⟩
abbrev aqK := a.aq.bc (algebraMap k K)
abbrev πK := a.π.bc (algebraMap k K)

/-- Identify the abelian quotient with the 1−e factor in the ambient's quotient. -/
def toA : P.A.toGS ⟶ a.A.toGS.bc (algebraMap k K) :=
  P.avMap a.aqK a.u

@[reassoc]
lemma π_toA : P.π ≫ a.toA P = a.u ≫ a.πK :=
  P.π_avMap a.aqK a.u

@[reassoc]
lemma u_e : a.u ≫ a.πK ≫ a.e = 0 :=
  hom_ext fun z _ => (a.exact z _).mpr ⟨_, rfl⟩

instance : Mono a.u := (mono_iff_app _).mpr a.injective

private lemma factors (f : H ⟶ a.Y.bc (algebraMap k K))
    (h : f ≫ a.πK ≫ a.e = 0) : ∃ g, g ≫ a.u = f := by
  have k : PtPullback a.u 0 (a.πK ≫ a.e) (0 : trivial K ⟶ _) :=
    { w := congrArg (forgetSpace K).map a.u_e
      ext r _ := a.injective _ r
      lift x _ j := by
        obtain ⟨y, rfl⟩ := (a.exact _ x).mp j
        exact ⟨y, rfl, rfl⟩ }
  obtain ⟨g, e, _⟩ := k.isPullback.exists_lift f 0 (by simpa using h)
  exact ⟨g, e⟩

@[reassoc]
lemma toA_e : a.toA P ≫ a.e = 0 := by
  rw [← cancel_epi P.π, π_toA_assoc, u_e, Limits.comp_zero]

open Limits

lemma has_fromA : ∃ r, a.toA P ≫ r = 𝟙 _ ∧ r ≫ a.toA P = 𝟙 _ - a.e := by
  let d := 𝟙 _ - a.e
  have dk : d ≫ a.e = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, a.idem, sub_self]
  have w := (fiberSquare a.πK d).isPullback.w
  have h := (a.smoothExact.bc (algebraMap k K)).pullback d
  have hp : Epi (fiberSnd a.πK d) := h.epi
  obtain ⟨f, u⟩ := a.factors (fiberFst a.πK d)
    (by rw [← Category.assoc, w, Category.assoc, dk, comp_zero])
  let r := h.avMap P.seq f
  have e : fiberSnd a.πK d ≫ r = f ≫ P.π := h.comp_avMap P.seq f
  refine ⟨r, ?_, ?_⟩
  · have l : a.u ≫ a.πK = (P.π ≫ a.toA P) ≫ d := by
      rw [π_toA]
      simp [d, a.u_e]
    obtain ⟨g, l₁, l₂⟩ := (fiberSquare _ _).isPullback.exists_lift _ _ l
    have j : g ≫ f = 𝟙 _ := by rw [← cancel_mono a.u, Category.assoc, u, l₁, Category.id_comp]
    rw [← cancel_epi P.π, ← Category.assoc, ← l₂, Category.assoc, e, ← Category.assoc, j,
      Category.id_comp, Category.comp_id]
  · rw [← cancel_epi (fiberSnd a.πK d), ← Category.assoc, e, Category.assoc, a.π_toA,
      ← Category.assoc, u, w]

def fromA : a.A.toGS.bc (algebraMap k K) ⟶ P.A.toGS := (a.has_fromA P).choose

@[reassoc]
lemma to_fromA : a.toA P ≫ a.fromA P = 𝟙 _ := (a.has_fromA P).choose_spec.1

@[reassoc]
lemma from_toA : a.fromA P ≫ a.toA P = 𝟙 _ - a.e := (a.has_fromA P).choose_spec.2

/-- Identification on the toric parts. -/
def toT : P.T ⟶ a.T.bc (algebraMap k K) := P.torMap a.aqK a.u

abbrev iK := a.i.bc (algebraMap k K)

@[reassoc]
lemma toT_i : a.toT P ≫ a.iK = P.i ≫ a.u := P.torMap_i a.aqK a.u

lemma mono_iK : Mono a.iK := (a.smoothExact.bc _).mono

instance : IsIso (a.toT P) := by
  obtain ⟨f, u⟩ := a.factors a.iK (by
    rw [← Category.assoc]
    have w : a.iK ≫ a.πK = 0 := a.aqK.seq.comp
    rw [w, zero_comp])
  obtain ⟨g, i⟩ := P.seq.fpqc.lift f (from_torus_zero _)
  refine ⟨g, ?_, ?_⟩
  · rw [← cancel_mono P.i, Category.assoc, i, ← cancel_mono a.u, Category.assoc, u, toT_i,
      Category.id_comp]
  · have := a.mono_iK
    rw [← cancel_mono a.iK, Category.assoc, toT_i, ← Category.assoc, i, u, Category.id_comp]

variable {P}

lemma lift_torus [G.IsSemiAV] (b : Ambient k G)
    (g : a.Y.bc (algebraMap k K) ⟶ b.Y.bc (algebraMap k K))
    (h : a.u ≫ g = b.u) :
    ∃ i, IsIso i ∧ a.iK ≫ g = i ≫ b.iK := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (AbQuot G))
  refine ⟨inv (a.toT P) ≫ b.toT P, inferInstance, ?_⟩
  rw [Category.assoc, toT_i, ← cancel_epi (a.toT P), IsIso.hom_inv_id_assoc, toT_i_assoc, h]

end Ambient
end BSD.Common.GS

/-! ## Filtration via the abelian quotient -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient

open P4 Pool Log Module

variable {K : Type} [Field K] [NumberField K]
  {G H : GS K} (a : Ambient ℚ G) (b : Ambient ℚ H)
  {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

section
variable {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]

/-- Geometric action on the filtration (direct groups). -/
def geoF (f : Y.HomOver Z K) : P.F Y.primary ⟶ P.F Z.primary := P.onF (geoD P j f)

@[reassoc]
lemma geoF_inc (f : Y.HomOver Z K) :
    geoF P j f ≫ P.incF _ = P.incF _ ≫ geoD P j f :=
  (geoD_filtered ..).inc

end

@[reassoc]
lemma sD_π : a.sD P ≫ geoD P j a.πK = 𝟙 _ := by
  rw [πK, geoD_base]
  exact (a.splitπ P).s_p

lemma iso_Fπ : IsIso (geoF P j a.πK) := by
  rw [geoF, πK, geoD_base, onF_mapD]
  apply P.isIso_mapF (⟨a.i.cof⟩ : a.T.primary ⟶ a.Y.primary) _ a.designated
  obtain ⟨n, ⟨e⟩⟩ := a.split.split
  exact (Coeff.DRWeights.trivial (.fin n)).twist.of_iso
    (splitTorus.cofIso _ ≪≫ cofIso e.symm)

@[reassoc]
private lemma inc_π_sD :
    P.incF _ ≫ geoD P j a.πK ≫ a.sD P = P.incF _ := by
  have := a.iso_Fπ P j
  have d : P.onF (a.sD P) ≫ geoF P j a.πK = 𝟙 _ := by
    rw [geoF, ← (a.sD_filtered P).compF, sD_π, onF_id]
  have e : geoF P j a.πK ≫ P.onF (a.sD P) = 𝟙 _ := by
    rw [← cancel_mono (geoF P j a.πK), Category.assoc, d, Category.comp_id, Category.id_comp]
  rw [← geoF_inc_assoc, ← (a.sD_filtered P).inc, ← Category.assoc, e, Category.id_comp]

def startF : (a.filtration P j).X ⟶ P.F a.Y.primary :=
  (a.filtration P j).i ≫ (a.dKer P j).i ≫ P.projF _

@[reassoc]
lemma startF_inc :
    a.startF P j ≫ P.incF _ = (a.filtration P j).i ≫ (a.dKer P j).i := by
  simpa only [startF, Category.assoc] using!
    (P.split a.Y.primary).factor_i ((a.filtration P j).i ≫ (a.dKer P j).i)
      (by rw [Category.assoc, ← proj_i, SplitK.zero_assoc, Limits.zero_comp])

/-- Embedding of ambient-kernel Fil into Fil of the ambient AV. -/
def wing : (a.filtration P j).X ⟶ P.F a.A.toGS.primary :=
  a.startF P j ≫ geoF P j a.πK

@[reassoc]
lemma wing_inc :
    a.wing P j ≫ P.incF _ = (a.filtration P j).i ≫ (a.dKer P j).i ≫ geoD P j a.πK := by
  rw [wing, Category.assoc, geoF_inc, startF_inc_assoc]

def returnF : P.F a.A.toGS.primary ⟶ (a.filtration P j).X :=
  P.incF _ ≫ a.sD P ≫ (a.dKer P j).p ≫ (a.filtration P j).p

@[reassoc]
lemma wing_return : a.wing P j ≫ a.returnF P j = 𝟙 _ := by
  rw [returnF, wing, Category.assoc, geoF_inc_assoc, inc_π_sD_assoc, startF_inc_assoc,
    SplitK.ip_assoc, SplitK.ip]

@[reassoc]
private lemma return_in :
    a.returnF P j ≫ (a.filtration P j).i =
      P.incF _ ≫ a.sD P ≫ (a.dKer P j).p := by
  simpa only [returnF, Category.assoc] using
    (a.filtration P j).factor (f := P.incF _ ≫ a.sD P ≫ (a.dKer P j).p) (by
      rw [Category.assoc, Category.assoc, p_proj, ← Category.assoc (a.sD P),
        ← Category.assoc, a.sD_filtered, Limits.zero_comp])

@[reassoc]
lemma return_wing :
    a.returnF P j ≫ a.wing P j = 𝟙 _ - geoF P j a.e := by
  rw [← cancel_mono (P.incF _), Preadditive.sub_comp, Category.id_comp, geoF_inc, Category.assoc,
    wing_inc, return_in_assoc, ← Category.assoc (a.dKer P j).p, (a.dKer P j).proj]
  have s : (a.dKer P j).s = a.sD P := rfl
  rw [s, Preadditive.sub_comp, Category.id_comp, Category.assoc, sD_π, Category.comp_id,
    Preadditive.comp_sub, sD_π]
  have q : geoD P j a.q = geoD P j a.πK ≫ geoD P j a.e := geoD_comp ..
  rw [q, sD_π_assoc, Preadditive.comp_sub, Category.comp_id]

/-- Fil of ambient kernel as split kernel in Fil of ambient AV. -/
def wingK : SplitK (geoF P j a.e) where
  X := (a.filtration P j).X
  i := a.wing P j
  p := a.returnF P j
  s := 𝟙 _
  ip := a.wing_return P j
  zero := by
    rw [← cancel_mono (P.incF _), Category.assoc, geoF_inc, wing_inc_assoc, ← geoD_comp]
    change _ ≫ (a.dKer P j).i ≫ geoD P j a.q = _
    rw [SplitK.zero, Limits.comp_zero, Limits.zero_comp]
  proj := by rw [return_wing, Category.comp_id]

variable (C)

lemma shows_wing : Shows C (fun P => a.wing P j) :=
  ((a.shown_filtration j).i.comp ((a.shown_dKer C j).i.comp (shows_projF C _))).comp
    (shows_onF (shows_dmap C _ _ _))

lemma shows_returnF : Shows C (fun P => a.returnF P j) :=
  (shows_incF C _).comp (a.s_shows.comp
    ((a.shown_dKer C j).p.comp (a.shown_filtration j).p))

variable {C}

section
variable {V : GS ℚ} [V.IsSplitSemiAV]

omit [V.IsSplitSemiAV] in
lemma local_bridge {f : G ⟶ H} (g : a.Y.HomOver V K) (h : b.Y.HomOver V K)
    (he : a.u ≫ g = f ≫ b.u ≫ h)
    {L : Type} [Field L] (t : K →+* L) {d : ℚ →+* L} (e : t.comp (algebraMap ℚ K) = d) :
    a.uConj t e ≫ g.bcMap t e = f.bc t ≫ b.uConj t e ≫ h.bcMap t e := by
  subst d
  exact congrArg (fun u => u.bc t) he

variable {a b P j} [G.IsSplitSemiAV] [H.IsSplitSemiAV]
    {f : G ⟶ H} {d q}

lemma Carries.bridge (c : a.Carries b P j f d q)
    (g : a.Y.HomOver V K) (h : b.Y.HomOver V K) (he : a.u ≫ g = f ≫ b.u ≫ h) :
    (a.dKer P j).i ≫ geoD P j g = d ≫ (b.dKer P j).i ≫ geoD P j h := by
  apply arch_detect
  intro σ x
  let r := complex P j
  have s : (r.bell a σ).col x ≫ (Raw.baseChange C.R.W.archAQ).map d.rational =
      (r.bell b σ).col (betti.map (f.bc _) x) := c.arch σ x
  change (r.bell a σ).col x ≫
    (Raw.baseChange C.R.W.archAQ).map ((a.dKer P j).i ≫ geoD P j g).rational =
    _ ≫ (Raw.baseChange C.R.W.archAQ).map (d ≫ (b.dKer P j).i ≫ geoD P j h).rational
  rw [rat_comp, rat_comp, rat_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  rw [← Category.assoc _ ((Raw.baseChange _).map d.rational), s,
    Playback.bell_i_assoc, Playback.bell_i_assoc,
    Playback.geo, Playback.geo, ← Sound.comp, ← Sound.comp, ← Sound.comp]
  have e : a.enter σ ≫ g.mapOver σ = f.bc _ ≫ b.enter σ ≫ h.mapOver σ :=
    local_bridge a b g h he _ σ.comp_algebraMap
  rw [e]
end

variable (A : AbQuot G) (B : AbQuot H)

/-- Transfer map on abelian quotients to map on the ambient quotients
(using zero on the discarded factors). -/
def compareA (f : G ⟶ H) : a.A.toGS.HomOver b.A.toGS K :=
  a.fromA A ≫ A.avMap B f ≫ b.toA B

@[reassoc]
lemma to_compareA (f : G ⟶ H) :
    a.toA A ≫ a.compareA b A B f = A.avMap B f ≫ b.toA B := by
  rw [compareA, to_fromA_assoc]

@[reassoc]
lemma u_compareA (f : G ⟶ H) :
    a.u ≫ a.πK ≫ a.compareA b A B f = f ≫ b.u ≫ b.πK := by
  rw [← a.π_toA_assoc A, to_compareA, A.π_avMap_assoc, b.π_toA]

variable {a b P j}

/-- For filtered d, its restriction to Fil (here defined generally using retraction). -/
def filMap (d : a.homology P j ⟶ b.homology P j) :
    (a.filtration P j).X ⟶ (b.filtration P j).X :=
  (a.filtration P j).i ≫ d ≫ (b.filtration P j).p

lemma shows_filMap {d : ∀ P : Pool C, a.homology P j ⟶ b.homology P j}
    (hd : Shows C d) : Shows C (fun P => filMap (d P)) :=
  (a.shown_filtration j).i.comp (hd.comp (b.shown_filtration j).p)

variable [G.IsSplitSemiAV] [H.IsSplitSemiAV] {f : G ⟶ H} {d q}

@[reassoc]
lemma Carries.fil_i (c : a.Carries b P j f d q) :
    filMap d ≫ (b.filtration P j).i = (a.filtration P j).i ≫ d := by
  rw [filMap, ← Category.assoc, Category.assoc]
  exact (b.filtration P j).factor
    (by rw [Category.assoc, c.proj, SplitK.zero_assoc, Limits.zero_comp])

lemma Carries.wing_nat (c : a.Carries b P j f d q) :
    filMap d ≫ b.wing P j = a.wing P j ≫ geoF P j (a.compareA b A B f) := by
  rw [← cancel_mono (P.incF _), Category.assoc, Category.assoc, geoF_inc, wing_inc, wing_inc_assoc,
    c.fil_i_assoc, ← geoD_comp, c.bridge _ _ (u_compareA _ _ A B f)]

end Ambient
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
