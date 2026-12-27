module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.Limits


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category HomologicalComplex _root_.CochainComplex CochainComplex
namespace BSD.P4.Trine

attribute [local instance] Abelian.hasFiniteBiproducts
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

structure Splice (M : Trine C) (V : C) where
  G : C
  S : C
  K : C
  L : C
  gx : G ⟶ M.X
  gs : G ⟶ S
  sb : S ⟶ M.B
  sections : Seam gx gs M.i (-sb)
  ks : K ⟶ S
  sl : S ⟶ L
  nl : M.N ⟶ L
  bands : Seam ks (0 : K ⟶ M.N) sl nl
  gl : G ⟶ L
  gr : G ⟶ M.R
  lv : L ⟶ V
  rv : M.R ⟶ V
  port : Seam gl gr lv rv
  gl_eq : gl = gs ≫ sl + gx ≫ M.j ≫ nl
  gr_eq : gr = gx ≫ M.k

variable {M : Trine C} {V : C}

abbrev pocket (M : Trine C) := cokernel M.f

def Hom.pocket {M N : Trine C} (a : Hom M N) : M.pocket ⟶ N.pocket :=
  cokernel.map _ _ _ _ a.w

@[reassoc]
lemma Hom.π_pocket {M N : Trine C} (a : Hom M N) :
    cokernel.π M.f ≫ a.pocket = a.loc ≫ cokernel.π N.f :=
  cokernel.π_desc ..

namespace Splice

variable (P : M.Splice V)


abbrev pane : Trine C :=
  ⟨P.G, P.S, M.N, M.R, P.gs, P.gx ≫ M.j, P.gr⟩

def into : P.pane.Hom M where
  X := P.gx
  B := P.sb
  N := 𝟙 _
  R := 𝟙 _
  wi := by simpa using P.sections.wi.symm
  wj := comp_id _
  wk := (comp_id _).trans P.gr_eq

def sProjection : P.pane.Loc ⟶ M.pocket :=
  P.into.loc ≫ cokernel.π M.f

/-- Completion. -/
def complete : P.pane.Loc ⟶ P.L ⊞ M.R :=
  biprod.desc (P.sl ≫ biprod.inl)
    (biprod.desc (P.nl ≫ biprod.inl) biprod.inr)

@[reassoc]
lemma f_complete : P.pane.f ≫ P.complete = biprod.lift P.gl P.gr := by
  rw [f, complete, biprod.lift_desc, biprod.lift_desc]
  ext <;> simp [pane, P.gl_eq]

private lemma pane_mono : Mono P.pane.f := by
  have : Mono (P.pane.f ≫ P.complete) := by rw [f_complete]; exact P.port.ses.mono
  exact mono_of_mono _ P.complete

open SharedCat.FM

private lemma fromSeam {G X S B Y : C} {gx : G ⟶ X} {gs : G ⟶ S}
    {i : X ⟶ B} {sb : S ⟶ B} {t : X ⟶ Y}
    (sec : Seam gx gs i (-sb)) (bound : Mono (biprod.lift gs (gx ≫ t))) :
    Mono (biprod.lift i t) := by
  rw [SharedCat.FM.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, hg⟩ := ((shortExact_mk_iff ..).mp sec.ses.shortExact).2.1
    (biPair x 0) (by simpa using congrArg (ap biprod.fst) hx)
  have e : ap gx g = x := by simpa using congrArg (ap biprod.fst) hg
  have : g = 0 := injective_ap (biprod.lift gs (gx ≫ t)) (by
    apply biprod_ext
    · simpa using congrArg (ap biprod.snd) hg
    · simpa [e] using congrArg (ap biprod.snd) hx)
  rw [← e, this, map_zero]

private lemma seamPadded {G X S B Y Z : C} {gx : G ⟶ X} {gs : G ⟶ S}
    {i : X ⟶ B} {sb : S ⟶ B} {t : X ⟶ Y} {π : (B ⊞ Y) ⟶ Z}
    (sec : Seam gx gs i (-sb))
    (bound : Mono (biprod.lift gs (gx ≫ t))) (bundle : IsSES (biprod.lift i t) π) :
    IsSES (biprod.lift gs (gx ≫ t)) (biprod.map sb (𝟙 Y) ≫ π) := by
  have sq : biprod.lift gs (gx ≫ t) ≫ biprod.map sb (𝟙 Y) = gx ≫ biprod.lift i t := by
    ext
    · simpa using sec.wi.symm
    · simp
  have zero : biprod.lift gs (gx ≫ t) ≫ biprod.map sb (𝟙 Y) ≫ π = 0 := by
    rw [← assoc, sq, assoc, bundle.zero, comp_zero]
  obtain ⟨_, bx, bs⟩ := (shortExact_mk_iff ..).mp bundle.shortExact
  obtain ⟨_, sx, ss⟩ := (shortExact_mk_iff ..).mp sec.ses.shortExact
  refine ((shortExact_mk_iff _ _ zero).mpr ⟨injective_ap _, ?_, ?_⟩).ses
  · intro z hz
    obtain ⟨x, hx⟩ := bx _ (by rw [← ap_comp]; exact hz)
    obtain ⟨g, hg⟩ := sx (biPair x (ap biprod.fst z)) (by
      simpa [← sub_eq_add_neg, sub_eq_zero] using congrArg (ap biprod.fst) hx)
    refine ⟨g, biprod_ext ?_ ?_⟩
    · simpa using congrArg (ap biprod.snd) hg
    · have gx' : ap gx g = x := by simpa using congrArg (ap biprod.fst) hg
      simpa [gx'] using congrArg (ap biprod.snd) hx
  · intro z
    obtain ⟨u, rfl⟩ := bs z
    obtain ⟨v, hv⟩ := ss (ap biprod.fst u)
    obtain ⟨x, s, rfl⟩ := biPair_surjective v
    simp at hv
    refine ⟨biPair (-s) (ap biprod.snd u - ap t x), ?_⟩
    rw [ap_comp]
    suffices ap (biprod.map sb (𝟙 Y)) (biPair (-s) (ap biprod.snd u - ap t x)) =
        u - ap (biprod.lift i t) x by
      rw [this, map_sub, ← ap_comp, bundle.zero]; simp
    apply biprod_ext
    · simp [← hv]
    · simp

private lemma pane_f : P.pane.f = biprod.lift P.gs (P.gx ≫ biprod.lift M.j M.k) := by
  ext <;> simp [pane, f, P.gr_eq]

include P in
lemma bundled : IsSES M.f (cokernel.π M.f) := by
  have : Mono M.f := fromSeam P.sections (P.pane_f ▸ P.pane_mono)
  exact IsSES.cokernel _

/-- Same cokernel for the bounded-below version. -/
lemma bounded : IsSES P.pane.f P.sProjection := by
  rw [pane_f]
  convert seamPadded P.sections (P.pane_f ▸ P.pane_mono) P.bundled using 2
  ext <;> simp [sProjection, Hom.loc, into]

/-- The completion comparison on vertical cokernels. -/
def release : M.pocket ⟶ V :=
  P.bounded.desc (P.complete ≫ biprod.desc P.lv P.rv) (by
    rw [P.f_complete_assoc, P.port.ses.zero])

@[reassoc]
lemma projection_release :
    P.sProjection ≫ P.release = P.complete ≫ biprod.desc P.lv P.rv :=
  P.bounded.g_desc ..

def admitK : P.K ⟶ M.pocket :=
  (P.ks ≫ P.pane.ιB) ≫ P.sProjection

private lemma finish {G K A U B W : C}
    {f : G ⟶ A} {x : A ⟶ U} {g : G ⟶ B} {y : B ⟶ W}
    {k : K ⟶ A} {u : A ⟶ B} {r : U ⟶ W}
    (p : IsSES f x) (q : IsSES g y) (h : IsSES k u)
    (i : f ≫ u = g) (e : x ≫ r = u ≫ y) : IsSES (k ≫ x) r := by
  have zero : (k ≫ x) ≫ r = 0 := by rw [assoc, e, ← assoc, h.zero, zero_comp]
  obtain ⟨_,pe,ps⟩ := (shortExact_mk_iff ..).mp p.shortExact
  obtain ⟨qi,qe,qs⟩ := (shortExact_mk_iff ..).mp q.shortExact
  obtain ⟨hi,he,hs⟩ := (shortExact_mk_iff ..).mp h.shortExact
  refine ((shortExact_mk_iff _ _ zero).mpr ⟨?_, ?_, ?_⟩).ses
  · rw [injective_iff_map_eq_zero]
    intro a ha
    rw [ap_comp] at ha
    obtain ⟨b,hb⟩ := pe _ ha
    have : b = 0 := qi (by rw [← i, ap_comp, hb, ← ap_comp, h.zero]; simp)
    exact hi (by rw [← hb, this]; simp)
  · intro a ha
    obtain ⟨b,rfl⟩ := ps a
    rw [← ap_comp, e, ap_comp] at ha
    obtain ⟨c,hc⟩ := qe _ ha
    obtain ⟨d,hd⟩ := he (b - ap f c) (by rw [map_sub, ← ap_comp, i, hc, sub_self])
    refine ⟨d, ?_⟩
    rw [ap_comp, hd, map_sub, ← ap_comp, p.zero]; simp
  · intro a
    obtain ⟨b,rfl⟩ := qs a
    obtain ⟨c,rfl⟩ := hs b
    rw [← ap_comp, ← e, ap_comp]
    exact ⟨_, rfl⟩

private lemma complete_ses : IsSES (P.ks ≫ P.pane.ιB) P.complete := by
  have zero : (P.ks ≫ P.pane.ιB) ≫ P.complete = 0 := by
    have h : P.ks ≫ P.sl = 0 := by simpa using P.bands.wi
    simp [ιB, complete, reassoc_of% h]
  obtain ⟨bi,be,bs⟩ := (shortExact_mk_iff ..).mp P.bands.ses.shortExact
  refine ((shortExact_mk_iff _ _ zero).mpr ⟨?_, ?_, ?_⟩).ses
  · intro a b h
    apply bi
    apply biprod_ext
    · simpa [ιB] using congrArg (ap biprod.fst) h
    · simp
  · intro a h
    obtain ⟨s,n,rfl⟩ := biPair_surjective a
    obtain ⟨n,r,rfl⟩ := biPair_surjective n
    obtain ⟨k,hk⟩ := be (biPair s n) (by
      simpa [complete] using congrArg (ap biprod.fst) h)
    refine ⟨k, biprod_ext ?_ (biprod_ext ?_ ?_)⟩
    · simpa [ιB] using congrArg (ap biprod.fst) hk
    · simpa [ιB] using congrArg (ap biprod.snd) hk
    · simpa [complete, ιB] using congrArg (ap biprod.snd) h.symm
  · intro a
    obtain ⟨l,r,rfl⟩ := biPair_surjective a
    obtain ⟨sn,rfl⟩ := bs l
    refine ⟨biPair (ap biprod.fst sn) (biPair (ap biprod.snd sn) r), ?_⟩
    apply biprod_ext <;> simp [complete]

lemma pockets : IsSES P.admitK P.release :=
  finish P.bounded P.port.ses P.complete_ses P.f_complete P.projection_release

section Nat
variable {M' : Trine C} {V' : C} (Q : Splice M' V')

/-- Compatibility hypotheses, keeping only maps on S, L and the port. -/
structure Accept (a : Hom M M') (v : V ⟶ V') (s : P.S ⟶ Q.S) (l : P.L ⟶ Q.L) : Prop where
  sb : P.sb ≫ a.B = s ≫ Q.sb
  sl : P.sl ≫ l = s ≫ Q.sl
  nl : P.nl ≫ l = a.N ≫ Q.nl
  lv : P.lv ≫ v = l ≫ Q.lv
  rv : P.rv ≫ v = a.R ≫ Q.rv

attribute [reassoc] Accept.sb Accept.sl Accept.nl Accept.lv Accept.rv

variable {P Q} {a : Hom M M'} {v : V ⟶ V'} {s : P.S ⟶ Q.S} {l : P.L ⟶ Q.L}
    (h : P.Accept Q a v s l)

include h in
lemma Accept.release : P.release ≫ v = a.pocket ≫ Q.release := by
  have := P.bounded.epi
  let m : P.pane.Loc ⟶ Q.pane.Loc := biprod.map s (biprod.map a.N a.R)
  have step : P.into.loc ≫ a.loc = m ≫ Q.into.loc := by
    ext <;> simp [Hom.loc, into, m, h.sb_assoc]
  have piece : P.sProjection ≫ a.pocket = m ≫ Q.sProjection := by
    rw [sProjection, assoc, a.π_pocket, ← assoc, step, assoc]
    rfl
  rw [← cancel_epi P.sProjection, P.projection_release_assoc,
    ← assoc P.sProjection, piece, assoc, Q.projection_release]
  ext <;> simp [complete, h.sl_assoc, h.nl_assoc, h.lv, h.rv, m]

end Nat
end Splice

attribute [local instance_reducible] Trine.post

section

variable (M) (F : C ⥤ D) [F.Additive]

def mesh : (M.post F).Loc ≅ F.obj M.Loc where
  hom := biprod.desc (F.map M.ιB) (biprod.desc (F.map M.ιN) (F.map M.ιR))
  inv := biprod.lift (F.map M.πB) (biprod.lift (F.map M.πN) (F.map M.πR))
  hom_inv_id := by ext <;> simp [post, ← Functor.map_comp]
  inv_hom_id := by
    simp only [post, biprod.lift_desc, ← F.map_comp, ← F.map_add]
    rw [← add_assoc, M.total, F.map_id]

@[reassoc]
lemma f_mesh : (M.post F).f ≫ (M.mesh F).hom = F.map M.f := by
  rw [← Iso.eq_comp_inv]
  apply (M.post F).ext <;>
    simp [mesh, πB, πN, πR, post, f, ← Functor.map_comp]

@[reassoc]
lemma b_mesh : (M.post F).ιB ≫ (M.mesh F).hom = F.map M.ιB := by
  simp [mesh, post, ιB]

@[reassoc]
lemma n_mesh : (M.post F).ιN ≫ (M.mesh F).hom = F.map M.ιN := by
  simp [mesh, post, ιN]

@[reassoc]
lemma mesh_nat {N : Trine C} (a : Hom M N) :
    (M.mesh F).hom ≫ F.map a.loc = (a.post F).loc ≫ (N.mesh F).hom := by
  ext <;> simp [mesh, post, Hom.post, Hom.loc, ιB, ιN, ιR, ← Functor.map_comp]

end

open mappingCone

section

-- Apply a cochain functor to the pocket calculation,
-- comparing bundled cone in one step to vertical cokernel.

variable (M) (F : C ⥤ CochainComplex D ℤ) [F.Additive]

abbrev pocketComplex : ShortComplex (CochainComplex D ℤ) :=
  ShortComplex.mk (M.post F).f ((M.mesh F).hom ≫ F.map (cokernel.π M.f))
    (by rw [f_mesh_assoc, ← F.map_comp, cokernel.condition, F.map_zero])

def project : (M.post F).cone ⟶ F.obj M.pocket :=
  descShortComplex (M.pocketComplex F)

lemma project_quasi [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : IsSES M.f (cokernel.π M.f)) : QuasiIso (M.project F) := by
  have h' : IsSES (M.pocketComplex F).f (M.pocketComplex F).g :=
    (h.map F).of_iso (Iso.refl _) (M.mesh F).symm (Iso.refl _)
      (by simp [pocketComplex, ← f_mesh]) (by simp [pocketComplex])
  exact quasiIso_descShortComplex h'.shortExact

@[reassoc]
lemma project_nat {N : Trine C} (a : Hom M N) :
    (a.post F).map ≫ N.project F = M.project F ≫ F.map a.pocket := by
  have sq : (M.mesh F).hom ≫ F.map (cokernel.π M.f) ≫ F.map a.pocket =
      (a.post F).loc ≫ (N.mesh F).hom ≫ F.map (cokernel.π N.f) := by
    rw [← F.map_comp, a.π_pocket, F.map_comp, mesh_nat_assoc]
  rw [← assoc] at sq
  exact map_descShortComplex (S₁ := M.pocketComplex F) (S₂ := N.pocketComplex F)
    ⟨_, _, _, (a.post F).w.symm, sq.symm⟩

variable {M F}

namespace Splice

variable (P : Splice M V)

def stitch (F : C ⥤ CochainComplex D ℤ) [F.Additive] :
    (M.post F).cone ⟶ F.obj V :=
  M.project F ≫ F.map P.release

lemma Accept.stitch {N : Trine C} {V' : C} {P : Splice M V} {Q : Splice N V'}
    {a : M.Hom N} {v : V ⟶ V'} {s l} (h : P.Accept Q a v s l)
    (F : C ⥤ CochainComplex D ℤ) [F.Additive] :
    (a.post F).map ≫ Q.stitch F = P.stitch F ≫ F.map v := by
  rw [Splice.stitch, Splice.stitch, project_nat_assoc, assoc,
    ← F.map_comp, ← F.map_comp, h.release]

theorem quasi [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : QuasiIso (F.map P.release)) : QuasiIso (P.stitch F) := by
  have := M.project_quasi F P.bundled
  unfold stitch
  infer_instance

@[reassoc]
lemma inr_stitch :
    inr (M.post F).f ≫ P.stitch F =
      (M.mesh F).hom ≫ F.map (cokernel.π M.f ≫ P.release) := by
  have w : inr (M.post F).f ≫ M.project F =
      (M.mesh F).hom ≫ F.map (cokernel.π M.f) :=
    inr_descShortComplex (M.pocketComplex F)
  rw [stitch, ← assoc, w, F.map_comp, assoc]

private lemma sb_eq :
    P.sb ≫ M.ιB ≫ cokernel.π M.f ≫ P.release = P.sl ≫ P.lv := by
  have t := P.pane.ιB ≫= P.projection_release
  simpa [ιB, sProjection, into, Hom.loc, complete] using t

private lemma n_eq :
    M.ιN ≫ cokernel.π M.f ≫ P.release = P.nl ≫ P.lv := by
  have t := P.pane.ιN ≫= P.projection_release
  simpa [ιN, sProjection, into, Hom.loc, complete] using t

set_option backward.isDefEq.respectTransparency false in
lemma cycle_stitch_lift {A : D} (h : (M.post F).Leaf A)
    (u : A ⟶ (F.obj P.S).X 1) (hu : u ≫ (F.map P.sb).f 1 = h.lB) :
    h.cycle ≫ (P.stitch F).f 1 =
      -((u ≫ (F.map P.sl).f 1 + h.γ ≫ (F.map P.nl).f 1) ≫ (F.map P.lv).f 1) := by
  have e :
      h.cycle = (-(h.lB ≫ (M.post F).ιB.f 1 + h.γ ≫ (M.post F).ιN.f 1)) ≫
        (inr (M.post F).f).f 1 := by
    simp [Leaf.cycle, wheel, liftX]
    exact add_comm _ _
  rw [e, assoc, ← comp_f, inr_stitch, ← hu]
  simp [← comp_f, ← Functor.map_comp, b_mesh_assoc, n_mesh_assoc, P.sb_eq, P.n_eq]

end Splice
end
end BSD.P4.Trine

end OAI.NumberTheory.BirchSwinnertonDyer
