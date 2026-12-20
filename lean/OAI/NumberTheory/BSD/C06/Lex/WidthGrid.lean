module

public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.AG.Pos.PDDOrder
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.AG.FMat.PDLift

/-!
# Grid sites; transformations

* `IsGrid.stable_tagLine`, `.site_tagLine`, `.cogen`, `.positive_all`
  (backward stable); `F.exact_of_grid`.
* Cogeneration by all tags or by any cofinal family of widths.
* `Good.add_pdd`, `Good.add_pd`, `F.goodPD_of_diagonal`.
* `LexMod.Hom.grid_ext`, `.ofGrid`, `.ofGrid_eval` etc for
  constructing morphisms by grid-level data; similarly `Iso`;
  more general probe widths.
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG

open scoped ComplexOrder

variable {E : Geo} {J : Scope} {W V : Width} {D : Set Width} {C : Stage}

abbrev widthSetup (E : Geo) (J : Scope) :=
  stage.setup E Kalg true J

abbrev tagProbes (E : Geo) (J : Scope) (D : Set Width) :
    D → (widthChart E J).Obj :=
  fun W => .ofTag W.val

section

variable [stage.GradeAPI]

theorem hasWidth_setup (E : Geo) (i : ↥J) :
    HasWidth ((widthSetup E J).d i) (2 • i.val.sq) := by
  rw [widthSetup, stage.setup_d]
  exact (HasWidth.coord E true i.property).nsmul 2

theorem rel_tag_step (E : Geo) (W : Width) (i : ↥J) :
    stage.Rel (tagLine E J W + (widthSetup E J).d i)
      (tagLine E J (W + 2 • i.val.sq)) := by
  refine ((hasWidth_tagLine E J W).add (hasWidth_setup E i)).related ?_
  have h := hasWidth_tagLine E J (W + 2 • i.val.sq)
  rw [roundWidth_add _ (.step i.property)] at h
  exact h

theorem rel_tag_step_back (E : Geo) (W : Width) (i : ↥J) :
    stage.Rel (tagLine E J W - (widthSetup E J).d i)
      (tagLine E J (W - 2 • i.val.sq)) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine ((hasWidth_tagLine E J W).add (hasWidth_setup E i).neg).related ?_
  have h := hasWidth_tagLine E J (W + -(2 • i.val.sq))
  rw [roundWidth_add _ (GoodWidthIn.step i.property).neg] at h
  exact h

theorem IsGrid.stable_tagLine (h : IsGrid J D) (E : Geo) :
    (widthSetup E J).Stable (fun W : D => tagLine E J W) where
  nonempty := h.nonempty.to_subtype
  add W i := ⟨⟨_, h.step W.property i.property⟩, ⟨(rel_tag_step E W i).iso⟩⟩

variable [stage.SetupAPI]

theorem IsGrid.site_tagLine (h : IsGrid J D) (E : Geo) :
    (widthSetup E J).IsSite (fun W : D => tagLine E J W) :=
  stage.setup_good E Kalg true J _ (h.stable_tagLine E)

theorem IsGrid.cogen (h : IsGrid J D) (E : Geo) :
    LexMod.Cogen (tagProbes E J D) :=
  (h.site_tagLine E).embed

theorem LexMod.cogen_tags (E : Geo) (J : Scope) :
    Cogen (widthTag E J) :=
  Cogen.of_subfamily _ ((IsGrid.all J).cogen E)

theorem IsGrid.positive_all (h : IsGrid J D)
    (back : ∀ W ∈ D, ∀ i ∈ J, W - 2 • i.sq ∈ D)
    (A : VB (stage E Kalg true J)) :
    A.Positive (fun W : D => tagLine E J W) :=
  (h.site_tagLine E).all
    (fun W i => ⟨⟨_, back _ W.property _ i.property⟩, ⟨(rel_tag_step_back E W i).iso⟩⟩)
    A

namespace LexMod

variable [LexSiteAPI] (F : LexMod (widthChart E J) C)

theorem exact_of_grid (h : IsGrid J D)
    (back : ∀ W ∈ D, ∀ i ∈ J, W - 2 • i.sq ∈ D)
    (ha : ∀ W ∈ D, F.IsAcyclic W) :
    F.Exact :=
  fun A => F.acyclic_positive (fun W => ha _ W.property) (h.positive_all back A)

theorem exact_of_width (h : ∀ W, GoodWidthIn J W → F.IsAcyclic W) : F.Exact :=
  F.exact_of_grid (.all J) (fun _ hw _ hi => GoodWidthIn.sub hw (.step hi)) h

theorem exact_of_good (h : ∀ W, GoodWidthIn J W → F.Good W) : F.Exact :=
  F.exact_of_width fun W hw => (h W hw).isAcyclic

end LexMod
end

/-! ## Cofinal cogeneration -/

private theorem embed_of_generated {X : Space} {L M : Line X}
    (h : (M-L).Generated) :
    ∃ (n : ℕ) (f : L.vb ⟶ᵥ VB.pi (fun _ : Fin n => M.vb)), f.Inj := by
  obtain ⟨n, s, hs, hc⟩ := h.sections
  refine ⟨n, .pi (fun i => Line.hom (hs i)), ?_⟩
  intro p x y e
  obtain ⟨i, hi⟩ := hc p
  rw [VB.Hom.pi_fiber, VB.Hom.pi_fiber] at e
  have he := congrFun (congrFun ((VB.piFiber _ p).symm.injective e) i) ()
  rw [VB.Hom.fiber_scalar, VB.Hom.fiber_scalar, Line.hom_scalar] at he
  exact funext fun _ => hi.mul_right_inj.mp he

variable {I : Type*}

section

variable [stage.PDDAPI]

theorem generated_widthLine (E : Geo) (hw : GoodWidthIn J W) (hn : 0 ≤ W) :
    (widthLine E J W).Generated :=
  stage.generated_line E Kalg.I hw (.inl Kalg.I_sq) hn

variable [stage.GradeAPI]

theorem generated_tagLine_sub (E : Geo) (hw : GoodWidthIn J W) (hv : GoodWidthIn J V)
    (hle : W ≤ V) :
    (tagLine E J V - tagLine E J W).Generated :=
  (generated_widthLine E (hv.sub hw) (sub_nonneg.mpr hle)).iso
    ((hv.hasWidth_tag E).sub (hw.hasWidth_tag E)).rel.symm.iso

variable [stage.SetupAPI]

namespace LexMod

theorem cogen_of_cofinal (E : Geo) (J : Scope) (w : I → Width)
    (hc : ∀ W, GoodWidthIn J W → ∃ i, GoodWidthIn J (w i) ∧ W ≤ w i) :
    Cogen (fun i => widthTag E J (w i)) := by
  refine VB.Cogen.trans ((IsGrid.all J).cogen E) ?_
  intro W
  obtain ⟨i, hi, hl⟩ := hc W.val W.property
  exact ⟨i, embed_of_generated (generated_tagLine_sub E W.property hi hl)⟩

theorem cogen_cofinal (E : Geo) (J : Scope) (w : I → Width)
    (hw : ∀ i, GoodWidthIn J (w i))
    (hc : ∀ W, GoodWidthIn J W → ∃ i, W ≤ w i) :
    Cogen (fun i => widthTag E J (w i)) :=
  cogen_of_cofinal E J w fun W h => (hc W h).imp fun i hi => ⟨hw i, hi⟩

end LexMod
end

/-! ## PDD increments -/

section

variable [stage.GradeAPI] [stage.PDDAPI]

theorem positive_tagLine_add (E : Geo) (hw : GoodWidthIn J W)
    (hv : GoodWidthIn J V) (hp : PDD J V)
    {L : I → Line (stage E Kalg true J)}
    (h : ∀ D, DiagonalWidthIn J D → (tagLine E J (W+D)).vb.Positive L) :
    (tagLine E J (W+V)).vb.Positive L := by
  rw [(hw.add hv).tagLine_eq]
  refine stage.positive_line_add E Kalg.I hw.1.toRawWidth hv (.inl Kalg.I_sq) hp ?_
  intro D hd hs
  have hd' : DiagonalWidthIn J D := ⟨hd,hs⟩
  change (widthLine E J (W+D)).vb.Positive L
  rw [← (hw.add hd'.valid).tagLine_eq]
  exact h D hd'

theorem positive_tagLine_of_pdd (E : Geo) (hw : GoodWidthIn J W)
    (hv : GoodWidthIn J V) (hp : PDD J (V-W))
    (h : ∀ U, DiagonalWidthIn J U → W + U ∈ D) :
    (tagLine E J V).vb.Positive (fun U : D => tagLine E J U) := by
  have he : V = W + (V-W) := (add_sub_cancel ..).symm
  rw [he]
  exact positive_tagLine_add E hw (hv.sub hw) hp fun U hu =>
    VB.Positive.line (L := fun U : D => tagLine E J U) ⟨_, h U hu⟩

theorem positive_tagLine_of_pd (E : Geo) (hw : GoodWidthIn J W) (hp : W.PD J)
    (h : ∀ U, DiagonalWidthIn J U → U.PD J → U ∈ D) :
    (tagLine E J W).vb.Positive (fun U : D => tagLine E J U) := by
  obtain ⟨T, ht, htp, hd⟩ := hw.1.exists_diagonal_pd hp
  have htd : DiagonalWidthIn J T := ⟨ht, htp.supp⟩
  exact positive_tagLine_of_pdd E htd.valid hw hd fun _ hu =>
    h _ (htd.add hu) (htp.add_psd hu.2 (FMat.nonneg_iff.mp hu.nonneg))

namespace LexMod

variable [LexSiteAPI] {F : LexMod (widthChart E J) C}

theorem Good.of_pdd (h : F.Good W) (hv : GoodWidthIn J V) (hp : PDD J (V-W)) :
    F.Good V where
  valid := hv
  acyclic_add {U} hu := by
    let D := {W | F.Good W}
    have hp' : PDD J (V+U-W) := by
      rw [add_sub_right_comm]
      exact hp.add_nonneg hu.nonneg
    exact F.acyclic_positive (fun x => Good.isAcyclic x.property)
      (positive_tagLine_of_pdd (D := D) E h.valid (hv.add hu.valid) hp'
        (fun _ hd => h.add_diag hd))

theorem Good.add_pdd (h : F.Good W) (hv : GoodWidthIn J V) (hp : PDD J V) :
    F.Good (W+V) :=
  h.of_pdd (h.valid.add hv) (by rwa [add_sub_cancel_left])

theorem Good.of_pd (h : F.Good W) (hv : GoodWidthIn J V) (hp : (V-W).PD J) :
    F.Good V :=
  h.of_pdd hv hp.pdd

theorem Good.add_pd (h : F.Good W) (hv : GoodWidthIn J V) (hp : V.PD J) :
    F.Good (W+V) :=
  h.add_pdd hv hp.pdd

variable (F)

theorem goodPD_of_diagonal
    (h : ∀ W, DiagonalWidthIn J W → W.PD J → F.IsAcyclic W) :
    F.GoodPD := by
  let D := {W | F.IsAcyclic W}
  intro W hw hp
  refine ⟨hw, fun {U} hu => F.acyclic_positive (M := fun x : D => tagLine E J x)
    (fun x => x.property) ?_⟩
  exact positive_tagLine_of_pd (D := D) E (hw.add hu.valid)
    (hp.add_psd hu.2 (FMat.nonneg_iff.mp hu.nonneg)) h

theorem goodPD_of_zero (h : F.Good 0) : F.GoodPD :=
  fun _ hw hp => h.of_pd hw (by rwa [sub_zero])

end LexMod
end

/-! ## High widths -/

open Filter

theorem eventually_add_nsmul_pd (hw : GoodWidthIn J W) (hv : V.PD J) :
    ∀ᶠ n : ℕ in atTop, (W + n • V).PD J :=
  (tendsto_natCast_atTop_atTop.eventually (hv.eventually_add_big hw.2 hw.1.herm)).mono
    fun _ h => by simpa only [Nat.cast_smul_eq_nsmul] using h

theorem two_smul_proj_pd (J : Scope) : (2 • projW J).PD J := by
  rw [two_smul]
  exact FMat.PD.proj.add .proj

theorem IsGrid.cofinal_pd (h : IsGrid J D) (hw : GoodWidthIn J W) :
    ∃ V ∈ D, (V-W).PD J := by
  obtain ⟨U, hu⟩ := h.nonempty
  obtain ⟨n, hn⟩ :=
    (eventually_add_nsmul_pd ((h.valid hu).sub hw) (two_smul_proj_pd J)).exists
  exact ⟨_, h.step_proj hu n, by rwa [add_sub_right_comm]⟩

theorem IsGrid.cofinal (h : IsGrid J D) (hw : GoodWidthIn J W) :
    ∃ V ∈ D, W ≤ V :=
  let ⟨_, hv, hp⟩ := h.cofinal_pd hw
  ⟨_, hv, sub_nonneg.mp hp.nonneg⟩

namespace LexMod

section
variable [LexSiteAPI] [stage.GradeAPI] [stage.PDDAPI] {F : LexMod (widthChart E J) C}

theorem HasGood.exists_grid (h : F.HasGood) (hd : IsGrid J D) :
    ∃ W ∈ D, F.Good W :=
  let ⟨_, hu⟩ := h
  let ⟨_, hw, hp⟩ := hd.cofinal_pd hu.valid
  ⟨_, hw, hu.of_pd (hd.valid hw) hp⟩

theorem HasGood.grid (h : F.HasGood) (hd : IsGrid J D) :
    IsGrid J {W | W ∈ D ∧ F.Good W} :=
  hd.inter h.isGrid (h.exists_grid hd)

theorem HasGood.exists_common {C' : Stage} {G : LexMod (widthChart E J) C'}
    (h : F.HasGood) (g : G.HasGood) :
    ∃ W, F.Good W ∧ G.Good W :=
  g.exists_grid h.isGrid

theorem HasGood.eventually_add_nsmul (h : F.HasGood)
    (hw : GoodWidthIn J W) (hv : GoodWidthIn J V) (hp : V.PD J) :
    ∀ᶠ n : ℕ in atTop, F.Good (W + n • V) :=
  let ⟨_, hu⟩ := h
  (eventually_add_nsmul_pd (hw.sub hu.valid) hp).mono fun _ hn =>
    hu.of_pd (hw.add (hv.nsmul _)) (by rwa [add_sub_right_comm])

end

/-! ## Construction and detection of transformations -/

variable [LexCogenAPI]
variable {F G : LexMod (widthChart E J) C}
variable (w : I → Width) (hc : Cogen (fun i => widthTag E J (w i)))

section

variable (F) [EncodeAPI]

include hc in
theorem probe_ext {x y : F.eval W}
    (h : ∀ i, ∀ s ∈ tagMarks E J W (w i), F.act W (w i) s x = F.act W (w i) s y) :
    x = y := by
  apply F.cogen_ext _ hc
  intro i f
  have he := h i _ (encodeHom_mem_tag f)
  rwa [act_encodeHom] at he

theorem grid_ext [stage.GradeAPI] [stage.SetupAPI] (hd : IsGrid J D) (hw : GoodWidthIn J W)
    {x y : F.eval W}
    (h : ∀ V ∈ D, ∀ s ∈ marks E (V-W), F.act W V s x = F.act W V s y) :
    x = y :=
  F.probe_ext _ (hd.cogen E) fun i s hs =>
    h _ i.property s (by rwa [← tagMarks_eq E hw (hd.valid i.property)])

end

namespace Hom

include hc in
theorem probe_ext {t t' : F.Hom G} (h : ∀ i, t.eval (w i) = t'.eval (w i)) : t = t' :=
  cogen_ext _ hc h

section
variable [stage.GradeAPI] [stage.SetupAPI]

theorem grid_ext (hd : IsGrid J D) {t t' : F.Hom G}
    (h : ∀ W ∈ D, t.eval W = t'.eval W) : t = t' :=
  cogen_ext _ (hd.cogen E) fun i => h _ i.property

theorem eval_valid_ext {t t' : F.Hom G}
    (h : ∀ W, GoodWidthIn J W → t.eval W = t'.eval W) : t = t' :=
  grid_ext (.all J) h

theorem eval_ext {t t' : F.Hom G} (h : ∀ W, t.eval W = t'.eval W) : t = t' :=
  eval_valid_ext fun W _ => h W

end

variable [EncodeAPI]

section

variable (p : ∀ i, F.eval (w i) ⟶ₒ G.eval (w i))
variable (hp : ∀ i j, ∀ s ∈ tagMarks E J (w i) (w j),
  (p j).comp (F.act (w i) (w j) s) = (G.act (w i) (w j) s).comp (p i))

def ofProbes : F.Hom G :=
  extendHom _ hc ⟨p, fun i j f => by
    have h := hp i j _ (encodeHom_mem_tag f)
    rwa [act_encodeHom, act_encodeHom] at h⟩

theorem ofProbes_eval (i : I) :
    (ofProbes w hc p hp).eval (w i) = p i := by
  rw [ofProbes, eval, extendHom_app]

end

variable [stage.GradeAPI]

section
variable (hw : ∀ i, GoodWidthIn J (w i))
variable (p : ∀ i, F.eval (w i) ⟶ₒ G.eval (w i))
variable (hp : ∀ i j, ∀ s ∈ marks E (w j - w i),
  (p j).comp (F.act (w i) (w j) s) = (G.act (w i) (w j) s).comp (p i))

def ofValidProbes : F.Hom G :=
  ofProbes w hc p fun i j s hs => hp i j s (by rwa [← tagMarks_eq E (hw i) (hw j)])

theorem ofValidProbes_eval (i : I) :
    (ofValidProbes w hc hw p hp).eval (w i) = p i := by
  rw [ofValidProbes, ofProbes_eval]

end

variable [stage.SetupAPI]

section
variable (hd : IsGrid J D) (p : ∀ W ∈ D, F.eval W ⟶ₒ G.eval W)
variable (hp : ∀ U, ∀ hu : U ∈ D, ∀ V, ∀ hv : V ∈ D, ∀ s ∈ marks E (V-U),
  (p V hv).comp (F.act U V s) = (G.act U V s).comp (p U hu))

def ofGrid : F.Hom G :=
  ofValidProbes (fun i : D => i) (hd.cogen E) (fun i => hd.valid i.property)
    (fun i => p i i.property) (fun i j => hp i i.property j j.property)

theorem ofGrid_eval (hw : W ∈ D) :
    (ofGrid hd p hp).eval W = p W hw := by
  rw [ofGrid]
  exact ofValidProbes_eval (fun i : D => i) (hd.cogen E) (fun i => hd.valid i.property)
    (fun i => p i i.property) (fun i j => hp i i.property j j.property) ⟨W,hw⟩

end

section
variable (p : ∀ W, GoodWidthIn J W → (F.eval W ⟶ₒ G.eval W))
variable (hp : ∀ U hu V hv, ∀ s ∈ marks E (V-U),
  (p V hv).comp (F.act U V s) = (G.act U V s).comp (p U hu))

def ofValid : F.Hom G := ofGrid (.all J) p hp

theorem ofValid_eval (hw : GoodWidthIn J W) :
    (ofValid p hp).eval W = p W hw :=
  ofGrid_eval (.all J) p hp hw

end

section
variable (p : ∀ W, F.eval W ⟶ₒ G.eval W)
variable (hp : ∀ U V, ∀ s ∈ tagMarks E J U V,
  (p V).comp (F.act U V s) = (G.act U V s).comp (p U))

def ofTags : F.Hom G := ofProbes (fun W => W) (cogen_tags E J) p hp

theorem ofTags_eval (W : Width) :
    (ofTags p hp).eval W = p W :=
  ofProbes_eval (fun W => W) (cogen_tags E J) p hp W

end
end Hom

namespace Iso

include hc in
theorem probe_ext {t t' : F.Iso G} (h : ∀ i, t.eval (w i) = t'.eval (w i)) : t = t' :=
  cogen_ext _ hc h

section
variable [stage.GradeAPI] [stage.SetupAPI]

theorem grid_ext (hd : IsGrid J D) {t t' : F.Iso G}
    (h : ∀ W ∈ D, t.eval W = t'.eval W) : t = t' :=
  cogen_ext _ (hd.cogen E) fun i => h _ i.property

theorem eval_valid_ext {t t' : F.Iso G}
    (h : ∀ W, GoodWidthIn J W → t.eval W = t'.eval W) : t = t' :=
  grid_ext (.all J) h

theorem eval_ext {t t' : F.Iso G} (h : ∀ W, t.eval W = t'.eval W) : t = t' :=
  eval_valid_ext fun W _ => h W

end

variable [EncodeAPI]

section

variable (p : ∀ i, F.eval (w i) ≅ₒ G.eval (w i))
variable (hp : ∀ i j, ∀ s ∈ tagMarks E J (w i) (w j),
  (p j).hom.comp (F.act (w i) (w j) s) = (G.act (w i) (w j) s).comp (p i).hom)

def ofProbes : F.Iso G :=
  extendIso _ hc ⟨p, fun i j f => by
    have h := hp i j _ (encodeHom_mem_tag f)
    rwa [act_encodeHom, act_encodeHom] at h⟩

theorem ofProbes_eval (i : I) :
    (ofProbes w hc p hp).eval (w i) = p i := by
  rw [ofProbes, eval, extendIso_app]

end

variable [stage.GradeAPI]

section
variable (hw : ∀ i, GoodWidthIn J (w i))
variable (p : ∀ i, F.eval (w i) ≅ₒ G.eval (w i))
variable (hp : ∀ i j, ∀ s ∈ marks E (w j - w i),
  (p j).hom.comp (F.act (w i) (w j) s) = (G.act (w i) (w j) s).comp (p i).hom)

def ofValidProbes : F.Iso G :=
  ofProbes w hc p fun i j s hs => hp i j s (by rwa [← tagMarks_eq E (hw i) (hw j)])

theorem ofValidProbes_eval (i : I) :
    (ofValidProbes w hc hw p hp).eval (w i) = p i := by
  rw [ofValidProbes, ofProbes_eval]

end

variable [stage.SetupAPI]

section
variable (hd : IsGrid J D) (p : ∀ W ∈ D, F.eval W ≅ₒ G.eval W)
variable (hp : ∀ U, ∀ hu : U ∈ D, ∀ V, ∀ hv : V ∈ D, ∀ s ∈ marks E (V-U),
  (p V hv).hom.comp (F.act U V s) = (G.act U V s).comp (p U hu).hom)

def ofGrid : F.Iso G :=
  ofValidProbes (fun i : D => i) (hd.cogen E) (fun i => hd.valid i.property)
    (fun i => p i i.property) (fun i j => hp i i.property j j.property)

theorem ofGrid_eval (hw : W ∈ D) :
    (ofGrid hd p hp).eval W = p W hw := by
  rw [ofGrid]
  exact ofValidProbes_eval (fun i : D => i) (hd.cogen E) (fun i => hd.valid i.property)
    (fun i => p i i.property) (fun i j => hp i i.property j j.property) ⟨W,hw⟩

end

section
variable (p : ∀ W, GoodWidthIn J W → (F.eval W ≅ₒ G.eval W))
variable (hp : ∀ U hu V hv, ∀ s ∈ marks E (V-U),
  (p V hv).hom.comp (F.act U V s) = (G.act U V s).comp (p U hu).hom)

def ofValid : F.Iso G := ofGrid (.all J) p hp

theorem ofValid_eval (hw : GoodWidthIn J W) :
    (ofValid p hp).eval W = p W hw :=
  ofGrid_eval (.all J) p hp hw

end

section
variable (p : ∀ W, F.eval W ≅ₒ G.eval W)
variable (hp : ∀ U V, ∀ s ∈ tagMarks E J U V,
  (p V).hom.comp (F.act U V s) = (G.act U V s).comp (p U).hom)

def ofTags : F.Iso G := ofProbes (fun W => W) (cogen_tags E J) p hp

theorem ofTags_eval (W : Width) :
    (ofTags p hp).eval W = p W :=
  ofProbes_eval (fun W => W) (cogen_tags E J) p hp W

end
end Iso

end LexMod
end OAI.NumberTheory.BSD
