module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
public import OAI.NumberTheory.BSD.C06.Lex.WidthSite
import OAI.NumberTheory.BSD.C07.Pair.Plus.DiagGrid
import OAI.NumberTheory.BSD.C07.Pair.Plus.Assembly
import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisInduction
import OAI.NumberTheory.BSD.C06.Lex.WidthLinear

/-!
# Section functors and choruses on the diagonal

Proof of `ChorusAPI`. Use:

* marker and step laws for the valid chorus;
* assembly followed by grid realization to build;
* step induction and grid extension to detect.
-/

-- Speed synthesis
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

open AG

variable {C : Stage} {J : Scope} {E : Geo}
variable {p : Set (J → ℚ)} {K : C.Scalars Kalg}
variable [EncodeAPI] [stage.GradeAPI]

namespace Chorus

variable {F G : LexMod (widthChart E J) C}

theorem valid [MarkAPI]
    (h : F.IsLinear K) (hd : AllDiv J) (hn : p.Nonempty) (hu : IsUpperSet p)
    (hg : ∀ d ∈ p, F.Good (diagW d)) :
    F.chorus.Valid E K p where
  div := hd
  nonempty := hn
  upper := hu
  one _ _ _ := F.act_one _
  add _ _ _ _ _ _ _ := F.act_add ..
  smul _ _ _ _ _ _ := h.act_smul ..
  mul _ _ _ hab hbc _ _ ht hs :=
    F.act_mul (.diagW hd) (.diagW hd) (.diagW hd)
      (by rwa [hbc.diagW_sub]) (by rwa [hab.diagW_sub])
  basic {i a} _ _ ha _ _ hab hbc eb ec := by
    simp only [Pencil, LexMod.chorus]
    rw [← F.act_neg, hbc.diagW_step ec, hab.diagW_step eb]
    exact (hg a ha).short_step i.property
  comm {i j} ne a b c d _ _ _ _ hab hac hbd hcd s t hs ht := by
    simp only [LexMod.chorus]
    calc
      _ = F.act _ _ (s*t) :=
        (F.act_mul (.diagW hd) (.diagW hd) (.diagW hd)
          (by rwa [hcd.diagW_sub, ← hbd i ne, ← hac i ne]) (by rwa [hac.diagW_sub])).symm
      _ = F.act _ _ (t*s) := by rw [mul_comm]
      _ = _ :=
        F.act_mul (.diagW hd) (.diagW hd) (.diagW hd)
          (by rwa [hbd.diagW_sub, ← hcd j ne.symm, ← hab j ne.symm]) (by rwa [hab.diagW_sub])

section Detection

variable [MarkAPI] [MarkRR] (hd : AllDiv J) (hn : p.Nonempty) (hu : IsUpperSet p)

include hd hu in
theorem inter_full (hk : J = ∅ → ∃ K : C.Scalars Kalg, F.IsLinear K ∧ G.IsLinear K)
    {f : ∀ W, F.eval W ⟶ₒ G.eval W}
    (h : F.chorus.Intertwines G.chorus E p (fun a => f (diagW a)))
    (U : Width) (hU : U ∈ diagW '' p) (V : Width) (_hV : V ∈ diagW '' p)
    (s) (hs : s ∈ marks E (V-U)) :
    f V ∘ₒ F.act U V s = G.act U V s ∘ₒ f U := by
  obtain ⟨a,ha,rfl⟩ := hU
  obtain ⟨b,_,rfl⟩ := _hV
  have closed : AxisClosed E p (fun a b s =>
      f (diagW b) ∘ₒ F.act _ _ s = G.act _ _ s ∘ₒ f (diagW a)) := by
    constructor
    · intro he a _ r
      obtain ⟨K,hF,hG⟩ := hk he
      rw [Algebra.algebraMap_eq_smul_one, hF.act_scalar, hG.act_scalar]
      exact K.comm _ _
    · intro a b ha hb _ i hab s hs
      exact h ha hb hab hs
    · intro a b _ _ _ s t _ _ hs ht
      rw [F.act_add, G.act_add, Hom.comp_add, Hom.add_comp, hs, ht]
    · intro a b c _ _ _ _ _ t s ht hs gt gs
      rw [F.act_mul (.diagW hd) (.diagW hd) (.diagW hd) ht hs,
        G.act_mul (.diagW hd) (.diagW hd) (.diagW hd) ht hs,
        ← Hom.assoc, gt, Hom.assoc, gs, Hom.assoc]
  exact closed.step hd hu ha (by simp) hs

include hd hn hu in
theorem detect [stage.SetupAPI] [LexCogenAPI] : Detector p where
  ext h := LexMod.Hom.grid_ext (diagW_grid hd hn hu) (by
    rintro _ ⟨d,e,rfl⟩
    exact h d e)
  lift {_ _ F G} hk f h := by
    obtain ⟨g,rfl⟩ := strictize diagW_injective
      (fun W => F.eval W ⟶ₒ G.eval W) (fun _ => 0) f
    exact ⟨LexMod.Hom.ofGrid (diagW_grid hd hn hu) (fun W _ => g W)
      (inter_full hd hu hk h),
      fun d e => LexMod.Hom.ofGrid_eval _ _ _ (Set.mem_image_of_mem _ e)⟩
  iso {_ _ F G} hk f h hf := by
    obtain ⟨g,rfl⟩ := strictize diagW_injective
      (fun W => F.eval W ⟶ₒ G.eval W) (fun _ => 0) f
    have hb : ∀ W ∈ diagW '' p, Function.Bijective (g W) := by
      rintro _ ⟨d,e,rfl⟩
      exact hf d e
    refine ⟨LexMod.Iso.ofGrid (diagW_grid hd hn hu) (fun W e => ⟨g W, hb W e⟩)
      (inter_full hd hu hk h), fun d e => ?_⟩
    exact congrArg Iso.hom (LexMod.Iso.ofGrid_eval (diagW_grid hd hn hu)
      (fun W e => (⟨g W, hb W e⟩ : F.eval W ≅ₒ G.eval W)) (inter_full hd hu hk h)
      (Set.mem_image_of_mem _ e))

end Detection

end Chorus

variable [MarkAPI] [Curve.CoordAPI] [Curve.ThetaAPI] [stage.SetupAPI]
variable [LexCogenAPI] [LexSiteAPI]

namespace Chorus

/-- With the data strictly on the grid. -/
theorem build_grid (T : LexMod.GridData C)
    {v : Chorus (fun d : J → ℚ => T.obj (diagW d))}
    (hv : v.Valid E K p)
    (hf : v.Assembly E K p (fun _ _ => T.act _ _)) :
    v.Score E K p (v.build E K p) (v.buildMap E K p) := by
  classical
  have grid := diagW_grid hv.div hv.nonempty hv.upper
  have mem {a} (ha : a ∈ p) : diagW a ∈ diagW '' p := Set.mem_image_of_mem _ ha
  have laws : T.Laws E (diagW '' p) := by
    constructor
    · rintro _ _ _ _ ⟨a,_,rfl⟩ ⟨b,_,rfl⟩
      exact (hf.lin a b).add
    · rintro _ ⟨_,ha,rfl⟩
      exact hf.one ha
    · rintro _ _ _ _ _ ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ ⟨_,hc,rfl⟩
      exact hf.mul ha hb hc
  have step : ∀ W ∈ diagW '' p, ∀ i ∈ J, T.StepShort E W i := by
    suffices ∀ a ∈ p, ∀ i : J, T.StepShort E (diagW a) i by
      rintro _ ⟨a,ha,rfl⟩ i hi
      exact this a ha ⟨i,hi⟩
    intro a ha i
    obtain ⟨b,hb,ab,eb⟩ := upper_step hv.upper ha i
    obtain ⟨c,hc,bc,ec⟩ := upper_step hv.upper hb i
    have zm {x y : J → ℚ} (e : diagW y = diagW x + 2 • i.val.sq) :
        markZ E i ^ 2 ∈ marks E (diagW y - diagW x) := by
      rw [e, add_sub_cancel_left]
      exact pow_mem_sections (markZ_mem ..) _
    have xm {x y : J → ℚ} (e : diagW y = diagW x + 2 • i.val.sq) :
        markX E i ∈ marks E (diagW y - diagW x) := by
      rw [e, add_sub_cancel_left]
      exact markX_mem ..
    have db := ab.diagW_step eb
    have dc := bc.diagW_step ec
    unfold LexMod.GridData.StepShort LexMod.GridData.stepCol LexMod.GridData.stepRow
    rw [← db, ← dc, laws.act_neg (mem hb) (mem hc) (xm dc),
      hf.axis ha hb ab (zm db), hf.axis ha hb ab (xm db),
      hf.axis hb hc bc (zm dc), hf.axis hb hc bc (xm dc)]
    exact hv.basic ha hb hc ab bc eb ec
  obtain ⟨F,⟨r⟩⟩ := T.realize grid laws (fun _ hw _ hi => (step _ hw _ hi).lex)
  refine build_spec ⟨F, fun d => if e : d ∈ p then (r.eval _ (mem e)).hom else 0,
    r.isLinear grid ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a,ha,rfl⟩ x
    have hm : (1 : MarkVal) ∈ M E a a := by
      rw [M, sub_self]
      exact one_mem_sections ..
    rw [(hf.lin a a).smul x hm, hf.one ha]
    rfl
  · intro d e
    exact ⟨grid.valid (mem e), fun hud =>
      r.isAcyclic grid step (diagW_add_mem hv.upper (mem e) hud)⟩
  · intro i a b ha hb ab s hs
    have hm : s ∈ marks E (diagW b - diagW a) := by rwa [ab.diagW_sub]
    dsimp only
    rw [dite_eq_left ha, dite_eq_left hb, ← hf.axis ha hb ab hm]
    exact r.naturality (mem ha) (mem hb) hm
  · intro d e
    rw [dite_eq_left e]
    exact (r.eval _ (mem e)).bijective

end Chorus

public theorem fillChorusAPI [MarkRR] : ChorusAPI where
  valid h hd _ hn hu hg := Chorus.valid h hd hn hu hg
  detector hd _ hn hu := Chorus.detect hd hn hu
  build {J C E X v} _ _ hv := by
    obtain ⟨f,hf⟩ := hv.assembly
    obtain ⟨Y,rfl⟩ := strictize diagW_injective (fun _ => C.Obj) (fun _ => X 0) X
    obtain ⟨g,rfl⟩ := strictize₂ diagW_injective
      (fun U V => MarkVal → (Y U ⟶ₒ Y V)) (fun _ _ _ => 0) f
    exact Chorus.build_grid ⟨Y,g⟩ hv hf

end OAI.NumberTheory.BSD.C07
