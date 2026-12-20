module

public import OAI.NumberTheory.BSD.C10.Stage.Assemble
import OAI.NumberTheory.BSD.C10.Stage.PiecesConfig
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.XSystem.Build
open XStage

variable {Ω : Sample} {I : Idx}
  {s : XStage .unit Ω} {t : XStage I (Ω.pow I)}
  {loc : t.A → I}

/-- Place groups compatibly also for empty supports. -/
theorem placement [Nonempty I]
    (ht : t.Split (.pow I Ω) loc)
    (f : (s.pow I).Emb t) (hf : ∀ x, loc (f.anc x) = Prod.fst x) :
    ∃ b : t.cfg.aux.ix → I,
      (∀ i k, loc (t.cfg.auxEmb i k) = b i) ∧
      (∀ x, b (f.hom.aux.emb x) = Prod.fst x) := by
  have H (i : t.cfg.aux.ix) : ∃ j,
      (∀ k, loc (t.cfg.auxEmb i k) = j) ∧
      (∀ x, f.hom.aux.emb x = i → j = Prod.fst x) := by
    by_cases h : i ∈ Set.range f.hom.aux.emb
    · obtain ⟨x,rfl⟩ := h
      refine ⟨Prod.fst x, fun k => ?_, fun y hy =>
        congrArg Prod.fst (f.hom.aux.emb.injective hy.symm)⟩
      rw [f.hom.aux_apply, hf]
      rfl
    have ex : ∃ j, ∀ k, loc (t.cfg.auxEmb i k) = j := by
      cases isEmpty_or_nonempty (t.cfg.aux.g i).supp
      · exact ⟨Classical.ofNonempty, fun k => isEmptyElim k⟩
      · exact ⟨_, fun k => ht.split i k Classical.ofNonempty⟩
    obtain ⟨j,hj⟩ := ex
    exact ⟨j,hj, fun x hx => False.elim (h ⟨x,hx⟩)⟩
  choose b hb hb' using H
  exact ⟨b,hb,fun x => hb' _ x rfl⟩

section

variable {p : PConfig}

/-- Slice. -/
@[implicit_reducible]
def slice (i : I) (a : p.Emb t.p) : XStage .unit Ω where
  p := p
  B := t.B.submatrix a.anc (fun _ => i)
  X x := (t.X (fun _ => x)).submatrix a.anc
  cont := (QHerm.continuous_submatrix _).comp
    (t.cont.comp (continuous_pi (fun _ => continuous_id)))
  ok _ := a.ok_submatrix (t.ok _)

/-- Embedding into a slice through which the given PConfig
single-site embedding factors. -/
theorem exists_slice_emb (f : (s.pow I).Emb t)
    (i : I) (a : p.Emb t.p) (b : s.p.Emb p)
    (h : b.trans a = (s.p.single I i).trans f.emb) :
    ∃ u : s.Emb (slice (t := t) i a),
      u.emb.trans a = (s.p.single I i).trans f.emb := by
  have he x : a.anc (b.anc x) = f.anc (i,x) :=
    congrArg (fun m => m.anc x) h
  refine ⟨⟨b, ?_, ?_⟩, h⟩
  · refine Matrix.ext fun x _ => ?_
    change t.B (a.anc (b.anc x)) i = s.B x ()
    rw [he]
    exact (Matrix.ext_iff.mpr f.B (i,x) i).trans ((s.pow_B_apply i x i).trans (ite_eq_left rfl))
  · intro w
    refine QHerm.ext (Matrix.ext fun x y => ?_)
    let v : Ω.pow I := fun _ => w
    change (t.X v).m (a.anc (b.anc x)) (a.anc (b.anc y)) = _
    rw [he, he]
    have eq := congrArg (fun X => X.m (i,x) (i,y)) (f.X v)
    exact eq.trans ((s.pow_X_apply v i i x y).trans (ite_eq_left rfl))

end

/-- Glue embeddings of slices into a common target. -/
theorem glue_slice (ht : t.Split (.pow I Ω) loc)
    {q : I → PConfig} (a : ∀ i, (q i).Emb t.p)
    (cover : PConfig.Cover a) (ha : ∀ i x, loc ((a i).anc x) = i)
    {Z : XStage .unit Ω}
    (v : ∀ i, (slice (t := t) i (a i)).Emb Z) :
    ∃ h : t.Emb (Z.pow I),
      ∀ i, (a i).trans h.emb = (v i).emb.trans (Z.p.single I i) := by
  let b i := (v i).emb.trans (Z.p.single I i)
  have hb : Config.Apart (fun i => (b i).hom) :=
    (Z.p.cover_single I).apart.pre (fun i => (v i).hom)
  let k := cover.glueEmb b hb
  have eq i : (a i).trans k = b i := cover.trans_glueEmb b hb i
  have he i x : k.anc ((a i).anc x) = (i, (v i).anc x) :=
    congrArg (fun m => m.anc x) (eq i)
  refine ⟨⟨k, ?_, ?_⟩, eq⟩
  · refine Matrix.ext fun x j => ?_
    obtain ⟨i,x,rfl⟩ := cover.anc.cover x
    rw [Matrix.submatrix_apply, id_eq, he, pow_B_apply]
    split
    · subst j
      exact Matrix.ext_iff.mpr (v i).B x ()
    · rename_i hij
      exact (ht.B.cross (Classical.ofNonempty : Ω.pow I) _ _
        (fun h => hij ((ha i x).symm.trans h))).symm
  · intro w
    refine QHerm.ext (Matrix.ext fun x y => ?_)
    obtain ⟨i,x,rfl⟩ := cover.anc.cover x
    obtain ⟨j,y,rfl⟩ := cover.anc.cover y
    rw [QHerm.submatrix_m, Matrix.submatrix_apply, he, he, pow_X_apply]
    split
    · subst j
      refine (congrArg (fun X => X.m x y) ((v i).X (w i))).trans ?_
      exact ht.X.mat.locality (fun _ => w i) w _ _ (by rw [ha])
    · rename_i hij
      exact (ht.X.mat.cross w _ _ (by rw [ha, ha]; exact hij)).symm

public theorem splitting (Ω : Sample) : Splitting Ω := by
  intro s I _ t f loc ht hf
  obtain ⟨b,hb,hbf⟩ := placement ht f hf
  obtain ⟨q,a,cover,ha,hg⟩ := t.p.exists_parts loc b hb
  have ex (i : I) :
      ∃ u : s.Emb (slice (t := t) i (a i)),
        u.emb.trans (a i) = (s.p.single I i).trans f.emb := by
    obtain ⟨p,hp⟩ := ((s.p.single I i).trans f.emb).factor (a i)
      (fun x => (ha _ _).mpr (hf (i,x)))
      (fun x => (hg _ _).mpr (hbf (i,x)))
    exact exists_slice_emb f i _ p hp
  choose u hu using ex
  refine ⟨_, u, ?_⟩
  intro Z g fac
  choose v hv using fac
  obtain ⟨h,hh⟩ := glue_slice ht a cover (fun i x => (ha _ _).mp ⟨x,rfl⟩) v
  refine ⟨h, Emb.ext ?_⟩
  rw [Emb.trans_emb, Emb.pow_emb]
  refine (s.p.cover_single I).emb_ext fun i => ?_
  rw [← PConfig.Emb.trans_assoc, ← hu, PConfig.Emb.trans_assoc, hh,
    ← PConfig.Emb.trans_assoc, ← Emb.trans_emb, hv, PConfig.Emb.single_pow]

end OAI.NumberTheory.BSD.C10.XSystem.Build
