module

public import OAI.NumberTheory.Langlands.AG.Orbit.Sleek
public import OAI.NumberTheory.Langlands.AG.Orbit.Probe
public import OAI.NumberTheory.Langlands.AG.QC.FrameGeometry
public import OAI.NumberTheory.Langlands.AG.PairDesc
public import OAI.NumberTheory.Langlands.AG.ChowEuler

/-!
# Frame probes and quotients
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Langlands

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}


variable {T W : Space k} {X Y : Nest G} {q : X.space ⟶ T}

lemma zar_base {T S U V : Space k} {f : T ⟶ S} (h : ZarSurj f)
    {i : U ⟶ T} {g : U ⟶ V} {j : V ⟶ S} (s : IsPullback i g f j) : ZarSurj g := by
  intro _ y
  refine (h (j.app y)).mono ?_
  rintro _ φ ⟨x,e⟩
  obtain ⟨z,_,a⟩ := s.exists_app _ _ (e.trans (j.naturality φ y).symm)
  exact ⟨z,a⟩

structure Atlas (X : Nest G) (q : X.space ⟶ T) : Prop where
  cover : ZarSurj q
  pair : IsPullback X.gd.src X.gd.tgt q q

lemma Atlas.source (h : Atlas X q)
    {a : Y ⟶ X} (ha : a.map.Cart) {r : Y.space ⟶ W} {f : W ⟶ T}
    (s : IsPullback r a.obj f q) (e : Y.gd.src ≫ r = Y.gd.tgt ≫ r) :
    Atlas Y r := by
  refine ⟨zar_base h.cover s.flip, (IsPullback.of_right ?_ e.symm s.flip).flip⟩
  have ht : a.map.arr ≫ X.gd.tgt = Y.gd.tgt ≫ a.obj := hom_ext fun _ => a.map.tgt
  rw [← ht, s.w]
  exact ha.sq.paste_horiz h.pair.flip

-- Same argument as GD.Kernel.EffectiveKernel
lemma Atlas.pairMap (h : Atlas X q) :
    Nonempty ((GD.pair q).Map X.gd (𝟙 _)) := by
  let R := GD.pair q
  obtain ⟨r,s,t⟩ := h.pair.exists_lift R.src R.tgt (pb.condition ..)
  have S {A} (x : R.arr A) : X.gd.src.app (r.app x) = R.src.app x :=
    congrArg (·.app x) s
  have T {A} (x : R.arr A) : X.gd.tgt.app (r.app x) = R.tgt.app x :=
    congrArg (·.app x) t
  refine ⟨⟨r,S,T,fun _ _ _ => h.pair.app_ext ?_ ?_⟩⟩
  · rw [S,GD.src_comp,GD.src_comp,S]
  · rw [T,GD.tgt_comp,GD.tgt_comp,T]

abbrev frame (M : EQC G) (n : ℕ) : Probe G :=
  ⟨_,_,M.framesAction n⟩

variable {M : EQC G} {r n : ℕ}

lemma act_vec {A} {y z : M.val.frames n A} {a}
    (h : G.Edge a y.x z.x)
    (e : (M.framesAction n).act a y h.src = z) (i) : M.act h (y.v i) = z.v i := by
  obtain ⟨hs,ht⟩ := h
  change (M.framesAction n).act a y hs = z at e
  subst z; rfl

/-- Relate the action on pulled frames to the action on fibers. -/
lemma act_move
    (m : GD.Map (GD.pair q) G X.base)
    (D : ((EQC.pull m).obj M).PairDesc)
    {A} {y z : ((QC.pull X.base).obj M.val).frames n A} (e : q.app y.x = q.app z.x)
    (h : let a := (GD.pair_edge _ _ e).push m
         (M.framesAction n).act _ ((QC.framesPull X.base M.val n).app y) a.src =
           (QC.framesPull X.base M.val n).app z) :
    let f := QC.framesMap D.iso n ≫ QC.framesPull q D.N n
    f.app y = f.app z := by
  refine QC.Frame.ext e fun i => (D.act _ _ e (y.v i)).symm.trans ?_
  exact congrArg (D.iso.hom.app z.x)
    (act_vec (y := (QC.framesPull X.base M.val n).app y)
      (z := (QC.framesPull X.base M.val n).app z)
      ((GD.pair_edge _ _ e).push m) h i)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k] [TotalChowAPI k]

lemma frame_smooth {L : QC T} (n : ℕ) (h : L.HasRank r) :
    BSmooth (L.framesProj n) (n * r) := by
  simpa using (h.isBundle.framesIn n).bsmooth.comp (h.tuples n).bsmooth

lemma frame_bs (n : ℕ) (h : M.val.HasRank r) :
    BSmooth (frame M n).base (n * r) := frame_smooth n h

/-- The probe transports atlases to smooth atlases. -/
def Refracts (P : Probe G) : Prop :=
  ∀ ⦃X : Nest G⦄ ⦃T : Space k⦄ ⦃q : X.space ⟶ T⦄, Atlas X q →
    ∃ (W : Space k) (d : ℕ) (f : W ⟶ T) (u : (P.on X).space ⟶ W),
      BSmooth f d ∧ Atlas (P.on X) u ∧ IsPullback u (P.proj X).obj f q

lemma refracts (n : ℕ) (h : M.val.HasRank r) :
    Refracts (frame M n) := by
  intro X T q hq
  let P := frame M n
  let p := P.proj X
  let s := P.see X
  obtain ⟨K⟩ := hq.pairMap
  let m : (GD.pair q).Map G X.base := K.trans X.root
  obtain ⟨D⟩ := EQC.PairDesc.exists hq.cover ((EQC.pull m).obj M)
  have t := QC.framesPull_isPullback X.base M.val n
  obtain ⟨j,a,b⟩ := t.exists_lift s.obj p.obj (P.square X).w
  let d : (QC.pull X.base).obj M.val ≅ (QC.pull q).obj D.N := D.iso
  let g := QC.framesMap d n
  let i := QC.framesPull q D.N n
  have sq₀ : IsPullback j p.obj _ (𝟙 _) :=
    IsPullback.of_right (by rw [a, Category.id_comp]; exact P.square X)
      (by rw [b, Category.comp_id]) t
  have sj : IsIso j := sq₀.isIso_fst_of_isIso
  have sq₁ : IsPullback (j ≫ g) p.obj (((QC.pull q).obj D.N).framesProj n) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.assoc, Category.comp_id]; exact b⟩
  have sq : IsPullback (j ≫ g ≫ i) p.obj (D.N.framesProj n) q := by
    simpa using sq₁.paste_horiz (QC.framesPull_isPullback q D.N n)
  refine ⟨_,_,_,_,frame_smooth n (D.rank hq.cover (h.pull X.base)),
    hq.source (P.cart X) sq ?_,sq⟩
  ext A x
  let y := j.app ((P.on X).gd.src.app x)
  let z := j.app ((P.on X).gd.tgt.app x)
  have l : X.gd.Edge (p.map.arr.app x) y.x z.x :=
    ⟨(p.map.src x).trans (congrArg (·.app ((P.on X).gd.src.app x)) b.symm),
      (p.map.tgt x).trans (congrArg (·.app ((P.on X).gd.tgt.app x)) b.symm)⟩
  have e : q.app y.x = q.app z.x := by
    rw [← l.src, ← l.tgt]; exact hq.pair.w_app _
  refine act_move (y := y) (z := z) m D e ?_
  have v : K.arr.app ⟨(y.x,z.x),e⟩ = p.map.arr.app x :=
    hq.pair.app_ext ((K.src _).trans l.src.symm) ((K.tgt _).trans l.tgt.symm)
  have r : m.arr.app ⟨(y.x,z.x),e⟩ = (s.map.arr.app x).val.1 :=
    congrArg X.root.arr.app v
  exact (P.action.act_congr (h' := (s.map.arr.app x).property) r
      ((congrArg (·.app ((P.on X).gd.src.app x)) a).trans
      (s.map.src x).symm)).trans
    ((s.map.tgt x).trans (congrArg (·.app ((P.on X).gd.tgt.app x)) a.symm))

end Orbit
end OAI.NumberTheory.Langlands.AG
