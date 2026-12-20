module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Spec
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Quasi

/-!
# Extension up to isomorphism

Consequences of abelization and its universal property. Under
`[AbelTheory]`, proves `AbelTheory.extendUpToIso`: given total
monoidal abelization `j` of a flat rectangle source, without
assuming object injectivity, can extend any total PP monoidal functor
(with rectangle and flat-image hypotheses) to a PP monoidal functor,
agreeing up to monoidal isomorphism respecting cuts.

Proof: also take the canonical abelization with object injectivity,
and extend both the given functor and `j` strictly over this. The
latter extension is an equivalence: one can test cut fullness and
reflection, and essential surjectivity, on generators. Use its
quasi-inverse.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Arr Ob

variable {B C D E : Sheet}

theorem spanning_induction (j : C.Map D) [j.Spans] (P : D.Ob → Prop)
    (base : ∀ X, j.Dom X → P (j.ob X))
    (sub : ∀ f : D.Arr, f.Mono → P f.tgt → P f.src)
    (quot : ∀ f : D.Arr, f.Epi → P f.src → P f.tgt)
    (A : D.Ob) : P A := by
  obtain ⟨X,d,V,i,p,hi,m,hp,e⟩ := j.presents A
  rw [← hp.tgt]
  apply quot p e
  rw [hp.src, ← hi.src]
  apply sub i m
  rw [hi.tgt]
  exact base X d

section TestOnGen
variable (H : D.Map E) [H.Total] [H.PP]

theorem reflects_of_generators (j : C.Map D) [j.Spans]
    (refl : ∀ X, j.Dom X → ∀ U V, U ≤ (j.ob X).full → V ≤ (j.ob X).full →
      H.cut U ≤ H.cut V → U ≤ V) : H.Reflects := by
  have h : ∀ A : D.Ob, ∀ U V, U ≤ A.full → V ≤ A.full →
      H.cut U ≤ H.cut V → U ≤ V := by
    refine spanning_induction j _ refl ?_ ?_
    · intro i m ih U V u v e
      apply (m.map_le_map_iff u).mp
      apply ih _ _ (by wt) (by wt)
      rw [H.cut_mapT u,H.cut_mapT v]
      exact map_mono _ e
    · intro p g ih U V u v e
      apply (g.comap_le_comap_iff u).mp
      apply ih _ _ (by wt) (by wt)
      rw [H.cut_comapT u,H.cut_comapT v]
      exact comap_mono _ e
  exact ⟨fun _ U V => h _ U V⟩

theorem cutSurj_of_generators (j : C.Map D) [j.Spans]
    (surj : ∀ X, j.Dom X → ∀ V, V ≤ (H.ob (j.ob X)).full →
      ∃ U, U ≤ (j.ob X).full ∧ H.cut U = V) : H.CutSurj := by
  have h : ∀ A : D.Ob, ∀ V, V ≤ (H.ob A).full → ∃ U, U ≤ A.full ∧ H.cut U = V := by
    refine spanning_induction j _ surj ?_ ?_
    · intro i m ih V v
      obtain ⟨U,u,e⟩ := ih ((H.arr i).map V) (by wt)
      exact ⟨i.comap U, by wt,
        by rwₒ [H.cut_comapT u,e,(H.mono_arrT m).comap_map]⟩
    · intro p g ih V v
      obtain ⟨U,u,e⟩ := ih ((H.arr p).comap V) (by wt)
      exact ⟨p.map U, by wt,
        by rwₒ [H.cut_mapT u,e,(H.epi_arrT g).map_comap]⟩
  exact ⟨fun A _ => h A⟩

theorem essSurj_of_generators [D.Ab] [H.CutSurj] (k : C.Map E) [k.Spans]
    (h : ∀ X, k.Dom X → ∃ l : H.Link, l.tgt = k.ob X) : H.EssSurj := by
  constructor
  refine spanning_induction k _ h ?_ ?_
  · rintro i m ⟨l,e⟩
    let f := l.iso.inv ⊚ i
    have t : f :ₒ i.src ⟶ H.ob l.src := by unfold f; wt
    have mf : f.Mono := by unfold f; wt
    obtain ⟨U,u,d⟩ := H.cut_surj (H.dom_all l.src) (W := f.im) (by wt)
    refine ⟨⟨l.src.sub U,i.src,by wt,(H.arr (l.src.incl U)).into f,by wt,
      iso_into (by wt) mf (by wt) ?_⟩,rfl⟩
    rw [← H.cut_imT, im_incl u, d]
  · rintro p m ⟨l,e⟩
    let f := p ⊚ l.iso
    have t : f :ₒ H.ob l.src ⟶ p.tgt := by unfold f; wt
    have mf : f.Epi := by unfold f; wt
    obtain ⟨U,u,d⟩ := H.cut_surj (H.dom_all l.src) (W := f.ker) (by wt)
    refine ⟨⟨l.src.quot U,p.tgt,by wt,f.outOf (H.arr (l.src.proj U)),by wt,
      iso_outOf mf (by wt) (by wt) ?_⟩,rfl⟩
    rw [← H.cut_kerT,ker_proj u,d]

end TestOnGen

namespace ExtendsAlong

variable {H : D.Map E} [H.Total] [H.PP] {j : C.Map D} [j.PP]
  {F : C.Map E} [F.PP]

theorem reflects [j.Spans] [j.CutSurj] [F.Reflects]
    (h : H.ExtendsAlong j F) : H.Reflects := by
  apply H.reflects_of_generators j
  intro X d U V u v
  obtain ⟨U,u',rfl⟩ := j.cut_surj d u
  obtain ⟨V,v',rfl⟩ := j.cut_surj d v
  rw [h.cut X d _ u',h.cut X d _ v', F.cut_le_cut (h.dom d) u' v']
  exact fun e => j.cut_mono e

theorem cutSurj [j.Spans] [F.CutSurj]
    (h : H.ExtendsAlong j F) : H.CutSurj := by
  apply H.cutSurj_of_generators j
  intro X d V v
  rw [h.ob X d] at v
  obtain ⟨U,u,rfl⟩ := F.cut_surj (h.dom d) v
  exact ⟨j.cut U,by wt,h.cut X d _ u⟩

theorem isEquiv [D.Ab] [j.Total] [j.Spans] [j.CutSurj] [F.Embeds] [F.Spans]
    (h : H.ExtendsAlong j F) : H.IsEquiv := by
  have := h.cutSurj
  refine { toCutSurj := this, toReflects := h.reflects, toEssSurj := ?_ }
  apply H.essSurj_of_generators F
  intro X _
  rw [← h.ob X (by wt)]
  exact ⟨⟨j.ob X,_,by wt,(H.ob (j.ob X)).id,by wt,by wt⟩,rfl⟩

end ExtendsAlong

section Sim

variable [B.Tensor] [C.Tensor] [D.Tensor] [E.Tensor]

/-- Existence of a monoidal isomorphism respecting cuts (target functor
may have larger domain). -/
@[expose] def IsoCompatible (F G : C.Map D) [F.PP] [F.Sym] [G.PP] [G.Sym] : Prop :=
  ∃ η : F.Trans G, η.IsIso ∧ η.Monoidal ∧ η.Respects

namespace IsoCompatible

variable {F G H : C.Map D} [F.PP] [F.Sym] [G.PP] [G.Sym] [H.PP] [H.Sym]

theorem trans : F.IsoCompatible G → G.IsoCompatible H → F.IsoCompatible H := by
  rintro ⟨η,i,m,r⟩ ⟨θ,j,n,s⟩
  exact ⟨θ.comp η, j.comp i,n.comp m,s.comp r⟩

theorem symm [F.Total] : F.IsoCompatible G → G.IsoCompatible F := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.inv i (fun _ _ => by wt), Trans.isIso_inv i _,m.inv i _,r.inv i _⟩

theorem pre (K : B.Map C) [K.PP] [K.Sym] :
    F.IsoCompatible G → (F.comp K).IsoCompatible (G.comp K) := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.pre K,i.pre K,m.pre K,r.pre K⟩

theorem post (K : D.Map E) [K.PP] [K.Sym] :
    F.IsoCompatible G → (K.comp F).IsoCompatible (K.comp G) := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.post K (i.postDom K),i.post _ _,m.post _ _,r.post _ _⟩

theorem of_matches
    (dom : ∀ X, F.Dom X → G.Dom X)
    (ob : ∀ X, F.Dom X → F.ob X = G.ob X)
    (arr : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → F.arr f = G.arr f)
    (cut : ∀ X, F.Dom X → ∀ U, U ≤ X.full → F.cut U = G.cut U)
    (unit : F.unit = G.unit)
    (split : ∀ X Y, F.Dom X → F.Dom Y → F.split X Y = G.split X Y) :
    F.IsoCompatible G := by
  have i := Trans.isId_ofEq dom ob arr
  exact ⟨_,i.isIso,i.monoidal unit split,i.respects cut⟩

theorem assoc (K : D.Map E) (G : C.Map D) (F : B.Map C)
    [K.PP] [K.Sym] [G.PP] [G.Sym] [F.PP] [F.Sym] :
    ((K.comp G).comp F).IsoCompatible (K.comp (G.comp F)) :=
  of_matches (fun _ => (assoc_dom K G F _).mp)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (assoc_unit ..) (fun _ _ => assoc_split K G F)

theorem id_comp (F : C.Map D) [F.PP] [F.Sym] :
    (D.idMap.comp F).IsoCompatible F :=
  of_matches (fun _ h => h.1)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (inclusion_comp_unit _ F) (fun _ _ _ _ => inclusion_comp_split _ F _ _)

end IsoCompatible

theorem ExtendsAlong.isoCompatible
    {H : D.Map E} [H.PP] [H.Sym] {j : C.Map D} [j.PP] [j.Sym]
    {F : C.Map E} [F.PP] [F.Sym] (h : H.ExtendsAlong j F) (s : H.ExtendsSymAlong j F) :
    (H.comp j).IsoCompatible F :=
  .of_matches (fun _ d => h.dom d.1) (fun _ d => h.ob _ d.1)
    (fun _ d e => h.arr _ d.1 e.1) (fun _ d => h.cut _ d.1) s.unit
    (fun _ _ d e => s.split _ _ d.1 e.1)

theorem IsoCompatible.quasi_comp {G : B.Map D} [G.Total] [G.PP] [G.Sym] [G.IsEquiv]
    {i : C.Map B} [i.Total] [i.PP] [i.Sym]
    {j : C.Map D} [j.PP] [j.Sym] (h : (G.comp i).IsoCompatible j) :
    (G.quasi.comp j).IsoCompatible i := by
  have q : (G.quasi.comp G).IsoCompatible B.idMap :=
    ⟨G.quasiSource,G.isIso_quasiSource,G.monoidal_quasiSource,G.respects_quasiSource⟩
  exact (h.symm.post G.quasi).trans <|
    (assoc G.quasi G i).symm.trans <| (q.pre i).trans (id_comp i)

end Sim

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.AbelTheory

/-- Universal property without object-injectivity hypothesis, for
total monoidal abelizations. -/
theorem extendUpToIso [AbelTheory] {C D E : Sheet}
    [C.Tensor] [C.Rectangle] [C.FlatRects]
    [D.Ab] [D.Tensor] [D.Rectangle] [D.RightExact]
    [E.Ab] [E.Tensor] [E.Rectangle] [E.RightExact]
    (j : C.Map D) [j.Total] [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect] [j.FlatImage]
    (F : C.Map E) [F.Total] [F.PP] [F.Sym] [F.Rect] [F.FlatImage] :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP) (_ : H.Sym) (η : (H.comp j).Trans F),
      η.IsIso ∧ η.Monoidal ∧ η.Respects := by
  obtain ⟨B,_,_,_,_,i,_,_,_,_,_,_,_,_,_,inj,_⟩ := tensor C
  obtain ⟨G,_,_,g⟩ := extend i j inj.injOn (by intros; wt)
  obtain ⟨K,_,_,k⟩ := extend i F inj.injOn (by intros; wt)
  obtain ⟨_,gs⟩ := extend_sym g
  obtain ⟨_,ks⟩ := extend_sym k
  have := g.isEquiv
  refine ⟨K.comp G.quasi,inferInstance,inferInstance,inferInstance,?_⟩
  exact (Map.IsoCompatible.assoc K G.quasi j).trans <|
    ((g.isoCompatible gs).quasi_comp.post K).trans (k.isoCompatible ks)

end OAI.NumberTheory.BSD.RADCOM.Sheet.AbelTheory
