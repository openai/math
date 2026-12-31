module

public import OAI.NumberTheory.Langlands.AG.BivHomotopy
import Mathlib.CategoryTheory.Limits.EpiMono
public import OAI.NumberTheory.Langlands.AG.Acyclic
public import OAI.NumberTheory.Langlands.AG.Expansion
public import OAI.NumberTheory.Langlands.AG.ChowLocalization
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Vanishing criteria for operations -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

open Langlands

section
variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [Limits.HasPullbacks C]
  {X Y S T U : C} {f : Y ⟶ X}

def Vanishes (α : Op f) (x : S ⟶ X) : Prop :=
  ∀ ⦃U : C⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ S⦄ (s : IsPullback v p f x), α.base s = 0

variable {α : Op f} {x : S ⟶ X} {v : U ⟶ Y} {p : U ⟶ S}


omit [Limits.HasPullbacks C] in
lemma vanishes (s : IsPullback v p f x) (h : α.base s = 0) : α.Vanishes x := by
  intro _ _ _ t
  rw [← rebase_base t s (Category.id_comp _),h,map_zero]

lemma Vanishes.comp (h : α.Vanishes x) (a : T ⟶ S) : α.Vanishes (a ≫ x) := by
  obtain ⟨_,_,_,s⟩ := obtain_pb f x
  intro _ _ _ t
  rw [← rebase_base t s rfl, h,map_zero]

lemma vanishes_base (s : IsPullback v p f x) (a : T ⟶ S) :
    (α.base s).Vanishes a ↔ α.Vanishes (a ≫ x) := by
  constructor
  · intro h
    obtain ⟨_,_,_,t⟩ := obtain_pb p a
    exact vanishes (t.paste_horiz s) (by rw [← base_base α s t, h])
  · intro h _ _ _ t
    rw [base_base,h]

omit [Limits.HasPullbacks C] in
lemma Vanishes.act [Good S] (h : α.Vanishes x)
    (s : IsPullback v p f x) : α.act s = 0 := by
  rw [← base_eval,h]; exact zero_act _

end

open Space
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X Y Z S T U W : Space k} {f : Y ⟶ X}
  [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]

/-- Diamond vanishing criterion by localization. -/
lemma excise {j : S ⟶ X} {i : T ⟶ X} [Mono i]
    (hj : OpenImm j) (hi : BProper i) (e : Set.range (ptMap i) = (Set.range (ptMap j))ᶜ)
    {g : Z ⟶ X} {α : Op f} {β : Op g} (hf : BRep f) (hg : BRep g)
    (ha : α.Vanishes j) (hb : β.Vanishes i)
    {a : W ⟶ Y} {b : W ⟶ Z} (r : IsPullback a b f g) :
    α.thenOp (β.base r.flip) = 0 := by
  apply ext_comp hf
  intro D E F _ _ x v w p q s t z
  rw [thenOp_act _ _ hf (hg.base r.flip) s t, base_act,zero_act,LinearMap.zero_apply]
  obtain ⟨_,_,c,u⟩ := obtain_pb j x
  obtain ⟨_,_,d,n⟩ := obtain_pb c p
  have m := n.paste_horiz u
  have := hj.bsmooth.rep u
  have hz := (α.comm (flatOp j) hj.bsmooth.rep s u n.flip z).symm
  rw [flatOp_act hj.bsmooth.flat m] at hz
  obtain ⟨_,l,k,h⟩ := obtain_pb i (p ≫ x)
  have ha' : α.Vanishes (c ≫ x) := by rw [← u.w]; exact ha.comp _
  rw [ha'.act,LinearMap.zero_apply] at hz
  have := (hj.base m).mono
  have := hj.bsmooth.rep m
  have := h.mono_snd_of_mono
  have := hi.rep h
  obtain ⟨y,ey⟩ := (ch_localization (hj.base m).bsmooth.flat (hi.base h)
    (injective_ptMap _) (by rw [m.flip.range_ptMap,h.flip.range_ptMap,e]; rfl) _).mp hz
  obtain ⟨_,_,_,sq⟩ := obtain_pb q k
  have hb' : β.Vanishes (k ≫ v ≫ f) := by rw [s.w,← h.w]; exact hb.comp _
  rw [← ey,β.natural (sq.paste_horiz (t.paste_horiz r.flip)) _ (hi.base h)
    rfl rfl sq.w,hb'.act,LinearMap.zero_apply,map_zero]

omit [Orientation k] [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k] in
lemma subsingleton_empty [BMLaws (Space k)] [CycleAPI k]
    (hf : BRep f) (e : Y.Pt → False) : Subsingleton (Op f) := by
  constructor
  intro α β
  apply Op.ext
  intro _ T _ x v p s z
  have := hf s
  apply sub_eq_zero.mp
  refine ch_induction (P := (· = 0)) _ rfl (by simp +contextual) (by simp +contextual)
    (fun t => (e (ptMap v t)).elim)

variable {i b : T ⟶ X} {q : X ⟶ T}

omit [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k] in
private lemma self_vanish [Mono i] (hq : BHomotopy q)
    (ei : i ≫ q = 𝟙 _) (eb : b ≫ q = 𝟙 _)
    (hn : ∀ x y, ptMap i x ≠ ptMap b y)
    (β : Op i) : β.Vanishes i := by
  have hi := hq.rep.sec ei
  let g := β.post i (Category.comp_id i)
  have hg : A.pull b g = 0 := by
    obtain ⟨_,v,p,s⟩ := obtain_pb i b
    have he := subsingleton_empty (hi.rep.base s)
      (fun z => hn (ptMap v z) (ptMap p z) (by rw [← ptMap_comp,s.w,ptMap_comp]))
    rw [A.pull_apply,post_base _ hi (.id _) _ s (Category.comp_id _) s,
      he.elim (β.base s) 0, ← postₗ_apply, map_zero]
  have gz : g = 0 := by
    have hp : Function.Bijective (A.pull q) := hq.bijective (.id _) (.id_vert _)
    obtain ⟨x,ex⟩ := hp.2 g
    rw [← ex, ← A.pull_comp,eb,A.pull_id] at hg
    rw [← ex,hg,map_zero]
  have s := (mono_iff_isPullback i).mp inferInstance
  apply vanishes s
  unfold g at gz
  rw [← post_id (β.base s) (.id _), ← post_base (e := Category.comp_id i) _ hi (.id _)
    (.id_vert i) s (Category.comp_id _) s, gz]
  exact map_zero (baseₗ _)

lemma specialization (hq : BHomotopy q)
    (ei : i ≫ q = 𝟙 _) (eb : b ≫ q = 𝟙 _)
    (hn : ∀ x y, ptMap i x ≠ ptMap b y)
    {j : S ⟶ X} (hj : OpenImm j) (e : Set.range (ptMap i) = (Set.range (ptMap j))ᶜ)
    {α : Op f} (hf : BRep f) (ha : α.Vanishes j) :
    α.Vanishes i := by
  have : Mono (i ≫ q) := by rw [ei]; infer_instance
  have := mono_of_mono i q
  have hi := hq.rep.sec ei
  obtain ⟨Q,d,hQ⟩ := hq
  obtain ⟨β,hβ⟩ := hQ.exists_divide hi.rep ei (unit _)
  intro _ a p r
  have hz := excise hj hi e hf hi.rep ha
    (self_vanish hQ.bhomotopy ei eb hn β) r
  have ew : (a ≫ f) ≫ q = p := by rw [r.w,Category.assoc,ei,Category.comp_id]
  have m := assoc Q β (α.base r) hQ.rep hi.rep (hf.base r) ei (Category.comp_id _) r.w.symm ew
  rw [hβ.1,unit_thenAs _ (hf.base r),interchange α β hf hi.rep r rfl,
    ← thenOp,hz,← thenAsₗ_apply,map_zero] at m
  exact m

end OAI.NumberTheory.Langlands.AG.Op
