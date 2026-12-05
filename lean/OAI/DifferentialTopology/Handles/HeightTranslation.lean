module

public import OAI.DifferentialTopology.Handles.NewCap

namespace OAI

@[expose] public section

/-! Height translation germs, and disjoint push-offs. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- A local height with prescribed translation. -/
structure HeightTranslation where
 height : complexTwoSpace → ℝ
 flow : ℝ×complexTwoSpace → complexTwoSpace

namespace HeightTranslation

structure LocalTranslation (q : HeightTranslation) (x : complexTwoSpace) : Prop where
 smoothAt : SmoothAt q.flow (0, x)
 identityAtZero : (fun y=>q.flow (0,y))=ᶠ[𝓝 x] id
 heightShift : ∀ᶠz in 𝓝 (0,x), q.height (q.flow z)=q.height z.2+z.1

structure TranslatesNear (q : HeightTranslation) (K L : Set complexTwoSpace) : Prop where
   translates :∀ x ∈ K, q.LocalTranslation x
   heightZero:∀x∈K,∀ᶠy in 𝓝 x,y∈L→q.height y=0

def agrees (q r:HeightTranslation)(x:complexTwoSpace):Prop:=
    q.height=ᶠ[𝓝 x] r.height ∧ q.flow=ᶠ[𝓝 (0,x)] r.flow

variable {K L A B : Set complexTwoSpace} {q r p : HeightTranslation} {x : complexTwoSpace}

lemma agrees.refl (q : HeightTranslation) (x : complexTwoSpace) : q.agrees q x :=
    ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
lemma agrees.symm (h : q.agrees r x) : r.agrees q x := ⟨h.1.symm, h.2.symm⟩
lemma agrees.trans (h : q.agrees r x) (i : r.agrees p x) : q.agrees p x :=
    ⟨h.1.trans i.1, h.2.trans i.2⟩

@[simp] lemma LocalTranslation.zero (b : q.LocalTranslation x) : q.flow (0, x) = x := b.identityAtZero.self_of_nhds

lemma LocalTranslation.congrNear (b : q.LocalTranslation x) (d : r.agrees q x) :
    r.LocalTranslation x := by
 refine ⟨b.smoothAt.congrOfEqOnNhd d.2, (d.2.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)).trans b.identityAtZero,?_⟩
 filter_upwards[b.heightShift, d.2, (show Tendsto q.flow (𝓝 (0, x)) (𝓝 x) by nth_rewrite 2 [←b.zero]; exact b.smoothAt.continuousAt).eventually d.1,
    tendsto_id.snd_nhds.eventually d.1] with z g h t u
 simp only[id] at u; rw[h, t, u, g]

lemma TranslatesNear.congrNear (s : q.TranslatesNear K L) (e :∀ x ∈ K, r.agrees q x) :
    r.TranslatesNear K L :=
 ⟨fun x m => (s.translates x m).congrNear (e x m), fun x m => ((s.heightZero x m).and (e x m).1).mono
     fun _ h i => h.2.trans (h.1 i)⟩

def SameGerm (r q : HeightTranslation) (K : Set complexTwoSpace) : Prop :=∀ x ∈ K, r.agrees q x

lemma glue (k : IsCompact K) (a : IsCompact A)
    (e :∀ x ∈ K ∩ A, q.agrees r x) :
    ∃ p : HeightTranslation, p.SameGerm q K ∧ p.SameGerm r A := by
 obtain ⟨b, x, y⟩ := glue_germs k a (fun u h => (e u h).1)
 obtain ⟨g, j, i⟩ := glue_germs (isCompact_singleton (x := (0 : ℝ))|>.prod k)
   (isCompact_singleton (x := (0 : ℝ))|>.prod a) (by
    rintro ⟨_, x⟩ ⟨⟨rfl, n⟩, ⟨-, m⟩⟩; exact (e x ⟨n, m⟩).2)
 refine ⟨⟨b, g⟩, fun w m =>?_, fun w m =>?_⟩
 · exact ⟨x.filter_mono (nhds_le_nhdsSet m), j.filter_mono (nhds_le_nhdsSet ⟨rfl, m⟩)⟩
 exact ⟨y.filter_mono (nhds_le_nhdsSet m), i.filter_mono (nhds_le_nhdsSet ⟨rfl, m⟩)⟩

lemma TranslatesNear.combine (s : q.TranslatesNear K L) (h : q.TranslatesNear A B)
    (l : IsClosed L) (b : IsClosed B)
    (m : K ∩ B ⊆ A) (n : A ∩ L ⊆ K) : q.TranslatesNear (K ∪ A) (L ∪ B) := by
 have w : ∀x∈K∪A, ∀ᶠy in 𝓝 x,y∈L→q.height y=0:= by
   rintro x t
   by_cases g:x∈L
   · exact s.heightZero x (t.elim id (fun a => n ⟨a, g⟩))
   filter_upwards[l.compl_mem_nhds g] with y r t using False.elim (r t)
 have z : ∀x∈K∪A, ∀ᶠy in 𝓝 x,y∈B→q.height y=0:= by
   rintro x t
   by_cases g : x ∈ B
   · exact h.heightZero x (t.elim (fun a => m ⟨a, g⟩) id)
   filter_upwards[b.compl_mem_nhds g] with y r t using False.elim (r t)
 exact ⟨fun x e => e.elim (s.translates x) (h.translates x), fun x e => ((w x e).and (z x e)).mono fun _ ⟨a, b⟩ f => f.elim a b⟩

lemma TranslatesNear.glue (s : q.TranslatesNear K L) (h : r.TranslatesNear A B)
 (k : IsCompact K) (l : IsCompact L) (a : IsCompact A) (b : IsCompact B)
 (m : K ∩ B ⊆ A) (n : A ∩ L ⊆ K)
 (e :∀ x ∈ K ∩ A, q.agrees r x) :
 ∃ p : HeightTranslation, TranslatesNear p (K ∪ A) (L ∪ B) ∧ p.SameGerm q K ∧ p.SameGerm r A := by
 obtain ⟨p, g, i⟩ := HeightTranslation.glue k a e
 exact ⟨p, (s.congrNear g).combine (h.congrNear i) l.isClosed b.isClosed m n, g, i⟩

lemma bundle {I : Type}[Finite I] {T U : I → Set complexTwoSpace} {g : I → HeightTranslation}
  (s :∀ i, TranslatesNear (g i) (T i) (U i))
  (k :∀ i, IsCompact (T i)) (l :∀ i, IsCompact (U i))
  (m :∀ i j, T i ∩ U j ⊆ T j)
  (e :∀ i j,∀ x ∈ T i ∩ T j, (g i).agrees (g j) x) :
  ∃ p : HeightTranslation, p.TranslatesNear (⋃i, T i) (⋃i, U i) ∧ ∀ i, p.SameGerm (g i) (T i) := by
 suffices ∀ A : Set I,∃ p : HeightTranslation, p.TranslatesNear (⋃i ∈ A, T i) (⋃i ∈ A, U i) ∧ ∀ i ∈ A, p.SameGerm (g i) (T i) by
    simpa using this univ
 intro A
 induction A, A.toFinite using Set.Finite.induction_on with
 | empty =>

   refine ⟨⟨0, 0⟩, ⟨?_,?_⟩,?_⟩ <;> simp
 | @insert j A _ _ H =>
   obtain ⟨q, a, i⟩ := H
   rw [biUnion_insert, biUnion_insert]
   obtain ⟨p, w, d, f⟩ := (s j).glue a (k j) (l j)
     ((toFinite A).isCompact_biUnion (fun i _ => k i))
     ((toFinite A).isCompact_biUnion (fun i _ => l i))
     (fun y ⟨u, v⟩ => by obtain ⟨t, c, h⟩ := mem_iUnion₂.mp v; exact mem_iUnion₂.mpr ⟨t, c, m j t ⟨u, h⟩⟩)
     (fun _ ⟨u, v⟩ => by obtain ⟨t, c, h⟩ := mem_iUnion₂.mp u; exact m t j ⟨h, v⟩)
     (fun y ⟨u, v⟩ => by obtain ⟨t, c, h⟩ := mem_iUnion₂.mp v; exact (e j t y ⟨u, h⟩).trans (i t c y h).symm)
   exact ⟨p, w, forall_mem_insert.mpr ⟨d, fun r g x h =>
       (f x (mem_iUnion₂.mpr ⟨r, g, h⟩)).trans (i r g x h)⟩⟩

structure GlobalTranslation (q : HeightTranslation) : Prop where
   smoothAt :∀ z, SmoothAt q.flow z
   initial :∀ x, q.flow (0, x) = x

lemma TranslatesNear.extend (s : q.TranslatesNear K L) (k : IsCompact K) :
    ∃ r : HeightTranslation, r.TranslatesNear K L ∧ r.SameGerm q K ∧ r.GlobalTranslation := by
 obtain ⟨b, w, m, t⟩ := exists_smooth_cutoff (isCompact_singleton (x := (0 : ℝ))|>.prod k)
   (p := SmoothAt q.flow) (by rintro ⟨_, _⟩ ⟨rfl, n⟩; exact (s.translates _ n).smoothAt.eventually)
 let h := interpolateWith b (Prod.snd) q.flow
 let r : HeightTranslation := ⟨q.height, fun z => z.2 - h (0, z.2) + h z⟩
 have u : r.SameGerm q K := by
   intro x n
   have v:h =ᶠ[𝓝 (0,x)] q.flow:= (eventually_nhdsSet_iff_forall.mp m (0,x) ⟨rfl,n⟩).mono
      fun _ e => by simp [h, interpolateWith, e]
   refine ⟨EventuallyEq.rfl,?_⟩
   filter_upwards[v, v.comp_tendsto (tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt),
     (s.translates x n).identityAtZero.comp_tendsto continuous_snd.continuousAt] with z g f e
   simp only [comp_apply, id_eq] at f e
   change z.2 - h (0, z.2) + h z = _
   simp[g, f, e]
 refine ⟨r, s.congrNear u, u, fun z =>?_, fun x => sub_add_cancel ..⟩
 have : ∀ x, SmoothAt h x := fun _ => w.interpolateWith_off_smoothAt (by fun_prop) _ (t _)
 change SmoothAt (fun z : ℝ×complexTwoSpace => z.2 - h (0, z.2) + h z) z
 fun_prop

def shift (q : HeightTranslation) (s : ℝ) (x : complexTwoSpace) : complexTwoSpace := q.flow (s, x)
lemma GlobalTranslation.step_zero (h : q.GlobalTranslation) : q.shift 0 = id := funext h.initial
lemma GlobalTranslation.smooth_step (h : q.GlobalTranslation) (s : ℝ) (x : complexTwoSpace) :
    SmoothAt (q.shift s) x := (h.smoothAt (s, x)).right

lemma LocalTranslation.read_push
 (s : q.TranslatesNear K L) (a : x ∈ K) :
    ∀ᶠz in 𝓝 (0,x),z.2∈L→q.height (q.flow z)=z.1:=by
 filter_upwards[(s.translates x a).heightShift, continuous_snd.continuousAt.eventually (s.heightZero x a)] with z h g t
 rw[h, g t, zero_add]

lemma GlobalTranslation.tendsto_push (h : q.GlobalTranslation) (x : complexTwoSpace) :
    Tendsto q.flow (𝓝 (0, x)) (𝓝 x) := by
 nth_rewrite 2 [← h.initial x]; exact (h.smoothAt _).continuousAt

lemma TranslatesNear.separate (s : q.TranslatesNear K L) (h : q.GlobalTranslation)
   (d : IsCompact A) (e : IsCompact B) (u : A ⊆ L) (v : B ⊆ L) (t : A ∩ B ⊆ K) :
   ∀ᶠp in 𝓝 (0:ℝ×ℝ),p.1≠p.2→ Disjoint (q.shift p.1 '' A) (q.shift p.2 '' B):=by
 suffices b:∀x∈A×ˢB,∀ᶠz in 𝓝 ((0:ℝ×ℝ),x),
     z.2 ∈ A ×ˢ B → q.shift z.1.1 z.2.1 = q.shift z.1.2 z.2.2 → z.1.1 = z.1.2 by
   have a: ∀ᶠp in 𝓝 (0:ℝ×ℝ),∀x∈A×ˢB,x∈A×ˢB →
       q.shift p.1 x.1 = q.shift p.2 x.2 → p.1 = p.2 := (d.prod e).eventually_uniform_on_compact b
   filter_upwards[a] with p r n
   refine disjoint_left.2 ?_
   rintro _ ⟨y, a, rfl⟩ ⟨x, b, e⟩; exact n (r (y, x) ⟨a, b⟩ ⟨a, b⟩ e.symm)
 rintro ⟨x, y⟩ ⟨l, m⟩
 let f := 𝓝 ((0 : ℝ×ℝ), x, y)
 have α : Tendsto (fun z => (z.1.1, z.2.1)) f (𝓝 ((0 : ℝ), x)) := by
   exact tendsto_id.fst_nhds.fst_nhds.prodMk_nhds tendsto_id.snd_nhds.fst_nhds
 have β : Tendsto (fun z => (z.1.2, z.2.2)) f (𝓝 ((0 : ℝ), y)) := by
   exact tendsto_id.fst_nhds.snd_nhds.prodMk_nhds tendsto_id.snd_nhds.snd_nhds
 by_cases g : x = y
 · subst y
   filter_upwards[α.eventually (LocalTranslation.read_push s (t ⟨l, m⟩)), β.eventually (LocalTranslation.read_push s (t ⟨l, m⟩))]
      with z b c w j
   exact (b (u w.1)).symm.trans ((congrArg q.height j).trans (c (v w.2)))
 filter_upwards[(((h.tendsto_push x).comp α).sub ((h.tendsto_push y).comp β)).eventually_ne (sub_ne_zero.mpr g)]
   with z n _ j using False.elim (n (sub_eq_zero.2 j))

end HeightTranslation
end DifferentialTopology.Handles

end

end

end OAI
