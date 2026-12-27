module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Mobile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Decomp
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# Forgetting a vertex in the absolute calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open SharedCat

namespace Mobile
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J K R : Finset ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X Y : Diagram J C} {A : C} {τ : Prop} {m n : ℤ}
variable {i : ℝ}

def face (e : K ⊆ J) (s : Faces K) : Faces J :=
  ⟨s.val, s.property.1.trans e,s.property.2⟩

abbrev sub (e : K ⊆ J) : Faces K ⥤ Faces J :=
  (show Monotone (face e) from fun _ _ h => h).functor

abbrev onBlock (X : Diagram J C) (e : K ⊆ J) := sub e ⋙ X

def Legs.onBlock (a : Legs X A) (e : K ⊆ J) : Legs (onBlock X e) A where
  app s := a.app (face e s)
  along _ := a.along _

open HomologicalComplex

private def lo (e : K ⊆ J) : Cell.Embedding (F K) (F J) where
  e := .ofMapLEIff (face e) (fun _ _ => Iff.rfl)
  deg _ := rfl
  inc _ _ := rfl

private lemma lo_range (e : K ⊆ J) (s : Faces J) :
    s ∈ Set.range (lo e) ↔ s.val ⊆ K :=
  ⟨by rintro ⟨t,rfl⟩; exact t.property.1, fun h => ⟨⟨s.val,h,s.property.2⟩,rfl⟩⟩

private lemma lower (e : K ⊆ J) : (lo e).Lower :=
  (lo e).lower (fun _ _ h k => (lo_range ..).mpr
    (Finset.Subset.trans h ((lo_range ..).mp k)))

private lemma subset_erase (s : Faces J) :
    s.val ⊆ J.erase i ↔ i ∉ s.val :=
  ⟨fun h k => Finset.notMem_erase i J (h k),
    fun h _ k => Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem k h,s.property.1 k⟩⟩

private abbrev hi (J R) : Cell.Embedding (zone J R) (F J) :=
  (F J).restrictEmb _ _

private lemma divide (J i) :
    Cell.Decomp (lo (Finset.erase_subset i J)) (hi J {i}) where
  isCompl := by
    rw [hi,Cell.range_restrictEmb]
    suffices core J {i} = (Set.range (lo (Finset.erase_subset i J)))ᶜ from this ▸ isCompl_compl
    ext s
    rw [Set.mem_compl_iff,lo_range, subset_erase,not_not]
    exact Finset.singleton_subset_iff
  lower := lower _

private abbrev drop (i : ℝ) (X : Diagram J C) :=
  (lo (Finset.erase_subset i J)).res X (lower _)

private lemma drop_Q (h : ∀ n ≤ m, (focus X {i}).ExactAt n) :
    Q m (drop i X) where
  iso _ l := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    (((divide J i).ses X).les.quasiIsoAt_g _ (h _ l.le) (h _ (by omega)))
  mono := ((divide J i).ses X).les.mono_g _ (h _ le_rfl).isZero_homology

theorem Expect.put_back {a : Legs X A} {p : Fee C}
    (h : Expect τ m (a.onBlock (Finset.erase_subset i J)) p)
    (low : 1 < m)
    (acy : ∀ n, (focus X {i}).ExactAt n) :
    Expect τ m a p := by
  refine h.pull low (drop i X) (Iso.refl _) ?_ (drop_Q (fun n _ => acy n))
  rw [Iso.refl_hom,Category.id_comp]
  apply point_ext
  intro j hj
  rw [start_point, Category.assoc]
  exact (congrArg (start a ≫ ·)
    ((lo _).res_π X (lower _) 0 (point hj))).trans
    (start_point a ((Finset.erase_subset i J) hj))

/-- Isomorphism away from i. -/
def Off (i : ℝ) (f : X ⟶ Y) : Prop := ∀ s, i ∉ s.val → IsIso (f.app s)

theorem step (hx : Rooted X) (hy : Rooted Y)
    (f : X ⟶ Y) (o : Off i f) : Q (reach J) (map f) := by
  by_cases e : i ∈ J
  swap
  · exact Q.of_app _ f (fun s => o s (fun hi => e (s.property.1 hi)))
  have x := drop_Q (hx.point e)
  have y := drop_Q (hy.point e)
  let b := lo (Finset.erase_subset i J)
  have h : Q (reach J) (map (b.pullMap f)) := Q.of_app _ _ fun s =>
    o (b s) ((subset_erase _).mp s.property.1)
  have eq (n) :
      homologyMap (map f) n ≫ homologyMap (drop i Y) n =
      homologyMap (drop i X) n ≫ homologyMap (map (b.pullMap f)) n := by
    rw [← homologyMap_comp, b.res_naturality, homologyMap_comp]
  constructor
  · intro n l
    have := x.iso n l
    have := y.iso n l
    have := h.iso n l
    have : IsIso (homologyMap (map f) n ≫ homologyMap (drop i Y) n) := by rw [eq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (homologyMap (drop i Y) n)
  · have := x.mono
    have := h.mono
    exact mono_of_mono_fac (eq _)

private lemma test {κ ν μ : Type} [Preorder κ] [Preorder ν] [Preorder μ]
    [Finite κ] [Finite ν] [Finite μ]
    {c : Cell κ} {d : Cell ν} {e : Cell μ}
    {lo : Cell.Embedding d c} {hi : Cell.Embedding e c}
    (h : Cell.Decomp lo hi)
    {X Y : κ ⥤ C} (f : X ⟶ Y)
    (o : ∀ s, IsIso (f.app (lo s)))
    (hx : (e.cochain (hi.pull X)).ExactAt n)
    (hy : ((c).cochain Y).ExactAt n) :
    ((c).cochain X).ExactAt n := by
  have : Mono (homologyMap (lo.res X h.lower) n) :=
    (h.ses X).les.mono_g n hx.isZero_homology
  have : IsIso (lo.pullMap f) := (NatTrans.isIso_iff_isIso_app _).mpr o
  have : IsIso (d.cochainMap (lo.pullMap f)) :=
    (inferInstance : IsIso (d.cochainFunctor.map _))
  have z : homologyMap (lo.res X h.lower) n = 0 := by
    rw [← cancel_mono (homologyMap (d.cochainMap (lo.pullMap f)) n),
      ← homologyMap_comp, ← lo.res_naturality, homologyMap_comp,
      hy.isZero_homology.eq_of_tgt (homologyMap _ n) 0, zero_comp, zero_comp]
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_mono (homologyMap (lo.res X h.lower) n), z, comp_zero, comp_zero]

private def compel (J R i) : Cell.Embedding (zone J (insert i R)) (zone J R) where
  e := .ofMapLEIff (fun s => ⟨s.val,(Finset.subset_insert ..).trans (Core.root s)⟩) (fun _ _ => Iff.rfl)
  deg _ := rfl
  inc _ _ := rfl

lemma step_focus (f : X ⟶ Y) (o : Off i f)
    (hx : (focus X (insert i R)).ExactAt n) (hy : (focus Y R).ExactAt n) :
    (focus X R).ExactAt n := by
  let s : Set (Core J R) := {p | i ∉ p.val.val}
  have l : IsLowerSet s := fun _ _ h k u => k (h u)
  have d : Cell.Decomp ((zone J R).restrictEmb s l.ordConnected) (compel J R i) := by
    constructor
    · rw [Cell.range_restrictEmb]
      have : Set.range (compel J R i) = sᶜ := by
        ext p
        change _ ↔ ¬ i ∉ p.val.val
        rw [not_not]
        refine ⟨?_, fun h => ⟨⟨p.val,Finset.insert_subset h (Core.root p)⟩,rfl⟩⟩
        rintro ⟨q,rfl⟩
        exact Core.root q (Finset.mem_insert_self ..)
      rw [this]; exact isCompl_compl
    · apply Cell.Embedding.lower; rwa [Cell.range_restrictEmb]
  exact test d (Functor.whiskerLeft (toFaces J R) f) (fun p => o p.val.val p.property) hx hy

/-! ## Free vertex -/

namespace Core

variable {s t : Core J R} {G : Core J R ⥤ C}

def rise (h : i ∈ J) (s : Core J R) : Core J R :=
  ⟨⟨insert i s.val.val,Finset.insert_subset h (sub s),Finset.insert_nonempty ..⟩,
    (root s).trans (Finset.subset_insert ..)⟩

lemma le_rise (h : i ∈ J) (s : Core J R) : s ≤ rise h s := Finset.subset_insert ..

lemma down (hr : (t.val.val.erase i).Nonempty) (d : i ∉ R) (h : i ∈ J) (a : i ∈ t.val.val) :
    ∃ s : Core J R, i ∉ s.val.val ∧ rise h s = t := by
  have k : R ⊆ t.val.val.erase i :=
    fun _ b => Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem b d, root t b⟩
  exact ⟨⟨⟨_,(Finset.erase_subset ..).trans (sub t),hr⟩,k⟩,
    Finset.notMem_erase _ _,Subtype.ext (Subtype.ext (Finset.insert_erase a))⟩

lemma inc_rise (h : i ∈ J) (d : i ∉ s.val.val) :
    (zone J R).inc s (rise h s) = 1 ∨ (zone J R).inc s (rise h s) = -1 := by
  rw [show (zone J R).inc s (rise h s) = _ from Cube.inc_insert _ _ d]
  exact neg_one_pow_eq_or ℤ _

lemma mem_faces (h : i ∈ J) (d : i ∉ s.val.val) :
    (zone J R).inc s (rise h s) ≠ 0 := by
  rcases inc_rise h d with a|a <;> rw [a] <;> decide

lemma rival (h : i ∈ J) (d : i ∉ s.val.val)
    (k : (zone J R).inc t (rise h s) ≠ 0) (n : t ≠ s) :
    i ∈ t.val.val := by
  change Cube.inc t.val.val (insert i s.val.val) ≠ 0 at k
  obtain ⟨j,a,e⟩ := Cube.inc_ne_zero.mp k
  have : i ∈ insert j t.val.val := e.symm ▸ Finset.mem_insert_self ..
  rcases Finset.mem_insert.mp this with rfl|k
  · apply (n (Subtype.ext (Subtype.ext ?_))).elim
    exact (Finset.erase_insert a).symm.trans
      ((congrArg (·.erase i) e).trans (Finset.erase_insert d))
  · exact k

variable (h : i ∈ J) (g : ∀ s, IsIso (G.map (homOfLE (le_rise h s))))

include g in
lemma iso_edge (d : i ∉ s.val.val) :
    IsIso ((zone J R).edge G s (rise h s)) := by
  rw [Cell.edge_of_le _ _ (le_rise h s)]
  rcases inc_rise h d with a|a
  · rw [a,one_smul]
    exact g s
  · rw [a,neg_smul,one_smul]
    have := g s
    exact ⟨-inv (G.map (homOfLE (le_rise h s))),by simp,by simp⟩

local notation "c" => zone J R
local notation "K'" => Cell.cochain c G

private lemma delta (x : A ⟶ (K').X n)
    (zero : ∀ t : Core J R, i ∈ t.val.val → x ≫ (c).π G n t = 0)
    (d : i ∉ s.val.val) :
    (x ≫ (K').d n (n+1)) ≫ (c).π G (n+1) (rise h s) =
    (x ≫ (c).π G n s) ≫ (c).edge G s (rise h s) := by
  rw [Category.assoc, Cell.d_π, Cell.comp_δ]
  exact Finset.sum_eq_single_of_mem _ ((c).mem_faces.mpr (mem_faces h d)) (fun t k ne => by
    dsimp only
    rw [zero t (rival h d ((c).mem_faces.mp k) ne), zero_comp])

include g

private lemma kill (x : A ⟶ (K').X n) (hx : x ≫ (K').d n (n+1) = 0)
    (zero : ∀ t : Core J R, i ∈ t.val.val → x ≫ (c).π G n t = 0) : x = 0 := by
  apply Cell.π_ext
  intro s _
  rw [zero_comp]
  by_cases d : i ∈ s.val.val
  · exact zero s d
  · have := iso_edge h g d
    rw [← cancel_mono ((c).edge G s (rise h s)), ← delta h x zero d, hx, zero_comp, zero_comp]

private lemma solve (hr : ∀ t : Core J R, t.val.val = {i} → IsZero (G.obj t))
    (e : i ∉ R) (n : ℤ)
    (x : A ⟶ (K').X (n+1)) (hx : x ≫ (K').d (n+1) (n+1+1) = 0) :
    ∃ y, y ≫ (K').d n (n+1) = x := by
  let f (s : Core J R) : A ⟶ G.obj s :=
    if d : i ∈ s.val.val then 0 else
      have := iso_edge h g d
      (x ≫ (c).π G (n+1) (rise h s)) ≫ inv ((c).edge G s (rise h s))
  let y := (c).lift G n (fun s _ => f s)
  have zero (t : Core J R) (d : i ∈ t.val.val) : y ≫ (c).π G n t = 0 := by
    by_cases a : (c).deg t = n
    · exact ((c).lift_π G _ _ a).trans (_root_.dite_eq_left d)
    · rw [Cell.π_zero _ _ a, comp_zero]
  refine ⟨y,sub_eq_zero.mp (kill h g _ ?_ ?_)⟩
  · rw [Preadditive.sub_comp,hx,Category.assoc,d_comp_d,comp_zero,sub_self]
  · intro t k
    by_cases a : (c).deg t = n+1
    swap
    · rw [Cell.π_zero _ _ a, comp_zero]
    rcases Finset.eq_empty_or_nonempty (t.val.val.erase i) with q|q
    · have l : t.val.val = {i} := by rw [← Finset.insert_erase k,q]; rfl
      exact (hr t l).eq_of_tgt _ _
    obtain ⟨s,d,rfl⟩ := down q e h k
    have := (c).step (mem_faces h d)
    have eq : (c).deg s = n := by omega
    have := iso_edge h g d
    rw [Preadditive.sub_comp, sub_eq_zero, delta h y zero d, (c).lift_π G _ _ eq]
    dsimp only [f]
    rw [_root_.dite_eq_right d, Category.assoc, IsIso.inv_hom_id,Category.comp_id]

theorem free (hr : ∀ t : Core J R, t.val.val = {i} → IsZero (G.obj t))
    (e : i ∉ R) (m : ℤ) :
    (K').ExactAt m := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,(sub_add_cancel ..).symm⟩
  obtain ⟨y,k⟩ := solve h g hr e n ((K').iCycles _) (iCycles_d ..)
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_epi ((K').homologyπ _), Category.comp_id, comp_zero,
    ← cancel_mono ((K').homologyι _), homology_π_ι, ← k, Category.assoc,
    d_pOpcycles, comp_zero, zero_comp]

end Core
end Mobile
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
