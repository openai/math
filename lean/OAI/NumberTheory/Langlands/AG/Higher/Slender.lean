module

public import OAI.NumberTheory.Langlands.AG.Higher.Strip
import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding

/-!
# Image and localization criteria

Small = finite fibers on k-points. Proper small surjections are onto
on chains. Proper injective + complementary open immersion gives
degreewise exact in the middle. Thus the `Lock` lemma (acyclic cokernel
of open restrictions) will give localization in homology (`Strip`).
Sufficient criterion `unlatch` via normalization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology CycleAPI Cy
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z : Space k} {f : X ⟶ Y}

abbrev OntoK (f : X ⟶ Y) := Function.Surjective (f.app : X.BasePts → Y.BasePts)
abbrev MonoK (f : X ⟶ Y) := Function.Injective (f.app : X.BasePts → Y.BasePts)
abbrev BijK (f : X ⟶ Y) := Function.Bijective (f.app : X.BasePts → Y.BasePts)
def SmallK (f : X ⟶ Y) := ∀ y : Y.BasePts, (f.app ⁻¹' {y}).Finite

lemma MonoK.small (h : MonoK f) : SmallK f :=
  fun _ => (Set.finite_singleton _).preimage h.injOn

lemma MonoK.along (h : MonoK f) (n) : MonoK (along f n) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ he
  obtain ⟨p,q⟩ := Prod.mk.inj he
  exact Prod.ext (h p) q

lemma OntoK.along (h : OntoK f) (n) : OntoK (along f n) := by
  rintro ⟨y,a⟩; obtain ⟨x,rfl⟩ := h y; exact ⟨(x,a),rfl⟩

lemma SmallK.along (h : SmallK f) (n) : SmallK (along f n) := by
  rintro ⟨y,a⟩
  refine ((h y).prod (Set.finite_singleton a)).subset ?_
  rintro ⟨x,b⟩ he
  exact Prod.mk.inj he

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] [Good Y]

lemma OntoK.pt (h : OntoK f) : Function.Surjective (ptMap f) :=
  all_tr (S:=Set.range (ptMap f)) (cp_range f) (by rw [tr_range]; exact h)

lemma MonoK.pt (h : MonoK f) : Function.Injective (ptMap f) := by
  have H {x y} (e : ptMap f x = ptMap f y) : x ≤ y := by
    have c : IsConstructible (closure {x}) := isClosed_closure.cstr
    apply pt_le_iff.mpr
    refine of_tr_sub ((PlotAPI.image f c).pre_noeth (continuous_ptMap f)) c ?_ (show
      ptMap f y ∈ ptMap f '' closure {x} from ⟨x, subset_closure rfl,e⟩)
    rw [tr_pre,tr_image f c,h.preimage_image]
  have := PlotAPI.t0 X
  intro x y e
  exact le_antisymm (H e) (H e.symm)

lemma SmallK.dim (h : SmallK f) (x : X.Pt) : iDim (ptMap f x) = iDim x := by
  have c : IsConstructible (closure {ptMap f x}) := isClosed_closure.cstr
  apply (ptMap_le _ _).antisymm
  have a := c.pre_noeth (continuous_ptMap f)
  apply (thin_tr a).mp _ (show ptMap f x ∈ closure {_} from subset_closure rfl)
  refine thin_fiber f (a.pre_noeth (rat_cont _)) ?_ ?_ (add_zero _).le
  · rw [tr_pre]
    exact le_trans (wt_mono (Set.image_subset_iff.mpr (fun _ h => h))) ((thin_tr c).mpr
      (fun _ hy => iDim_le (PlotAPI.finite _) (pt_le_iff.mpr hy)))
  · exact fun y _ => wt_finite.mpr ((h y).subset Set.inter_subset_right)

variable {n : ℕ} {i : ℤ}

lemma Clean.small {s} (h : Clean i s) (hf : SmallK f) :
    Clean i (ptMap (along f n) ⁻¹' s) := by
  intro m e he x hx
  have sq := rush_pb f e
  change ptMap (along f n) (ptMap (rush X e) x) ∈ s at hx
  rw [← ptMap_comp,← sq.w,ptMap_comp] at hx
  show iDim x ≤ _
  rw [← (hf.along m).dim]
  exact h e he hx

lemma Ready.small (hf : SmallK f) {x : (pad X n).Pt}
    (h : Ready i (ptMap (along f n) x)) : Ready i x :=
  ⟨((hf.along n).dim x).symm.trans h.1,
    (h.2.small hf).sub <| closure_minimal
      (Set.singleton_subset_iff.mpr (show ptMap _ x ∈ closure {_} from subset_closure rfl))
      (isClosed_closure.preimage (continuous_ptMap _))⟩

omit [Orientation k] [Desk k] [Good X] [Good Y] in
lemma along_prop (h : BProper f) (n) : BProper (along f n) :=
  h.base (along_pb f n).flip

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] [Good Y] in
lemma along_range (f : X ⟶ Y) (n) :
    Set.range (ptMap (along f n)) = ptMap (shelf Y n) ⁻¹' Set.range (ptMap f) := by
  simpa using (along_pb f n).pt_image_preimage Set.univ

lemma lift_send (hf : BProper f) (h : SmallK f)
    {z : block Y n} (hz : z ∈ chain Y i n)
    (hr : z ∈ supported (Set.range (ptMap (along f n)))) :
    ∃ w ∈ chain X i n, send f n w = z := by
  have : z ∈ supported ({x | Ready i x} ∩ Set.range (ptMap (along f n))) :=
    fun _ hx => ⟨hz hx,hr hx⟩
  show z ∈ (chain X i n).map (send f n)
  refine SetLike.le_def.mp ?_ this
  rw [supported_span, Submodule.span_le]
  rintro _ ⟨_,⟨hy,⟨x,rfl⟩⟩,rfl⟩
  have hp := pushWeight_pos (along_prop hf n) ((h.along n).dim x)
  refine ⟨_, (chain X i n).smul_mem (pushWeight (along f n) x)⁻¹
    (gen_chain.mpr (Ready.small h hy)),?_⟩
  rw [send,map_smul,push_gen,← mul_smul, inv_mul_cancel₀ hp.ne', one_smul]

lemma inj_send (hf : BProper f) (h : MonoK f) (n) : Function.Injective (send f n) :=
  push_injective (along_prop hf _) (h.along n).pt

lemma onto_send (hf : BProper f) (h : SmallK f) (ho : OntoK f)
    {z : block Y n} (hz : z ∈ chain Y i n) :
    ∃ w ∈ chain X i n, send f n w = z :=
  lift_send hf h hz fun y _ => (ho.along n).pt y

lemma bij_send (hf : BProper f) (h : BijK f) (i) :
    (script X i).Bij (script Y i) (send f) where
  toMap := send_map hf i
  ker _ he := inj_send hf h.1 _ (he.trans (map_zero _).symm)
  surj := onto_send hf (MonoK.small h.1) h.2

lemma pe_rad {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (hf : PerfectEquiv p f) : BProper f ∧ BijK f :=
  ⟨(ChowModelAPI.perfect_equiv hf (.of_good _)).proper, hf _⟩

-- Open restriction
variable {w : block Y n}

omit [Biv (Space k)] [Orientation k] [Desk k] [Good X] [Good Y] [ChowBM k] in
lemma along_open (h : OpenImm f) (n) : OpenImm (along f n) :=
  h.base (along_pb f n).flip

lemma back_zero (h : OpenImm f) :
    back f n w = 0 ↔
    w ∈ supported (ptMap (shelf Y n) ⁻¹' (Set.range (ptMap f))ᶜ) := by
  rw [back,ker_pull (along_open h n).bsmooth.flat,along_range]; rfl

def lip (f : X ⟶ Y) (i : ℤ) (n : ℕ) : Submodule ℚ (block X n) :=
  (chain Y i n).map (back f n)

lemma mem_lip (h : OpenImm f) {z : block X n} :
    z ∈ lip f i n ↔ z ∈ supported (ptMap (along f n) ⁻¹' {y | Ready i y}) := by
  have j := along_open h n
  have := j.mono
  rw [lip,chain,back,pull_supported_eq j.bsmooth.flat (injective_ptMap _)]

def scarf (i : ℤ) (h : OpenImm f) : Polish X where
  null := lip f i
  stable := by
    rintro n m _ ⟨w,hw,rfl⟩ e
    exact ⟨_,page_chain hw e,(page_back h.bsmooth hw e).symm⟩

lemma unlatch (h : OpenImm f)
    (solve : ∀ t z, z ∈ chain X i (t+1) → (∀ j, skip X j z ∈ lip f i t) →
      z ∈ lip f i (t+1) ⊔ (script X i).b t) :
    (script Y i).Loose (script X i) (back f) := by
  intro t z hz hd
  obtain ⟨w,hw,b,fg⟩ := (scarf i h).clean hz hd
  obtain ⟨_,⟨u,hu,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp (solve _ _ hw fg)
  exact ⟨u,hu,by
    convert ((script X i).b t).add_mem b hv using 1; abel⟩

variable (k) in
class Lock : Prop where
  loose {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} :
    OpenImm f → ∀ i, (script Y i).Loose (script X i) (back f)

structure Door (f : X ⟶ Y) (g : Z ⟶ Y) : Prop where
  proper : BProper f
  inj : MonoK f
  op : OpenImm g
  pair : Set.range (ptMap f) = (Set.range (ptMap g))ᶜ

namespace Door
variable {g : Z ⟶ Y}

lemma strip [Lock k] [Good Z] (h : Door f g) (i) :
    (script X i).Strip (script Y i) (script Z i) (send f) (back g) where
  c := script_laws _ _
  d := script_laws _ _
  e := script_laws _ _
  left := send_map h.proper _
  right := back_map h.op.bsmooth (add_zero _)
  inj := inj_send h.proper h.inj
  comp _ := by
    rw [back_zero h.op, ← h.pair, ← along_range]
    exact push_supported (fun _ _ => Set.mem_range_self _) supported_univ
  mid hw hz := by
    rw [back_zero h.op, ← h.pair, ← along_range] at hz
    exact lift_send h.proper h.inj.small hw hz
  loose := Lock.loose h.op _

omit [Good X] in
lemma close (p : BProper f) (m : MonoK f) :
    Door f (locus.incl (Set.range (ptMap f))ᶜ) where
  proper := p
  inj := m
  op := openImm_onSet (closedMap p).isClosed_range.isOpen_compl
  pair := (compl_compl _).symm.trans (congrArg _ (range_ptMap_onSet _)).symm

omit [Good Y] in
lemma outside (op : OpenImm g) :
    Door (locus.incl (Set.range (ptMap g))ᶜ) g where
  proper := bproper_locus op.isOpen.isClosed_compl
  inj := app_injective _
  op := op
  pair := range_ptMap_onSet _

variable {S X' Z' : Space k} {a : S ⟶ Y}
  {i : X' ⟶ X} {j : Z' ⟶ Z} {f' : X' ⟶ S} {g' : Z' ⟶ S}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] [Good Y] in
lemma pt_eq (s : IsPullback i f' f a) :
    Set.range (ptMap f') = ptMap a ⁻¹' Set.range (ptMap f) := by
  simpa using s.flip.pt_image_preimage Set.univ

omit [Orientation k] [Desk k] [Good X] [Good Y] in
lemma base (h : Door f g) (s : IsPullback i f' f a)
    (t : IsPullback j g' g a) : Door f' g' where
  proper := h.proper.base s
  inj := by
    intro x y e
    refine s.app_ext (h.inj ?_) e
    show (i ≫ f).app x = (i ≫ f).app y
    rw [s.w]
    exact congrArg a.app e
  op := h.op.base t
  pair := by rw [pt_eq s,h.pair,pt_eq t]; rfl
