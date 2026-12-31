module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif

/-! Transport of Loom data, particularly to retracts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric
open scoped Ac

variable {ι : Type}

section
variable {C : Ac} [Abel C] {X Y : C} {f : Mor X Y}

def Thread (f : Mor X Y) (a : Shutter X) (b : Shutter Y) : Prop :=
  f.push a.lit ≤ b.lit ∧ f.push a.dim ≤ b.dim

namespace Thread
variable {a : Shutter X} {b : Shutter Y}

lemma iris (h : Thread f a b) :
    a.iris ≫ₐ f = f ≫ₐ b.iris :=
  Sb.project_natural _ _ (Mor.sends_iff_push.mpr h.1) (Mor.sends_iff_push.mpr h.2)

lemma keeps (h : Thread f a b) {U} (k : a.Keeps U) :
    b.Keeps (f.push U) := by
  rw [Keeps,castOn, ←Mor.seq_push,←h.iris,Mor.seq_push]
  exact f.push_mono k

lemma both {c : Shutter X} {d : Shutter Y} (h : Thread f a b) (k : Thread f c d)
    (m : a.Compat c) (n : b.Compat d) : Thread f m.both n.both := by
  refine ⟨le_inf ((f.push_mono inf_le_left).trans h.1) ((f.push_mono inf_le_right).trans k.1),
    ?_⟩
  rw [Compat.both_dim,Mor.push_sup]
  exact sup_le_sup h.2 k.2

end Thread

variable [Measured C] [LengthComplete C]


lemma Thread.join {a : ι → Shutter X} {b : ι → Shutter Y}
    (h : ∀ i, Thread f (a i) (b i)) (m : Cohere a) (n : Cohere b) :
    Thread f m.join n.join := by
  constructor
  · rw [Cohere.join_lit,Mor.push_le_iff]
    exact iSup_le fun i => (Mor.push_le_iff ..).mp ((h i).1.trans (n.le_join i).1)
  · rw [Cohere.join_dim n]
    exact le_iInf fun i => (f.push_mono (m.le_join i).2).trans (h i).2

lemma Reel.thread {e : BaseGeo X} {g : BaseGeo Y}
    {σ : Type*} (r : Reel e σ) (s : Reel g σ) (p)
    (v : ∀ y, Thread f (r.v.pre p y) (s.v.pre p y))
    (w : ∀ z, Thread f (r.h.pre p z) (s.h.pre p z))
    (k : ∀ x, Thread f (e.band.pre x) (g.band.pre x)) (t) :
    Thread f (r.weight p t) (s.weight p t) :=
  Thread.join (fun _ => ((v _).both (w _) _ _).both (k _) _ _) _ _

namespace Loom

structure Maps (v : Loom X ι) (w : Loom Y ι) (f : Mor X Y) : Prop where
  width : v.width = w.width
  freq : v.base.freq = w.base.freq
  band (x) : Thread f (v.base.band.pre x) (w.base.band.pre x)
  age (u) : f.push (v.base.age u) ≤ w.base.age u
  pkt (i P x) : f.push ((v.ax i).pkt P x) ≤ (w.ax i).pkt P x

variable {v : Loom X ι} {w : Loom Y ι}

lemma Maps.flip (h : v.Maps w f) (i) {P Q} (n : P ≠ Q) (x) :

    Thread f ((v.ax i).flip n x) ((w.ax i).flip n x) := by
  refine ⟨h.pkt ..,?_⟩
  change f.push ((v.ax i).pkt Q (v.width i - x)) ≤ _
  rw [h.width]
  exact h.pkt ..

lemma Maps.foot (h : v.Maps w f) (u P y) :
    f.push (v.foot u P y) ≤ w.foot u P y :=
  le_inf (le_iInf (fun i => (f.push_mono (le_trans inf_le_left (iInf_le _ i))).trans (h.pkt ..)))
    ((f.push_mono inf_le_right).trans (h.age _))

/-- Smaller loom as a retract. -/
structure Peel (v : Loom X ι) (w : Loom Y ι) (f : Mor X Y)
    (g : Mor Y X) : Prop where
  out : v.Maps w f
  back : w.Maps v g
  cancel : g ≫ₐ f = aid _

end Loom
end

variable {B : Base} [Arith.Coherent B.R] {A A' C : B.R.Bundle}
  {v : Loom A.gen ι} {w : Loom A'.gen ι} {f : Mor A.gen A'.gen}


lemma Loom.Maps.tax [Fintype ι] (h : v.Maps w f) (y) :
    v.tax y = w.tax y := by unfold Loom.tax BaseGeo.L; rw [h.freq]

lemma Thread.left {C' : B.R.Bundle} (g : Mor C.gen C'.gen)
    {r : Shutter A.gen} {s : Shutter A'.gen} (h : Thread f r s) :
    Thread (f ⊗ₐ g) (r.map (ambL A C)) (s.map (ambL A' C')) := by
  change (f ⊗ₐ g).push (ambL A C r.lit) ≤ ambL A' C' s.lit ∧
    (f ⊗ₐ g).push (ambL A C r.dim) ≤ ambL A' C' s.dim
  simp only [ambL_eq,Sb.push_tensor]
  exact ⟨Sb.tensor_mono h.1 le_top,Sb.tensor_mono h.2 le_top⟩

lemma Thread.right {C' : B.R.Bundle} (f : Mor A.gen A'.gen) {g : Mor C.gen C'.gen}
    {r : Shutter C.gen} {s : Shutter C'.gen} (h : Thread g r s) :
    Thread (f ⊗ₐ g) (r.map (ambR A C)) (s.map (ambR A' C')) := by
  change (f ⊗ₐ g).push (ambR A C r.lit) ≤ ambR A' C' s.lit ∧
    (f ⊗ₐ g).push (ambR A C r.dim) ≤ ambR A' C' s.dim
  simp only [ambR_eq,Sb.push_tensor]
  exact ⟨Sb.tensor_mono le_top h.1,Sb.tensor_mono le_top h.2⟩

lemma Loom.Maps.thread (h : v.Maps w f) (m : Rack C.gen ι) (i p t) :
    Thread (f ⊗ₐ aid _) (((lace v m).pair i).weight p t) (((lace w m).pair i).weight p t) :=
  Reel.thread _ _ _
    (fun _ => (h.flip i p.finite _).left _)
    (fun z => Thread.right (r := (m.ax i).flip p.finite z)
      (s := (m.ax i).flip p.finite z) _ (by simp [Thread]))
    (fun _ => (h.band _).left _) _

variable [Fintype ι]


lemma Loom.Maps.cut (h : v.Maps w f) (m : Motif C ι) (e) :
    (f ⊗ₐ aid _).push (m.cut v e) ≤ m.cut w e := by
  rw [Mor.push_le_iff]
  refine m.cut_le v (fun u n P p y t k => ?_)
  rw [h.tax] at k
  rw [←Mor.push_le_iff,Sb.push_tensor,Mor.aid_push]
  exact (Sb.tensor_mono (h.foot ..) le_rfl).trans (m.add_cut w n p k)

namespace Loom.Peel
variable {g} (h : v.Peel w f g) (m : Motif C ι)
include h

omit [Fintype ι] in
lemma foot (u P y) : f.push (v.foot u P y) = w.foot u P y := by
  refine (h.out.foot ..).antisymm (le_trans ?_ (f.push_mono (h.back.foot ..)))
  rw [←Mor.seq_push,h.cancel,Mor.aid_push]

omit [Fintype ι] in
lemma cancelT (C : B.R.Bundle) : (g ⊗ₐ aid C.gen) ≫ₐ (f ⊗ₐ aid _) = aid _ := by
  simp [tMap_seq_tMap,h.cancel]


lemma cut_push (e) : (f ⊗ₐ aid _).push (m.cut v e) = m.cut w e := by
  refine (h.out.cut ..).antisymm (le_trans ?_ (Mor.push_mono _ (h.back.cut ..)))
  rw [←Mor.seq_push,h.cancelT,Mor.aid_push]

lemma cut (e) : (g ⊗ₐ aid _).pull (m.cut v e) = m.cut w e := by
  refine le_antisymm ?_ ((Mor.push_le_iff ..).mp (h.back.cut ..))
  intro x r
  exact (h.out.cut ..) ⟨_,r,by rw [←Mor.seq_apply,h.cancelT]; simp⟩

omit [Fintype ι] in
lemma foot_pull {Q : (A'.tensor C).Cut} {u P y} {Z : C.Cut} :
    (v.foot u P y).tensor Z ≤ (f ⊗ₐ aid _).pull Q ↔
      (w.foot u P y).tensor Z ≤ Q := by
  rw [←Mor.push_le_iff,Sb.push_tensor,Mor.aid_push,h.foot]

lemma cut_pull {e} {Q : (A'.tensor C).Cut} :
    m.cut v e ≤ (f ⊗ₐ aid _).pull Q ↔ m.cut w e ≤ Q := by
  rw [←Mor.push_le_iff,h.cut_push]

lemma woven (k : m.Woven v) : m.Woven w where
  lower l _ p _ _ _ n a _ r :=
    h.foot_pull.mp (k.lower ((h.cut_pull _).mpr l) p n a
      (fun d l s => h.foot_pull.mpr (r d l (by rwa [h.out.tax] at s))))

  upper inj o _ l _ _ r :=
    (h.cut_pull _).mp (k.upper inj o (by rw [h.out.width,h.out.freq]; exact l)
      (fun u n j t s => h.foot_pull.mpr (r u n j t (by rwa [h.out.tax] at s))))
  generate inj o _ _ r :=
    (h.cut_pull _).mp (k.generate inj o
      (fun u n j y t s => h.foot_pull.mpr (r u n j y t (by rwa [h.out.tax] at s))))
  stripe i t e := by
    rw [←h.cut_push]
    exact (h.out.thread ..).keeps (k.stripe ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Loom.Peel
