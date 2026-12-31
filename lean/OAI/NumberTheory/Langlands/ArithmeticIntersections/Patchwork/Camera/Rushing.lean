module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye.FlashOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film.InkReflection
import OAI.NumberTheory.Langlands.Charts.Price.LightGentle
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye.FlashBill

/-! # Runs with fixed flashes

All the anchor tests can be run with fixed flashes. Starting from a
word (an atom), build static runs for frozen samples, then form larger
runs by direct sums, isomorphisms and harmonic shifts. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera

open scoped Ac
open Measurements CameraEye Reel BLine Charts.Price Filter Set

variable {p : ℕ} [Fact p.Prime]
variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
variable {L : LabelCat C S.sensors} [L.Law]
variable {A B : Row L.cat}
variable {c : Camera p L} {R : c.film.price.Recovery} {T : StudyOf p} {V : Region p}
variable {g f : c.Flashes}

/-- Motion exhibited by a shining kit. -/
def Runs (R : c.film.price.Recovery) (T : StudyOf p) (V : Region p)
    (g : c.Flashes) (u : Ground p → R.S A) : Prop :=
  ∃ (k : c.Kits g A) (l : c.Marks A), c.Bright R T V k l ∧
    ∀ z, pt z ∈ V → R.map (l.x z) = u z

variable {k : c.Kits g A} {l : c.Marks A}

lemma Bright.mono (h : c.Bright R T V k l) {W} (i : W ⊆ V) : c.Bright R T W k l :=
  ⟨h.valid.mono fun _ w => w.mono i, h.shines.mono i⟩

variable (hc : c.Good)
include hc in
private lemma Bright.panel_good (h : c.Bright R T V k l) :
    ∀ᶠ i in c.U.f, ∀ z, pt z ∈ V → ((k i).panel z).Good := by
  by_contra bad
  rw [← Ultrafilter.eventually_not] at bad
  push Not at bad
  obtain ⟨v,hv⟩ := Film.evChoice bad
  have : ∀ᶠ i in c.U.f, (c.ink k i (v i)).Nonempty :=
    (h.valid.and hv).mono fun _ w => w.1.available w.2.1
  change ∀ᶠ i in c.U.f, ∃ _, _ at this
  obtain ⟨a,ha⟩ := Film.evChoice this
  obtain ⟨x,-,d,-,m⟩ := h.shines.realize v a ((hv.mono fun _ w => w.1).and ha)
  have good := (hc.results.admissible x).good
  obtain ⟨i,⟨⟨_,w⟩,g⟩,⟨_,near⟩,u⟩ :=
    ((hv.and good).and (m.and ha)).exists
  have ok := near.good g.lower
  obtain ⟨_,_,eq⟩ := u
  rw [← eq] at ok
  exact w ok

include hc in
lemma Bright.reflects [IsAlgClosed (Ground p)] [Literal.Helpers] [Template.BillInterpolation]
    (ht : T.Admissible) (hv : IsOpen V) (hs : V ⊆ T.region) (h : c.Bright R T V k l) :
    l.Reflects c.film.price c.U.ultra V := by
  apply h.shines.reflects hc.lawful hc.results hc.scale hv
  refine ⟨h.valid.mono fun _ w _ hz => w.available hz, ?_⟩
  intro y J hJ
  have good := (hc.results.admissible y).good
  filter_upwards [hc.eyes, good, h.valid, h.panel_good hc] with i e hy vk hx
  exact Kit.interpolate e hy.upper ht hv hs vk (mul_pos (hc.lawful.scale i) hJ) hx _

variable {u : Ground p → R.S A} {v : Ground p → R.S B}

lemma IsAtom.runs (h : c.IsAtom R T V u) : ∃ g, Runs R T V g u := by
  obtain ⟨g,k,l,q,-,f⟩ := h
  exact ⟨g,k,l,q,f⟩

lemma IsAtom.mono (h : c.IsAtom R T V u) {W} (i : W ⊆ V) : c.IsAtom R T W u := by
  obtain ⟨g,k,l,q,r,f⟩ := h
  exact ⟨g,k,l,q.mono i,r,fun z hz => f z (i hz)⟩

lemma Runs.mono (h : Runs R T V g u) {W} (i : W ⊆ V) : Runs R T W g u := by
  obtain ⟨k,l,q,f⟩ := h
  exact ⟨k,l,q.mono i,fun z hz => f z (i hz)⟩

include hc

lemma IsAtom.mul [Literal.Helpers] (h : c.IsAtom R T V u) (j : c.IsAtom R T V v) :
    c.IsAtom R T V (fun z => R.S.mul (u z) (v z)) := by
  obtain ⟨g,k,l,h,r,f⟩ := h
  obtain ⟨g',k',l',j,r',f'⟩ := j
  refine ⟨fun i => (g i).prod (g' i),
    fun i => ((k i).prod (k' i)).post ((c.proj i).mul A B).hom,
    l.mul l', ⟨?_,?_⟩, Eventually.of_forall (fun _ _ => rfl), ?_⟩
  · filter_upwards [h.valid,j.valid,hc.eyes] with i a b e
    exact (a.prod b e).post _
  · apply (h.shines.mul hc.results j.shines).sub
    filter_upwards [r,r'] with i a b z _
    rw [ink, Kit.ink_post]
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Kit.ink_prod a b z hm
    exact ⟨x,hx,y,hy,rfl⟩
  · intro z hz
    beta_reduce
    rw [← f z hz, ← f' z hz]
    exact R.map_mul _ _

lemma Runs.act (h : Runs R T V g u) (e : A.Iso B) :
    Runs R T V g (fun z => R.S.act e (u z)) := by
  obtain ⟨k,l,h,f⟩ := h
  refine ⟨fun i => (k i).post ((c.proj i).map _ _ e.hom), l.act e,
    ⟨h.valid.mono (fun _ w => w.post _),?_⟩, ?_⟩
  · apply (h.shines.act hc.results e).sub
    refine Eventually.of_forall fun i z _ => ?_
    exact (Kit.ink_post ..).subset
  · intro z hz
    beta_reduce
    rw [← f z hz]
    exact R.map_act _ _

lemma Runs.shift [IsAlgClosed (Ground p)] (h : Runs R T V g u)
    {t} (ht : HarmOn V t) {M : ℝ} (bd : ∀ z, pt z ∈ V → |t z| ≤ M) :
    Runs R T V g (fun z => BT.shift (u z) (t z)) := by
  obtain ⟨k,l,h,f⟩ := h
  refine ⟨fun i => (k i).shift (fun z => c.s i * t z), l.shift c.U.ultra t,
    ⟨h.valid.mono (fun _ w => w.shift (ht.const_mul _)),?_⟩, ?_⟩
  · apply (h.shines.shift hc.lawful hc.results ht bd).sub
    exact Eventually.of_forall fun i z _ => (Kit.ink_shift ..).subset
  · intro z hz
    beta_reduce
    rw [← f z hz]
    exact R.map_shift _ _

lemma Runs.sum [Literal.Helpers] (h : Runs R T V g u) (j : Runs R T V g v) (e : A.Same B) :
    Runs R T V g (fun z => R.S.sum e (u z) (v z)) := by
  obtain ⟨k,l,h,f⟩ := h
  obtain ⟨k',l',j,f'⟩ := j
  refine ⟨fun i => ((k i).post ((c.proj i).map _ _ bip.inl)).combine
    ((k' i).post ((c.proj i).map _ _ bip.inr)), l.sum e l', ⟨?_,?_⟩, ?_⟩
  · filter_upwards [h.valid,j.valid,hc.eyes] with i a b c
    exact (a.post _).combine (b.post _) c
  · exact (h.shines.sum hc.results e j.shines).sub
      (Eventually.of_forall fun _ _ _ => Kit.ink_sum ..)
  · intro z hz
    beta_reduce
    rw [← f z hz, ← f' z hz]
    exact R.map_sum _ _ _

omit hc in
lemma Bright.snapshot (h : c.Bright R T V k l) {z} (hz : pt z ∈ V) :
    ∃ x ∈ l.over (fun _ => z), ∃ m : ∀ i, Mor (g i).port (g i).port,
      Film.Matches x (fun i => (k i).apron z (m i)) := by
  let (i : I) : Nonempty (Mor (g i).port (g i).port) := ⟨aid _⟩
  have : ∀ᶠ i in c.U.f, ∃ m, m ∈ (g i).prints z :=
    h.valid.mono fun _ w => w.shows.nonempty hz
  obtain ⟨m,hm⟩ := Film.evChoice this
  obtain ⟨x,w,t⟩ := h.shines.realize (fun _ => z) (fun i => (k i).apron z (m i))
    (hm.mono fun _ w => ⟨hz, _, w, rfl⟩)
  exact ⟨x,w,m,t⟩

lemma Runs.still (h : Runs R T V g u) {z} (hz : pt z ∈ V) :
    Runs R T V g (fun _ => u z) := by
  obtain ⟨k,l,h,f⟩ := h
  obtain ⟨x,hx,m,w⟩ := h.snapshot hz
  have eq := h.shines.light.constant_fiber hc.results.good hz hx
  refine ⟨fun i => (k i).still z (m i), Fleck.constant x,
    ⟨?_,?_⟩,fun _ _ => eq.trans (f z hz)⟩
  · filter_upwards [h.valid, hc.eyes] with i a e
    exact a.still e _ _
  · exact (Film.Shines.constant hc.results w).sub
      (Eventually.of_forall fun _ _ _ => Kit.ink_still ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera
