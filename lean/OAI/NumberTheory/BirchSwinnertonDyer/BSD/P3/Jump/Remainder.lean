module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Plane.Axes

/-! # Triangular remainder

For a valid bow and total-degree weight m, take remainders in X:
truncate in the bow coordinates across the full simplex allowed by Y aperture.
We define a total operator by clipping to this simplex first (homogeneous truncation).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}

open FM

section

variable {C : Type*} [Category* C] [Abelian C] {X : C}

def project (S T : Subobject X) (a : End X) : End X :=
  Classical.epsilon fun b => ∀ x, b ❯ x ∈ S ∧ a ❯ x - b ❯ x ∈ T

lemma project_spec (S T : Subobject X) (a : End X) (h : Disjoint S T)
    (ha : ∀ x, a ❯ x ∈ S ⊔ T) :
    ∀ x, project S T a ❯ x ∈ S ∧ a ❯ x - project S T a ❯ x ∈ T := by
  apply Classical.epsilon_spec (p := fun b => ∀ x, b ❯ x ∈ S ∧ a ❯ x - b ❯ x ∈ T)
  refine exists_end (fun x y => y ∈ S ∧ a ❯ x - y ∈ T) ?_ ?_ ?_
  · intro x
    obtain ⟨y,hy,z,hz,e⟩ := mem_sup.mp (ha x)
    refine ⟨y, ⟨hy,by simpa [← e]⟩, ?_⟩
    rintro b ⟨hb,ht⟩
    have : y - b ∈ S ⊓ T :=
      mem_inf.mpr ⟨S.sub_mem hy hb,by
        rw [show y - b = a ❯ x - b - z by rw [← e]; abel]
        exact T.sub_mem ht hz⟩
    symm
    simpa [h.eq_bot, sub_eq_zero] using this
  · rintro _ _ _ _ ⟨hy,ht⟩ ⟨hy',ht'⟩
    exact ⟨S.add_mem hy hy', by rw [map_add,add_sub_add_comm]; exact T.add_mem ht ht'⟩
  · rintro _ _ ⟨hy,ht⟩ z
    exact ⟨S.smul_mem z hy, by rw [map_smul, ← smul_sub]; exact T.smul_mem z ht⟩

end


namespace Plane

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} (P : Plane W) (B : Bow p) (S R : Rod p)

def chop (m d : ℝ) : End W.room :=
  project (P.total m d) (P.initial m d) 1

def remainder (m d : ℝ) : End W.room :=
  project (P.padX.deg d ⊓ P.total m P.y.A) (P.order B d ⊓ P.total m P.y.A)
    (P.chop m P.y.A)

variable {m d : ℝ} {f : El W.room}

lemma chop_spec (hm : 0 ≤ m) (d f) :
    P.chop m d ❯ f ∈ P.total m d ∧ f - P.chop m d ❯ f ∈ P.initial m d := by
  have b := P.mono.blade_total (P.homog_zero hm) d
  have hd := b.disjoint
  have hs := b.split
  change Disjoint (_ ⊓ ⊤) (_ ⊓ ⊤) at hd
  change ⊤ = (_ ⊓ ⊤) ⊔ (_ ⊓ ⊤) at hs
  rw [inf_top_eq, inf_top_eq] at hd hs
  simpa only [chop,one_act] using project_spec _ _ 1 hd (fun _ => by rw [← hs]; exact mem_top _) f


lemma chop_unique (hm : 0 ≤ m) {g} (hg : g ∈ P.total m d) (h : f - g ∈ P.initial m d) :
    P.chop m d ❯ f = g := by
  obtain ⟨ha,hb⟩ := P.chop_spec hm d f
  exact (P.mono.blade_total (P.homog_zero hm) d).unique (mem_top _) (mem_top _) ha hg
    (by simpa using Subobject.sub_mem _ h hb)

lemma chop_fix (hm : 0 ≤ m) (hf : f ∈ P.total m d) :
    P.chop m d ❯ f = f :=
  P.chop_unique hm hf (by simp)

lemma chop_zero (hm : 0 ≤ m) (hf : f ∈ P.initial m d) :
    P.chop m d ❯ f = 0 :=
  P.chop_unique hm (Subobject.zero_mem _) (by simpa)

lemma chop_swap (d) : P.swap.chop 1 d = P.chop 1 d := by
  rw [chop,P.total_swap,P.initial_swap]; rfl

lemma Lens.chop {P : Plane W} {B} (c : P.Lens B (.root 0)) (h : P.Homog B m)
    (hf : f ∈ c.frame) {Q} (hp : c.chart.Forces f Q) (d) :
    c.chart.Forces (P.chop m d ❯ f) Q :=
  (c.blade_total h d).preserves hf (P.chop_spec h.nonneg d f).1
    (P.chop_spec h.nonneg d f).2 hp


lemma chop_total (hm : 0 ≤ m) {M} (hf : f ∈ P.total m M) (d) :
    P.chop m d ❯ f ∈ P.total m M :=
  (P.mono.total_rod hm _).take (mem_top _)
    (P.mono.chop (P.homog_zero hm) (mem_top _) ((P.mono.total_rod hm _).gives hf) d)

namespace Valid

variable {P B} (h : P.Valid B m)
include h

abbrev full (R) := h.tent R le_rfl

lemma remainder_spec (d f) :
    P.remainder B m d ❯ f ∈ P.padX.deg d ∧
    P.remainder B m d ❯ f ∈ P.total m P.y.A ∧
    P.chop m P.y.A ❯ f - P.remainder B m d ❯ f ∈ P.order B d := by
  have b := (h.full (.root 0)).blade d
  obtain ⟨ha,hb⟩ := project_spec _ _ (P.chop m P.y.A) b.disjoint (fun x => by
    rw [← b.split]; exact (P.chop_spec h.nonneg _ x).1) f
  rw [FM.mem_inf] at ha hb
  exact ⟨ha.1,ha.2,hb.1⟩

lemma remainder_low (d f) : P.remainder B m d ❯ f ∈ P.padX.deg d :=
  (h.remainder_spec d f).1

lemma remainder_full (d f) : P.remainder B m d ❯ f ∈ P.total m P.y.A :=
  (h.remainder_spec d f).2.1

lemma remainder_order (hf : f ∈ P.total m P.y.A) (d) :
    f - P.remainder B m d ❯ f ∈ P.order B d := by
  simpa only [P.chop_fix h.nonneg hf] using (h.remainder_spec d f).2.2


lemma remainder_unique' {g} (hg : g ∈ P.total m P.y.A) (hl : g ∈ P.padX.deg d)
    (he : P.chop m P.y.A ❯ f - g ∈ P.order B d) :
    P.remainder B m d ❯ f = g := by
  obtain ⟨ha,hb,hc⟩ := h.remainder_spec d f
  exact ((h.full (.root 0)).blade d).unique hb hg ha hl
    (by simpa using Subobject.sub_mem _ he hc)

lemma remainder_unique (hf : f ∈ P.total m P.y.A) {g} (hg : g ∈ P.total m P.y.A)
    (hl : g ∈ P.padX.deg d) (he : f - g ∈ P.order B d) :
    P.remainder B m d ❯ f = g :=
  h.remainder_unique' hg hl (by rwa [P.chop_fix h.nonneg hf])

lemma remainder_fix (hf : f ∈ P.total m P.y.A) (hl : f ∈ P.padX.deg d) :
    P.remainder B m d ❯ f = f :=
  h.remainder_unique hf hf hl (by simp)

lemma remainder_zero (hf : f ∈ P.total m P.y.A) :
    P.remainder B m d ❯ f = 0 ↔ f ∈ P.order B d :=
  ⟨fun hz => by simpa only [hz,sub_zero] using h.remainder_order hf d,
   fun hf' => h.remainder_unique hf (by simp) (by simp) (by simpa)⟩

variable {R}

lemma forces (d) (hf : f ∈ P.total m P.y.A) {Q} (hp : (h.full R).chart.Forces f Q) :
    (h.full R).chart.Forces (P.remainder B m d ❯ f) Q :=
  ((h.full R).blade d).preserves hf (h.remainder_low ..) (h.remainder_order hf d) hp


lemma preserves (d) (hf : f ∈ P.total m P.y.A) {U Q} (hu : (h.full R).chart.Face U Q)
    (hf' : f ∈ U) : P.remainder B m d ❯ f ∈ U :=
  hu.take (h.remainder_full ..) (h.forces d hf (hu.gives hf'))

lemma remainder_total {M} (hf : f ∈ P.total m M) (d) :
    P.remainder B m d ❯ f ∈ P.total m M := by
  rcases le_total M P.y.A with hm|hm
  · exact h.preserves d (mem_of_le (P.total_mono _ hm) hf) ((h.full (.root 0)).total h M) hf
  · exact mem_of_le (P.total_mono _ hm) (h.remainder_full ..)

lemma remainder_rod (hf : f ∈ P.total m P.y.A) {a} (hf' : f ∈ W.order P.y R a) (d) :
    P.remainder B m d ❯ f ∈ W.order P.y R a :=
  h.preserves d hf ((h.full R).orderY a) hf'

lemma remainder_van (hf : f ∈ P.total m P.y.A) (a : Center p)
    (hf' : f ∈ P.padY.van a.val d) (r) :
    P.remainder B m r ❯ f ∈ P.padY.van a.val d :=
  h.preserves _ hf ((h.full (.root a)).vanY d) hf'

end Valid

def base (W' : Window p C) : Plane W' := ⟨P.x,P.y,P.sep⟩

lemma Valid.base {P : Plane W} {B} (h : P.Valid B m) (W') : (P.base W').Valid B m :=
  ⟨h.nonneg,h.scales⟩


variable {W' : Window p C}

/-- A map preserving tests. -/
def Carries (z : W.room ⟶ W'.room) :=
  ∀ ⦃U d x⦄, x ∈ P.test U d → ap z x ∈ (P.base W').test U d

namespace Carries

variable {P B} {z : W.room ⟶ W'.room} (hz : P.Carries z)
include hz

lemma test {U} (hf : f ∈ P.test U d) : ap z f ∈ (P.base W').test U d := hz hf

lemma degX (hf : f ∈ P.padX.deg d) : ap z f ∈ (P.base W').padX.deg d := by
  unfold padX at *
  rw [W.deg_cloud,P.test_x (fun n x => Bound (- P.x.σ p n) x)] at hf
  rw [W'.deg_cloud,(P.base W').test_x (fun n x => Bound (- (P.base W').x.σ p n) x)]
  exact hz hf

lemma chop (hm : 0 ≤ m) (d) : Links z (P.chop m d) ((P.base W').chop m d) := by
  intro x
  obtain ⟨ha,hb⟩ := P.chop_spec hm d x
  exact ((P.base W').chop_unique hm (hz ha) (by rw [← map_sub]; exact hz hb)).symm

lemma remainder (h : P.Valid B m) (d) :
    Links z (P.remainder B m d) ((P.base W').remainder B m d) := by
  intro x
  obtain ⟨ha,hb,hc⟩ := h.remainder_spec d x
  exact ((h.base W').remainder_unique' (hz hb) (hz.degX ha)
    (by rw [← hz.chop h.nonneg, ← map_sub]; exact hz hc)).symm

end Carries


/-- Ring of operators preserving all plane tests. -/
def keep : Subring (End W.room) :=
  ⨅ U, ⨅ d, stabilizer (P.test U d)

lemma mem_keep (a : End W.room) : a ∈ P.keep ↔ P.Carries a.coeHom := by
  simp only [keep,Subring.mem_iInf]
  rfl

open scoped RankMetric in
lemma keep_closed : IsClosed (P.keep : Set (End W.room)) := by
  simp only [keep, Subring.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => stabilizer_closed _

lemma ring_le {t : Track} (hx : t.key ≠ P.x.key) (hy : t.key ≠ P.y.key) :
    (W.pad t).ring ≤ P.keep :=
  le_iInf fun U => le_iInf fun d => P.test_stable hx hy U d

lemma Valid.central {P : Plane W} {B} (h : P.Valid B m)
    {t : Track} (hx : t.key ≠ P.x.key) (hy : t.key ≠ P.y.key) (d) :
    (W.pad t).Central (P.remainder B m d) :=
  fun _ ha => (links_comm.mp (((P.mem_keep _).mp (P.ring_le hx hy ha)).remainder h d)).symm

end Plane
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
