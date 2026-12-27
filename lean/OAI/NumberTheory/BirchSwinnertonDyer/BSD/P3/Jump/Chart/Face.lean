module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Secondary

/-! # Faces on a frequency chart

This is an interface to the spectral calculus useful for polynomial arguments.
A subobject is a `Face` with predicate P if, within the chart frame, it corresponds to
a list of clip inequalities on the frequencies, jointly equivalent there to P.

A `Blade` is an ordered pair of subobjects corresponding to opposite clips.
They are complementary within the chart frame. Splitting along them preserves
all faces. In particular we get spectral projections such as remainder operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump.Chart
open SharedCat Clip FM

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
    [Length C] [Length.Complete C] {ι : Type} [Fintype ι]
    {W : Window p C} (c : Chart W ι)

def Face (A : Subobject W.room) (P : (ι → ℝ) → Prop) : Prop :=
  ∃ hs : List (Clip ι), c.cell hs = A ⊓ c.frame ∧
    ∀ x ∈ c.domain, x ∈ cut hs ↔ P x

/-- Conditional support assertion for an element: within the frame it satisfies a
finite list of clips together implying P. -/
def Forces (f : El W.room) (P : (ι → ℝ) → Prop) : Prop :=
  f ∈ c.frame → ∃ hs, f ∈ c.cell hs ∧ ∀ x ∈ c.domain, x ∈ cut hs → P x

lemma face_ray (g) : c.Face (c.ray g) g.holds :=
  ⟨[g],c.cell_single g,by simp⟩

lemma face_top : c.Face ⊤ (fun _ => True) :=
  ⟨[],by simp [c.cell_nil],by simp⟩


lemma Forces.of_domain (f) {P} (h : ∀ x ∈ c.domain, P x) : c.Forces f P :=
  fun hf => ⟨[], by rwa [cell_nil], fun x hx _ => h x hx⟩

variable {c} {P Q : (ι → ℝ) → Prop} {A B : Subobject W.room}
    {f : El W.room}

lemma Forces.mono (hf : c.Forces f P) (h : ∀ x ∈ c.domain, P x → Q x) : c.Forces f Q := by
  intro hfr
  obtain ⟨hs,hf,hp⟩ := hf hfr
  exact ⟨hs,hf,fun x hx hxs => h x hx (hp x hx hxs)⟩

lemma Forces.and (hp : c.Forces f P) (hq : c.Forces f Q) :
    c.Forces f (fun x => P x ∧ Q x) := by
  intro hf
  obtain ⟨hs,hf₁,hp⟩ := hp hf
  obtain ⟨ks,hf₂,hq⟩ := hq hf
  refine ⟨hs ++ ks, ?_, ?_⟩
  · simpa [cell_append] using And.intro hf₁ hf₂
  · rw [cut_append]; exact fun x hx h => ⟨hp x hx h.1,hq x hx h.2⟩

lemma Forces.zero (hp : c.Forces f P) (hf : f ∈ c.frame)
    (h : ∀ x ∈ c.domain, ¬ P x) : f = 0 := by
  obtain ⟨hs,hf,hp⟩ := hp hf
  have : c.cell hs = ⊥ := c.cell_eq_bot (fun x hx hc => h x hx (hp x hx hc))
  simpa [this] using hf


namespace Face

lemma congr (hp : c.Face A P) (h : ∀ x ∈ c.domain, P x ↔ Q x) : c.Face A Q := by
  obtain ⟨hs,he,hp⟩ := hp
  exact ⟨hs,he,fun x hx => (hp x hx).trans (h x hx)⟩

lemma congr_left (hp : c.Face A P) (h : A ⊓ c.frame = B ⊓ c.frame) : c.Face B P := by
  unfold Face; rwa [← h]

lemma restrict (hp : c.Face A P) : c.Face (A ⊓ c.frame) P :=
  hp.congr_left (by simp)

lemma inf (hp : c.Face A P) (hq : c.Face B Q) :
    c.Face (A ⊓ B) (fun x => P x ∧ Q x) := by
  obtain ⟨hs,ha,hp⟩ := hp
  obtain ⟨ks,hb,hq⟩ := hq
  refine ⟨hs ++ ks, ?_, ?_⟩
  · rw [cell_append, ha, hb, inf_inf_inf_comm, inf_idem]
  · rw [cut_append]; exact fun x hx => and_congr (hp x hx) (hq x hx)

lemma gives (hp : c.Face A P) (hf : f ∈ A) : c.Forces f P := by
  obtain ⟨hs,ha,hp⟩ := hp
  exact fun h => ⟨hs, by rw [ha]; exact FM.mem_inf.mpr ⟨hf,h⟩,
    fun x hx => (hp x hx).mp⟩


lemma take (hp : c.Face A P) (hf : f ∈ c.frame) (hs : c.Forces f P) : f ∈ A := by
  obtain ⟨ks,ha,hp⟩ := hp
  obtain ⟨hs,hf,he⟩ := hs hf
  exact FM.mem_of_le ((c.cell_mono (fun x hx h => (hp x hx).mpr (he x hx h))).trans
    (ha.le.trans inf_le_left)) hf

lemma get (hp : c.Face A P) (hf : f ∈ c.frame) (hs : c.Forces f Q)
    (h : ∀ x ∈ c.domain, Q x → P x) : f ∈ A :=
  hp.take hf (hs.mono h)

lemma size_eq (hp : c.Face A P) :
    size (A ⊓ c.frame) = frac c.s.a.A {x ∈ c.domain | P x} * len W.room := by
  obtain ⟨hs,e,hp⟩ := hp
  rw [← e, size_cell]
  congr 2
  ext
  exact and_congr_right (hp _)

end Face

variable (c) in
def Blade (A B : Subobject W.room) : Prop :=
  ∃ g : Clip ι, g.w ≠ 0 ∧
    A ⊓ c.frame = c.cell [g] ∧
    B ⊓ c.frame = c.cell [-g]

variable (c) in
lemma blade_ray {g : Clip ι} (hg : g.w ≠ 0) : c.Blade (c.ray g) (c.ray (-g)) :=
  ⟨g,hg,(c.cell_single _).symm,(c.cell_single _).symm⟩


lemma Face.equal (hp : c.Face A P) (hq : c.Face B P) :
    A ⊓ c.frame = B ⊓ c.frame := by
  refine FM.ext_iff.mpr fun {f} => ?_
  rw [FM.mem_inf, FM.mem_inf]
  exact and_congr_left fun hf => ⟨fun h => hq.take hf (hp.gives h),
    fun h => hp.take hf (hq.gives h)⟩

lemma blade_of {g : Clip ι} (hg : g.w ≠ 0)
    (ha : c.Face A g.holds) (hb : c.Face B (-g).holds) : c.Blade A B :=
  ⟨g,hg,(ha.equal (c.face_ray g)).trans (c.cell_single _).symm,
    (hb.equal (c.face_ray _)).trans (c.cell_single _).symm⟩

namespace Blade

lemma symm (h : c.Blade A B) : c.Blade B A := by
  obtain ⟨g,hg,ha,hb⟩ := h
  exact ⟨-g,neg_ne_zero.mpr hg,hb, by simpa⟩

lemma disjoint (h : c.Blade A B) : Disjoint (A ⊓ c.frame) (B ⊓ c.frame) := by
  obtain ⟨g,hg,ha,hb⟩ := h
  rw [ha,hb]; exact c.disjoint [] hg

lemma split_cell (h : c.Blade A B) (hs) :
    c.cell hs = A ⊓ c.cell hs ⊔ B ⊓ c.cell hs := by
  obtain ⟨g,hg,ha,hb⟩ := h
  have e := c.split hs g
  rw [cell_cons, c.cell_cons (-g) hs, ← ha, ← hb] at e
  simpa only [inf_assoc, inf_eq_right.mpr (c.cell_le hs)] using e


lemma split (h : c.Blade A B) : c.frame = A ⊓ c.frame ⊔ B ⊓ c.frame := by
  rw [← cell_nil]; exact h.split_cell []

lemma exists_part (h : c.Blade A B) (hf : f ∈ c.frame) :
    ∃ g ∈ c.frame, g ∈ A ∧ f - g ∈ B := by
  rw [h.split] at hf
  obtain ⟨g,hg,r,hr,rfl⟩ := FM.mem_sup.mp hf
  rw [FM.mem_inf] at hg hr
  exact ⟨g,hg.2,hg.1,by simpa using hr.1⟩

lemma zero (h : c.Blade A B) (hf : f ∈ c.frame) (ha : f ∈ A) (hb : f ∈ B) : f = 0 := by
  have hm : f ∈ (A ⊓ c.frame) ⊓ (B ⊓ c.frame) := by simp [hf,ha,hb]
  simpa [h.disjoint.eq_bot] using hm

lemma unique (h : c.Blade A B) {g} (hf : f ∈ c.frame) (hg : g ∈ c.frame)
    (ha : f ∈ A) (hb : g ∈ A) (he : f - g ∈ B) : f = g :=
  sub_eq_zero.mp (h.zero (c.frame.sub_mem hf hg) (A.sub_mem ha hb) he)

lemma preserves (h : c.Blade A B) {g} (hf : f ∈ c.frame) (ha : g ∈ A) (hb : f - g ∈ B)
    (hp : c.Forces f P) : c.Forces g P := by
  intro hg
  obtain ⟨hs,hf,hp'⟩ := hp hf
  rw [h.split_cell] at hf
  obtain ⟨y,hy,r,hr,rfl⟩ := FM.mem_sup.mp hf
  rw [FM.mem_inf] at hy hr

  have e : y = g := by
    refine h.unique (mem_of_le (c.cell_le _) hy.2) hg hy.1 ha ?_
    rw [show y - g = y + r - g - r by abel]
    exact B.sub_mem hb hr.1
  exact ⟨hs,e ▸ hy.2,hp'⟩
end Blade

open Filter

lemma Forces.cloud {U : Zone p ι} {b : ℝ} (hp : c.Forces f P) (hf : f ∈ c.frame)
    (h : ∀ᶠ n in atTop, ∃ v : ι → ℝ, 0 ≤ v ∧ (∀ y ∈ U n, ∀ i, ‖y i‖ ≤ 1) ∧
      ∀ y ∈ U n, ∃ w ≤ v, y ∈ c.s.zone w n ∧
        ∀ x ∈ c.domain, P x → b ≤ w ⬝ᵥ x) :
    f ∈ W.cloud c.s.a U b := by
  obtain ⟨hs,hf,hp⟩ := hp hf
  refine mem_of_le (c.cell_le_cloud hs U b ?_) hf
  filter_upwards [h] with n hn
  obtain ⟨v,hv,hu,hw⟩ := hn
  refine ⟨v,hv,hu,fun y hy => ?_⟩
  obtain ⟨w,hle,hr,hb⟩ := hw y hy
  exact ⟨w,hle,hr,fun x hx ht => hb x hx (hp x hx ht)⟩


lemma face_cloud (c : Chart W ι) (U : Zone p ι) (b : ℝ) (w : ι → ℝ)
    (h : U =ᶠ[atTop] c.s.zone w) :
    c.Face (W.cloud c.s.a U b) (fun x => b ≤ w ⬝ᵥ x) := by
  rw [W.cloud_congr _ h b]
  exact c.face_ray ⟨w,b⟩

lemma Face.blade (w : ι → ℝ) (hw : w ≠ 0) (b : ℝ)
    (ha : c.Face A (fun x => w ⬝ᵥ x ≤ b))
    (hb : c.Face B (fun x => b ≤ w ⬝ᵥ x)) : c.Blade A B := by
  apply Blade.symm
  exact blade_of (g := ⟨w,b⟩) hw hb (ha.congr (by simp))

lemma Face.blade_axis (i : ι) (b : ℝ)
    (ha : c.Face A (fun x => x i ≤ b))
    (hb : c.Face B (fun x => b ≤ x i)) : c.Blade A B := by
  classical
  exact Face.blade (Pi.single i 1) (by simp) b (by simpa) (by simpa)


lemma Forces.wall (hp : c.Forces f P) (hf : f ∈ c.frame)
    (w : ι → ℝ) (hw : w ≠ 0) (b : ℝ)
    (h : ∀ x ∈ c.domain, P x → w ⬝ᵥ x = b) : f = 0 :=
  (c.blade_ray (g := ⟨w,b⟩) hw).zero hf
    ((c.face_ray _).get hf hp fun x hx he => (h x hx he).ge)
    ((c.face_ray _).get hf hp fun x hx he => (neg_holds ..).mpr (h x hx he).le)

lemma Forces.flat (hp : c.Forces f P) (hf : f ∈ c.frame)
    (i : ι) (b : ℝ) (h : ∀ x ∈ c.domain, P x → x i = b) : f = 0 := by
  classical
  exact hp.wall hf (Pi.single i 1) (by simp) b (by simpa)

end BSD.P3.Jump.Chart

end OAI.NumberTheory.BirchSwinnertonDyer
