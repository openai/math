module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX

/-! Padding rectangles. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

section

variable {I J K S : Type}

namespace Lor

def pad (K S : Type) (p : Lor (I × J)) :
    Lor ((I ⊕ K) × (J ⊕ S)) :=
  (p.1, p.2.1, fun ij =>
    ij.1.elim (fun i => ij.2.elim (fun j => p.2.2 (i,j)) (fun _ => 0))
      (fun _ => 0))

def proj (p : Lor ((I ⊕ K) × (J ⊕ S))) : Lor (I × J) :=
  (p.1, p.2.1, fun ij => p.2.2 (.inl ij.1,.inl ij.2))

@[simp] lemma proj_pad (p : Lor (I × J)) :
    proj (pad K S p) = p := rfl

lemma pad_pair [Fintype I] [Fintype J] [Fintype K] [Fintype S]
    (p : Lor (I × J)) (q : Lor ((I ⊕ K) × (J ⊕ S))) :
    pair (pad K S p) q = pair p (proj q) := by
  simp [pair, pad, proj, Fintype.sum_prod_type,Fintype.sum_sum_type]

end Lor

namespace Probes

variable {ι : Type} (X : Probes ι I) (Y : Probes ι J)

def sum : Probes ι (I ⊕ J) where
  block := Sum.elim X.block Y.block
  col := Sum.elim X.col Y.col

def scale (s : ℝ) : Probes ι I where
  block := X.block
  col := s • X.col

variable [Fintype I] [Fintype J]

@[simp] lemma sum_test : (X.sum Y).test = X.test + Y.test := by
  simp [sum,test,Fintype.sum_sum_type]

@[simp] lemma scale_test (s) : (X.scale s).test = s^2 • X.test := by
  simp [scale,test, Finset.smul_sum]

omit [Fintype I] [Fintype J] in
@[simp] lemma scale_z (s κ k) :
    (X.scale s).z (Y.scale s) κ k = s^2 • X.z Y κ k := by
  by_cases h : X.block k.1 = Y.block k.2
  · simp only [scale,z,ite_eq_left h,Pi.smul_apply,mix_smul1,mix_smul2,smul_smul]
    rw [sq,mul_comm _ (s*s)]
  · simp [scale,z,h]

lemma scale_val (s κ g) :
    (X.scale s).val (Y.scale s) κ g = s^2 • X.val Y κ g := by
  simp only [val,scale_z,scale_test,map_smul]; rfl

variable [Fintype K] [Fintype S] {X Y} (A : Probes ι K) (B : Probes ι S)

lemma Allowed.pad {p} (h : X.Allowed Y p) :
    (X.sum A).Allowed (Y.sum B) (Lor.pad K S p) := by
  obtain ⟨h0,s,t,hs,ht,hs',ht',hb⟩ := h
  refine ⟨?_,Sum.elim s 0, Sum.elim t 0, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i|i) (j|j) h <;> try rfl
    exact h0 i j h
  · rintro (i|i)
    exact hs i
    exact le_rfl
  · rintro (i|i)
    exact ht i
    exact le_rfl
  · simpa [Fintype.sum_sum_type,Lor.pad]
  · simpa [Fintype.sum_sum_type,Lor.pad]
  · rintro (i|i) (j|j) <;> simp [Lor.pad,hb]

variable (X Y) in
lemma proj_val (hA : A.test = 0) (hB : B.test = 0) (κ g) :
    Lor.proj ((X.sum A).val (Y.sum B) κ g) = X.val Y κ g := by
  simp only [val,sum_test,hA,hB,add_zero]; rfl

end Probes

namespace Packet

variable {L : Type*}

def proj (P : Packet L ((I ⊕ K) × (J ⊕ S))) :
    Packet L (I × J) := ⟨fun x => Lor.proj (P.m x), P.e⟩

lemma proj_one [Fintype I] [Fintype J] [Fintype K] [Fintype S]
    [Lattice L] [Ranked L] (P : Packet L ((I ⊕ K) × (J ⊕ S))) (x) (p) :
    (P.one x (Lor.pad K S p)).proj = P.proj.one x p := by
  apply Packet.ext
  · rfl
  · simp [one,dot,proj,Lor.Q,Lor.pad_pair]

end Packet

end

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

namespace Chart

variable {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
  {I J K S : Type} [Fintype I] [Fintype J]
  {X : Probes ι I} {Y : Probes ι J}

/-- Alternate presentation: charge one at a time. -/
lemma rect_iff_reach :
    c.Rect κ e X Y ↔ ∀ {P},
      (c.packet κ e X Y).Reach (fun x p => c.reg x ∧ X.Allowed Y p) P →
      P.Rect c.reg := by
  constructor
  · intro h P hp
    obtain ⟨K,kf,u,r,hr,rfl⟩ := hp.exists_charge
    exact h u r (fun i => (hr i).1) (fun i => (hr i).2)
  · intro h K _ u r hu hr
    exact h (Packet.Reach.refl.charge (fun i => ⟨hu i, hr i⟩))

lemma Rect.unpad [Fintype K] [Fintype S]
    {A : Probes ι K} {B : Probes ι S} (hA : A.test = 0) (hB : B.test = 0)
    (h : c.Rect κ e (X.sum A) (Y.sum B)) : c.Rect κ e X Y := by
  refine rect_iff_reach.mpr fun {P} hp => ?_
  have : ∃ Q, (c.packet κ e (X.sum A) (Y.sum B)).Reach
      (fun x p => c.reg x ∧ (X.sum A).Allowed (Y.sum B) p) Q ∧ Q.proj = P := by
    induction hp with
    | refl =>
      refine ⟨_,.refl,?_⟩
      apply Packet.ext
      · exact funext fun _ => X.proj_val Y A B hA hB κ _
      · simp [Packet.proj,packet,hA,hB]
    | one _ hr ih =>
      obtain ⟨Q,hq,rfl⟩ := ih
      exact ⟨_,hq.one ⟨hr.1,hr.2.pad A B⟩,Q.proj_one ..⟩
  obtain ⟨Q,hq,rfl⟩ := this
  exact rect_iff_reach.mp h hq
