module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Continuous

/-!
# Rephasing CA functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.CA

open _root_.MeasureTheory MeasureTheory Common.Hodge
variable {p : Nat.Primes} {m n : ℕ}
variable {g h : Phase p → Gp p}

lemma exists_simple_smul (hg : Measurable g) (x : CA p n) (k : ℕ) :
    ∃ b : SimpleFunc (Phase p) (WInt p n), ∀ q, WInt.z p n ^ k ∣ g q • x q - b q := by
  obtain ⟨a,ha⟩ := x.near k
  obtain ⟨b,hb⟩ := WInt.exists_simple_smul hg k a
  refine ⟨b,fun q => ?_⟩
  rw [← sub_add_sub_cancel (g q • x q) (g q • a q), ← smul_sub]
  exact dvd_add ((WInt.z_pow_dvd_smul _ _ _).mpr (ha q)) (hb q)


def spin (hg : Measurable g) : CA p n →+* CA p n where
  toFun x := mk (fun q => g q • x q) (exists_simple_smul hg x)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' := by intros; ext; simp
  map_mul' := by intros; ext; simp [smul_mul']

@[simp] lemma spin_apply (hg : Measurable g) (x : CA p n) (q) :
    spin hg x q = g q • x q := by rw [spin, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mk_apply]

lemma spin_inv_spin (hg : Measurable g) (x : CA p n) :
    spin hg.inv (spin hg x) = x := by ext; simp

lemma spin_spin_inv (hg : Measurable g) (x : CA p n) :
    spin hg (spin hg.inv x) = x := by ext; simp

lemma reduce_spin (h : m ≤ n) (hg : Measurable g) (x : CA p n) :
    reduce h (spin hg x) = spin hg (reduce h x) := by ext; simp [WInt.reduce_smul]

lemma z_pow_dvd_spin (hg : Measurable g) (x : CA p n) (k : ℕ) :
    z p n ^ k ∣ spin hg x ↔ z p n ^ k ∣ x := by
  simp [z_pow_dvd_iff, WInt.z_pow_dvd_smul]

def indicator (n : ℕ) (s : Set (Phase p)) : CA p n :=
  simple ((1 : SimpleFunc (Phase p) (WInt p n)).restrict s)

lemma indicator_apply (n : ℕ) {s : Set (Phase p)} (hs : MeasurableSet s) (q) :
    indicator n s q = s.indicator (fun _ => 1) q := by
  simp [indicator, SimpleFunc.restrict_apply _ hs]
  rfl

lemma dense_place (S : Subring (CA p n))
    (ha : ∀ x, atPlace (WInt.map p n x) ∈ S)
    (he : ∀ (s) (_ : MeasurableSet s), indicator n s ∈ S)
    (x : CA p n) (k : ℕ) :
    ∃ y ∈ S, z p n ^ k ∣ x - y := by
  have g := Phase.measurable_adjust (p := p)
  have hf (f : SimpleFunc (Phase p) (WInt p n)) :
      spin g.inv (simple f) ∈ S := by
    induction f using SimpleFunc.induction with
    | @const c s hs =>
      have eq : spin g.inv (simple (SimpleFunc.piecewise s hs (SimpleFunc.const _ c)
          (SimpleFunc.const _ 0))) = atPlace c * indicator n s := by
        ext q
        by_cases hq : q ∈ s <;> simp [indicator_apply n hs, hq]
      obtain ⟨c,rfl⟩ := WInt.map_surjective c
      rw [eq]
      exact S.mul_mem (ha _) (he _ hs)
    | add _ a b =>
      rw [map_add, map_add]
      exact S.add_mem a b
  obtain ⟨f,h⟩ := (spin g x).exists_near k
  refine ⟨_, hf f, ?_⟩
  rw [← z_pow_dvd_spin g, map_sub, spin_spin_inv]
  exact h


lemma reduce_atPlace (h : m ≤ n) (x : WInt p n) :
    reduce h (atPlace x) = atPlace (WInt.reduce h x) := by ext; simp [WInt.reduce_smul]

lemma reduce_indicator (h : m ≤ n) {s : Set (Phase p)} (hs : MeasurableSet s) :
    reduce h (indicator n s) = indicator m s := by
  ext q; by_cases hq : q ∈ s <;> simp [indicator_apply _ hs, hq]

lemma reduce_simple (h : m ≤ n) (x : SimpleFunc (Phase p) (WInt p n)) :
    reduce h (simple x) = simple (x.map (WInt.reduce h)) := by ext; simp

lemma reduce_same (x : CA p n) :
    reduce le_rfl x = x := by ext; simp


end BSD.P3.CA

namespace BSD.P3.PhaseActions
open CategoryTheory Limits SharedCat SharedCat.QSlot P2 _root_.MeasureTheory MeasureTheory Filter Common.Hodge

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} {S C : Type*} [Category* C] [Preadditive C] [HasCokernels C]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable {X : Twist I (RefinedPole p) S ⥤ C}

variable (A : PhaseActions p n X) (i : I)

lemma actC_indicator {s} (hs : MeasurableSet s) :
    A.actC i (CA.indicator n s) = A.event i s := by
  rw [CA.indicator, actC_simple, A.act_indicator _ hs]

lemma actC_congr (qs) (l : Live X [expPin p i 1] qs) (k : ℕ)
    (hk : Killed (QSlot X qs) (expPin p i k))
    {x y : CA p n} (h : CA.z p n ^ k ∣ x - y) :
    TowerEnd.slot qs l (A.actC i x) = TowerEnd.slot qs l (A.actC i y) := by
  obtain ⟨b,hb⟩ := y.exists_near k
  have h' : CA.z p n ^ k ∣ x - CA.simple b := by
    rw [← sub_add_sub_cancel x y]
    exact dvd_add h hb
  rw [A.actC_of_near _ _ _ hk h', A.actC_of_near _ _ _ hk hb]

lemma Rephased.place_eq {A : PhaseActions p n X}
    {W : (i : I) → WindowActions p (TowerEnd X [window p i 1])}
    (h : A.Rephased W) (i : I) (x : AInf p) :
    A.actC i (CA.atPlace (WInt.map p n x)) =
      TowerEnd.restrict (fun _ => live_expPin_iff.mp) ((W i).t x) :=
  TowerEnd.slot_ext fun qs l => h.actC_atPlace i x qs l

end BSD.P3.PhaseActions

end OAI.NumberTheory.BirchSwinnertonDyer
