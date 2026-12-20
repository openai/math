module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact

/-! Elementary rules for bounds. -/

public section
open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh
variable {X : Scheme.{0}} {M N P : X.Mod} {L K : X.Line} {b c : ℤ}
  {ι : Type} [Finite ι] {Q : ι → X.Mod}

namespace Regular

lemma of_equiv (h : M.Regular L b) (e : M.Equiv N) : N.Regular L b :=
  fun n hn => (h n hn).of_equiv (e.twist _)

lemma of_isomorphic (h : M.Regular L b) (e : L.Isomorphic K) : M.Regular K b :=
  fun n hn => (h n hn).of_equiv (M.twistIso (e.zpow n))

lemma acyclic (h : M.Regular L b) (le : b ≤ 0) : M.Acyclic := by
  simpa only [zpow_zero, twist_one] using h 0 le

lemma twist (h : M.Regular L b) (a : ℤ) : (M.twist (L^a)).Regular L (b-a) := by
  intro n hn
  rw [twist_twist, ← zpow_add]
  exact h _ (by omega)

lemma of_twist {a : ℤ} (h : (M.twist (L^a)).Regular L b) : M.Regular L (b+a) := by
  simpa only [twist_twist, zpow_neg, inv_mul_cancel, twist_one, sub_neg_eq_add] using h.twist (-a)

lemma line (h : X.𝒪.self.Regular L b) (a : ℤ) : (L^a).toMod.Regular L (b-a) :=
  (h.twist a).of_equiv (twistSelf _)

lemma pi (h : ∀ i, (Q i).Regular L b) : (ModSh.pi Q).Regular L b :=
  fun n hn => (acyclic_pi _ (fun i => h i n hn)).of_equiv (twistPi ..).symm

lemma free (h : X.𝒪.self.Regular L b) (ι : Type) [Finite ι] :
    (X.𝒪.free ι).Regular L b :=
  (pi fun _ : ι => h).of_equiv (freePi ..).symm

end Regular

namespace HasBound

lemma of_equiv (h : M.HasBound L b) (e : M.Equiv N) : N.HasBound L b :=
  ⟨h.vb.of_equiv e, h.regular.of_equiv e, h.regular_dual.of_equiv e.dual⟩

lemma of_isomorphic (h : M.HasBound L b) (e : L.Isomorphic K) : M.HasBound K b :=
  ⟨h.vb, h.regular.of_isomorphic e, h.regular_dual.of_isomorphic e⟩

lemma dual (h : M.HasBound L b) : M.dual.HasBound L b :=
  ⟨h.vb.dual, h.regular_dual, h.regular.of_equiv h.vb.bidual⟩

lemma twist (h : M.HasBound L b) (a : ℤ) : (M.twist (L^a)).HasBound L (b+|a|) := by
  have ha := abs_le.mp (le_refl |a|)
  refine ⟨h.vb.twist _, (h.regular.twist a).mono (by omega), ?_⟩
  refine Regular.of_equiv ?_ (h.vb.fp.twistDual _).symm
  rw [← zpow_neg]
  exact (h.regular_dual.twist _).mono (by omega)

lemma line (h : X.𝒪.self.HasBound L b) (a : ℤ) :
    (L^a).toMod.HasBound L (b+|a|) :=
  (h.twist a).of_equiv (twistSelf _)

lemma pi (h : ∀ i, (Q i).HasBound L b) : (ModSh.pi Q).HasBound L b :=
  ⟨.pi (fun i => (h i).vb), .pi (fun i => (h i).regular),
    (Regular.pi (fun i => (h i).regular_dual)).of_equiv
      (piDual (fun i => (h i).vb.fp)).symm⟩

lemma free (h : X.𝒪.self.HasBound L b) (ι : Type) [Finite ι] :
    (X.𝒪.free ι).HasBound L b :=
  (pi fun _ : ι => h).of_equiv (freePi ..).symm

end HasBound

namespace ShortExact
variable {u : M.Hom N} {v : N.Hom P}

lemma regular_mid (s : ShortExact u v) (h : M.Regular L b) (k : P.Regular L b) :
    N.Regular L b :=
  fun n hn => (s.twist _).acyclic_mid (h n hn) (k n hn)

lemma regular_right (s : ShortExact u v) (h : M.Regular L b) (k : N.Regular L b) :
    P.Regular L b :=
  fun n hn => (s.twist _).acyclic_right (h n hn) (k n hn)

lemma hasBound_mid (s : ShortExact u v) (h : M.HasBound L b) (k : P.HasBound L b) :
    N.HasBound L b := by
  have vb := s.vb_middle h.vb k.vb
  obtain ⟨_,_,s'⟩ := s.dual h.vb.fp vb.fp k.vb
  exact ⟨vb, s.regular_mid h.regular k.regular, s'.regular_mid k.regular_dual h.regular_dual⟩

lemma acyclic_left (s : ShortExact u v) (h : N.Acyclic) (k : P.Acyclic)
    (hv : Function.Surjective v.sections) : M.Acyclic := by
  intro i hi
  by_cases hi' : i = 1
  · subst i
    apply Cx.zero_of_exact_surj_inj (s.les.right (show (0:ℤ)+1=1 by rfl))
      (s.les.left rfl) (s.les.mid 1) _ (fun _ _ _ => (h 1 hi).elim ..)
    intro x
    obtain ⟨x,rfl⟩ := P.hZero.surjective x
    obtain ⟨y,rfl⟩ := hv x
    exact ⟨_, v.H_hZero y⟩
  · exact Cx.zero_of_exact_zero (s.les.left (sub_add_cancel i 1)) (k _ (by omega)) (h _ hi)

lemma regular_left (s : ShortExact u v) (h : N.Regular L b) (k : P.Regular L b)
    (hv : ∀ n : ℤ, b ≤ n → Function.Surjective (v.twist (L^n)).sections) :
    M.Regular L b :=
  fun n hn => (s.twist _).acyclic_left (h n hn) (k n hn) (hv n hn)

end ShortExact
end OAI.NumberTheory.Transcendence.ModSh
