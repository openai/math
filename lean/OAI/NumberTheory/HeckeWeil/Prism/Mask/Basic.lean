module

public import OAI.NumberTheory.HeckeWeil.Prism.Mask.Lift

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Filter Topology

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

namespace Mask

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] in
lemma good_tap (a : Pair S) : (tap a).Good := fun i => Fin.elim0 i

lemma profile_tap (a : Pair S) : (tap a).profile = a.pl := by
  refine le_antisymm (finInf_le _ none) (le_finInf ?_)
  rintro (_ | i)
  · exact le_rfl
  · exact Fin.elim0 i

variable (m : Mask S)

lemma le_pair (i) : m.profile ≤ (m.pair i).pl := finInf_le _ (i : Option (Fin m.n))

lemma le_main : m.profile ≤ m.main.pl := m.le_pair none

lemma le_branch (i) : m.profile ≤ (m.branch i).pl := m.le_pair (some i)

lemma le_profile (p : S) {r : ℝ} (hh : r ≤ m.main p) (hs : ∀ i, r ≤ m.branch i p) :
    r ≤ m.profile p := by
  rw [profile, PL.finInf_apply]
  apply le_finInf; rintro (_ | i)
  · exact hh
  · exact hs i

variable {m}

lemma Good.near (h : m.Good) : m.profile =ᶠ[𝓝 0] m.main := by
  have : ∀ᶠ p in 𝓝 0, ∀ i, m.main.pl p < (m.branch i).pl p :=
    eventually_all.mpr fun i => PL.persist (by simpa using h i)
  exact this.mono fun p hp => le_antisymm (m.le_main p) (m.le_profile p le_rfl fun i => (hp i).le)

lemma Good.zero (h : m.Good) : m.profile 0 = m.main.b := by
  simpa using h.near.self_of_nhds

end Mask

namespace Bank

variable (b : Bank S)

lemma le_raise (f) : f ≤ b.raise f :=
  le_finSup (fun i : Option (Fin b.n) => i.elim f fun i => (b.mask i).profile) none

lemma mask_le (f) (i) : (b.mask i).profile ≤ b.raise f :=
  le_finSup (fun i : Option (Fin b.n) => i.elim f fun i => (b.mask i).profile) (some i)

lemma raise_le {f g} (le : f ≤ g) (h : ∀ i, (b.mask i).profile ≤ g) : b.raise f ≤ g := by
  apply finSup_le; rintro (_ | i)
  · exact le
  · exact h i

lemma raise_le_point {f : PL S} {p r} (le : f p ≤ r) (h : ∀ i, (b.mask i).profile p ≤ r) :
    b.raise f p ≤ r := by
  rw [raise, PL.finSup_apply]
  apply finSup_le; rintro (_ | i)
  · exact le
  · exact h i

lemma Below.near {b : Bank S} {f : PL S} (h : b.Below (f 0)) : b.raise f =ᶠ[𝓝 0] f := by
  have : ∀ᶠ p in 𝓝 0, ∀ i, (b.mask i).main.pl p < f p :=
    eventually_all.mpr fun i => PL.persist (by simpa using h i)
  exact this.mono fun p hp => le_antisymm (b.raise_le_point le_rfl fun i =>
    ((b.mask i).le_main p).trans (hp i).le) (b.le_raise f p)

/-- Empty bank. -/
def nil : Bank S := ⟨0, Fin.elim0⟩

/-- Adjoin one mask. -/
def cons (m : Mask S) : Bank S := ⟨b.n + 1, Fin.cons m b.mask⟩

lemma raise_nil (f : PL S) : nil.raise f = f :=
  le_antisymm (nil.raise_le le_rfl fun i => Fin.elim0 i) (nil.le_raise f)

section

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S]

lemma cons_zero (m : Mask S) : (b.cons m).mask (0 : Fin (b.n + 1)) = m := rfl

lemma cons_succ (m : Mask S) (i : Fin b.n) : (b.cons m).mask i.succ = b.mask i := rfl

lemma cons_all (m : Mask S) (P : Mask S → Prop) :
    (∀ i, P ((b.cons m).mask i)) ↔ P m ∧ ∀ i, P (b.mask i) :=
  Fin.forall_fin_succ

lemma Below.mono {b : Bank S} {r z} (h : b.Below r) (le : r ≤ z) :
    b.Below z := fun i => (h i).trans_le le

lemma good_cons (m) : (b.cons m).Good ↔ m.Good ∧ b.Good := b.cons_all m _

lemma below_cons (m) (r) : (b.cons m).Below r ↔ m.main.b < r ∧ b.Below r :=
  b.cons_all m (fun k => k.main.b < r)

@[elab_as_elim]
lemma induct {P : Bank S → Prop} (nil : P nil)
    (cons : ∀ (b : Bank S) (m), P b → P (b.cons m)) : P b := by
  obtain ⟨n, mask⟩ := b
  induction n with
  | zero =>
    rw [show mask = Fin.elim0 from funext fun i => Fin.elim0 i]
    exact nil
  | succ n ih =>
    rw [← Fin.cons_self_tail mask]
    exact cons ⟨_, Fin.tail mask⟩ _ (ih _)

end

lemma raise_cons (m) (f : PL S) : (b.cons m).raise f = b.raise f ⊔ m.profile := by
  apply le_antisymm
  · exact (b.cons m).raise_le ((b.le_raise f).trans le_sup_left)
      ((b.cons_all m (fun k => k.profile ≤ _)).mpr ⟨le_sup_right,
        fun i => (b.mask_le f i).trans le_sup_left⟩)
  · exact sup_le (b.raise_le ((b.cons m).le_raise f) fun i => (b.cons m).mask_le f i.succ)
      ((b.cons m).mask_le f (0 : Fin (b.n + 1)))

section

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {T : Tariff K} [Quiet T] [SaleAPI] {P : Price Site T}

lemma packet_prod (b : Bank Site) (y : A) :
    b.packet P y = ∏ i, (b.mask i).packet P y := Bell.bell_prod _

lemma packet_nil (y : A) : nil.packet P y = 1 := by
  have : IsEmpty (Fin (nil (S := Site)).n) := ⟨Fin.elim0⟩
  rw [packet_prod, Fintype.prod_empty]

lemma packet_cons (b : Bank Site) (m) (y : A) :
    (b.cons m).packet P y = b.packet P y * m.packet P y := by
  rw [packet_prod, packet_prod, mul_comm]
  exact Fin.prod_univ_succ (fun i : Fin (b.n + 1) => ((b.cons m).mask i).packet P y)

end

end Bank

end OAI.NumberTheory.HeckeWeil.Prism
