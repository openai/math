module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Choosing paired axes and kinds
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05

variable {pool : Set ℕ} {k : Kinds} {p : Pairs}

public theorem Pairs.Valid.pool_infinite (hp : p.Valid k pool) (b : Bool) :
    {i ∈ pool | k i = b}.Infinite :=
  (hp.infinite b).mono fun _ hi => ⟨hi.1.1, hi.2⟩

public theorem Pairs.Valid.pad_subset (hp : p.Valid k pool) :
    ↑p.pad ⊆ {i ∈ pool | k i = false} :=
  fun _ hi => ⟨hp.pad_sub hi, hp.pad_kind hi⟩

public theorem choosePairs {z pad : Finset ℕ} {c : Color}
    (hz : ↑z ⊆ pool) (hp : ↑pad ⊆ pool)
    (hd : Disjoint z pad)
    (hc : ∀ i ∈ z, color i = c)
    (hinf : {i ∈ pool | color i = c}.Infinite) :
    ∃ (k : Kinds) (p : Pairs), p.Valid k pool ∧
      (∀ i ∈ pool, k i = true → color i = c) ∧
      (∀ i ∈ p.axes z.card, color i = c) ∧
      p.axisSet false z.card = z ∧ p.pad = pad := by
  classical
  let R := ({i ∈ pool | color i = c} \ ↑z) \ ↑pad
  have : Infinite R := ((hinf.sdiff z.finite_toSet).sdiff pad.finite_toSet).to_subtype
  let f : Bool × Bool × ℕ ↪ R :=
    (Encodable.encode' _).trans (Infinite.natEmbedding _)
  let g (a b : Bool) (n : ℕ) : ℕ := (f (a,b,n)).1
  have gr (a b n) : g a b n ∈ R := (f _).2
  have gi {a b n a' b' n'} (h : g a b n = g a' b' n') :
      a = a' ∧ b = b' ∧ n = n' := by
    have H : (a,b,n) = (a',b',n') := f.injective (Subtype.ext h)
    exact Prod.mk.inj H |>.imp_right Prod.mk.inj

  let k : Kinds := ⟨fun i => decide (∃ b n, i = g true b n)⟩
  have kT {i} : k i = true ↔ ∃ b n, i = g true b n := decide_eq_true_iff
  have kg (a b n) : k (g a b n) = a := by
    cases a with
    | true => exact kT.mpr ⟨_, _, rfl⟩
    | false =>
      apply Bool.eq_false_iff.mpr
      rw [Ne, kT]
      rintro ⟨_, _, e⟩
      cases (gi e).1
  have kr {i} (h : k i = true) : i ∈ R := by
    obtain ⟨_, _, rfl⟩ := kT.mp h
    exact gr ..

  let e := z.equivFin.symm
  let p : Pairs :=
    ⟨fun a n => if h : a = false ∧ n < z.card then
      (e ⟨n,h.2⟩).1 else g a false n, pad⟩
  have cases_ax (a n) :
      (a = false ∧ ∃ h, p.axis a n = (e ⟨n,h⟩).1) ∨ p.axis a n = g a false n := by
    dsimp only [p]
    split
    · rename_i h
      exact Or.inl ⟨h.1, h.2, rfl⟩
    · exact Or.inr rfl

  have clash (a b n i) : g a b n ≠ (e i).1 :=
    fun h => (gr a b n).1.2 (h.symm ▸ (e i).2)
  have ax (a n) :
      p.axis a n ∈ pool ∧ k (p.axis a n) = a ∧ p.axis a n ∉ pad ∧
      color (p.axis a n) = c := by
    rcases cases_ax a n with ⟨rfl,h,l⟩ | l <;> rw [l]
    · have hz' := (e ⟨n,h⟩).2
      exact ⟨hz hz', Bool.eq_false_iff.mpr (fun h => (kr h).1.2 hz'),
        Finset.disjoint_left.mp hd hz', hc _ hz'⟩
    · have H := gr a false n
      exact ⟨H.1.1.1, kg .., H.2, H.1.1.2⟩
  have hv : p.Valid k pool := by
    refine ⟨fun a n => (ax a n).1, ?_, fun a n => (ax a n).2.1, hp, ?_,
      fun a n => (ax a n).2.2.1, ?_⟩
    · intro a n m h
      rcases cases_ax a n with ⟨_,_,l⟩ | l <;>
        rcases cases_ax a m with ⟨_,_,l'⟩ | l' <;> rw [l,l'] at h
      · exact Fin.mk.inj (e.injective (Subtype.ext h))
      · exact False.elim (clash _ _ _ _ h.symm)
      · exact False.elim (clash _ _ _ _ h)
      · exact (gi h).2.2
    · exact fun _ hi => Bool.eq_false_iff.mpr (fun h => (kr h).2 hi)
    · intro a
      have inj : Function.Injective (g a true) := fun _ _ h => (gi h).2.2
      apply (Set.infinite_range_of_injective inj).mono
      rintro _ ⟨m,rfl⟩
      have H := gr a true m
      refine ⟨⟨H.1.1.1, H.2, ?_⟩, kg ..⟩
      intro d n
      rcases cases_ax d n with ⟨_,_,l⟩ | l <;> rw [l]
      · exact clash _ _ _ _
      · intro h
        cases (gi h).2.1

  refine ⟨k,p,hv,fun _ _ h => (kr h).1.1.2, ?_, ?_, rfl⟩
  · intro i hi
    obtain ⟨_,_,_,rfl⟩ := Pairs.mem_axes_iff.mp hi
    exact (ax ..).2.2.2
  · refine Finset.eq_of_subset_of_card_le ?_ (hv.card_axisSet ..).ge
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Pairs.mem_axisSet.mp hi
    dsimp only [p]
    rw [dite_eq_left (And.intro rfl hn)]
    exact (e _).2

end OAI.NumberTheory.BSD.RADCOM.C05
