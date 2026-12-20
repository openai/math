module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.System
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.VacBasis

/-!
# Coding the vacuum feasible space

Here we give coordinates that will determine feasible vectors in vacuum.
We keep

* at each distribution index, all past-weight-cutoff words (the tail)
  as well as all-horizontal and all-vertical words;
* some sparse extra **anchor** coordinates. For each nonempty bag of
  symbols within the weight budget, choose one of its symbols. Remove
  this symbol to get the distribution index and take words of sections,
  shifted by this symbol at slot zero.

The number of coordinates gives the desired dimension bound.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

variable {s : Stage k C q} {S : Slot k C ι} {v : Vacuum s S}

namespace Stage.D

lemma deg_eq_zero {a : s.D} : a.deg = 0 ↔ a = 0 := by
  simp [deg, D.ext_iff, bag_zero]

lemma prev {a : s.D} {z} (h : z ∈ a.bag) : ∃ b : s.D, b.Next z a := by
  obtain ⟨t,e⟩ := Multiset.exists_cons_of_mem h
  have sm := a.small
  rw [e, mass_cons] at sm
  exact ⟨⟨t, by omega⟩, e⟩

lemma some_prev {a : s.D} (h : a ≠ 0) : ∃ (b : s.D) (z : s.Z), b.Next z a := by
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero
    (fun e : a.bag = 0 => h (D.ext e))
  obtain ⟨b,hb⟩ := prev hz
  exact ⟨b,z,hb⟩

end Stage.D

namespace VacBasis
variable (d : VacBasis v)

abbrev arr : Pos q → Split s ι := fun _ => d.toSplit
abbrev Word := Pos q → d.Idx
abbrev wb : Basis d.Word k (U k C q ι) := wordBasis d.arr
abbrev coeff := d.wb.coord
abbrev weight (r : d.Word) := total d.arr r

def PH (a : s.D) (r : d.Word) : Prop :=
  (∀ i, d.b (r i) ∈ S.H) ∨ a.room ≤ d.weight r

def PV (a : s.D) (r : d.Word) : Prop :=
  (∀ i, d.b (r i) ∈ S.V) ∨ a.room ≤ d.weight r

def keep (a : s.D) (r : d.Word) : Prop :=
  d.PH a r ∨ d.PV a r

/-- A section word shifted at one slot by one symbol. -/
def mark (i : Pos q) (z : s.Z) (u : Pos q → v.σ) : d.Word :=
  Function.update (fun j => d.sec (u j)) i (d.symb z (u i))

/-- A feasible vector hidden from all chosen coordinates. -/
structure Hidden (w : s.W ι) : Prop where
  answer : w ∈ s.answers (fun _ => S)
  kept : ∀ {a r}, d.keep a r → d.coeff r (w a) = 0
  anchor : ∀ c : s.D, c ≠ 0 →
    ∃ (a : s.D) (z : s.Z), a.Next z c ∧ ∀ u, d.coeff (d.mark 0 z u) (w a) = 0

variable [Fintype ι] [FiniteDimensional k C]

lemma count (a : s.D) :
    Nat.card (Subtype (d.keep a)) +
      (finrank k (s.tail (ι := ι) a.room) + Nat.card (Pos q → v.σ)) ≤
      finrank k (s.padH (fun _ => S) a) + finrank k (s.padV (fun _ => S) a) := by
  have t := coord_tail d.arr a.room
  have h : Coord d.wb (s.padH (fun _ => S) a) (d.PH a) :=
    (coord_box d.arr (P := fun _ => S.H) (fun _ => d.hor)).sup t
  have p : Coord d.wb (s.padV (fun _ => S) a) (d.PV a) :=
    (coord_box d.arr (P := fun _ => S.V) (fun _ => d.ver)).sup t
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,
    (h.sup p).finrank_eq_card, (h.inf p).finrank_eq_card, t.finrank_eq_card, ← Nat.card_sum]
  refine Nat.add_le_add (le_refl _) ?_
  refine Nat.card_le_card_of_injective (Sum.elim
    (fun r => ⟨r.val, .inr r.property, .inr r.property⟩)
    (fun u => ⟨(fun i => d.sec (u i)),
      .inl (fun _ => (d.sec_mem _).1), .inl (fun _ => (d.sec_mem _).2)⟩))
    (Sum.elim_injective.mpr ⟨fun _ _ e => Subtype.ext (Subtype.mk.inj e),
      fun _ _ e => funext (fun i => d.sec_inj (congrFun (congrArg Subtype.val e) i)), ?_⟩)
  rintro ⟨r,hr⟩ u e
  obtain rfl : r = _ := congrArg Subtype.val e
  simp [total, arr, wt_sec, Nat.ne_of_gt a.room_pos] at hr

private lemma two_le
    {X Y Z : Type} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (f : X × Y →ₗ[k] Z) (h : ∀ x, f x = 0 → x = 0) :
    finrank k X + finrank k Y ≤ finrank k Z := by
  rw [← finrank_prod]
  exact f.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero f).mpr h)

lemma bound_of_invisible
    (vanish : ∀ w, d.Hidden w → w = 0) :
    finrank k (s.answers (fun _ => S)) + s.tailDim ι + Fintype.card v.σ ^ (q+1) ≤
      s.padding (fun _ => S) := by
  classical
  choose a z hz using fun (c : s.D) (h : c ≠ 0) => Stage.D.some_prev h
  let A := s.answers (fun _ => S)
  let P := (Pos q → v.σ) → k
  let encode : (A × P) →ₗ[k] (∀ c : s.D, (Subtype (d.keep c) → k) × P) :=
    LinearMap.pi fun c =>
      let atC (b : s.D) (r : d.Word) :=
        (d.coeff r).comp ((LinearMap.proj b).comp (A.subtype.comp (LinearMap.fst k A P)))
      (LinearMap.pi (fun r => atC c r.val)).prod
        (if h : c ≠ 0 then LinearMap.pi (fun u => atC (a c h) (d.mark 0 (z c h) u))
         else LinearMap.snd k A P)
  have ker : ∀ x, encode x = 0 → x = 0 := by
    intro x hx
    have snd (c : s.D) : (encode x c).2 = 0 := congrArg Prod.snd (congrFun hx c)
    refine Prod.ext (Subtype.ext (vanish x.1 ⟨x.1.property, ?_, ?_⟩)) ?_
    · exact fun {c r} hr => congrFun (congrArg Prod.fst (congrFun hx c)) ⟨r,hr⟩
    · intro c h
      refine ⟨_,_,hz c h, fun u => ?_⟩
      have e := snd c
      simp only [encode, LinearMap.pi_apply, LinearMap.prod_apply, dite_eq_left h] at e
      exact congrFun e u
    · simpa [encode] using snd 0
  have e := two_le (k := k) (X := A) (Y := P)
    (Z := ∀ c : s.D, (Subtype (d.keep c) → k) × P) encode ker
  rw [finrank_pi_fintype k (ι := s.D)] at e
  have p : finrank k P = Nat.card (Pos q → v.σ) := by simp [P]
  rw [show Fintype.card v.σ ^ (q+1) = finrank k P by simp [p, Pos],
    add_right_comm]
  refine le_trans (Nat.add_le_add_right e _) ?_
  rw [Stage.padding, Stage.tailDim, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [finrank_prod, finrank_pi, ← Nat.card_eq_fintype_card, p,
    add_right_comm, add_assoc]
  exact d.count c

end VacBasis
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
