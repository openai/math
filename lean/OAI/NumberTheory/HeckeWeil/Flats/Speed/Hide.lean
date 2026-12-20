module
public import OAI.NumberTheory.HeckeWeil.Flats.Paid

/-! Hiding variables in Paid. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {k : ℕ} {X : Type} [Finite X] {V : View (Point k) X}

/-- Fee for summing out variables hidden at the stated sites. -/
structure Hide {Y : Type} (W : View (Point k) Y) (fee : ℝ) : Prop where
  sum {X : Type} [Finite X] {V : View (Point k) X} [Fintype Y] {f : X × Y → ℚ} {c : ℝ} :
    Paid (V.prod W) f c → Paid V (fun x => ∑ y, f (x, y)) (c + fee)

namespace Hide
variable {Y Z : Type} {U : View (Point k) Y} {W : View (Point k) Z} {a b : ℝ}

theorem free [Fintype Y] {f : X × Y → ℚ} {c : ℝ}
    (h : Hide U 0) (p : Paid (V.prod U) f c) : Paid V (fun x => ∑ y, f (x, y)) c :=
  add_zero c ▸ h.sum p

theorem mono (h : Hide U a) (le : a ≤ b) : Hide U b :=
  ⟨fun p => (h.sum p).mono (by gcongr)⟩

theorem edge (p q : Point k) (Y : Type) :
    Hide (joint p q Y) (dist p q * Nat.clog 2 (Nat.card Y)) where
  sum {X} _ {V} _ {f c} h := by
    have t : Paid (V.prod (View.pi fun _ : Unit => joint p q Y))
        (fun z => f (z.1, z.2 ())) c :=
      h.pull _ (fun _ _ _ j => ⟨j.1, j.2 ()⟩)
    have r := Paid.wires _ _ t
    rw [Fintype.sum_unique] at r
    apply r.congr
    intro x
    let : DecidableEq Unit := Classical.typeDecidableEq _
    exact Fintype.sum_equiv ⟨fun z => z (), fun y _ => y, fun _ => rfl, fun _ => rfl⟩
      _ _ (fun _ => rfl)

theorem atom (p : Point k) (Y : Type) : Hide (View.atom p Y) 0 := by
  simpa [joint] using edge p p Y

theorem via (h : Hide U a) (e : Y ≃ Z) (le : W.comap e ≤ U) :
    Hide W a where
  sum {X} _ {V} _ {f c} p := by
    let := Fintype.ofEquiv Z e.symm
    have t : Paid (V.prod U) (fun z => f (z.1, e z.2)) c :=
      p.pull _ (fun _ _ _ j => ⟨j.1, le j.2⟩)
    exact (h.sum t).congr (fun _ => Fintype.sum_equiv e _ _ (fun _ => rfl))

theorem prod [Finite Y] [Finite Z] (h : Hide U a) (g : Hide W b) :
    Hide (U.prod W) (a + b) where
  sum {X} _ {V} yz {f c} p := by
    let := Fintype.ofFinite Y
    let := Fintype.ofFinite Z
    have t : Paid ((V.prod U).prod W) (fun z => f (z.1.1, z.1.2, z.2)) c :=
      p.pull _ (fun _ _ _ j => ⟨j.1.1, j.1.2, j.2⟩)
    rw [add_comm a b, ← add_assoc]
    refine (h.sum (g.sum t)).congr ?_
    intro x
    symm
    rw [Subsingleton.elim yz (instFintypeProd Y Z)]
    exact Fintype.sum_prod_type (fun z => f (x, z))

open scoped Classical

theorem pi {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, Finite (Y i)]
    {U : ∀ i, View (Point k) (Y i)} {fee : ι → ℝ}
    (h : ∀ i, Hide (U i) (fee i)) :
    Hide (View.pi U) (∑ i, fee i) := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine (atom (k := k) 0 _).via (Equiv.refl _) ?_
    exact fun _ _ _ _ i => isEmptyElim i
  · let i : ι := Classical.ofNonempty
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    refine ((h i).prod (pi (fun j : {j // j ≠ i} => h j.val))).via
      (Equiv.piSplitAt i Y).symm ?_
    rw [View.le_def]
    simp only [View.rel_comap, View.rel_pi, Equiv.piSplitAt_symm_apply]
    intro _ _ _ h' j
    by_cases e : j = i
    · subst j
      simpa using h'.1
    · simpa [e] using h'.2 ⟨j, e⟩
termination_by Fintype.card ι
decreasing_by
  exact Fintype.card_subtype_lt (x := i) (by simp [i])

theorem piZero {ι : Type} [Finite ι] {Y : ι → Type} [∀ i, Finite (Y i)]
    {U : ∀ i, View (Point k) (Y i)} (h : ∀ i, Hide (U i) 0) :
    Hide (View.pi U) 0 := by
  let := Fintype.ofFinite ι
  simpa using pi h

end Hide

/-- Pay for an equality test. -/
theorem paidEq (p q : Point k) {Y : Type} [Finite Y] [DecidableEq Y]
    {u v : X → Y} (hu : V.Has p u) (hv : V.Has q v) :
    Paid V (fun x => if u x = v x then 1 else 0)
      (dist p q * Nat.clog 2 (Nat.card Y)) := by
  let W := V.prod (joint p q Y)
  have i : Paid W (fun z => if u z.1 = z.2 then 1 else 0) 0 :=
    .here p (fun x y r => by rw [hu r.1, show x.2 = y.2 from r.2.1 rfl])
  have j : Paid W (fun z => if z.2 = v z.1 then 1 else 0) 0 :=
    .here q (fun x y r => by rw [hv r.1, show x.2 = y.2 from r.2.2 rfl])
  let := Fintype.ofFinite Y
  simpa using (Hide.edge p q Y).sum (i.mul j)

end OAI.NumberTheory.HeckeWeil.Flats.Speed
