module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rent
public import OAI.NumberTheory.Langlands.FuelChainDefs

/-! Reading a file as a FlagChain and comparing fuel. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft

noncomputable section

variable {L : Type} [Lattice L] [Ranked L]
  {J : Type}

/-- A file, unfolded as consecutive intervals. -/
def Seriatim (d : J → L → ℝ) (U V : L) (P : List (Parcel J)) : Prop :=
  ∃ (n : ℕ) (f : Fin (n+1) → L), Monotone f ∧ f 0 = U ∧ f (Fin.last n) = V ∧
    P = List.ofFn (fun i : Fin n => parcel d (f i.castSucc) (f i.succ))

variable {d : J → L → ℝ}

theorem seriatim {U V P} (h : File d U V P) : Seriatim d U V P := by
  suffices ∀ W Q, Seriatim d V W Q → Seriatim d U W (P ++ Q) by
    simpa using this V [] ⟨0,fun _ => V, monotone_const, rfl, rfl, by simp⟩
  induction h with
  | empty => simp
  | append _ _ h₁ h₂ =>
    intro W Q h
    rw [List.append_assoc]
    exact h₁ _ _ (h₂ _ _ h)
  | @single U V huv =>
    rintro W Q ⟨n,f,hf,rfl,rfl,rfl⟩
    refine ⟨n+1, Fin.cons U f, ?_, by simp, by simp, ?_⟩
    · rw [Fin.monotone_iff_le_succ]
      intro i; cases i using Fin.cases
      · simpa
      · simpa using Fin.monotone_iff_le_succ.mp hf _
    · rw [List.ofFn_succ]; simp

theorem chain [BoundedOrder L] {P} (h : File d ⊥ ⊤ P) :
    ∃ (n : ℕ) (C : FlagChain L n),
      P = List.ofFn (fun i => parcel d (C.lo i) (C.hi i)) := by
  obtain ⟨n,f,hf,h₁,h₂,e⟩ := seriatim h
  exact ⟨n, ⟨f,hf,h₁,h₂⟩, e⟩

theorem cell {M : Type} [CompleteLattice M] [Ranked M] (p : M → Prop) (π : L → M)
    (hle : ∀ x y, π x ≤ π y ↔ x ≤ y) (rk' : ∀ x, rk (π x) = rk x)
    (cover : ∀ z, p z ↔ ∃ x, π x = z) {d : L → ℝ} {e : M → ℝ}
    (on : ∀ x, e (π x) = d x) (a b : L) (h : π a ≤ π b) :
    cellFuel p e h = rent d a b := by
  let q (x : RankIcc h) := p x.val
  let z (x : RankIcc h) := e x.val - e (π a)
  let k (x : Set.Icc a b) : Subtype q :=
    ⟨⟨π x, (hle ..).mpr x.2.1, (hle ..).mpr x.2.2⟩, (cover _).mpr ⟨_,rfl⟩⟩
  have hk : Function.Surjective k := by
    intro x
    obtain ⟨y,hy⟩ := (cover _).mp x.property
    have h₁ : a ≤ y := (hle ..).mp (hy.symm ▸ x.val.lower)
    have h₂ : y ≤ b := (hle ..).mp (hy.symm ▸ x.val.upper)
    exact ⟨⟨y,h₁,h₂⟩,Subtype.ext (RankIcc.val_injective hy)⟩
  have ne (t) (x : RankIcc h) (y) (he : x.val = π y) :
      z x - t * rk x = gain d t a y := by
    unfold z gain net
    rw [RankIcc.rk_eq, he, rk', rk', on, on]
    ring
  have profit t : rawProfit q z t = win d a b t := by
    rw [rawProfit, ← hk.iSup_comp]
    exact iSup_congr (fun y => ne t (k y) y rfl)
  have eq : fuelKernel q z = kernel d a b := by
    ext t
    rw [fuelKernel, profit, ne t ⊤ b (RankIcc.val_top _), kernel]
    split
    · rfl
    · rw [sub_zero]
  change fuel q z = _
  rw [fuel,rent,eq]

theorem free {d : L → ℝ} (neg : ∀ x, d x ≤ 0)
    {a b} (h : a ≤ b) (ha : d a = 0) (hb : d b = 0) : rent d a b = 0 := by
  have hz t : ENNReal.ofReal (kernel d a b t) = 0 := by
    rw [ENNReal.ofReal_eq_zero, kernel]
    split
    · refine back_le h (fun x _ r => ?_)
      unfold gain net
      nlinarith [rk_mono r, neg x]
    · refine win_le h (fun x l _ => ?_)
      unfold gain net
      nlinarith [rk_mono l, neg x]
  simp [rent, hz]

theorem funded [BoundedOrder L] (detect a : J) (cross : ℝ → J) (r : Parcel J → ℝ)
    (bot : ∀ j, d j ⊥ = 0) (top : ∀ j, d j ⊤ = 0) (neg : ∀ j x, d j x ≤ 0)
    (zero : ∀ p, (∀ j, p.due j = 0) → r p = 0)
    (full : ∀ (n) (F : FlagChain L n),
      Funded (List.ofFn (fun i => parcel d (F.lo i) (F.hi i))) detect a cross r)
    {U V P} (h : File d U V P) (hU : ∀ j, d j U = 0) (hV : ∀ j, d j V = 0) :
    Funded P detect a cross r := by
  obtain ⟨n,F,e⟩ := chain (File.append (.single bot_le) (h.append (.single le_top)))
  have ext := full n F
  rw [← e] at ext
  have r₁ := zero (parcel d ⊥ U) (fun j => by simp [parcel,hU,bot])
  have r₂ := zero (parcel d V ⊤) (fun j => by simp [parcel,hV,top])
  have z₁ j : (parcel d ⊥ U).cost j = 0 := free (neg j) bot_le (bot j) (hU j)
  have z₂ j : (parcel d V ⊤).cost j = 0 := free (neg j) le_top (hV j) (top j)
  simpa [Funded,costs,z₁,z₂,r₁,r₂] using ext
