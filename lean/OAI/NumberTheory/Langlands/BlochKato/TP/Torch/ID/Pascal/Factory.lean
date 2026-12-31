module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal.Scale

/-!
# Sharp estimates imply Cauchy blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal

open Filter OC Real _root_.NumberField

variable {F : LField}

structure PriceList (F : LField) where
  set : Finset (FinPlace F)
  fee : FinPlace F → ℝ

def PriceList.twist (p : PriceList F) (B : Base) : B.R.Twist :=
  ∑ z ∈ p.set, (B.place F z.toPlace).twist (p.fee z)

open Classical in
def PriceList.charge (p : PriceList F) (v : InfinitePlace F) (t : ℝ) : Place F → ℝ
  | .infinite z => if z = v then -t else 0
  | .finite z => p.fee z

/-- Bounds for a centre difference `x`. -/
structure Sharp (v : InfinitePlace F) (t k l : ℝ) (x : F) (p : PriceList F) : Prop where
  arch (z : InfinitePlace F) : ∃ a ≤ 0, z ((1+x)⁻¹) ≤ exp a ∧
    2*l+6*k+l*a ≤ p.charge v t (.infinite z)
  finite (z : FinPlace F) : z ∈ p.set → ∃ a, 0 ≤ a ∧ z.toPlace.abv (1+x)⁻¹ ≤ exp a ∧
    (l+2*k)*a ≤ p.fee z
  even (z : FinPlace F) : z ∉ p.set → z.toPlace.abv (1+x)⁻¹ ≤ 1

variable {v : InfinitePlace F} {t k l : ℝ} {x : F} {p : PriceList F}
  {s : Scale} {B : Base}

open Finset Divisor

lemma Sharp.works (r : Realization s B) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (h : Sharp v t k l x p) :
    ∃ a : Divisor s F, (core s k l x).Budget a ∧
      r.twist a ≤ -(B.place F (.infinite v)).twist t + p.twist B := by
  classical
  let a : Finset (Place F) := univ.image Place.infinite
  let b := p.set.image Place.finite
  have dj : Disjoint a b := by
    refine disjoint_left.mpr fun z arch fin => ?_
    obtain ⟨_,_,rfl⟩ := mem_image.mp arch
    obtain ⟨_,_,e⟩ := mem_image.mp fin
    cases e
  refine ⟨_, Mat.budget_sum_single rfl (a ∪ b) (p.charge v t) ?_ ?_, ?_⟩
  · rintro (z|z) hz
    · have zin : z ∈ p.set := by
        rcases mem_union.mp hz with hz|hz <;>
          obtain ⟨_,inSet,e⟩ := mem_image.mp hz <;> cases e
        exact inSet
      obtain ⟨c,hc,w,g⟩ := h.finite z zin
      exact (charge hk hl (Or.inr ⟨rfl,z.isNonarchimedean⟩) w le_rfl hc).mono
        (le_trans (le_of_eq (by ring)) g)
    · obtain ⟨c,hc,w,g⟩ := h.arch z
      have w' : (Place.infinite z).abv (1+x)⁻¹ ≤ exp c := w
      exact (charge hk hl (Or.inl rfl) w' hc le_rfl).mono (le_trans (by simp) g)
  · apply Eventually.of_forall
    rintro i (z|z) nz t' r'
    · have tax : Tax z.toPlace.abv 0 := Or.inr ⟨rfl,z.isNonarchimedean⟩
      have w : z.toPlace.abv (1+x)⁻¹ ≤ exp 0 := by
        rw [exp_zero]
        exact h.even z (fun hin => nz (mem_union_right _ (mem_image_of_mem _ hin)))
      exact (tax.charge w le_rfl le_rfl t' r').trans (by simp)
    · exact (nz (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))).elim
  · let φ : Divisor s F →+ B.R.Twist := {
      toFun := r.twist
      map_zero' := (r.good F).twistLaw.zero
      map_add' := (r.good F).twistLaw.add }
    rw [show r.twist = (φ : Divisor s F → B.R.Twist) from rfl,map_sum]
    simp only [φ,AddMonoidHom.coe_mk,ZeroHom.coe_mk,r.path]
    rw [sum_union dj,sum_image,sum_image]
    · apply add_le_add _ le_rfl
      rw [sum_eq_single v]
      · simp [PriceList.charge]
      · intro z _ ne; simp [PriceList.charge,ne]
      · simp
    · intro _ _ _ _ e; cases e; rfl
    · intro _ _ _ _ e; cases e; rfl

variable [WireAPI] [PathAPI]

lemma factory (ord : B.Ordinary) {ι : Type} [Fintype ι] (p : ι → ι → PriceList F)
    {m : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (km : k ≤ m)
    (x : ι → F) (hx : ∀ i (z : FinPlace F), z.toPlace.abv (x i) ≤ 1)
    (sharp : ∀ j i, j ≠ i → Sharp v t k l (x i - x j) (p j i))
    (u : FinPlace F) (a d : ℝ) (ha : a < 0) (hd : (m-k)*a ≤ -d)
    (tight : ∀ i j, u.toPlace.abv (x i - x j) ≤ exp a) :
    ∃ c : Cauchy (B.place F (.infinite v)) t (B.place F u.toPlace) d
        (fun j i => (p j i).twist B),
      c.Z.rank = k ∧ c.W.rank = m := by
  obtain ⟨s,⟨r⟩⟩ := ord
  have hm := hk.trans km
  obtain ⟨c,h₁,h₂⟩ := realize r (.leaf (cube s k)) (.leaf (cube s m)) (.infinite v)
    u.toPlace t d (fun j i => (p j i).twist B) (fun j i => core s k l (x i - x j))
    (fun i => lower s k m l (x i)) (fun j => upper s k m l (-x j))
    (by intro i; rw [sub_self]; exact normal ..) (fun j i ne => (sharp j i ne).works r hk hl)
    (fun i => cost_lower hk hm hl (hx i) u)
    (fun j => cost_upper hk hm hl (fun z => by rw [AbsoluteValue.map_neg]; exact hx j z) u)
    (by
      intro j i
      rw [sub_eq_add_neg (x i)]; simp only [sub_eq_add_neg] at tight
      exact (compressed hk u _ _ ha (tight i j) km).mono hd)
  exact ⟨c,h₁.trans (rank s hk),h₂.trans (rank s hm)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal
