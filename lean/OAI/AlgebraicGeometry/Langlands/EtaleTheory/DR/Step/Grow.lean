module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step.Bud
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Ink

/-! # Two-row criterion for stair -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step

open NumberTheory.Langlands

open _root_.CategoryTheory

variable {K : Type} [Field K] {X : Spc} (u : X ⟶ spec K) {P : Family X}

@[expose] public section

structure Root (P : Family X) : Prop where
  inj : Function.Injective (seed u P)
  start (x : cell u P 0 0) : δ x = 0 → ∃ t, seed u P t = x
  fill {i} (x : cell u P 0 (i+1)) : δ x = 0 → ∃ y, δ y = x

abbrev doubleCell (u : X ⟶ spec K) (P : Family X) (p i) :=
  (cell u P (p+1) i) × (cell u P p i)

def diff (z : (Gm X).Cocycle P) {p i} : doubleCell u P p i →+ doubleCell u P p (i+1) :=
  .mk' (fun x => (δ x.1 + θ u z x.2, δ x.2)) (by
    intro _ _
    exact Prod.ext (by dsimp; rw [map_add,map_add,add_add_add_comm]) (map_add ..))

structure Clears (z : (Gm X).Cocycle P) (p : ℕ) : Prop where
  start (x : doubleCell u P p 0) : diff u z x = 0 → x = 0
  fill {i} (x : doubleCell u P p (i+1)) : diff u z x = 0 → ∃ y, diff u z y = x

end

variable {u} [Entree] (d : Studio P)

include d

lemma base (r : Root u P) : Function.Bijective
    (fun t : K => lower (spot_le 0) (Over.mk u) 0 (t • unit _)) := by
  constructor
  · intro a b e
    have : lower (spot_le 0) (Over.mk u) 0 ((a-b) • unit _) = 0 := by
      rw [sub_smul,map_sub,sub_eq_zero]; exact e
    rw [mark_seed _ _ d] at this
    exact sub_eq_zero.mp (r.inj ((mark_zero_inj d rfl _ this).trans (map_zero _).symm))
  · intro x
    obtain ⟨x,h,rfl⟩ := mark_surj d (show 0+0=0 from rfl) x
    obtain ⟨t,rfl⟩ := r.start x h
    exact ⟨_,mark_seed ..⟩

lemma empty (r : Root u P) (n) (h : 0 < n) (x : H (spot 0) (Over.mk u) n) : x = 0 := by
  obtain _|i := n
  · omega
  obtain ⟨x,h,rfl⟩ := mark_surj d (Nat.add_zero _) x
  obtain ⟨y,rfl⟩ := r.fill x h
  exact mark_δ ..

variable {p : ℕ} {z : (Gm X).Cocycle P} (r : Clears u z p)
include r

lemma zero (x : H (spot (p+1)) (Over.mk u) (p+1)) : x = 0 := by
  obtain ⟨x,h,rfl⟩ := mark_surj d (Nat.zero_add _) x
  have hx : x = 0 := congrArg Prod.fst (r.start (x,0)
    (Prod.ext (show δ x + θ u z 0 = 0 by rw [map_zero,h,add_zero]) (map_zero _)))
  subst x
  exact mark_zero ..

lemma injective (n) : Function.Injective (up u d z p n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_cases l : n < p
  · exact H_zero (I:=spot _) l x
  obtain ⟨i,e⟩ : ∃ i, i+p=n := ⟨n-p,by omega⟩
  obtain ⟨x,h,rfl⟩ := mark_surj d e x
  rw [up_mark] at hx
  replace hx := congrArg (sgn i • ·) hx
  rw [← mul_smul,sgn_mul_self,one_smul,smul_zero] at hx
  obtain ⟨y,g⟩ := mark_exact d _ _ hx
  have w : diff u z (-y,x) = 0 :=
    Prod.ext (show δ (-y) + θ u z x = 0 by rw [map_neg,g,neg_add_cancel]) h
  cases i with
  | zero =>
    have : x = 0 := congrArg Prod.snd (r.start _ w)
    subst x
    exact mark_zero ..
  | succ i =>
    obtain ⟨q,a⟩ := r.fill _ w
    have : δ q.2 = x := congrArg Prod.snd a
    subst x
    exact mark_δ ..

lemma surjective (n) : Function.Surjective (up u d z p n) := by
  by_cases l : n < p
  · intro x
    have h : ∀ m, m ≤ p+1 → ∀ x : H (spot (p+1)) (Over.mk u) m, x = 0 :=
      fun m h => by
        rcases h.lt_or_eq with g|rfl
        · exact H_zero (I:=spot _) g
        exact zero d r
    exact ⟨0,(map_zero _).trans (h _ (by omega) x).symm⟩
  obtain ⟨i,e⟩ : ∃ i, i+p=n := ⟨n-p,by omega⟩
  intro x
  have g : i+1+(p+1)=n+2 := by omega
  obtain ⟨x,h,rfl⟩ := mark_surj d g x
  obtain ⟨⟨y,q⟩,a⟩ := r.fill (x,0)
    (Prod.ext (show δ x + θ u z 0 = 0 by rw [map_zero,h,add_zero]) (map_zero _))
  have hq : δ q = 0 := congrArg Prod.snd a
  have : δ y + θ u z q = x := congrArg Prod.fst a
  subst x
  refine ⟨sgn i • mark d e q hq,?_⟩
  rw [map_zsmul,up_mark,← mul_smul,sgn_mul_self,one_smul,
    mark_add d _ _ _ (δδ _) (closed_θ u z hq),mark_δ,zero_add]

omit r

public lemma stair [AG.IsScheme X] {L : AG.QC.Line X} (e : Gm.Frames L P)
    (D : ℕ) (root : Root u P) (clears : ∀ p, p+1 < D → Clears u e.cocycle p)
    (high : ∀ p, D ≤ p → ∀ i, ∀ x : cell u P p i, x = 0) :
    (ink K).Stair (Over.mk u) L.cls D := by
  refine ⟨base d root,empty d root,?_,?_,fun h => zero d (clears 0 h)⟩
  · intro p n m x
    by_cases h : n < p
    · exact H_zero (I:=spot _) h x
    obtain ⟨y,_,rfl⟩ := mark_surj d (show n-p+p=n by omega) x
    obtain rfl := high p m _ y
    exact mark_zero ..
  · intro p n h
    have : AG.IsScheme (Over.mk u).left := ‹AG.IsScheme X›
    erw [ink_formula (Over.mk u) (spot_le 1) d.cover e]
    exact ⟨injective d (clears p h) n,surjective d (clears p h) n⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step
