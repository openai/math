module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.PriceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Flat H
open H.Format

variable {P Q K I J Λ Γ : Type} [Field K]

namespace Flat.TF

variable (p : TF P K)
variable {L : Layout P I} {M : Layout P J} {a : I → K} {b : J → K}

theorem price_kernel₀ (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(L.score i - M.score j))
    (hf : ∀ j, (Function.support (fun i => a i * k i j)).Finite)
    (hb : ∀ j, b j = ∑ᶠ i, a i * k i j) :
    p.price M b ≤ p.price L a := by
  simpa using p.price_kernel (δ := 0) k hs (by simpa) hf hb

/-- Zero padding price identity -/
theorem price_pad (L : Layout P I) (a : I → K)
    {F : Format P J} {f} (hf : F.Morph L.fmt f)
    (hi : Function.Injective f) (ha : Function.support a ⊆ Set.range f) :
    p.price (L.pull hf) (fun j => a (f j)) = p.price L a := by
  classical
  refine le_antisymm (p.price_select f hf (fun _ => rfl) (fun _ _ => le_rfl)) ?_
  apply p.price_kernel₀ (fun j i => if f j = i then 1 else 0)
  · exact Sep.delta _ _ (hf.comp morph_fst) morph_snd
  · intro j i
    split
    · subst i; simp
    simp
  · intro i
    refine ((Set.finite_singleton i).preimage hi.injOn).subset ?_
    intro j h
    by_contra e
    exact h (by simp [show f j ≠ i from e])
  · intro i
    by_cases h : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := h
      rw [finsum_eq_single _ j]
      · simp
      · intro i e; simp [hi.ne e]
    · simp [show a i = 0 from by_contra fun g => h (ha g),
        show ∀ j, f j ≠ i from fun j hj => h ⟨j,hj⟩]

theorem price_congr
    {L' : Layout P I} {a' : I → K}
    (hf : L.fmt = L'.fmt) (ha : ∀ i, a i = a' i)
    (hc : ∀ i, a i ≠ 0 → L.score i = L'.score i) :
    p.price L a = p.price L' a' := by
  rw [←funext ha]
  exact le_antisymm (p.price_mono hf fun i hi => (hc i hi).le)
    (p.price_mono hf.symm fun i hi => (hc i hi).ge)

end Flat.TF

namespace H.Match

variable {L : Layout P I} {M : Layout P J} {a : Λ → I → K} {b : Λ → J → K}

/-- Prices respect isomorphism on support. -/
theorem price [Finite Λ] (p : TF P K) {r} (h : Match L a M b r) :
    p.price L (fun i => ∑ᶠ l, a l i) = p.price M (fun j => ∑ᶠ l, b l j) := by
  let F := L.fmt.prod M.fmt
  let S : Set (I × J) := {x | r x.1 x.2}
  let H := F.hull S
  have box : F.Rect H := F.rect_hull S
  let f (x : H) := x.val.1
  let g (x : H) := x.val.2
  have hf : (F.sub box).Morph L.fmt f := fun _ _ _ e => e.1
  have hg : (F.sub box).Morph M.fmt g := fun _ _ _ e => e.2
  have reflect (x y : H) : f x = f y ↔ g x = g y := by
    have sep {D : Type} (F : Format P D) {x y} : x = y ↔ ∀ q, F.agrees q x y :=
      ⟨by rintro rfl; exact fun _ => F.refl .., F.sep⟩
    rw [sep L.fmt, sep M.fmt]
    refine forall_congr' fun q => ?_
    obtain ⟨i,hi,xi⟩ := x.2.2 q
    obtain ⟨j,hj,yj⟩ := y.2.2 q
    have change {D : Type} (F : Format P D) {x y z w}
        (a : F.agrees q x y) (b : F.agrees q z w) :
        F.agrees q x z ↔ F.agrees q y w :=
      ⟨fun e => F.trans (F.symm a) (F.trans e b), fun e => F.trans a (F.trans e (F.symm b))⟩
    exact (change L.fmt xi.1 yj.1).trans
      ((h.agrees hi hj q).trans (change M.fmt xi.2 yj.2).symm)
  have fi : Function.Injective f :=
    fun x y e => Subtype.ext (Prod.ext e ((reflect x y).mp e))
  have gi : Function.Injective g :=
    fun x y e => Subtype.ext (Prod.ext ((reflect x y).mpr e) e)
  let A i := ∑ᶠ l, a l i
  let B i := ∑ᶠ l, b l i
  have left (i) (hi : A i ≠ 0) : ∃ x, f x = i ∧ r (f x) (g x) := by
    obtain ⟨l,hl⟩ : ∃ l, a l i ≠ 0 :=
      by_contra fun e => hi (finsum_eq_zero_of_forall_eq_zero (by simpa using e))
    obtain ⟨j,hj⟩ := h.left hl
    exact ⟨⟨(i,j),F.subset_hull S hj⟩,rfl,hj⟩
  have right (i) (hi : B i ≠ 0) : ∃ x, g x = i ∧ r (f x) (g x) := by
    obtain ⟨l,hl⟩ : ∃ l, b l i ≠ 0 :=
      by_contra fun e => hi (finsum_eq_zero_of_forall_eq_zero (by simpa using e))
    obtain ⟨j,hj⟩ := h.right hl
    exact ⟨⟨(j,i),F.subset_hull S hj⟩,rfl,hj⟩
  rw [←p.price_pad L A hf fi (fun _ hi => (left _ hi).imp fun _ => And.left),
      ←p.price_pad M B hg gi (fun _ hi => (right _ hi).imp fun _ => And.left)]
  have rel (x) (hx : A (f x) ≠ 0) : r (f x) (g x) := by
    obtain ⟨y,e,g⟩ := left _ hx
    exact fi e ▸ g
  refine p.price_congr rfl (fun x => ?_) (fun x hx => h.score (rel x hx))
  by_cases he : r (f x) (g x)
  · exact finsum_congr (h.entry he)
  refine (by_contra fun hx => he (rel x hx) : A (f x) = 0).trans ?_
  symm; by_contra hx
  obtain ⟨y,e,g⟩ := right _ hx
  exact he (gi e ▸ g)


end H.Match

namespace H.Factor
variable [Finite Λ]

theorem price_of (p : TF P K) (L : Layout P I) (a : Λ → I → K) :
    (of L a).price p = p.price L (fun i => ∑ᶠ l, a l i) := by
  obtain ⟨_,h⟩ := of_eq.mp (of_repr (of L a))
  exact h.price p

theorem price_of_kernel (p : TF P K)
    {L : Layout P I} {M : Layout P J} {a : Λ → I → K} {b : Λ → J → K}
    {δ : ℝ} (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(δ + L.score i - M.score j))
    (hf : ∀ l j, (Function.support (fun i => a l i * k i j)).Finite)
    (hb : ∀ l j, b l j = ∑ᶠ i, a l i * k i j) :
    (of M b).price p ≤ (of L a).price p + δ := by
  let := Fintype.ofFinite Λ
  rw [price_of,price_of]
  refine p.price_kernel k hs hc ?_ ?_
  · intro j
    refine (Set.finite_iUnion fun l => hf l j).subset ?_
    intro i hi
    by_contra! h
    exact hi (by
      simp only [finsum_mul]
      exact finsum_eq_zero_of_forall_eq_zero (fun l => by_contra fun e => h (Set.mem_iUnion.mpr ⟨l,e⟩)))
  · intro j
    simp only [hb,finsum_mul]
    simp only [finsum_eq_sum_of_fintype]
    exact sum_finsum_comm _ _ (fun _ _ => hf _ _)


theorem price_kernel (p : TF P K) (C : Factor P K Λ)
    {L : Layout P I} {M : Layout P J} {a : Λ → I → K} {b : Λ → J → K}
    {δ : ℝ} (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(δ + L.score i - M.score j))
    (hf : ∀ l j, (Function.support (fun i => a l i * k i j)).Finite)
    (hb : ∀ l j, b l j = ∑ᶠ i, a l i * k i j) :
    (C * of M b).price p ≤ (C * of L a).price p + δ := by
  classical
  refine Factor.induction C ?_
  intro D N c
  rw [of_mul,of_mul]
  have fin (l : Λ) (j : D × J) :
      (Function.support fun i : D × I =>
        c l i.1 * a l i.2 * ((if i.1 = j.1 then 1 else 0) * k i.2 j.2)).Finite := by
    refine ((hf l j.2).image (Prod.mk j.1)).subset ?_
    rintro ⟨d,i⟩ h
    by_cases e : d = j.1
    · subst d
      simp only [Function.mem_support,_root_.ite_eq_left,one_mul,mul_assoc] at h
      exact ⟨i,right_ne_zero_of_mul h,rfl⟩
    · simp [e] at h
  apply price_of_kernel p (fun x y => (if x.1 = y.1 then 1 else 0) * k x.2 y.2)
  · exact (Sep.delta _ _ (morph_fst.comp morph_fst) (morph_fst.comp morph_snd)).mul
      (hs.comp _ ((morph_snd.comp morph_fst).prod (morph_snd.comp morph_snd)))
  · rintro ⟨d,i⟩ ⟨e,j⟩
    by_cases h : d = e
    · subst e
      simpa [show δ + (N.score d + L.score i) - (N.score d + M.score j) =
        δ + L.score i - M.score j by ring] using hc i j
    · simp [h]
  · exact fin
  · rintro l ⟨d,j⟩
    rw [finsum_curry _ (fin l (d,j)),finsum_eq_single _ d]
    · simp [hb,mul_finsum,mul_assoc]
    · intro y hy
      simp [hy]
theorem price_kernel₀ (p : TF P K) (C : Factor P K Λ)
    {L : Layout P I} {M : Layout P J} {a : Λ → I → K} {b : Λ → J → K}
    (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(L.score i - M.score j))
    (hf : ∀ l j, (Function.support (fun i => a l i * k i j)).Finite)
    (hb : ∀ l j, b l j = ∑ᶠ i, a l i * k i j) :
    (C * of M b).price p ≤ (C * of L a).price p := by
  simpa using price_kernel p C (δ := 0) k hs (by simpa) hf hb

theorem price_select (p : TF P K) (C : Factor P K Λ)
    {L : Layout P I} {M : Layout P J} {a : Λ → I → K} {b : Λ → J → K}
    (f : J → I) (hf : M.fmt.Morph L.fmt f)
    (hb : ∀ l j, b l j = a l (f j))
    (hc : ∀ l j, b l j ≠ 0 → M.score j ≤ L.score (f j)) :
    (C * of M b).price p ≤ (C * of L a).price p := by
  refine Factor.induction C ?_
  intro D N c
  rw [of_mul,of_mul,price_of,price_of]
  refine p.price_select (fun x => (x.1,f x.2))
    (morph_fst.prod (hf.comp morph_snd)) (by simp [hb]) (fun x hx => ?_)
  obtain ⟨l,hl⟩ : ∃ l, c l x.1 * b l x.2 ≠ 0 :=
    by_contra fun e => hx (finsum_eq_zero_of_forall_eq_zero (fun l => by_contra fun g => e ⟨l,g⟩))
  exact add_le_add le_rfl (hc l x.2 (right_ne_zero_of_mul hl))

variable (p : TF P K)

@[simp] theorem price_mul_cash (A : Factor P K Λ) (c : ℝ) :
    (A * cash c).price p = A.price p + c := by
  refine Factor.induction A ?_
  intros; rw [of_mul_cash,price_of,price_of,p.price_shift]

@[simp] theorem price_cash_mul (A : Factor P K Λ) (c : ℝ) :
    (cash c * A).price p = c + A.price p := by
  rw [mul_comm,price_mul_cash,add_comm]

theorem price_one :
    (1 : Factor P K Λ).price p = wbIncl (p.logVal (Nat.card Λ : K)) := by
  let := Fintype.ofFinite Λ
  rw [one_def,price_of,p.price_tiny _ _ ()]
  simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]

theorem price_pull_equiv [Finite Γ] (e : Γ ≃ Λ) (A : Factor P K Λ) :
    (pull e A).price p = A.price p := by
  cases A
  rw [pull_of,price_of,price_of]
  congr 1; funext _
  exact finsum_eq_of_bijective e e.bijective (fun _ => rfl)

theorem price_prod [Finite Γ] (A : Factor P K Λ) (B : Factor P K Γ) :
    (pull (@Prod.fst Λ Γ) A * pull Prod.snd B).price p =
      A.price p + B.price p := by
  let := Fintype.ofFinite Λ
  let := Fintype.ofFinite Γ
  cases A; cases B
  rw [pull_of,pull_of,of_mul,price_of,price_of,price_of,←p.price_prod]
  congr 1; funext _
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem price_mul_const (A : Factor P K Λ) (B : Factor P K Unit) :
    (A * pull (fun _ => ()) B).price p = A.price p + B.price p := by
  rw [←price_prod,←price_pull_equiv p (Equiv.prodPUnit Λ).symm
    (pull _ A * pull _ B),map_mul,pull_pull,pull_pull]
  change _ = Factor.price (pull id A * _) _
  rw [pull_id]

theorem price_mul_fixed (A : Factor P K Λ) (L : Layout P I) (a : I → K) :
    (A * of L (fun _ => a)).price p = A.price p + p.price L a := by
  simpa [price_of,finsum_unique] using price_mul_const p A (of L (fun _ => a))

theorem price_pi {T : Type} [Fintype T] {Λ : T → Type} [∀ t, Finite (Λ t)]
    (A : ∀ t, Factor P K (Λ t)) :
    (∏ t, pull (fun l : ∀ t, Λ t => l t) (A t)).price p = ∑ t, (A t).price p := by
  classical
  let : ∀ t, Fintype (Λ t) := fun t => Fintype.ofFinite _
  rw [←show (fun t => of _ _) = A from funext (fun t => of_repr (A t))]
  simp only [pull_of,prod_of,price_of, ← TF.price_pi]
  congr 1; funext i
  simp [finsum_eq_sum_of_fintype,Fintype.prod_sum]

theorem price_map (f : Q → P) (A : Factor Q K Λ) :
    (map f A).price p = A.price (p.pull f) := by
  cases A; rw [map_of,price_of,price_of,TF.price_pull]

theorem price_mapCoeff {k : Type} [Field k] (f : k →+* K) (A : Factor P k Λ) :
    (Factor.mapCoeff f A).price p = A.price (p.pullCoeff f) := by
  let := Fintype.ofFinite Λ
  cases A; rw [mapCoeff_of,price_of,price_of,TF.price_pullCoeff]
  simp [finsum_eq_sum_of_fintype]

theorem price_scale (u : ℝ) (hu : 0 < u) (A : Factor P K Λ) :
    (scale u A).price (p.scale u hu) = u * A.price p := by
  cases A; rw [scale_of,price_of,price_of,TF.price_scale]

variable {p}

theorem price_invariant {f} (hf : p.Invariant f) (A : Factor P K Λ) :
    (map f A).price p = A.price p := by
  rw [price_map,show p.pull f = p from TF.ext hf]

theorem price_homogeneous {dil} (hp : p.Homogeneous dil)
    {u} (hu : 0 < u) (A : Factor P K Λ) :
    (map (dil u) (scale u A)).price p = u * A.price p := by
  rw [price_map,←price_scale p u hu]
  suffices p.pull (dil u) = p.scale u hu by rw [this]
  apply TF.ext
  intro a
  by_cases h : a.NZ
  · rw [←TF.coe_real _ h, ←TF.coe_real _ h, TF.pull_real, TF.scale_real, hp hu a]
  rw [(TF.eq_bot_iff ..).mpr h, (TF.eq_bot_iff ..).mpr h]

section
variable [PseudoMetricSpace P] {u : ℝ} {A B C : Factor P K Λ}

theorem Interp.price_le (h : Interp u A B C) (hp : p.Realizes) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    C.price p ≤ ↑(1-u) * A.price p + u * B.price p := by
  obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩ := h
  simp only [price_of]
  exact p.price_interp hp hu h _

theorem Interp.cost_le (h : Interp u A B C) (hp : p.Realizes) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ha : A.Bdd p) (hb : B.Bdd p) :
    C.Bdd p ∧ C.cost p ≤ (1-u) * A.cost p + u * B.cost p := by
  have hi := h.price_le hp hu
  rw [ha.price_eq,hb.price_eq,←EReal.coe_mul,←EReal.coe_mul,←EReal.coe_add] at hi
  have hc : C.Bdd p := by
    refine ⟨?_,(lt_of_le_of_lt hi (EReal.coe_lt_top _)).ne⟩
    obtain ⟨_,_,_,_,_,_,rfl,rfl,rfl⟩ := h
    simpa [price_of] using ha.ne_bot
  exact ⟨hc,hc.le_iff.mp hi⟩

end

variable (p)

/-- Records can always be erased at no cost. -/
theorem le_price_record (A : Factor P K Λ) (x : P) (f : Λ → I) :
    A.price p ≤ (A * record x f).price p := by
  classical
  rw [record_def]
  nth_rw 1 [←mul_one A]
  rw [one_def]
  apply price_kernel₀ p A (fun _ _ => 1)
  · exact Sep.const _
  · simp
  · intro l j
    refine (Set.finite_singleton (f l)).subset ?_
    intro i h
    simp at h
    exact h.symm
  · intro l j
    rw [finsum_eq_single _ (f l)]
    · simp
    · intro i h; simp [Ne.symm h]

omit [Finite Λ] in
theorem prod_record_univ {T : Type} [Fintype T]
    (x : T → P) (f : Λ → I) [DecidableEq I] :
    ∏ t, record (x t) f =
      of ((Format.legs x).layout)
        (fun l i => if ∀ t, f l = i t then (1 : K) else 0) := by
  classical
  simp only [record_def, prod_of]
  refine of_congr (Layout.ext rfl ?_) ?_
  · funext; simp
  · intro l i; simp [Finset.prod_boole]

omit [Finite Λ] in
theorem prod_record (s : Finset P) (f : Λ → I) [DecidableEq I] :
    ∏ x ∈ s, record x f =
      of ((Format.legs ((↑) : s → P)).layout)
        (fun l i => if ∀ t, f l = i t then (1 : K) else 0) := by
  rw [←s.prod_attach]
  exact prod_record_univ _ f

theorem price_diag [Nonempty Λ] (s : Finset P) (hs : s.Nonempty) :
    (∏ x ∈ s, record x (id : Λ → Λ)).price p =
      ↑(p.width s * Real.log (Nat.card Λ)) := by
  classical
  rw [prod_record,price_of,p.price_eq_eval,p.eval_const,WithBot.coe_zero,add_zero,
    ← wbIncl_coe,← p.diag s Λ]
  change _ = wbIncl (p.on (Format.legs ((↑) : s → P))
      (fun i : s → Λ => if ∃ x, i = fun _ => x then 1 else 0))
  congr 2; funext i
  split
  next h =>
    obtain ⟨x,rfl⟩ := h
    rw [finsum_eq_single _ x]
    · simp
    · intro y hy
      have : Nonempty ↑s := hs.to_subtype
      simp [hy]
  next h =>
    refine finsum_eq_zero_of_forall_eq_zero fun x => _root_.ite_eq_right (fun e => h ⟨x, ?_⟩)
    exact funext fun t => (e t).symm

@[simp] theorem price_record_id [Nonempty Λ] (x : P) :
    (record x (id : Λ → Λ)).price p = 0 := by
  simpa using price_diag (Λ := Λ) p {x} (by simp)

end H.Factor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
