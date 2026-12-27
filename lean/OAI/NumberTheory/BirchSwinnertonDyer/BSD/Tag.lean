module

public import OAI.NumberTheory.BirchSwinnertonDyer.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.DirectSum

/-! Sparse pair stacking via relabeling. To recognize a full
stack it suffices to exhibit two injective families of labels
preserving agreements, disjoint at each active point between sectors,
and exhausting nonzeros. Even if the target layout doesn't have the
formal tags, comparing active symbols with a reference stack gives
the same price. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row Filter Topology
open scoped Classical

open scoped _root_.Matrix Kronecker
variable {I J K L A B C D : Type} {lam : ℝ}
variable {s : Finset Base} {p q : Base}
variable {R : Rack I} {S : Rack J}

/-- Binary LSE. -/
def lseTwo (w : ℝ) (x y : WithBot ℝ) : WithBot ℝ :=
  lse w (fun i => cond i x y)

namespace Rack

/-- Full tags at a chosen point set. -/
structure Full (s : Finset Base) (R : Rack I) (S : Rack J) (T : Rack (I ⊕ J)) where
  b : Box.Blocks s (fun i => cond i R.box S.box) T.box
  left i : T.code (.inl i) = b.emb true (R.code i)
  right j : T.code (.inr j) = b.emb false (S.code j)

variable {T : Rack (I ⊕ J)} (t : Full s R S T)

include t

theorem Full.same_ll (p i j) :
    T.same p (.inl i) (.inl j) ↔ R.same p i j := by
  rw [same,t.left,t.left]
  exact (t.b.emb true).agrees_iff

theorem Full.same_rr (p i j) :
    T.same p (.inr i) (.inr j) ↔ S.same p i j := by
  rw [same,t.right,t.right]
  exact (t.b.emb false).agrees_iff

theorem Full.same_lr (p i j) :
    T.same p (.inl i) (.inr j) ↔ p ∉ s := by
  rw [same,t.left,t.right]
  exact ⟨fun h hp => Bool.noConfusion (t.b.disjoint hp h),fun hp => t.b.on _ hp _ _⟩

theorem Full.isStack [Zero K] (x : I → K) (y : J → K) :
    Ten.IsStack s (fun i => cond i (R.plot x) (S.plot y))
      (T.plot (Sum.elim x y)) := by
  let a i := cond i R.box S.box
  let z : ∀ i, (a i).I → K := Bool.rec (S.pack y) (R.pack x)
  rw [show (fun i => cond i (R.plot x) (S.plot y)) =
      (fun i => (a i).tensor (z i)) by funext i; cases i <;> rfl]
  refine ⟨t.b,T.pack_eq _ ?_ ?_⟩
  · rintro (i|j)
    · rw [t.left,Box.Blocks.stack_apply]
      exact (R.pack_code x i).symm
    · rw [t.right,Box.Blocks.stack_apply]
      exact (S.pack_code y j).symm
  · intro i hi
    by_cases hx : i ∈ Set.range t.b.index
    · obtain ⟨⟨b,k⟩,rfl⟩ := hx
      rw [Box.Blocks.stack_index]
      cases b
      · apply S.pack_of_not
        rintro ⟨j,rfl⟩
        exact hi ⟨_,t.right j⟩
      · apply R.pack_of_not
        rintro ⟨i,rfl⟩
        exact hi ⟨_,t.left i⟩
    exact t.b.stack_of_not_mem z hx

omit t

theorem exists_full (hs : s.Nonempty) (hR : R.On s) (hS : S.On s) :
    ∃ T, Nonempty (Full s R S T) := by
  have h i : (cond i R.box S.box).On s := by
    cases i
    exacts [hS,hR]
  let b := Box.dsumBlocks hs _ h
  let c i := b.index (Sum.elim (fun i => ⟨true,R.code i⟩)
    (fun j => ⟨false,S.code j⟩) i)
  have inj : Function.Injective c := by
    rintro (i|i) (j|j) e <;> have e' := b.index_injective e
    · have e'' := sigma_mk_injective e'
      rw [R.code.injective e'']
    · cases congrArg Sigma.fst e'
    · cases congrArg Sigma.fst e'
    · have e'' := sigma_mk_injective e'
      rw [S.code.injective e'']
  exact ⟨⟨Box.dsum _ _,c,inj⟩, ⟨⟨b,fun _=>rfl,fun _=>rfl⟩⟩⟩

section
variable (hs : s.Nonempty) (hR : R.On s) (hS : S.On s)

/-- Full sum at prescribed tags. -/
def tagged : Rack (I ⊕ J) := (exists_full hs hR hS).choose

def taggedFull : Full s R S (tagged hs hR hS) :=
  (exists_full hs hR hS).choose_spec.some

theorem tagged_on : (tagged hs hR hS).On s := (taggedFull hs hR hS).b.on

@[simp] theorem same_tagged_ll (p i j) :
    (tagged hs hR hS).same p (.inl i) (.inl j) ↔ R.same p i j :=
  (taggedFull ..).same_ll ..

@[simp] theorem same_tagged_rr (p i j) :
    (tagged hs hR hS).same p (.inr i) (.inr j) ↔ S.same p i j :=
  (taggedFull ..).same_rr ..

@[simp] theorem same_tagged_lr (p i j) :
    (tagged hs hR hS).same p (.inl i) (.inr j) ↔ p ∉ s :=
  (taggedFull ..).same_lr ..

@[simp] theorem same_tagged_rl (p i j) :
    (tagged hs hR hS).same p (.inr i) (.inl j) ↔ p ∉ s := by
  rw [same_comm, same_tagged_lr]

end

/- Default tags via `sum`. -/

variable (R S)

@[simp] theorem same_sum_ll (p i j) :
    (R.sum S).same p (.inl i) (.inl j) ↔ R.same p i j := by
  rw [same,(R.stack S).left_code,(R.stack S).left_code]
  exact (R.stack S).left.agrees_iff

@[simp] theorem same_sum_rr (p i j) :
    (R.sum S).same p (.inr i) (.inr j) ↔ S.same p i j := by
  rw [same,(R.stack S).right_code,(R.stack S).right_code]
  exact (R.stack S).right.agrees_iff

@[simp] theorem same_sum_lr (p i j) :
    (R.sum S).same p (.inl i) (.inr j) ↔ p ∉ R.tags S := by
  rw [same,(R.stack S).left_code,(R.stack S).right_code]
  exact ⟨fun h hp => (R.stack S).disjoint _ _ hp h,
    fun hp => R.sum_on S p hp _ _⟩

@[simp] theorem same_sum_rl (p i j) :
    (R.sum S).same p (.inr i) (.inl j) ↔ p ∉ R.tags S := by
  rw [same_comm,same_sum_lr]

theorem tags_ne : (R.tags S).Nonempty := ⟨_,R.zero_mem_tags S⟩

theorem left_on : R.On (R.tags S) := R.on_tags_left S

theorem right_on : S.On (R.tags S) := R.on_tags_right S

theorem sumOn : (R.sum S).On (R.tags S) := R.sum_on S

variable {R S}

theorem tags_sub (h0 : (0:Base) ∈ s) (hR : R.On s) (hS : S.On s) :
    R.tags S ⊆ s :=
  Finset.insert_subset h0 (Finset.union_subset
    ((Box.on_iff _).mp hR) ((Box.on_iff _).mp hS))

theorem On.sum (hR : R.On s) (hS : S.On s) (h0 : (0:Base) ∈ s) :
    (R.sum S).On s :=
  (R.sumOn S).mono (tags_sub h0 hR hS)

/-- Pair stacking certificate. -/
structure Pair [Zero K] (s : Finset Base) (R : Rack I) (S : Rack J) (T : Rack L)
    (f : I → L) (g : J → L) (x : I → K) (y : J → K) (z : L → K) : Prop where
  ne : s.Nonempty
  onL : R.On s
  onR : S.On s
  subL : R.Sub T f
  subR : S.Sub T g
  tags p i j : T.same p (f i) (g j) ↔ p ∉ s
  left i : z (f i) = x i
  right j : z (g j) = y j
  cover l : z l ≠ 0 → l ∈ Set.range f ∨ l ∈ Set.range g

theorem Pair.recode [Zero K] {U : Rack L} {f g x y} {z : L → K}
    (h : Pair s R S U f g x y z) (t : Full s R S T) :
    T.Recode U (Sum.elim f g) (Sum.elim x y) z where
  sub := by
    rintro p (i|i) (j|j)
    · rw [t.same_ll]; exact h.subL ..
    · rw [t.same_lr]; exact h.tags ..
    · rw [U.same_comm,T.same_comm,t.same_lr]; exact h.tags ..
    · rw [t.same_rr]; exact h.subR ..
  entry := by
    rintro (i|j)
    exacts [h.left i,h.right j]
  cover l hl := by
    rcases h.cover l hl with ⟨i,rfl⟩|⟨j,rfl⟩
    exacts [⟨.inl i,rfl⟩, ⟨.inr j,rfl⟩]

end Rack

variable {T : Rack L}

theorem Price.pair_plot (P : Price Base lam)
    (f g) {x y z} (h : Rack.Pair s R S T f g x y z) :
    P (T.plot z) = lseTwo (P.width s) (P (R.plot x)) (P (S.plot y)) := by
  obtain ⟨U,⟨t⟩⟩ := Rack.exists_full h.ne h.onL h.onR
  rw [P.recode _ (h.recode t), P.stack (t.isStack x y)]
  exact congrArg _ (funext (by rintro (_|_) <;> rfl))

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.pair_plot [Field K] (P : TF Base K)
    (f g) {x y z} (h : Rack.Pair s R S T f g x y z) :
    P (T.plot z) = lseTwo (P.width s) (P (R.plot x)) (P (S.plot y)) := by
  obtain ⟨U,⟨t⟩⟩ := Rack.exists_full h.ne h.onL h.onR
  rw [P.recode _ (h.recode t), P.stack (t.isStack x y)]
  exact congrArg _ (funext (by rintro (_|_) <;> rfl))

variable (R S) [Finite A] [Finite B]

namespace Rack

/-- Product diagrams rebracket to Kronecker. -/
theorem tensor_kron_recode [MulZeroClass K] (M : Matrix A I K) (N : Matrix B J K) (q) :
    (((leg q A).prod R).prod ((leg q B).prod S)).Recode
      ((leg q (A × B)).prod (R.prod S))
      (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      (fun x => M x.1.1 x.1.2 * N x.2.1 x.2.2)
      (fun x => (M ⊗ₖ N) x.1 x.2) where
  sub p x y := by simp only [same_prod,same_leg, Prod.mk.injEq, imp_and]; exact and_and_and_comm
  entry _ := rfl
  cover := by rintro ⟨⟨a,b⟩,i,j⟩ -; exact ⟨((a,i),b,j),rfl⟩

theorem tensor_pair [Zero K] (M : Matrix A I K) (N : Matrix B J K) (q) :
    Pair (insert q (R.tags S)) ((leg q A).prod R) ((leg q B).prod S)
      ((leg q (A ⊕ B)).prod (R.sum S))
      (fun x => (.inl x.1,.inl x.2))
      (fun x => (.inr x.1,.inr x.2))
      (fun x => M x.1 x.2)
      (fun x => N x.1 x.2)
      (fun x => Matrix.fromBlocks M 0 0 N x.1 x.2) where
  ne := Finset.insert_nonempty ..
  onL := (leg_on _ (by simp)).prod ((R.left_on S).mono (Finset.subset_insert ..))
  onR := (leg_on _ (by simp)).prod ((R.right_on S).mono (Finset.subset_insert ..))
  subL p x y := by simp
  subR p x y := by simp
  tags p x y := by simp [eq_comm (a:=p)]
  left _ := rfl
  right _ := rfl
  cover := by
    rintro ⟨x|x,i|i⟩ h
    · exact .inl ⟨(x,i),rfl⟩
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact .inr ⟨(x,i),rfl⟩

end Rack

variable {R S}

theorem Price.tensor_kron (P : Price Base lam)
    (R : Rack I) (S : Rack J) (M : Matrix A I ℂ) (N : Matrix B J ℂ) (q) :
    P ((R.prod S).tensor (M ⊗ₖ N) q) = P (R.tensor M q) + P (S.tensor N q) := by
  simp only [Rack.tensor_eq_plot]
  rw [P.recode _ (R.tensor_kron_recode S M N q), ← P.mul, ← Rack.plot_prod]

theorem Price.tensor_sum (P : Price Base lam)
    (R : Rack I) (S : Rack J) (M : Matrix A I ℂ) (N : Matrix B J ℂ) (q) :
    P ((R.sum S).tensor (Matrix.fromBlocks M 0 0 N) q) =
      lseTwo (P.width (insert q (R.tags S))) (P (R.tensor M q)) (P (S.tensor N q)) := by
  simp only [Rack.tensor_eq_plot]
  exact P.pair_plot _ _ (R.tensor_pair S M N q)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.tensor_kron [Field K] (P : TF Base K)
    (R : Rack I) (S : Rack J) (M : Matrix A I K) (N : Matrix B J K) (q) :
    P ((R.prod S).tensor (M ⊗ₖ N) q) = P (R.tensor M q) + P (S.tensor N q) := by
  simp only [Rack.tensor_eq_plot]
  rw [P.recode _ (R.tensor_kron_recode S M N q), ← P.mul, ← Rack.plot_prod]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.tensor_sum [Field K] (P : TF Base K)
    (R : Rack I) (S : Rack J) (M : Matrix A I K) (N : Matrix B J K) (q) :
    P ((R.sum S).tensor (Matrix.fromBlocks M 0 0 N) q) =
      lseTwo (P.width (insert q (R.tags S))) (P (R.tensor M q)) (P (S.tensor N q)) := by
  simp only [Rack.tensor_eq_plot]
  exact P.pair_plot _ _ (R.tensor_pair S M N q)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
