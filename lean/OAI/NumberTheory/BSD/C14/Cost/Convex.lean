module

public import OAI.NumberTheory.BSD.C14.Cost.Purse
public import OAI.NumberTheory.BSD.C14.Cost.Spread

/-!
# Restricted convexity tools

For use in constructing the purse:

* `turn_add_reduction`: suffices to check submodularity on a bounded
  sublattice containing the neutral cuts on S and the fixed cut X.
* We show how to produce such sublattices, and control preservation of
  meets and joins there. Say X independently cuts a sublattice when
  meeting with X scales lengths there by a constant. Then adjoining X,
  we can give a normal form for every element in the new sublattice
  (binary `fork`), and a monotone length-scaling map (such as
  specialization) preserves meets and joins there if it already
  preserved meets of X with sublattice elements and preserved meets
  and joins within the sublattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Cost
open HeckeWeil.AR ShaFiniteness

section

variable {L M : Type*} [RankLat L] [RankLat M]
  {D : Set L} {x a b : L} {θ : ℝ}

/-- x independently cuts a sublattice. -/
structure Slice (D : Set L) (x : L) (θ : ℝ) : Prop extends IsBasisLattice D where
  cut ⦃a : L⦄ : a ∈ D → len (a ⊓ x) = θ * len a

def fork (x a b : L) := a ⊔ b ⊓ x

def forks (D : Set L) (x : L) : Set L :=
  {z | ∃ a ∈ D, ∃ b ∈ D, a ≤ b ∧ fork x a b = z}

theorem subset_forks (x : L) : D ⊆ forks D x :=
  fun a ha => ⟨a, ha, a, ha, le_rfl, sup_eq_left.mpr inf_le_left⟩

theorem basis_image {f : L → M} (b : IsBasisLattice D)
    (bot : f ⊥ = ⊥) (top : f ⊤ = ⊤)
    (inf : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) = f a ⊓ f b)
    (sup : ∀ a ∈ D, ∀ b ∈ D, f (a ⊔ b) = f a ⊔ f b) :
    IsBasisLattice (f '' D) where
  bot_mem := ⟨_, b.bot_mem, bot⟩
  top_mem := ⟨_, b.top_mem, top⟩
  supClosed := by
    rintro _ ⟨_, h, rfl⟩ _ ⟨_, k, rfl⟩
    exact ⟨_, b.sup_mem h k, sup _ h _ k⟩
  infClosed := by
    rintro _ ⟨_, h, rfl⟩ _ ⟨_, k, rfl⟩
    exact ⟨_, b.inf_mem h k, inf _ h _ k⟩

theorem basis_embed {f : L → M} {c : ℝ} (p : Embed c f) (b : IsBasisLattice D) :
    IsBasisLattice (f '' D) :=
  basis_image b p.bot p.top (fun _ _ _ _ => p.inf ..) (fun _ _ _ _ => p.sup ..)

namespace Slice

variable (S : Slice D x θ)
include S

theorem fork_self : x ∈ forks D x :=
  ⟨⊥, S.bot_mem, ⊤, S.top_mem, bot_le, by simp [fork]⟩

theorem slice_sup (ha : a ∈ D) (hb : b ∈ D) :
    (a ⊔ b) ⊓ x = (a ⊓ x) ⊔ (b ⊓ x) := by
  symm
  refine eq_of_len_eq (sup_le (inf_le_inf le_sup_left le_rfl)
    (inf_le_inf le_sup_right le_rfl)) ?_
  have h := len_val (a ⊓ x) (b ⊓ x)
  rw [inf_inf_inf_comm, inf_idem, S.cut ha, S.cut hb, S.cut (S.inf_mem ha hb),
    ← mul_add, ← len_val] at h
  rw [S.cut (S.sup_mem ha hb)]
  exact add_left_cancel ((h.trans (mul_add ..)))

theorem len_fork (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    len (fork x a b) = (1-θ) * len a + θ * len b := by
  have h := len_val a (b ⊓ x)
  rw [← inf_assoc, inf_eq_left.mpr hab, S.cut ha, S.cut hb] at h
  unfold fork
  linear_combination h

variable {a' b' : L}

theorem fork_sup (hb : b ∈ D) (hb' : b' ∈ D) :
    fork x (a ⊔ a') (b ⊔ b') = fork x a b ⊔ fork x a' b' := by
  rw [fork, S.slice_sup hb hb', sup_sup_sup_comm]; rfl

theorem fork_inf (ha : a ∈ D) (ha' : a' ∈ D) (hb : b ∈ D) (hb' : b' ∈ D)
    (hab : a ≤ b) (hab' : a' ≤ b') :
    fork x (a ⊓ a') (b ⊓ b') = fork x a b ⊓ fork x a' b' := by
  refine eq_of_len_eq (le_inf
    (sup_le_sup inf_le_left (inf_le_inf inf_le_left le_rfl))
    (sup_le_sup inf_le_right (inf_le_inf inf_le_right le_rfl))) ?_
  apply add_left_inj (len (fork x a b ⊔ fork x a' b')) |>.mp
  rw [len_val (fork ..), ← S.fork_sup hb hb',
    S.len_fork ha hb hab, S.len_fork ha' hb' hab',
    S.len_fork (S.sup_mem ha ha') (S.sup_mem hb hb') (sup_le_sup hab hab'),
    S.len_fork (S.inf_mem ha ha') (S.inf_mem hb hb') (inf_le_inf hab hab')]
  linear_combination (1-θ) * len_val a a' + θ * len_val b b'

theorem basis : IsBasisLattice (forks D x) where
  bot_mem := subset_forks x S.bot_mem
  top_mem := subset_forks x S.top_mem
  supClosed := by
    rintro _ ⟨_,h,_,k,l,rfl⟩ _ ⟨_,h',_,k',l',rfl⟩
    exact ⟨_, S.sup_mem h h', _, S.sup_mem k k', sup_le_sup l l', S.fork_sup k k'⟩
  infClosed := by
    rintro _ ⟨_,h,_,k,l,rfl⟩ _ ⟨_,h',_,k',l',rfl⟩
    exact ⟨_, S.inf_mem h h', _, S.inf_mem k k', inf_le_inf l l', S.fork_inf h h' k k' l l'⟩

variable {f : L → M} {c : ℝ} (p : Grade c f)
  (hi : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) = f a ⊓ f b)
  (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊔ b) = f a ⊔ f b)
  (hc : ∀ a ∈ D, f (a ⊓ x) = f a ⊓ f x)
include p hi hs hc

theorem image : Slice (f '' D) (f x) θ where
  toIsBasisLattice := basis_image S.toIsBasisLattice p.bot p.top hi hs
  cut := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← hc a ha, p.len_eq, p.len_eq, S.cut ha, mul_left_comm]

theorem map_fork (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    f (fork x a b) = fork (f x) (f a) (f b) := by
  symm
  apply eq_of_len_eq
  · rw [fork, ← hc b hb]
    exact sup_le (p.mono le_sup_left) (p.mono le_sup_right)
  · rw [(S.image p hi hs hc).len_fork ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ (p.mono hab),
      p.len_eq, p.len_eq, p.len_eq, S.len_fork ha hb hab]
    ring

/-- Specialization preserves meets and joins after adjoining x. -/
theorem preserves :
    ∀ a ∈ forks D x, ∀ b ∈ forks D x,
      f (a ⊓ b) = f a ⊓ f b ∧ f (a ⊔ b) = f a ⊔ f b := by
  rintro _ ⟨a,h,b,k,l,rfl⟩ _ ⟨a',h',b',k',l',rfl⟩
  rw [← S.fork_sup k k', ← S.fork_inf h h' k k' l l',
    S.map_fork p hi hs hc h k l, S.map_fork p hi hs hc h' k' l',
    S.map_fork p hi hs hc (S.inf_mem h h') (S.inf_mem k k') (inf_le_inf l l'),
    S.map_fork p hi hs hc (S.sup_mem h h') (S.sup_mem k k') (sup_le_sup l l'),
    hi _ h _ h', hi _ k _ k', hs _ h _ h', hs _ k _ k']
  exact ⟨(S.image p hi hs hc).fork_inf ⟨_,h,rfl⟩ ⟨_,h',rfl⟩
      ⟨_,k,rfl⟩ ⟨_,k',rfl⟩ (p.mono l) (p.mono l'),
    (S.image p hi hs hc).fork_sup ⟨_,k,rfl⟩ ⟨_,k',rfl⟩⟩

end Slice
end

/-! ### Shifted convexity -/

variable {σ : Type*} {B : Bank σ} (p : Purse B)
  {ι : Type} [Fintype ι] (b : Blocks B.L ι) (g : ι → Gate)

/-- Charge a cut after shifting sectorwise. -/
def turned (X : B.L) : ℝ :=
  p.weigh (b.glue fun i => B.gate (g i) X)

theorem turn_eq (x : B.X) : p.turn b g x = spread (turned p b g) x := by
  rw [Purse.turn, Purse.cost]
  apply spread_congr_levels
  · simpa only [turned, map_top] using congrArg p.weigh b.split_top.symm
  · simp [turned, Blocks.cut_mix, Bank.cut_act]

theorem turned_lip (hp : ChargeLip p.weigh 1) :
    ChargeLip (turned p b g) (Fintype.card ι) where
  bot := by
    simp only [turned, map_bot]
    exact (congrArg p.weigh b.split_bot).trans hp.bot
  lip X Y := by
    refine ((hp.lip ..).trans_eq (one_mul _)).trans ((b.dist_glue _ _).trans_eq ?_)
    have h (g : Gate) := ((B.gate g).embed.dist_eq X Y).trans (one_mul _)
    simp [h]

theorem turn_add_reduction (hp : ChargeLip p.weigh 1)
    {S T : Finset (Addr σ)} {X : B.L} {x y : B.X} {s t : ℝ}
    (hst : Disjoint S T) (hX : B.Here T X)
    (hx : B.On S x) (nx : B.Neutral x) (hy : B.On S y) (ny : B.Neutral y)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    {D : Set B.L} (d : IsBasisLattice D) (hX' : X ∈ D)
    (hn : ∀ z, B.Here S z → z ∈ B.neutral → z ∈ D)
    (hd : ∀ z ∈ D, ∀ w ∈ D, turned p b g (z ⊓ w) + turned p b g (z ⊔ w) ≤
      turned p b g z + turned p b g w) :
    p.turn b g (cadd (cadd x y) (dil (s + t) (indic X))) ≤
      p.turn b g (cadd x (dil s (indic X))) + p.turn b g (cadd y (dil t (indic X))) := by
  have hI := Bank.on_indic.mpr hX
  have hI' : Lives d.complete (indic X : B.X) :=
    lives_ind.mpr (d.subset_complete hX')
  have hx' : Lives d.complete x := fun t => d.subset_complete (hn _ (hx t) (nx t))
  have hy' : Lives d.complete y := fun t => d.subset_complete (hn _ (hy t) (ny t))
  rw [dil_add hs ht, ← B.interchange hst hx (hI.dil s) hy (hI.dil t)]
  simp only [turn_eq]
  exact (turned_lip p b g hp).spread_cadd_le d hd (hx'.cadd (hI'.dil s)) (hy'.cadd (hI'.dil t))

end OAI.NumberTheory.BSD.C14.Cost
