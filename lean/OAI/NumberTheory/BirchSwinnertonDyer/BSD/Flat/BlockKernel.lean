module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Gate

/-! Simultaneous restrictions from direct sums, prescribed on each
block separately. Gated factorization is glued at each point thanks to
disjointness on every alphabet. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

variable {a b c d : Box P}

namespace Box.Blocks

variable {b : L → Box P} {s : Finset P}
variable (B : Blocks s b c)

/-- Piecewise prescription at a block coordinate, with fallback -/
private def atBlocks (p : P) (fallback : K)
    (u : ∀ l, (b l).alphabet p → K) : c.alphabet p → K :=
  Function.extend (fun x : Σ l, (b l).I => c.coord p (B.index x))
    (fun x => u x.1 ((b x.1).coord p x.2)) (fun _ => fallback)

private theorem atBlocks_coord {p} (hp : p ∈ s) (fallback : K)
    (u : ∀ l, (b l).alphabet p → K) (l i) :
    B.atBlocks p fallback u (c.coord p (B.emb l i)) = u l ((b l).coord p i) := by
  unfold atBlocks
  refine Function.FactorsThrough.extend_apply
    (f := fun x : Σ l, (b l).I => c.coord p (B.index x))
    (g := fun x => u x.1 ((b x.1).coord p x.2)) ?_ _ ⟨l,i⟩
  rintro ⟨l₁,i₁⟩ ⟨l₂,i₂⟩ e
  have he := coord_eq.mp e
  have ee : l₁ = l₂ := B.disjoint hp he
  subst l₂
  exact congrArg (u l₁) (coord_eq.mpr ((B.emb l₁).agrees_iff.mp he))

theorem extend_ker [CommGroupWithZero K] (hd : d.On s) (G : Gate K)
    (k : ∀ l, Ker (b l) d K) (hk : ∀ l, (k l).In G) :
    ∃ f : Ker c d K, f.In G ∧ ∀ l i j, f.val (B.emb l i) j = (k l).val i j := by
  choose v hv ev using fun l => (hk l).factorOn B.ne (B.on_src l) hd
  let w (p : P) (x : c.alphabet p) (y : d.alphabet p) : {z : K // z ∈ G} :=
    B.atBlocks p ⟨0,G.zero⟩ (fun l x => ⟨v l p x y, hv l p x y⟩) x
  refine ⟨Ker.ofFactorsOn s (fun p x y => (w p x y).val),
    Ker.ofFactorsOn_in s (fun p x y => (w p x y).property),fun l i j => ?_⟩
  rw [← ev l,Ker.ofFactorsOn_val,Ker.ofFactorsOn_val]
  exact Finset.prod_congr rfl fun _ hp => congrArg Subtype.val (B.atBlocks_coord hp ..)

variable [Finite L]

theorem stack_sum [AddCommMonoid K] (u : ∀ l, (b l).I → K) :
    B.stack u = ∑ᶠ l, (B.emb l).extend (u l) := by
  classical
  let := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype]
  symm
  apply B.eq_stack
  · intro l i
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · exact (B.emb l).extend_apply ..
    intro m _ hm
    refine (B.emb m).extend_of_not_mem _ ?_
    rintro ⟨j,h⟩
    exact hm (congrArg Sigma.fst
      (B.index_injective (a₁ := ⟨m,j⟩) (a₂ := ⟨l,i⟩) h))
  · intro j hj
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun l _ => (B.emb l).extend_of_not_mem _
      (by rintro ⟨i,h⟩; exact hj ⟨⟨l,i⟩,h⟩)

theorem act_stack [CommSemiring K] (f : Ker c d K) (k : ∀ l, Ker (b l) d K)
    (h : ∀ l i j, f.val (B.emb l i) j = (k l).val i j)
    (u : ∀ l, (b l).I → K) :
    f.act (B.stack u) = ∑ᶠ l, (k l).act (u l) := by
  rw [stack_sum,Ker.act_finsum]
  apply finsum_congr
  intro l
  have e : ((B.emb l).ker K).trans f = k l := by ext; rw [Emb.ker_trans_val,h]
  rw [Emb.act_extend,e]

theorem exists_ker_stack [Field K] (hd : d.On s) (G : Gate K)
    (k : ∀ l, Ker (b l) d K) (hk : ∀ l, (k l).In G) :
    ∃ f : Ker c d K, f.In G ∧ ∀ u, f.act (B.stack u) = ∑ᶠ l, (k l).act (u l) := by
  obtain ⟨f,hf,h⟩ := B.extend_ker hd G k hk
  exact ⟨f,hf,B.act_stack f k h⟩

end Box.Blocks

variable [Field K]

namespace Ker.In

variable {G : Gate K}

theorem top (k : Ker a b K) : k.In ⊤ := fun _ _ => trivial

theorem zero : (0 : Ker a b K).In G := fun _ _ => G.zero

theorem delta (f : b.I → c.I) (hf : b.fmt.Morph c.fmt f) (G : Gate K) :
    (Ker.delta K f hf).In G := by
  classical
  intro i j
  rw [delta_val]
  split <;> simp

theorem id (G : Gate K) (b : Box P) : (Ker.id b K).In G := delta _ _ _

theorem emb (e : Box.Emb b c) (G : Gate K) : (e.ker K).In G := delta _ _ _

theorem transpose {k : Ker a b K} (h : k.In G) : k.transpose.In G := fun i j => h j i

theorem push {k : Ker a b K} (h : k.In G) (f : P → Q) : (k.push f).In G := h

theorem prod {k : Ker a b K} {l : Ker c d K} (h : k.In G) (h' : l.In G) :
    (k.prod l).In G := fun _ _ => G.mul (h ..) (h' ..)

theorem pi [Finite L] {b c : L → Box P} {k : ∀ l, Ker (b l) (c l) K}
    (h : ∀ l, (k l).In G) : (Ker.pi k).In G := by
  intro i j
  let := Fintype.ofFinite L
  rw [pi_val,finprod_eq_prod_of_fintype]
  exact G.prod (fun l _ => h l ..)

theorem trans_emb {k : Ker a b K} (h : k.In G) (e : Box.Emb b c) :
    (k.trans (e.ker K)).In G := by
  intro i j
  rw [Box.Emb.trans_ker_val]
  by_cases hj : j ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hj
    rw [Box.Emb.extend_apply]
    exact h ..
  · rw [e.extend_of_not_mem _ hj]
    exact G.zero

theorem emb_trans {k : Ker b c K} (h : k.In G) (e : Box.Emb a b) :
    ((e.ker K).trans k).In G := by
  intro i j
  rw [Box.Emb.ker_trans_val]
  exact h ..

end Ker.In

namespace Box.Blocks

variable {b d : L → Box P} {s : Finset P}
variable [Finite L]

theorem exists_ker_stack_stack (B : Blocks s b a) (D : Blocks s d c)
    (G : Gate K) (k : ∀ l, Ker (b l) (d l) K) (hk : ∀ l, (k l).In G) :
    ∃ f : Ker a c K, f.In G ∧ ∀ u, f.act (B.stack u) =
      D.stack (fun l => (k l).act (u l)) := by
  obtain ⟨f,hf,h⟩ := B.exists_ker_stack D.on G
    (fun l => (k l).trans ((D.emb l).ker K))
    (fun l => (hk l).trans_emb _)
  refine ⟨f,hf,fun u => ?_⟩
  rw [h,D.stack_sum]
  simp

end Box.Blocks

namespace Ten.IsStack

variable [Finite L] {s : Finset P} {t v : L → Ten P K} {u w : Ten P K}

/-- Restriction between two block sums. Includes associativity
comparisons by giving two different block certificates for one output. -/
theorem exists_ker (hu : IsStack s t u) (hw : IsStack s v w)
    (G : Gate K)
    (h : ∀ l, ∃ k : Ker (t l).toBox (v l).toBox K,
      k.In G ∧ k.act (t l).val = (v l).val) :
    ∃ f : Ker u.toBox w.toBox K, f.In G ∧ f.act u.val = w.val := by
  choose k hk ek using h
  obtain ⟨B,eu⟩ := hu
  obtain ⟨D,ew⟩ := hw
  obtain ⟨f,hf,H⟩ := B.exists_ker_stack_stack D G k hk
  exact ⟨f,hf,by rw [eu,ew,H,funext ek]⟩

theorem mono (hu : IsStack s t u) (hw : IsStack s v w) (h : ∀ l, t l ≤ v l) : u ≤ w := by
  obtain ⟨k,_,hk⟩ := hw.exists_ker hu ⊤ fun l => by
    obtain ⟨k,hk⟩ := h l
    exact ⟨k,Ker.In.top k,hk⟩
  exact ⟨k,hk⟩

theorem le (hu : IsStack s t u) (hw : IsStack s t w) : u ≤ w :=
  hu.mono hw fun _ => le_rfl

omit [Finite L] in
theorem select (hu : IsStack s t u) (l : L) (G : Gate K) :
    ∃ f : Ker u.toBox (t l).toBox K, f.In G ∧ f.act u.val = (t l).val := by
  obtain ⟨B,h⟩ := hu
  refine ⟨((B.emb l).ker K).transpose, (Ker.In.emb _ G).transpose, ?_⟩
  funext i
  simp [h]

omit [Finite L] in
theorem le_block_sum (hu : IsStack s t u) (l : L) : t l ≤ u := by
  obtain ⟨k,_,hk⟩ := hu.select l ⊤
  exact ⟨k,hk⟩

end Ten.IsStack

namespace Ten

variable [Finite P] [Nonempty P]

theorem add_le {t u v w : Ten P K} (h : t ≤ u) (h' : v ≤ w) : t+v ≤ u+w :=
  (isStack_add ..).mono (isStack_add ..) (by rintro (_|_); exact h'; exact h)

theorem le_add_left (t u : Ten P K) : t ≤ t + u :=
  (isStack_add ..).le_block_sum true

theorem le_add_right (t u : Ten P K) : u ≤ t + u :=
  (isStack_add ..).le_block_sum false

end Ten
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
