module
public import OAI.NumberTheory.EllipticRank.Brief.Small
public import OAI.NumberTheory.RankCircuits.NSA.StrongSat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Budget

abbrev Decoder := ℕ → ℕ → ℕ → ℕ

private theorem decoder_embedding : Nonempty (Decoder ↪ ShelfModel.Letter) := by
  let pair (i s t j : ℕ) := i.pair (s.pair (t.pair j))
  let graph (d : Decoder) : Set ℕ :=
    {p | ∃ i s t, p = pair i s t (d i s t)}
  refine ⟨fun d => ⟨1,graph d⟩, fun d e he => ?_⟩
  have eq : graph d = graph e := eq_of_heq (Sigma.mk.inj he).2
  funext i s t
  obtain ⟨x,y,z,g⟩ : pair i s t (d i s t) ∈ graph e :=
    eq ▸ (show _ ∈ graph d from ⟨_,_,_,rfl⟩)
  simp only [pair,Nat.pair_eq_pair] at g
  obtain ⟨rfl,rfl,rfl,h⟩ := g
  exact h

private theorem catalogue {X : Type u} (f : X → ℕ) (inj : Function.Injective f)
    (i s : ℕ) (l : List Decoder)
    (Q : ℝ) (hQ : 0 ≤ Q) (hl : (l.length:ℝ) ≤ Q / 2) :
    ∃ p : X → Prop, Finite (Subtype p) ∧ Real.log (Nat.card (Subtype p)) ≤ Q ∧
      ∀ x d, d ∈ l → ∀ t : ℕ, Real.log (t+1) ≤ Q/2 → f x = d i s t → p x := by
  let B := Real.exp (Q / 2)
  let g (j : Fin l.length × Fin ⌊B⌋₊) := l.get j.1 i s j.2
  let p x := ∃ j, f x = g j
  choose j hj using fun (x : Subtype p) => x.property
  have jin : Function.Injective j := by
    intro x y e
    apply Subtype.ext
    exact inj ((hj x).trans ((congrArg _ e).trans (hj y).symm))
  let : Finite (Subtype p) := Finite.of_injective _ jin
  refine ⟨p,inferInstance,?_,?_⟩
  · rcases (Nat.card (Subtype p)).eq_zero_or_pos with h | h
    · simp [h,hQ]
    rw [Real.log_le_iff_le_exp (by positivity)]
    have k := Nat.card_le_card_of_injective _ jin
    rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at k
    calc
      _ ≤ (l.length:ℝ) * ⌊B⌋₊ := by exact_mod_cast k
      _ ≤ B * B := mul_le_mul (hl.trans (by unfold B; linarith [Real.add_one_le_exp (Q/2)]))
        (Nat.floor_le (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = _ := by dsimp [B]; rw [← Real.exp_add,add_halves]
  · intro x d hd t ht e
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hd
    have tlt : t + 1 ≤ ⌊B⌋₊ := Nat.le_floor (by
      push_cast
      exact (Real.log_le_iff_le_exp (by positivity)).mp ht)
    exact ⟨(j,⟨t,tlt⟩),e⟩

/-- Internal set captures all Brief data in a type with Brief injection to naturals. -/
theorem capture_map (b : Budget) (Q : ℝˢ)
    (hi : (idx : ℝˢ) ≤ Q / 2)
    (hgap : ¬ b.q.Mod Q)
    {X : Obj.{u}} (hX : Brief b X)
    {f : X ⟶ᵢ ℕˢ} (hf : Brief b f) (inj : Function.Injective f) :
    ∃ p : IPred X, HFinite (ISub p) ∧ hlog (hcard (ISub p)) ≤ Q ∧
      ∀ x, Brief b x → x ∈ p := by
  have ip : (0:ℝˢ) ≤ idx := by standardize; positivity
  have Qp : 0 ≤ Q := by linarith
  obtain ⟨l,hlen,cov⟩ := standard_book decoder_embedding.some
  obtain ⟨p,fin,len,useP⟩ : ∃ p : IPred X, HFinite (ISub p) ∧ hlog (hcard (ISub p)) ≤ Q ∧
      ∀ x (d : Hy Decoder), ★(d ∈ l) → ∀ t : ℕˢ, hlog (t+1) ≤ Q/2 →
        f x = ★[i := idx,s := b.seed](d i s t) → x ∈ p := by
    unfold Function.Injective at inj
    have h := ShelfModel.capacity_small id
    standardize with inj hi hlen h Qp
    exact catalogue f inj _ _ l Q Qp
      (le_trans (by exact_mod_cast hlen.trans h) hi)
  refine ⟨p,fin,len,fun x hx => ?_⟩
  obtain ⟨t,ht,d,e⟩ := (show Brief b (f x) by brief).has
  have c := cov d
  exact useP x (std d) (by standardize with c; exact c) t
    (by unfold Small at ht; trop) (by standardize with e; exact e)

/-- Menu capturing all Brief elements of a finite type. -/
theorem capture (b : Budget) (Q : ℝˢ)
    (hi : (idx : ℝˢ) ≤ Q / 2)
    (hgap : ¬ b.q.Mod Q)
    {X : Obj.{u}} (hX : Brief b X) [HFinite X] :
    ∃ p : IPred X, hlog (hcard (ISub p)) ≤ Q ∧
      (∀ x, Brief b x → x ∈ p) ∧
      ∃ c, b ≤ c ∧ c.q = b.q ∧ Brief c p := by
  obtain ⟨p,_,len,cov⟩ := b.capture_map Q hi hgap hX (by brief) (Brief.address_injective X)
  exact ⟨p,len,cov,extend (by brief) p⟩
