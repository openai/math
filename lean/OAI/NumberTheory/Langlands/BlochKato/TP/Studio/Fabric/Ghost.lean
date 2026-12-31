module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# The category of fee-forgetting operators

Forgetting twists up to a prescribed cone, but without requiring operators'
shifts themselves to lie in the cone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H I : Fabric R D} {K L M : Set D} {a b c d e r s t : D}
variable {A B : AddSubmonoid D}

namespace Ghost

structure Step (A : AddSubmonoid D) (a b : D) : Prop where
  le : a ≤ b
  small : ∃ u ∈ A, b ≤ a + u

namespace Step

omit [IsOrderedAddMonoid D] in
theorem refl (A : AddSubmonoid D) (a) : Step A a a :=
  ⟨le_rfl, 0, A.zero_mem, (add_zero _).ge⟩

theorem trans (h : Step A a b) (k : Step A b c) : Step A a c := by
  obtain ⟨u, hu, hu'⟩ := h.small
  obtain ⟨v, hv, hv'⟩ := k.small
  refine ⟨h.le.trans k.le, u + v, A.add_mem hu hv, ?_⟩
  rw [← add_assoc]
  exact hv'.trans (add_le_add_left hu' _)

theorem add (h : Step A a b) (k : Step A c d) : Step A (a+c) (b+d) := by
  obtain ⟨u, hu, hu'⟩ := h.small
  obtain ⟨v, hv, hv'⟩ := k.small
  refine ⟨add_le_add h.le k.le, u + v, A.add_mem hu hv, ?_⟩
  rw [add_add_add_comm]
  exact add_le_add hu' hv'

theorem diamond (h : Step A a b) (k : Step A a c) :
    ∃ d, Step A b d ∧ Step A c d := by
  use b + (-a + c)
  constructor
  · simpa [← add_assoc] using (refl A (b + -a)).add k
  · simpa [← add_assoc] using h.add (refl A (-a + c))

end Step

abbrev Packet (F G : Fabric R D) (K : Set D) := Σ a, Op F G K a

def Related (A : AddSubmonoid D) (p q : Packet F G K) : Prop :=
  ∃ t, ∃ h : Step A p.1 t, ∃ k : Step A q.1 t, p.2.pay h.le = q.2.pay k.le

def setoid (A : AddSubmonoid D) (F G : Fabric R D) (K : Set D) :
    Setoid (Packet F G K) where
  r := Related A
  iseqv := {
    refl p := ⟨_, .refl .., .refl .., rfl⟩
    symm := by rintro p q ⟨t,h,k,e⟩; exact ⟨t,k,h,e.symm⟩
    trans := by
      rintro p q r ⟨t,h₁,k₁,e⟩ ⟨s,h₂,k₂,f⟩
      obtain ⟨u,hu,ku⟩ := k₁.diamond h₂
      refine ⟨u, h₁.trans hu, k₂.trans ku, ?_⟩
      rw [← Op.pay_pay _ h₁.le hu.le, ← Op.pay_pay _ k₂.le ku.le, e, ← f, Op.pay_pay,
          Op.pay_pay] }

end Ghost

def Ghost (A : AddSubmonoid D) (F G : Fabric R D) (K : Set D) :=
  Quotient (Ghost.setoid A F G K)

def Op.whisper (A : AddSubmonoid D) (f : Op F G K a) : Ghost A F G K :=
  Quotient.mk _ ⟨a,f⟩

namespace Ghost

theorem all (g : Ghost A F G K) : ∃ d, ∃ f : Op F G K d, g = f.whisper A := by
  obtain ⟨⟨d,f⟩,rfl⟩ := Quotient.exists_rep g
  exact ⟨d,f,rfl⟩

theorem agree {f : Op F G K a} {g : Op F G K b} :
    f.whisper A = g.whisper A ↔
    ∃ t, ∃ h : Step A a t, ∃ k : Step A b t, f.pay h.le = g.pay k.le :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

def comp (g : Ghost A G H K) (f : Ghost A F G K) : Ghost A F H K :=
  Quotient.liftOn₂ g f
    (fun q p => (q.2.comp p.2).whisper A)
    (by
      rintro q p r s ⟨t,h₁,k₁,e⟩ ⟨u,h₂,k₂,v⟩
      refine agree.mpr ⟨_, h₂.add h₁, k₂.add k₁, ?_⟩
      simpa only [Op.pay_comp, Op.comp_pay, Op.pay_pay] using congrArg₂ Op.comp e v)

def id (A : AddSubmonoid D) (F : Fabric R D) (K : Set D) : Ghost A F F K :=
  (Op.id F K).whisper A

@[simp]
theorem whisper_comp (A : AddSubmonoid D) (g : Op G H K b) (f : Op F G K a) :
    (g.comp f).whisper A = (g.whisper A).comp (f.whisper A) := rfl

@[simp]
theorem whisper_id :
    (Op.id F K).whisper A = id A F K := rfl

theorem whisper_pay (f : Op F G K a) (h : Step A a b) :
    (f.pay h.le).whisper A = f.whisper A :=
  agree.mpr ⟨_, .refl .., h, by simp⟩

theorem whisper_adjust (A : AddSubmonoid D) (f : Op F G K a) (h : a = b) :
    (f.pay h.le).whisper A = f.whisper A := by subst b; simp

@[simp]
theorem id_comp (f : Ghost A F G K) : (id A G K).comp f = f := by
  obtain ⟨a,f,rfl⟩ := all f
  rw [← whisper_id, ← whisper_comp, Op.id_comp]
  exact whisper_adjust _ _ (add_zero _).symm

@[simp]
theorem comp_id (f : Ghost A F G K) : f.comp (id A F K) = f := by
  obtain ⟨a,f,rfl⟩ := all f
  rw [← whisper_id, ← whisper_comp, Op.comp_id]
  exact whisper_adjust _ _ (zero_add _).symm

theorem assoc (h : Ghost A H I K) (g : Ghost A G H K) (f : Ghost A F G K) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  obtain ⟨c,h,rfl⟩ := all h
  obtain ⟨b,g,rfl⟩ := all g
  obtain ⟨a,f,rfl⟩ := all f
  simp only [← whisper_comp, Op.comp_assoc]
  exact whisper_adjust _ _ (add_assoc ..)

def restrict (f : Ghost A F G K) (i : G.Covers K L) : Ghost A F G L :=
  Quotient.liftOn f
    (fun p => (p.2.restrict i).whisper A)
    (by
      rintro p q ⟨t,h,k,e⟩
      refine agree.mpr ⟨t,h,k,?_⟩
      rw [← Op.restrict_pay, ← Op.restrict_pay, e])

abbrev cut (f : Ghost A F G K) (i : K ⊆ L) : Ghost A F G L :=
  f.restrict (G.covers_subset i)

@[simp]
theorem whisper_restrict (f : Op F G K a) (i : G.Covers K L) :
    (f.restrict i).whisper A = (f.whisper A).restrict i := rfl

@[simp]
theorem whisper_cut (f : Op F G K a) (i : K ⊆ L) :
    (f.cut i).whisper A = (f.whisper A).cut i := rfl

@[simp]
theorem restrict_self (f : Ghost A F G K) (i : G.Covers K K) : f.restrict i = f := by
  obtain ⟨a,f,rfl⟩ := all f
  rw [← whisper_restrict, Op.restrict_refl]

@[simp]
theorem restrict_id (i : F.Covers K L) : (id A F K).restrict i = id A F L := by
  rw [← whisper_id, ← whisper_restrict, Op.restrict_id, whisper_id]

@[simp]
theorem restrict_restrict (f : Ghost A F G K) (i : G.Covers K L) (j : G.Covers L M) :
    (f.restrict i).restrict j = f.restrict (i.trans j) := by
  obtain ⟨a,f,rfl⟩ := all f
  simp only [← whisper_restrict, Op.restrict_restrict]

theorem restrict_comp (g : Ghost A G H K) (f : Ghost A F G K)
    (i : H.Covers K L) (j : G.Covers K L) :
    (g.comp f).restrict i = (g.restrict i).comp (f.restrict j) := by
  obtain ⟨b,g,rfl⟩ := all g
  obtain ⟨a,f,rfl⟩ := all f
  simp only [← whisper_restrict, ← whisper_comp]
  rw [Op.restrict_comp g f i j]

@[simp]
theorem cut_self (f : Ghost A F G K) (i : K ⊆ K) : f.cut i = f := restrict_self ..

@[simp]
theorem cut_id (i : K ⊆ L) : (id A F K).cut i = id A F L := restrict_id ..

@[simp]
theorem cut_cut (f : Ghost A F G K) (i : K ⊆ L) (j : L ⊆ M) :
    (f.cut i).cut j = f.cut (i.trans j) := restrict_restrict ..

@[simp]
theorem cut_comp (g : Ghost A G H K) (f : Ghost A F G K) (i : K ⊆ L) :
    (g.comp f).cut i = (g.cut i).comp (f.cut i) := restrict_comp ..

theorem hear {f : Op F G K a} {g : Op F G K b}
    (m : ∀ u ∈ A, 0 ≤ u → G.Monic K u)
    (h : f.whisper A = g.whisper A) (i : d+a ≤ e) (j : d+b ≤ e) :
    f.map i = g.map j := by
  obtain ⟨t,h₁,h₂,hfg⟩ := agree.mp h
  obtain ⟨u,hu,ku⟩ := h₁.small
  have pu : 0 ≤ u := by simpa using (h₁.le.trans ku)
  have l : d + t ≤ e + u := by
    apply le_trans (add_le_add_right ku d)
    rw [← add_assoc]
    exact add_le_add_left i _
  have eq : (f.pay h₁.le).map l = (g.pay h₂.le).map l := by rw [hfg]
  have eu : e ≤ e + u := le_add_of_nonneg_right pu
  ext x
  apply (m u hu pu).inj_of eu le_rfl
  rw [Op.post_apply, Op.post_apply, ← Op.pay_map f h₁.le l, ← Op.pay_map g h₂.le l, eq]

theorem audible (m : ∀ u ∈ A, 0 ≤ u → G.Monic K u) :
    Function.Injective (Op.whisper A : Op F G K a → _) :=
  fun _ _ h => Op.ext fun _ _ i => hear m h i i

/-- We don't require shifts in the cone. We can still take paired sums
of equalities with fixed shifts on both sides, provided nonempty index. -/
theorem whisper_sum {ι : Type*} (v : Finset ι) (hv : v.Nonempty)
    (f : ι → Op F G K a) (g : ι → Op F G K b)
    (h : ∀ i ∈ v, (f i).whisper A = (g i).whisper A) :
    (∑ i ∈ v, f i).whisper A = (∑ i ∈ v, g i).whisper A := by
  classical
  induction hv using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (by simp)
  | cons i v hiv hv ih =>
    obtain ⟨r,h₁,k₁,e⟩ := agree.mp (h i (by simp))
    obtain ⟨s,h₂,k₂,w⟩ := agree.mp (ih fun j hj => h j (by simp [hj]))
    obtain ⟨t,i₁,i₂⟩ := h₁.diamond h₂
    refine agree.mpr ⟨_, h₁.trans i₁, k₁.trans i₁, ?_⟩
    rw [Finset.sum_cons, Finset.sum_cons, Op.pay_add, Op.pay_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simpa using congrArg (fun x => Op.pay x i₁.le) e
    · simpa using congrArg (fun x => Op.pay x i₂.le) w

end Ghost

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
