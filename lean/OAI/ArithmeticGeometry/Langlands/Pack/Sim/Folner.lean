module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Device

/-!
# Multipliers

Følner lists of `C`-scalars over `L`. For any finite list of vectors
over `C`, expanding along these multipliers scales its rank nearly
exactly, even computed over `L`.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open Filter Finset

private theorem slow_step {d : ℝ} (hd : 1 < d) (k : ℕ) (f : ℕ → ℝ)
    (one : 1 ≤ f 0) (poly : ∀ n, f n ≤ (n+1 : ℝ)^k) :
    ∃ n, f (n+1) ≤ d * f n := by
  have dp := zero_lt_one.trans hd
  by_contra! h
  have grow (n) : d^n ≤ f n := by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih dp.le).trans (h n).le
  obtain ⟨n,hn,bad⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_pow_const_div_const_pow_of_one_lt k hd).eventually
      (gt_mem_nhds (one_div_pos.mpr dp)))).exists
  obtain _ | n := n
  · omega
  rw [pow_succ, div_lt_div_iff₀ (by positivity) dp,
    one_mul, mul_lt_mul_iff_left₀ dp, Nat.cast_succ] at bad
  exact not_lt_of_ge ((grow n).trans (poly n)) bad

/-- A list of independent scalars. -/
structure Multiplier (L C : Type) [Field L] [Field C] [Algebra L C] where
  ι : Type
  [ft : Fintype ι]
  [ne : Nonempty ι]
  val : ι → C
  indep : LinearIndependent L val

attribute [instance] Multiplier.ft Multiplier.ne

variable {C L : Type} [Field C] [Field L] [Algebra L C]

def Multiplier.Linked (c : Multiplier L C) (s : Finset C) (d : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → C),
    (Fintype.card κ : ℝ) ≤ d * Fintype.card c.ι ∧
    ∀ i x, x ∈ s → c.val i * x ∈ Submodule.span L (Set.range w)

namespace Multiplier

private def mon (s : Finset C) (n : ℕ) (k : s → Fin (n+1)) : C :=
  ∏ i, i.val ^ (k i).val

private theorem mon_mul (s : Finset C) (n : ℕ) (k : s → Fin (n+1)) (x : s) :
    mon s n k * x.val ∈ Set.range (mon s (n+1)) := by
  classical
  let t (i : s) : Fin (n+2) := ⟨(k i).val + if i = x then 1 else 0, by split <;> omega⟩
  use t
  simp only [mon,t,pow_add, pow_ite, prod_mul_distrib]
  simp

private theorem mon_nonempty (s : Finset C) (n : ℕ) (f : Frame L (mon s n)) :
    Nonempty f.ι := by
  by_contra! h
  have t := f.sum 0
  simp [mon] at t

theorem exists_linked (L : Type) [Field L] [Algebra L C] (s : Finset C)
    {d : ℝ} (hd : 1 < d) : ∃ c : Multiplier L C, c.Linked s d := by
  classical
  have one : 1 ≤ price L (mon s 0) := by
    obtain ⟨f⟩ := Frame.nonempty L (mon s 0)
    have := mon_nonempty _ _ f
    rw [← f.card]
    exact_mod_cast (Fintype.card_pos (α := f.ι))
  have poly (n) : price L (mon s n) ≤ (n+1 : ℝ)^(Fintype.card s) := by
    simpa using price_card L (mon s n)
  obtain ⟨n,hn⟩ := slow_step hd _ (fun n ↦ price L (mon s n)) one poly
  obtain ⟨f⟩ := Frame.nonempty L (mon s n)
  obtain ⟨g⟩ := Frame.nonempty L (mon s (n+1))
  have := mon_nonempty _ _ f
  let c : Multiplier L C := ⟨f.ι,f.basis,f.indep⟩
  refine ⟨c,g.ι,inferInstance,g.basis,?_,?_⟩
  · simpa only [c,g.card,f.card] using hn
  · intro i x hx
    rw [g.span]
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (f.mem i)
    rw [show c.val i = f.basis i from rfl, ← ha, sum_mul]
    apply Submodule.sum_mem
    intro k _
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mon_mul _ _ k ⟨x,hx⟩))

def search (L : Type) [Field L] [Algebra L C] (i : Finset C × ℝ) : Multiplier L C :=
  Classical.choose (exists_linked L i.1
    (show 1 < 1 + 1 / max 1 i.2 by exact lt_add_of_pos_right _ (by positivity)))

open Classical in
def net (L C : Type) [Field C] [Field L] [Algebra L C] : Filter (Multiplier L C) :=
  Filter.map (search L) atTop

open Classical in
instance : (net L C).NeBot := by unfold net; infer_instance

variable {X V : Type} [AddCommGroup V] [Module C V]

def expand (c : Multiplier L C) (v : X → V) (i : X × c.ι) : V :=
  c.val i.2 • v i.1

variable [Fintype X] [Module L V] [IsScalarTower L C V]

theorem expand_indep (c : Multiplier L C) {v : X → V} (h : LinearIndependent C v) :
    LinearIndependent L (expand c v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_prod_type] at ha
  have h' : ∑ x, (∑ j, a (x, j) • c.val j) • v x = 0 := by
    simpa only [sum_smul, smul_assoc, expand] using ha
  have t := Fintype.linearIndependent_iff.mp h _ h' i.1
  exact Fintype.linearIndependent_iff.mp c.indep _ t i.2

omit [Fintype X] in
theorem price_linked (v : X → V) (f : Frame C v) {s : Finset C}
    (hs : ∀ x i, f.coef x i ∈ s) {c : Multiplier L C} {d : ℝ} (h : c.Linked s d) :
    price L (c.expand v) ≤ price C v * (d * Fintype.card c.ι) := by
  obtain ⟨κ,_,w,card,mem⟩ := h
  let u (z : f.ι × κ) := w z.2 • f.basis z.1
  calc
    _ ≤ price L u := by
      apply price_le
      rintro ⟨x,j⟩
      unfold expand
      dsimp
      rw [← f.sum x, smul_sum]
      apply Submodule.sum_mem
      intro i _
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp
        (mem j _ (hs x i))
      rw [← mul_smul, ← ha, sum_smul]
      apply Submodule.sum_mem
      intro k _
      rw [smul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,k),rfl⟩)
    _ ≤ _ := by
      apply (price_card L u).trans
      rw [Fintype.card_prod, Nat.cast_mul, f.card]
      exact mul_le_mul_of_nonneg_left card (price_nonneg _ _)

theorem price_net (v : X → V) {η : ℝ} (hp : 0 < η) :
    ∀ᶠ c in net L C, price L (c.expand v) ≤ (price C v + η)*Fintype.card c.ι := by
  classical
  obtain ⟨f⟩ := Frame.nonempty C v
  let s := univ.image (Function.uncurry f.coef)
  apply eventually_map.mpr
  filter_upwards [eventually_ge_atTop (s, price C v / η)] with i hi
  have hs (x j) : f.coef x j ∈ i.1 :=
    hi.1 (mem_image.mpr ⟨(x,j), mem_univ _, rfl⟩)
  have t : (search L i).Linked i.1 (1 + 1 / max 1 i.2) :=
    Classical.choose_spec (exists_linked L _
      (show 1 < 1 + 1 / max 1 i.2 by exact lt_add_of_pos_right _ (by positivity)))
  apply (price_linked v f hs t).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_add, mul_one, add_le_add_iff_left, mul_one_div,
    div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hp]
  exact le_max_of_le_right hi.2

end Multiplier
end OAI.ArithmeticGeometry.Langlands.Pack.Sim

/-! Passing simulation to larger scalar fields. -/

namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open Filter Real

variable {K X I : Type}

namespace Device

variable [Fintype I] [Nonempty I] (d : Device K (X × I))

/-- Group slots. -/
def group : Device K X where
  radix := d.radix
  Copy := I × d.Copy
  coef := d.coef ∘ (Equiv.prodAssoc _ _ _).symm
  box := d.box

theorem card_group : Fintype.card d.group.Copy = Fintype.card I * Fintype.card d.Copy :=
  Fintype.card_prod _ _

theorem unit_group : d.group.unit = Fintype.card I * d.unit := by
  unfold unit
  rw [card_group, Nat.cast_mul, mul_assoc]
  rfl

variable [NormedField K]

theorem shift_group [Fintype X] (w : d.group.Word) :
    d.group.shift w = d.shift (w ∘ Equiv.prodAssoc _ _ _) := by
  unfold shift
  symm
  apply Fintype.sum_equiv (Equiv.prodAssoc X I d.Copy)
  intro i
  rfl

theorem valid_group [Fintype X] {η ζ G : ℝ} (h : d.Valid ζ G)
    (hz : ζ ≤ η * Fintype.card I) : d.group.Valid η G where
  big := h.big
  cap := by rw [card_group]; simpa [mul_assoc] using! h.cap
  coef := fun i ↦ h.coef _
  shifts w := by rw [shift_group]; exact h.shifts _
  box := h.box
  mem w := by rw [shift_group]; exact h.mem _
  scale := by rw [unit_group]; simpa [mul_assoc] using! h.scale
  upper := by
    apply h.upper.trans
    rw [unit_group, ← mul_assoc, add_mul _ η, Fintype.card_prod, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ d.unit_pos.le
    gcongr
  err := by
    rw [unit_group, ← mul_assoc]
    exact h.err.trans (mul_le_mul_of_nonneg_right hz d.unit_pos.le)

def regroup (Y : Type) :
    (Y × (X × I) → d.Copy → ZMod d.radix) →ₗ[ZMod d.radix]
      (Y × X → I × d.Copy → ZMod d.radix) where
  toFun r := fun i j ↦ r (i.1, i.2, j.1) j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Device

variable [NormedField K] {L C F : Type} [Field L] [Field C] [Field F]
  [Algebra L C] [Algebra C F] [Algebra L F] [IsScalarTower L C F] {b : PhaseBase K}

namespace Multiplier

theorem watches_group {Y : Type} [Fintype Y]
    (c : Multiplier L C) (d : Device K (X × c.ι)) {a : Y → K} {v : Y × X → F}
    {budget old : ℝ} (hb : old ≤ budget)
    (h : d.Watches b L a ((c.expand v) ∘ (Equiv.prodAssoc _ _ _).symm) old) :
    d.group.Watches b C a v budget := by
  obtain ⟨card,rows,rich,phase⟩ := h
  let r' := rows.map (d.regroup Y)
  refine ⟨card, r', ?_, ?_⟩
  · rintro f ⟨j,k⟩
    obtain ⟨p,p1,p0⟩ := picker c.indep j
    obtain ⟨r,hr,read⟩ := rich (p.comp (f.restrictScalars L)) k
    refine ⟨d.regroup Y r, ⟨_,hr,rfl⟩, ?_⟩
    rintro ⟨y,x⟩
    have e (t : c.ι) :
        p (f (c.expand v ((y,x),t))) = p (c.val t * f (v (y,x))) :=
      congrArg p (f.map_smul _ _)
    constructor
    · rintro hf ⟨u,l⟩
      exact (read (y,x,u)).1 ((e u).trans (by rw [hf,mul_zero,map_zero])) l
    · intro hf
      have t := (read (y,x,j)).2 ((e j).trans (by rw [hf,mul_one,p1]))
      refine ⟨t.1,?_⟩
      rintro ⟨u,l⟩ hn
      by_cases hu : u = j
      · subst u
        exact t.2 l (fun hl ↦ hn (by rw [hl]))
      · exact (read (y,x,u)).1 ((e u).trans (by rw [hf,mul_one,p0 _ hu])) l
  · rintro _ ⟨r,hr,rfl⟩
    obtain ⟨θ,hθ,read⟩ := phase r hr
    exact ⟨θ,hθ.trans (exp_le_exp.mpr hb),fun y x j ↦ read y (x,j.1) j.2⟩

variable (c : Multiplier L C)
omit [Algebra L F] [IsScalarTower L C F]

theorem plus_eq {J : Type} (w : X → F) (h : J → X) (z : F) :
    plus (c.expand w) (Prod.map h id) z =
      c.expand (plus w h z) ∘ (Equiv.sumProdDistrib _ _ _).symm := by
  funext i
  rcases i with i|i
  · rfl
  · exact mul_smul_comm _ _ _

theorem effects_eq {Y : Type} (w : X → F) (y : Y → F) :
    effects (c.expand w) y =
      c.expand (effects w y) ∘ (Equiv.prodAssoc _ _ _).symm := by
  funext i
  exact mul_smul_comm _ _ _
end Multiplier

theorem Simulates.ascend {R : K → F → Prop} (hL : Simulates b L R) :
    Simulates b C R := by
  intro η G D ηp X J A Y _ _ _ _ _ w h z z' rz ind a a' ra y y' ry
  have t {T : Type} [Fintype T] (v : T → F) :=
    Multiplier.price_net (L := L) (C := C) v (half_pos ηp)
  obtain ⟨c, py, pa⟩ := ((t (effects w y')).and
    (eventually_all.mpr (fun i ↦ t (plus w id (a' i))))).exists
  have ci : (0 : ℝ) < Fintype.card c.ι := by exact_mod_cast Fintype.card_pos
  have hi : LinearIndependent L (plus (c.expand w) (Prod.map h id) z') := by
    rw [c.plus_eq]
    exact (c.expand_indep ind).comp _ (Equiv.injective _)
  let ζ := η/2 * Fintype.card c.ι
  have he : ζ ≤ η * Fintype.card c.ι := by unfold ζ; gcongr; linarith
  obtain ⟨d,dv,lo,up,watch⟩ := hL ζ G (D * Fintype.card c.ι)
    (mul_pos (half_pos ηp) ci) _ _ _ _ rz hi a a' ra y y' ry
  refine ⟨d.group, d.valid_group dv he, ?_, ?_, ?_⟩
  · intro cost thin
    apply le_trans _ (lo cost thin)
    rw [Device.unit_group, ← mul_assoc, Fintype.card_prod, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ d.unit_pos.le
    rw [sub_mul]
    gcongr
  · intro i prec hp cost hc
    rw [Device.unit_group, ← mul_assoc] at hp hc
    apply up i prec hp cost
    apply le_trans _ hc
    apply mul_le_mul_of_nonneg_right _ d.unit_pos.le
    have key := c.plus_eq w id (a' i)
    rw [Prod.map_id] at key
    rw [key, price_comp, Fintype.card_prod, Nat.cast_mul]
    unfold ζ
    linarith only [pa i]
  · rw [c.effects_eq, price_comp] at watch
    refine c.watches_group _ ?_ watch
    rw [Device.unit_group, ← mul_assoc _ _ d.unit]
    apply mul_le_mul_of_nonneg_right _ d.unit_pos.le
    unfold ζ
    linarith only [py]

end OAI.ArithmeticGeometry.Langlands.Pack.Sim
