module

public import OAI.NumberTheory.BSD.C02.Win.Defs
import OAI.NumberTheory.BSD.C02.Win.Matrix
import OAI.NumberTheory.BSD.C02.Win.Basic

/-!
# Slot operations in rational vector spaces

These are the elementary rational-linear calculations for some
stack/mix/window properties on a raw web coming from a core.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Assign.LinearTray

open HeckeWeil.G HeckeWeil.G.Slots Win

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (I : Slots)

/-- Direct sum on a slot. -/
def stack (x : I → Submodule ℚ V) : Submodule ℚ (I → V) :=
  .pi Set.univ x

theorem mem_stack (x : I → Submodule ℚ V) (z : I → V) :
    z ∈ stack I x ↔ ∀ i, z i ∈ x i := by
  simp [stack, Submodule.mem_pi]

abbrev diag (x : Submodule ℚ V) : Submodule ℚ (I → V) :=
  stack I fun _ => x

theorem mem_diag (x : Submodule ℚ V) (z : I → V) :
    z ∈ diag I x ↔ ∀ i, z i ∈ x :=
  mem_stack _ _ _

theorem stack_inf (x y : I → Submodule ℚ V) :
    stack I (fun i => x i ⊓ y i) = stack I x ⊓ stack I y := by
  ext
  simp [mem_stack, forall_and]

theorem stack_sup (x y : I → Submodule ℚ V) :
    stack I (fun i => x i ⊔ y i) = stack I x ⊔ stack I y := by
  ext
  simp only [mem_stack, Submodule.mem_sup]
  constructor
  · intro h
    choose a ha b hb e using h
    exact ⟨a, ha, b, hb, funext e⟩
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    exact ⟨_, ha i, _, hb i, rfl⟩

/-- An axis interval can be read by projection. -/
theorem axis (i : I) (x y : Submodule ℚ V) (z : Submodule ℚ (I → V))
    (lo : diag I x ≤ z) (hi : z ≤ stack I (I.only i y x)) :
    stack I (I.only i (z.map (LinearMap.proj i)) x) = z := by
  have outside {v : I → V} (h : v ∈ z) {k : I} (hk : k ≠ i) : v k ∈ x := by
    simpa [Slots.only, hk] using (mem_stack ..).mp (hi h) k
  ext v
  rw [mem_stack]
  constructor
  · intro h
    obtain ⟨w, hw, e⟩ : v i ∈ z.map (LinearMap.proj i) := by simpa [Slots.only] using h i
    apply (z.sub_mem_iff_left hw).mp
    refine lo <| (mem_diag ..).mpr fun k => ?_
    by_cases hk : k = i
    · subst k
      simpa using show v i - w i ∈ x by rw [← e]; simp
    · exact x.sub_mem (by simpa [Slots.only, hk] using h k) (outside hw hk)
  · intro h k
    by_cases hk : k = i
    · subst k
      rw [Slots.only, ite_eq_left rfl]
      exact ⟨_, h, rfl⟩
    · rw [Slots.only, ite_eq_right hk]
      exact outside h hk

abbrev mix (g : I.GLQ) (x : Submodule ℚ (I → V)) : Submodule ℚ (I → V) :=
  (Box.subspaces V).mix I g x

private theorem act_mem_stack (g : I.GLQ) (x y : I → Submodule ℚ V)
    (supp : ∀ i j, mat I g i j ≠ 0 → x j ≤ y i) (v : I → V)
    (hv : v ∈ stack I x) :
    act V (mat I g) v ∈ stack I y := by
  refine (mem_stack ..).mpr fun i => Submodule.sum_mem _ fun j _ => ?_
  by_cases h : mat I g i j = 0
  · simp [h]
  · exact Submodule.smul_mem _ _ (supp i j h ((mem_stack ..).mp hv j))

theorem mix_stack (g : I.GLQ) (x y : I → Submodule ℚ V)
    (fwd : ∀ i j, mat I g i j ≠ 0 → x j ≤ y i)
    (bwd : ∀ i j, mat I g.symm i j ≠ 0 → y j ≤ x i) :
    mix I g (stack I x) = stack I y := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact act_mem_stack _ _ _ _ fwd _ hv
  · intro v hv
    exact (Box.mem_mix ..).mpr (act_mem_stack _ _ _ _ bwd _ hv)

theorem mix_diag (g : I.GLQ) (x : Submodule ℚ V) :
    mix I g (diag I x) = diag I x :=
  mix_stack I g _ _ (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)


private theorem single_inv (g : I.GLQ) (i j) (h : I.Single g i j) :
    I.Single g.symm j i := by
  obtain ⟨c, h⟩ := h
  have hc : c ≠ 0 := by
    rintro rfl
    have z : I.only i (1 : ℚ) 0 = 0 := by
      apply g.injective
      rw [h, map_zero]
      ext; simp [Slots.only]
    simpa [Slots.only] using congrFun z i
  refine ⟨c⁻¹, g.injective ?_⟩
  have eq : I.only i c⁻¹ 0 = c⁻¹ • I.only i (1 : ℚ) 0 := by
    ext; simp [Slots.only]
  rw [eq, g.apply_symm_apply, map_smul, h]
  ext; simp [Slots.only, hc]

theorem mix_only (g : I.GLQ) (i j) (hg : I.Single g i j)
    (x u : Submodule ℚ V) (h : u ≤ x) :
    mix I g (stack I (I.only i x u)) = stack I (I.only j x u) := by
  have supp (f : I.GLQ) (p q) (hf : I.Single f p q) (k l : I)
      (ne : mat I f k l ≠ 0) :
      I.only p x u l ≤ I.only q x u k := by
    by_cases el : l = p
    · subst l
      obtain ⟨c,hc⟩ := hf
      have ek : k = q := by
        by_contra b
        simp [mat_apply, hc, Slots.only, b] at ne
      simp [Slots.only, ek]
    · by_cases ek : k = q <;> simp [Slots.only, el, ek, h]
  exact mix_stack _ _ _ _ (supp _ _ _ hg) (supp _ _ _ (single_inv I g i j hg))

def twin {X : Type*} (x y : X) : two → X
  | false => x
  | true => y

def pair (x y : Submodule ℚ V) := stack two (twin x y)
def shear (x y : Submodule ℚ V) := mix two boolShear (pair x y)

theorem mem_pair (x y : Submodule ℚ V) (z : two → V) :
    z ∈ pair x y ↔ z false ∈ x ∧ z true ∈ y :=
  (mem_stack ..).trans Bool.forall_bool

theorem mem_shear (x y : Submodule ℚ V) (z : two → V) :
    z ∈ shear x y ↔ z false ∈ x ∧ z true - z false ∈ y := by
  rw [shear, mix, Box.mem_mix, mem_pair, act_apply, act_apply,
    Fintype.sum_bool, Fintype.sum_bool]
  simp [mat_apply, boolShear, Slots.only, sub_eq_add_neg]

theorem shear_inf (x y u v : Submodule ℚ V) (h : u ≤ y) (k : x ≤ v) :
    shear x y ⊓ pair v u = pair (x ⊓ y) u := by
  ext
  rw [Submodule.mem_inf, mem_shear, mem_pair, mem_pair, Submodule.mem_inf]
  constructor
  · rintro ⟨⟨hx,hy⟩,-,hu⟩
    exact ⟨⟨hx, by simpa using y.sub_mem (h hu) hy⟩, hu⟩
  · rintro ⟨⟨hx,hy⟩,hu⟩
    exact ⟨⟨hx, y.sub_mem (h hu) hy⟩, k hx, hu⟩

theorem shear_sup (x y u v : Submodule ℚ V) (h : u ≤ y) (k : x ≤ v) :
    shear x y ⊔ pair v u = pair v (x ⊔ y) := by
  ext z
  rw [Submodule.mem_sup, mem_pair, Submodule.mem_sup]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨hx,hy⟩ := (mem_shear ..).mp ha
    obtain ⟨hv,hu⟩ := (mem_pair ..).mp hb
    refine ⟨v.add_mem (k hx) hv, _, hx, _, y.add_mem hy (h hu), ?_⟩
    rw [Pi.add_apply]
    abel
  · rintro ⟨hv,b,hx,c,hy,e⟩
    refine ⟨twin b (z true), (mem_shear ..).mpr ⟨hx,?_⟩, z - twin b (z true),
      (mem_pair ..).mpr ⟨v.sub_mem hv (k hx),?_⟩,
      by abel⟩
    · change z true - b ∈ y
      rwa [← e, add_sub_cancel_left]
    · change z true - z true ∈ u
      simp

/-! ## Restriction to a subspace

To represent an interval [a,b] we can choose c complementary to a in b
and restrict there.
-/

variable (c : Submodule ℚ V)

/-- Restriction to tuples valued in c. -/
def cut (x : Submodule ℚ (I → V)) : Submodule ℚ (I → c) :=
  x.comap (.pi fun i => c.subtype.comp (LinearMap.proj i))

theorem mem_cut (x : Submodule ℚ (I → V)) (z : I → c) :
    z ∈ cut I c x ↔ (fun i => (z i : V)) ∈ x := Iff.rfl

theorem cut_inf (x y : Submodule ℚ (I → V)) :
    cut I c (x ⊓ y) = cut I c x ⊓ cut I c y := rfl

theorem cut_mix (g : I.GLQ) (x : Submodule ℚ (I → V)) :
    cut I c (mix I g x) = mix I g (cut I c x) := by
  ext z
  unfold mix
  rw [mem_cut, Box.mem_mix, Box.mem_mix, mem_cut,
    show (fun i => ((act c (mat I g.symm) z i : c) : V)) = _
      from funext (act_map c.subtype _ _)]
  rfl

theorem cut_perm (J : Slots) (p : I ≃ J) (x : Submodule ℚ (I → V)) :
    cut J c ((Box.subspaces V).perm I J p x) =
      (Box.subspaces c).perm I J p (cut I c x) := by
  ext
  rw [mem_cut, Box.mem_perm, Box.mem_perm, mem_cut]

theorem cut_block (J : Slots) (x : I → Submodule ℚ (J → V)) :
    cut (I.prod J) c ((Box.subspaces V).block I J x) =
      (Box.subspaces c).block I J (fun i => cut J c (x i)) := by
  ext
  rw [mem_cut, Box.mem_block, Box.mem_block]
  rfl

variable {a b c : Submodule ℚ V}

theorem exists_complement (h : a ≤ b) : ∃ c, Disjoint a c ∧ a ⊔ c = b :=
  IsModularLattice.exists_disjoint_and_sup_eq h

theorem cut_lo (h : Disjoint a c) : cut I c (diag I a) = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  rw [mem_cut, mem_diag] at hz
  change z = 0
  exact (funext fun i =>
    Subtype.ext (Submodule.disjoint_def.mp h _ (hz i) (z i).property))

theorem cut_hi (h : a ⊔ c = b) : cut I c (diag I b) = ⊤ := by
  have le : c ≤ b := h ▸ le_sup_right
  exact eq_top_iff.mpr fun z _ =>
    (mem_cut ..).mpr ((mem_diag ..).mpr (fun i => le (z i).property))

variable {I} {x y : Submodule ℚ (I → V)}

private theorem split_cut (h : a ⊔ c = b) {z : I → V}
    (hz : z ∈ diag I b) :
    ∃ w : I → c, z - (fun i => (w i : V)) ∈ diag I a := by
  have e : diag I b = diag I a ⊔ diag I c := h ▸ stack_sup I (fun _ => a) (fun _ => c)
  rw [e, Submodule.mem_sup] at hz
  obtain ⟨_,hu,v,hv,rfl⟩ := hz
  exact ⟨fun i => ⟨v i, (mem_diag ..).mp hv i⟩, by simpa⟩

theorem le_of_cut_le (h : a ⊔ c = b)
    (lox : diag I a ≤ x) (hi : x ≤ diag I b) (loy : diag I a ≤ y)
    (le : cut I c x ≤ cut I c y) : x ≤ y := by
  intro z hz
  obtain ⟨w,hw⟩ := split_cut h (hi hz)
  have wx : w ∈ cut I c x := (mem_cut ..).mpr (by simpa using x.sub_mem hz (lox hw))
  simpa using y.add_mem (loy hw) ((mem_cut ..).mp (le wx))

theorem cut_sup (h : a ⊔ c = b)
    (lox : diag I a ≤ x) (hi : x ≤ diag I b) (loy : diag I a ≤ y) :
    cut I c (x ⊔ y) = cut I c x ⊔ cut I c y := by
  apply le_antisymm
  · intro z hz
    rw [mem_cut, Submodule.mem_sup] at hz
    obtain ⟨u,hu,v,hv,e⟩ := hz
    obtain ⟨w,hw⟩ := split_cut h (hi hu)
    refine Submodule.mem_sup.mpr ⟨w, (mem_cut ..).mpr ?_, z - w, (mem_cut ..).mpr ?_, by abel⟩
    · simpa using x.sub_mem hu (lox hw)
    · change (fun i => (z i : V)) - (fun i => (w i : V)) ∈ y
      rw [← e, add_comm u, add_sub_assoc]
      exact y.add_mem hv (loy hw)
  · unfold cut
    exact sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right)

end OAI.NumberTheory.BSD.C02.Assign.LinearTray
