module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Glue

/-!
# Two independent light actions; propagating annihilation from sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function ENV Filter

structure Duo (p : ℕ) [Fact p.Prime] (R M : Type) [Ring R] [AddCommGroup M] [Module R M] where
  x : Light p →+* Module.End R M
  y : Light p →+* Module.End R M
  comm (f g) : Commute (x f) (y g)

namespace Duo

variable {p : ℕ} [Fact p.Prime] {R M N : Type} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable (A : Duo p R M) (B : Duo p R N)

def hole (f g : Light p) : Submodule R M :=
  LinearMap.range (A.x f) ⊔ LinearMap.range (A.y g)

@[simps]
def flip : Duo p R M where
  x := A.y
  y := A.x
  comm f g := (A.comm g f).symm

variable {f g f' g' : Light p}

lemma mem_hole {v : M} :
    v ∈ A.hole f g ↔ ∃ a b, A.x f a + A.y g b = v := by
  simp only [hole, Submodule.mem_sup, LinearMap.mem_range]
  exact ⟨by rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩; exact ⟨a,b,h⟩,
    by rintro ⟨a,b,h⟩; exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩⟩

@[simp] lemma hole_flip : A.flip.hole f g = A.hole g f := sup_comm ..


lemma xy (f g v) : A.x f (A.y g v) = A.y g (A.x f v) :=
  LinearMap.congr_fun (A.comm f g).eq v

lemma hole_left (v) : A.x f v ∈ A.hole f g :=
  (A.mem_hole).2 ⟨v,0,by simp⟩

lemma hole_right (v) : A.y g v ∈ A.hole f g :=
  (A.mem_hole).2 ⟨0,v,by simp⟩

@[simp] lemma hole_one : A.hole 1 g = ⊤ := top_unique fun v _ => by
  simpa using A.hole_left (f := 1) (g := g) v

@[simp] lemma hole_one' : A.hole f 1 = ⊤ := by rw [← hole_flip, hole_one]

lemma hole_dvd (h : f' ∣ f) (k : g' ∣ g) : A.hole f g ≤ A.hole f' g' :=
  sup_le_sup (range_anti A.x.toMonoidHom h) (range_anti A.y.toMonoidHom k)

lemma hole_x (a : Light p) (e : f' ∣ a*f)
    {v} (h : v ∈ A.hole f g) : A.x a v ∈ A.hole f' g := by
  apply A.hole_dvd e (dvd_refl g)
  obtain ⟨x,y,rfl⟩ := A.mem_hole.mp h
  exact A.mem_hole.mpr ⟨x, A.x a y, by rw [map_add, A.xy, map_mul]; rfl⟩

lemma hole_y (b : Light p) (e : g' ∣ b*g)
    {v} (h : v ∈ A.hole f g) : A.y b v ∈ A.hole f g' := by
  rw [← hole_flip] at h ⊢
  exact A.flip.hole_x b e h


lemma hole_map (u : M →ₗ[R] N)
    (x : ∀ a, u (A.x f a) = B.x f (u a)) (y : ∀ b, u (A.y g b) = B.y g (u b))
    {v} (h : v ∈ A.hole f g) : u v ∈ B.hole f g := by
  obtain ⟨a,b,rfl⟩ := A.mem_hole.mp h
  exact B.mem_hole.mpr ⟨u a,u b,by rw [map_add, x, y]⟩

lemma hole_map_iff (u : M →ₗ[R] N)
    (x : ∀ a, u (A.x f a) = B.x f (u a)) (y : ∀ b, u (A.y g b) = B.y g (u b))
    (epi : Surjective u) (kill : ∀ v, u v = 0 → v ∈ A.hole f g) (v) :
    u v ∈ B.hole f g ↔ v ∈ A.hole f g := by
  refine ⟨fun h => ?_, A.hole_map B u x y⟩
  obtain ⟨a,b,e⟩ := B.mem_hole.mp h
  obtain ⟨a,rfl⟩ := epi a
  obtain ⟨b,rfl⟩ := epi b
  apply (A.hole f g).sub_mem_iff_left (A.mem_hole.mpr ⟨a,b,rfl⟩) |>.mp
  exact kill _ (by rw [map_sub, map_add, x, y, e, sub_self])

def mask (I J : Gap p) := A.x I.zone.ind * A.y J.zone.ind

variable {I J : Gap p}

@[simp] lemma mask_flip : A.flip.mask I J = A.mask J I := (A.comm _ _).eq.symm


lemma mask_join {U V : Gap p} (h : I.Join U V) :
    A.mask V J = A.mask I J + A.mask U J := by
  simp [mask, h.zone_ind, add_mul]

lemma mask_join' {U V : Gap p} (h : J.Join U V) :
    A.mask I V = A.mask I J + A.mask I U := by
  simp [mask, h.zone_ind, mul_add]

lemma raw_left : A.x I.zone.ind * A.mask I J = A.mask I J := by
  rw [mask, ← mul_assoc, ← map_mul, Sector.ind_mul_self]

lemma raw_right : A.y J.zone.ind * A.mask I J = A.mask I J := by
  rw [← mask_flip]; exact A.flip.raw_left

lemma mask_idem : A.mask I J * A.mask I J = A.mask I J := by
  change (_ * _) * A.mask I J = _
  rw [mul_assoc, raw_right, raw_left]

lemma hole_mask (l : f' ∣ I.zone.ind * f) (r : g' ∣ J.zone.ind * g)
    {v} (h : v ∈ A.hole f g) : A.mask I J v ∈ A.hole f' g' :=
  A.hole_x _ l (A.hole_y _ r h)

lemma hole_transfer (l : f' ∣ I.zone.ind * f) (r : g' ∣ J.zone.ind * g)
    {v} (h : A.mask I J v ∈ A.hole f g) : A.mask I J v ∈ A.hole f' g' := by
  rw [← mask_idem]
  exact A.hole_mask l r h

open Real Cell
variable {a b c d : ℝ}

private lemma lp : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out (p := p.Prime)).one_lt)

@[simp] lemma mask_full (h : 0 < log p) : A.mask (full h) (full h) = 1 := by simp [mask]


lemma miss {v} (ab : a ≤ b) (h : Miss I a b) :
    A.mask I J v ∈ A.hole (leg p a b) g := by
  apply A.hole_mask (f := 1) _ (dvd_mul_left g _) (by simp)
  rw [mul_one]
  exact leg_dvd_ind p ab fun x hx k => by
    rw [← freq_ray]
    exact h _ (mem_zone.mp hx) k

lemma hit {k : ℤ} (short : b ≤ p*a) (h : Hit I a b k)
    {v} (z : A.mask I J v ∈ A.hole (Light.spike p k) g) :
    A.mask I J v ∈ A.hole (leg p a b) g := by
  apply A.hole_transfer _ (dvd_mul_left g _) z
  exact leg_dvd_spike p short fun x hx => by
    rw [← freq_ray]
    exact h _ (mem_zone.mp hx)

lemma strip (pa : 0 < a) (ab : a ≤ b) (short : b ≤ p*a) (v)
    (small : ∀ U k, Hit U a b k → A.mask U J v ∈ A.hole (Light.spike p k) g) :
    A.mask I J v ∈ A.hole (leg p a b) g := by
  refine Cell.strip pa ab (fun i => A.mask i J v ∈ A.hole (leg p a b) g)
    ?_ (fun _ h => A.miss ab h) (fun _ _ h => A.hit short h (small _ _ h)) I
  intro _ _ _ h x y
  rw [A.mask_join h, LinearMap.add_apply]
  exact (A.hole _ _).add_mem x y


lemma bands (pa : 0 < a) (ab : a ≤ b) (hx : b ≤ p*a)
    (pc : 0 < c) (cd : c ≤ d) (hy : d ≤ p*c) (v)
    (small : ∀ U V k j, Hit U a b k → Hit V c d j →
      A.mask U V v ∈ A.hole (Light.spike p k) (Light.spike p j)) :
    v ∈ A.hole (leg p a b) (leg p c d) := by
  suffices A.mask (full lp) (full lp) v ∈ A.hole (leg p a b) (leg p c d) by simpa
  apply A.strip pa ab hx
  intro i k h
  rw [← mask_flip, ← hole_flip]
  apply A.flip.strip pc cd hy
  intro j l h'
  rw [mask_flip, hole_flip]
  exact small _ _ _ _ h h'

lemma stable_y (g : Light p) : stable A.x (LinearMap.range (A.y g)) := by
  rintro f _ ⟨v,rfl⟩
  rw [A.xy]
  exact ⟨_, rfl⟩


section Family
variable {ι : Type*} {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
variable (D : ∀ i, Duo p R (X i)) (v : ∀ i, X i)

/-- Uniform annihilation in a phase rectangle in a family of slots. -/
def Dark (f g : Light p) (I J : Gap p) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ i, (D i).mask I J (p^m • v i) ∈ (D i).hole f g

variable {D v}

namespace Dark

lemma left {U V : Gap p} (j : I.Join U V)
    (h : Dark D v f g I J) (k : Dark D v f g U J) :
    Dark D v f g V J := by
  filter_upwards [h,k] with m x y i
  rw [mask_join _ j, LinearMap.add_apply]
  exact ((D i).hole _ _).add_mem (x i) (y i)

lemma right {U V : Gap p} (j : J.Join U V)
    (h : Dark D v f g I J) (k : Dark D v f g I U) :
    Dark D v f g I V := by
  filter_upwards [h,k] with m x y i
  rw [mask_join' _ j, LinearMap.add_apply]
  exact ((D i).hole _ _).add_mem (x i) (y i)


lemma of_once (m : ℕ)
    (h : ∀ i, p^m • ((D i).mask I J (v i)) ∈ (D i).hole f g) : Dark D v f g I J := by
  filter_upwards [eventually_ge_atTop m] with n hn i
  rw [map_nsmul, ← Nat.sub_add_cancel hn, pow_add, mul_smul]
  exact nsmul_mem (h i) _

lemma mul (apart : Coaway p f f') (h : Dark D v f g I J) (k : Dark D v f' g I J) :
    Dark D v (f*f') g I J := by
  obtain ⟨m,mix⟩ := glue apart
  obtain ⟨n,x,y⟩ := (Eventually.and h k).exists
  apply of_once (m+n)
  intro i
  rw [pow_add, mul_smul, ← map_nsmul]
  exact mix (D i).x _ ((D i).stable_y _) _ (x i) (y i)

lemma tiny {δ : ℝ} (pos : 0 < δ)
    (small : ∀ U V : Gap p, U ≤ I → U.width < δ → V.width < δ → Dark D v f g U V) :
    Dark D v f g I J := by
  apply subdiv pos (Dark D v f g I) (fun _ _ _ => right)
  intro V hv
  refine subdiv pos (fun U => U ≤ I → Dark D v f g U V) ?_
    (fun _ hu h => small _ _ h hu hv) I le_rfl
  intro _ _ _ j x y le
  exact left j (x (j.left_le.trans le)) (y (j.right_le.trans le))


/-- Clear any band away from frequency zero using only spike tests in tiny
rectangles. The exponent must be uniform in the family member (it may
depend on the spike test and phase rectangle). -/
lemma band {δ : ℝ} (pos : 0 < δ) (pa : 0 < a) (ab : a ≤ b)
    (small : ∀ (U V : Gap p) (k : ℤ), U.width < δ → V.width < δ → Hit U a b k →
      Dark D v (Light.spike p k) g U V) :
    ∃ m : ℕ, ∀ i, p^m • v i ∈ (D i).hole (leg p a b) g := by
  suffices Dark D v (leg p a b) g (full lp) (full lp) by
    simpa using Eventually.exists this
  refine bisect pa (fun c d => Dark D v (leg p c d) g (full lp) (full lp)) ?_ ?_ ab
  · intro c d ac cd db short
    have pc := pa.trans_le ac
    have s : d ≤ p*c := short.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Fact.out (p := p.Prime)).two_le) pc.le)
    refine Cell.strip pc cd (fun U => Dark D v (leg p c d) g U (full lp)) (fun _ _ _ => left) ?_ ?_ _
    · intro U h
      exact Eventually.of_forall fun _ i => (D i).miss cd h
    · intro U k h
      have dk : Dark D v (Light.spike p k) g U (full lp) :=
        tiny pos (fun _ _ w x y => small _ _ _ x y fun _ ht =>
          Set.Ioc_subset_Ioc ac db (h.mono w _ ht))
      filter_upwards [dk] with m hm i
      exact (D i).hit s h (hm i)
  · intro c d e _ cd de _ h k
    rw [← leg_mul_leg p cd de]
    exact mul (leg_apart p cd le_rfl de) h k

end Dark
end Family

/-- Succession powering. If a first substep paid one order, then it remains
to pay either of two smaller bidegrees on the remaining substeps. -/
lemma power_step (u : M →ₗ[R] N)
    (x : ∀ a, u (A.x f a) = B.x f (u a)) (y : ∀ b, u (A.y g b) = B.y g (u b))
    (i j : ℕ)
    (low : ∀ a, u a ∈ B.hole (f^i) (g^(j+1)))
    (right : ∀ a, u a ∈ B.hole (f^(i+1)) (g^j))
    {v} (h : v ∈ A.hole f g) :
    u v ∈ B.hole (f^(i+1)) (g^(j+1)) := by
  obtain ⟨a,b,rfl⟩ := A.mem_hole.mp h
  rw [map_add, x, y]
  apply Submodule.add_mem
  · exact B.hole_x _ (by rw [pow_succ']) (low a)
  · exact B.hole_y _ (by rw [pow_succ']) (right b)


lemma cancel (reg : ∀ w, A.y g' w ∈ LinearMap.range (A.x f) →
      w ∈ LinearMap.range (A.x f))
    {v} (h : A.y g' v ∈ A.hole f (g'*g)) :
    v ∈ A.hole f g := by
  obtain ⟨a,b,e⟩ := A.mem_hole.mp h
  obtain ⟨w,s⟩ := reg (v - A.y g b) ⟨a, by
    rw [map_sub, ← e, map_mul, Module.End.mul_apply, add_sub_cancel_right]⟩
  exact A.mem_hole.mpr ⟨w,b,by rw [s, sub_add_cancel]⟩

lemma extra_leg (p : ℕ) [Fact p.Prime] (m : ℕ)
    (pa : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) :
    ∃ k : ℕ, ∀ {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (A : Duo p R M) (f : Light p)
    (_ : ∀ w, A.y (leg p a b^m) w ∈ LinearMap.range (A.x f) →
      w ∈ LinearMap.range (A.x f))
    (v) (_ : A.y (leg p 0 c^m) v ∈ A.hole f (leg p a b^(m+1))),
    p^k • v ∈ A.hole f (leg p a b) := by
  obtain ⟨r,eq,co⟩ := factorLeg (p := p) pa ab bc
  have co' := co.pow 1 m
  rw [pow_one] at co'
  obtain ⟨k,h⟩ := remove co'
  refine ⟨k,fun A f reg v s => ?_⟩
  rw [eq, mul_pow, map_mul, Module.End.mul_apply, pow_succ] at s

  have e : LinearMap.range (A.y (leg p a b)) ≤ A.hole f (leg p a b) := le_sup_right
  have ht := h A.y (A.hole f (leg p a b))
    (fun _ _ => A.hole_y _ (dvd_mul_left _ _)) v (A.cancel reg s)
  rwa [sup_eq_right.mpr e] at ht

end Duo
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
