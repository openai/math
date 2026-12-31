module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Budget
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Negative

/-!
# Testing and intrinsic wall relation
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

open Code Wall

open Filter in
theorem high (U : Wid) : ∃ d, 0 ≤ d ∧ Width.Nonneg (Width.diag d - U) := by
  obtain ⟨q,hq,e⟩ := ((eventually_ge_atTop (0 : ℚ)).and
    (Width.positive_one.eventually_smul_sub U)).exists
  exact ⟨q • 1, fun i => mul_nonneg hq zero_le_one,by simpa using e.nonneg⟩

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [IsOrderedAddMonoid Γ]
  [PosSMulMono ℝ Γ] [Division] [TorsionData] [TorsionLaws] [Division.Laws]
variable {b : Box E R Γ}
variable {C : I → Γ} {a : b.Plot} (p : Proper rect C a) (h : b.Valid)
include p h

namespace Proper

private theorem test {r} (hr : 0 ≤ r) {s t} (hs : s ∈ unary r) (ht : t ∈ unary r)
    (u v : b.W C)
    {d} (hd : 0 ≤ d) {c} (hc : Tests c (sumWidth r) (Width.diag d)) :
    b.wall.actor d (along t * c) * u = b.wall.actor d (along s * c) * v ↔
      a.act (Width.diag d) c (a.act (sumWidth r) (along t) (a.stamp 0 C u)) =
      a.act (Width.diag d) c (a.act (sumWidth r) (along s) (a.stamp 0 C v)) := by
  have e := h.there p.wide hd
  have g := p.up p.zero (by simpa using sum_nonneg hr : Width.Nonneg (sumWidth r - 0))
  have st := along_tests ht (sub_zero _)
  have ss := along_tests hs (sub_zero _)
  have vt := h.supports.switch p.here e (hc.mul st) u.property
  have vs := h.supports.switch p.here e (hc.mul ss) v.property
  rw [p.mul p.zero g e.good st hc,p.mul p.zero g e.good ss hc,
    p.action p.here e (hc.mul st) u ⟨_,vt⟩ rfl,p.action p.here e (hc.mul ss) v ⟨_,vs⟩ rfl,
    (p.inject e).eq_iff,Subtype.mk.injEq, sub_zero, mul_comm c,mul_comm c]

theorem rel_iff {r} (hr : 0 ≤ r) {s t} (hs : s ∈ unary r) (ht : t ∈ unary r)
    (u v : b.W C) :
    b.wall.Rel r s t u v ↔
      a.act (sumWidth r) (along t) (a.stamp 0 C u) =
      a.act (sumWidth r) (along s) (a.stamp 0 C v) := by
  constructor
  · intro k
    obtain ⟨d,hd,e⟩ := high (sumWidth r)
    apply sub_eq_zero.mp
    apply p.detect (p.up p.zero (by simpa using sum_nonneg hr)) e
    intro c hc
    rw [map_sub,(p.test h hr hs ht u v hd hc).mp (k _ _ hc), sub_self]
  · intro k d c hc
    by_cases hd : 0 ≤ d
    · rw [p.test h hr hs ht u v hd hc, k]
    rw [diag_negative hd (along_test ht hc),diag_negative hd (along_test hs hc)]
    simp

variable [Phases] [InfiniteLaws]

theorem cut_iff {l} (hl : b.good rect C (-charge l)) (u : b.W C) :
    (u:R) ∈ b.wall.cut (b.W C) l ↔ a.stamp 0 C u ∈ (a.place l).range := by
  rw [p.range_iff hl]
  constructor
  · intro k t ht
    obtain ⟨v,hv,g⟩ := k.2 _ ht
    exact ⟨_, (p.rel_iff h (by positivity) (theta_mem l) ht u ⟨v,hv⟩).mp g⟩
  · intro k
    refine ⟨u.property,fun t ht => ?_⟩
    obtain ⟨z,g⟩ := k _ ht
    obtain ⟨v,rfl⟩ := p.onto p.here z
    exact ⟨v,v.property,(p.rel_iff h (by positivity) (theta_mem l) ht u v).mpr g⟩

theorem clean (reg : a.Regular) : b.wall.Clean (b.W C) := by
  intro l t ht _ v v' hv hv' g g'
  have r : b.wall.Rel l.total (theta l) t 0 (v-v') := by
    intro _ _ e
    rw [mul_zero,mul_sub,← g _ _ e, ← g' _ _ e,sub_self]
  have z := (p.rel_iff h (by positivity) (theta_mem l) ht
    0 (⟨v,hv⟩ - (⟨v',hv'⟩ : b.W C))).mp r
  suffices (⟨v,hv⟩ : b.W C) = ⟨v',hv'⟩ from congrArg Subtype.val this
  apply sub_eq_zero.mp
  apply p.inject p.here
  apply reg l
  rw [map_zero,map_zero]
  rw [map_zero,map_zero] at z
  exact z.symm

theorem zero_cut : b.wall.cut (b.W C) 0 = b.W C := by
  have g : b.good rect C (-charge 0) := by simpa [charge_zero] using p.zero
  refine Set.Subset.antisymm (b.wall.cut_subset ..) ?_
  intro u hu
  apply (p.cut_iff h g ⟨u,hu⟩).mpr
  rw [p.range_zero]
  exact Submodule.mem_top

theorem sup_cut (reg : a.Regular) {l m} (hs : b.good rect C (-charge (l ⊔ m))) :
    b.wall.cut (b.W C) (l ⊔ m) = b.wall.cut (b.W C) l ∩ b.wall.cut (b.W C) m := by
  ext u
  rw [Set.mem_inter_iff]
  by_cases hu : u ∈ b.W C
  · have hl := p.narrow hs le_sup_left
    have hm := p.narrow hs le_sup_right
    generalize hx : (⟨u,hu⟩ : b.W C) = x
    have : u = (x:R) := congrArg Subtype.val hx
    rw [this,p.cut_iff h hs,p.cut_iff h hl,p.cut_iff h hm,p.range_sup reg hs]
    rfl
  exact iff_of_false (fun k => hu k.1) (fun k => hu k.1.1)

end Proper

variable [Phases] [InfiniteLaws] [PhaseLaws] [UnaryLaws]

namespace Proper

private theorem negative4
    (g4 : b.good rect C (-sumWidth 4))
    (η : P) (u : code 4 0 → b.W C)
    (line : ∀ f g : code 4 0, b.wall.Rel 4 (shift4 (-η) f.val) (shift4 (-η) g.val) (u f) (u g)) :
    ∃ z : a.X (-sumWidth 4), ∀ f : code 4 0,
      a.act 0 (along (shift4 (-η) f.val)) z = a.stamp 0 C (u f) := by
  let k (f : code 4 0) := along (shift4 (-η) f)
  let w (f) := a.stamp 0 C (u f)
  have ee (f : code 4 0) := unary_shift4 (-η) _ f.property
  have cr (f g : code 4 0) :
      a.act (sumWidth 4) (k g) (w f) = a.act (sumWidth 4) (k f) (w g) :=
    (p.rel_iff h (by norm_num) (ee f) (ee g) _ _).mp (line f g)
  obtain ⟨x,y,d⟩ := shift_pair (-η)
  have e : (0 : Wid) - -sumWidth 4 = sumWidth 4 := by simp
  obtain ⟨z,xx,yy⟩ := (p.koszul g4 d e e (Y := sumWidth 4) (by simp)).lift (cr x y)
  refine ⟨z,fun f => ?_⟩
  have g : b.good rect C (sumWidth 4) :=
    p.up p.zero (by rw [sub_zero]; apply sum_nonneg; norm_num)
  apply (p.koszul p.zero d (sub_zero _) (sub_zero _) (Y := sumWidth 4 + sumWidth 4)
    (by simp)).ext
  · rw [p.swap g4 p.zero p.zero g (along_tests (ee f) e) (along_tests (ee x) e) (by simp), xx]
    exact cr x f
  · rw [p.swap g4 p.zero p.zero g (along_tests (ee f) e) (along_tests (ee y) e) (by simp), yy]
    exact cr y f

private theorem cut_at
    (g4 : b.good rect C (-sumWidth 4)) (η : P) (u : code 4 0 → b.W C)
    (line : ∀ f g : code 4 0, b.wall.Rel 4 (shift4 (-η) f.val) (shift4 (-η) g.val) (u f) (u g))
    (f : code 4 0) (hz : f.val 0 = 0) :
    (u f : R) ∈ b.wall.cut (b.W C) (Finsupp.single (red η) 1) := by
  obtain ⟨z,he⟩ := p.negative4 h g4 η u line
  obtain ⟨q,hq,e⟩ := div_shift η f.property hz
  let l : Bill := Finsupp.single (red η) 1
  have step : -charge l - -sumWidth 4 = sumWidth 3 := by
    rw [charge,total_single,Nat.cast_one,show (4 : ℚ) = 3+1 by norm_num,sum_add]
    abel
  have g : b.good rect C (-charge l) :=
    p.up g4 (by rw [step]; apply sum_nonneg; norm_num)
  rw [p.cut_iff h g, ←he, e]
  exact ⟨a.act _ _ z, p.mul g4 g p.zero (along_tests hq step)
    (along_tests (theta_mem l) (by simp [charge])) z⟩

theorem column_cut
    (g4 : b.good rect C (-sumWidth 4))
    {ι : Type} [Fintype ι] (f : Module.Basis ι K0 (code 4 0))
    (η : P) (v : ι → R) (hv : ∀ i, v i ∈ b.W C)
    (line : ∀ i j,
      b.wall.Rel 4 (shift4 (-η) (f i)) (shift4 (-η) (f j)) (v i) (v j))
    (c : ι → K0) (hc : ∑ i, c i * (f i : P → K0) 0 = 0) :
    ∑ i, c i • v i ∈ b.wall.cut (b.W C) (Finsupp.single (red η) 1) := by
  let u := f.constr K0 v
  have e (i) : u (f i) = v i := f.constr_basis ..
  have mem (x) : u x ∈ b.W C := by
    rw [← f.sum_repr x]
    simp only [map_sum,map_smul,e]
    exact Submodule.sum_mem _ fun i _ => h.supports.smul_mem h _ (hv i)
  let w := ∑ i, c i • f i
  rw [show ∑ i, c i • v i = u w by simp [w,e]]
  refine p.cut_at h g4 η (fun x => ⟨_,mem x⟩) ?_ w (by simpa [w])
  intro x y d t ht
  let aln : (P → K0) →ₗ[K0] Fn := ⟨⟨along, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let s := b.wall.actor d ∘ₗ LinearMap.mulRight K0 t ∘ₗ aln ∘ₗ shiftLinear (-η) ∘ₗ
    (code 4 0).subtype
  change s y * u x = s x * u y
  have lift (z) (h : ∀ i, s z * u (f i) = s (f i) * u z) (p) : s z * u p = s p * u z := by
    suffices LinearMap.mulLeft K0 (s z) ∘ₗ u =
        LinearMap.mulRight K0 (u z) ∘ₗ s from DFunLike.congr_fun this p
    exact f.ext h
  refine lift y (fun i => (lift (f i) (fun j => ?_) y).symm) x
  rw [e,e]
  exact line j i d t ht
