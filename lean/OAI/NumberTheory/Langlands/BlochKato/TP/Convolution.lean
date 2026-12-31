module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Profiles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Lip

/-! # Operations with variable profiles -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {A : Spectrum R}
variable {U : Type} [AddCommGroup U] [Module ℝ U]
variable {I J K : Band} {p q t : ℝ → U} {x y : R}

namespace Layer

section

variable [PartialOrder U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U] {L : Layer A U}

/-- Every test-level multiplication needed from p and q levels. For example, if
the through-zero rule has extra conditions on cost/depth, it suffices to check
them for outer bounds seconding p(0), q(0). -/
def HasProducts (L : Layer A U) (I J : Band) (p q : ℝ → U) : Prop :=
  ∀ ⦃i j : Band⦄ ⦃a b : U⦄ ⦃x y : R⦄,
  i ≤ I → j ≤ J → (∀ r ∈ i.range, p r ≤ a) → (∀ s ∈ j.range, q s ≤ b) →
  x ∈ L.level i a → y ∈ L.level j b → x * y ∈ L.level (i + j) (a + b)

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [Module ℝ U] [AddCommGroup U] in
private theorem reduce_to_short (hx : x ∈ L.family I p) {ε : ℝ} (hε : 0 < ε) (P : R → Prop)
    (add : ∀ x y, P x → P y → P (x + y))
    (small : ∀ i ≤ I, i.span ≤ ε → ∀ x ∈ L.family i p, P x) : P x :=
  I.induction_small (fun i => ∀ x ∈ L.family i p, P x) hε small
    (fun _ _ _ _ hs hL hH y hy => by
      rw [← A.mem_part.mp hy.1, A.slice_split hs]
      exact add _ _ (hL _ (L.slice_mem_family _ hy)) (hH _ (L.slice_mem_family _ hy))) x hx

private theorem mul_test (hc : L.Closed) (hp : I.Lip p) (hq : J.Lip q) {d : U}
    (h : ∀ r ∈ I.range, ∀ s ∈ J.range, r + s ∈ K.range → p r + q s ≤ d)
    (hm : L.HasProducts I J p q)
    (hx : x ∈ L.family I p) (hy : y ∈ L.family J q) :
    A.slice K (x * y) ∈ L.level K d := by
  obtain ⟨a, hp⟩ := hp
  obtain ⟨b, hq⟩ := hq
  refine hc (add_nonneg hp.nonneg hq.nonneg) (fun ε hε => ?_)
  let S := L.level K (d + ε • (a + b))
  refine reduce_to_short hx hε (fun x => A.slice K (x * y) ∈ S) ?_ ?_
  · intro _ _ hx₁ hx₂
    rw [add_mul, map_add]; exact S.add_mem hx₁ hx₂
  intro i hi hiε x hx
  refine reduce_to_short hy hε (fun y => A.slice K (x * y) ∈ S) ?_ ?_
  · intro _ _ hy₁ hy₂
    rw [mul_add, map_add]; exact S.add_mem hy₁ hy₂
  intro j hj hjε y hy
  -- Unless the slice vanishes already, find a contributing pair (r,s).
  rcases A.slice_shrink (A.mul_mem_part hx.1 hy.1) K with hz | ⟨k, hk, hk', -⟩
  · rw [hz]
    exact S.zero_mem
  obtain ⟨r, hr, s, hs, he⟩ := Band.mem_range_add_iff.mp (Band.range_mono hk k.lo_mem)
  have hrs := h r (Band.range_mono hi hr) s (Band.range_mono hj hs)
    (by rw [he]; exact Band.range_mono hk' k.lo_mem)
  have haur : ∀ t ∈ i.range, p t ≤ p r + ε • a :=
    fun _ ht => (hp.mono hi).small hiε ht hr
  have hbus : ∀ t ∈ j.range, q t ≤ q s + ε • b :=
    fun _ ht => (hq.mono hj).small hjε ht hs
  have hm' := hm hi hj haur hbus (L.family_le_level haur hx) (L.family_le_level hbus hy)
  refine L.mono le_rfl ?_ (L.slice_mem K hm')
  rw [add_add_add_comm, smul_add]
  exact add_le_add hrs le_rfl

/-- Product rule. No condition needed outside the desired output band. -/
theorem Closed.slice_mul_mem (hc : L.Closed) (hp : I.Lip p) (hq : J.Lip q)
    (h : ∀ r ∈ I.range, ∀ s ∈ J.range, r + s ∈ K.range → p r + q s ≤ t (r + s))
    (hm : L.HasProducts I J p q)
    (hx : x ∈ L.family I p) (hy : y ∈ L.family J q) :
    A.slice K (x * y) ∈ L.family K t := by
  refine ⟨A.slice_mem_part _ _, fun k hk d hd => ?_⟩
  rw [A.slice_slice_left hk]
  exact mul_test hc hp hq
    (fun r hr s hs hrs => (h r hr s hs (Band.range_mono hk hrs)).trans (hd _ hrs))
    hm hx hy

theorem Closed.mul_mem (hc : L.Closed) (hp : I.Lip p) (hq : J.Lip q)
    (h : ∀ r ∈ I.range, ∀ s ∈ J.range, p r + q s ≤ t (r + s))
    (hm : L.HasProducts I J p q)
    (hx : x ∈ L.family I p) (hy : y ∈ L.family J q) :
    x * y ∈ L.family (I + J) t := by
  rw [← A.mem_part.mp (A.mul_mem_part hx.1 hy.1)]
  exact hc.slice_mul_mem hp hq (fun r hr s hs _ => h r hr s hs) hm hx hy

end

end Layer

namespace Budget

variable [Lattice U] {B : Budget R U}

omit [Module ℝ U] in
theorem hasProducts (B : Budget R U) (I J : Band) (p q : ℝ → U) :
    B.layer.HasProducts I J p q := by
  intro _ _ _ _ _ _ _ _ _ _
  exact B.mul_mem_wire

variable [IsOrderedAddMonoid U]

omit [Module ℝ U] in
theorem static_mul_mem_family {d : U} (hx : B.Static x) (hx' : x ∈ B.box d)
    (hy : y ∈ B.family I p) : x * y ∈ B.family I (fun r => d + p r) := by
  rw [mem_family]
  refine ⟨hx.mul_mem_part hy.1, fun J hJ e he => ?_⟩
  rw [hx.slice_mul]
  have h := (B.mem_family.mp hy).2 J hJ (e - d) (fun r hr => by
    rw [le_sub_iff_add_le, add_comm]; exact he r hr)
  have := B.mul_mem hx' h
  rwa [add_sub_cancel] at this

variable [PosSMulMono ℝ U]

theorem slice_mul_mem_family (hc : B.Closed) (hp : I.Lip p) (hq : J.Lip q)
    (h : ∀ r ∈ I.range, ∀ s ∈ J.range, r + s ∈ K.range → p r + q s ≤ t (r + s))
    (hx : x ∈ B.family I p) (hy : y ∈ B.family J q) :
    B.slice K (x * y) ∈ B.family K t :=
  hc.slice_mul_mem hp hq h (B.hasProducts ..) hx hy

theorem mul_mem_family (hc : B.Closed) (hp : I.Lip p) (hq : J.Lip q)
    (h : ∀ r ∈ I.range, ∀ s ∈ J.range, p r + q s ≤ t (r + s))
    (hx : x ∈ B.family I p) (hy : y ∈ B.family J q) :
    x * y ∈ B.family (I + J) t :=
  hc.mul_mem hp hq h (B.hasProducts ..) hx hy

theorem mul_mem_ribbon (hc : B.Closed) {s d e : U}
    (hx : x ∈ B.ribbon I s d) (hy : y ∈ B.ribbon J s e) :
    x * y ∈ B.ribbon (I + J) s (d + e) :=
  mul_mem_family hc (I.lip_affine ..) (J.lip_affine ..)
    (fun _ _ _ _ => by rw [add_smul, add_add_add_comm]) hx hy

theorem family_inf (hc : B.Closed) (hp : I.Lip p) (hq : I.Lip q) :
    B.family I (fun r => p r ⊓ q r) = B.family I p ⊓ B.family I q := by
  apply le_antisymm
  · exact le_inf (B.layer.family_mono le_rfl fun _ _ => inf_le_left)
      (B.layer.family_mono le_rfl fun _ _ => inf_le_right)
  intro x hx
  obtain ⟨a, hp⟩ := hp
  obtain ⟨b, hq⟩ := hq
  replace hp := hp.weaken (le_sup_left (b := b))
  replace hq := hq.weaken (le_sup_right (a := a))
  refine ⟨hx.1.1, fun J hJ d hd => hc hp.nonneg (fun ε hε => ?_)⟩
  refine ⟨B.slice_mem_part _ _, ?_⟩
  refine J.induction_small (fun K => B.slice K x ∈ B.box (d + ε • (a ⊔ b))) hε ?_ ?_
  · intro K hK hε
    have hi := hK.trans hJ
    apply B.box_mono (add_le_add (hd _ (Band.range_mono hK K.lo_mem)) le_rfl)
    rw [inf_add, box_inf]
    exact ⟨(hx.1.2 K hi _ (fun _ hr => (hp.mono hi).small hε hr K.lo_mem)).2,
           (hx.2.2 K hi _ (fun _ hr => (hq.mono hi).small hε hr K.lo_mem)).2⟩
  · intro _ _ _ _ hs hL hH
    rw [B.slice_split hs]
    exact AddSubgroup.add_mem _ hL hH

end Budget

end OAI.NumberTheory.Langlands.BlochKato.TP
