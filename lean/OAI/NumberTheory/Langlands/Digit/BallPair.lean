module

public import OAI.NumberTheory.Langlands.MovesBasic
import OAI.NumberTheory.Langlands.BLine.DiskSup

/-!
# Gauss-pair criterion for ordinary digit motion

See Paper 1 Sect. H1.7.
It suffices to test against a generic Gauss sample, as detected on residue
classes. Indeed on *one* residue class per index suffices. The physical
hypothesis is available wherever the joint physical and ordinary meters are. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open Set BLine Real

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {h k : ℝ}

open Filter Topology

/-- Standalone consequence of joint physical Jensen and the reading law. -/
def PhysicalPSH (S : Study K) (V : Set (BLine K)) : Prop :=
  ∀ (D : Type) [AddCommGroup D] [Finite D] [PPower p D]
    (U : K → DShell p D), MovesOn S V U →
    ∀ Y, IsShell Y → WPSHOn V (fun z => (physical p D).dSq (U z) Y)

variable {L : ℕ → Type} [∀ i, AddCommGroup (L i)]

/-- Pairwise rank distance small on some residue class. -/
def BallPair (s : Scale) (V : Set (BLine K)) (U : K → OShell p L) : Prop :=
  ∀ z, pt z ∈ V → ∃ d : Disk K, d.c = z ∧ d.closed ⊆ V ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.l, ∃ a ∈ Metric.closedBall z d.r, ∀ y ∈ Metric.ball a d.r,
      (physical p (L i)).rank (U y i) (U z i) / ((s.n i : ℝ)^2 * s.M i) ≤ ε

theorem PhysicalPSH.oMovesOn [IsAlgClosed K] [ShellAPI] [∀ i, Finite (L i)] [∀ i, PPower p (L i)]
    (hP : PhysicalPSH S V) {s : Scale} {U : K → OShell p L}
    (hs : ∃ h k : ℝ, ∀ᶠ i in s.l, ShowsOn S V (fun z => U z i) (s.n i * h) (s.n i * k))
    (hh : ∀ᶠ i in s.l, HarmOn V (fun z => (physical p (L i)).cost (U z i)))
    (hp : BallPair s V U) : OMovesOn s S V U := by
  refine ⟨hs, hh, ?_⟩
  obtain ⟨h,k,hs⟩ := hs
  intro z hz ε hε
  obtain ⟨d,rfl,hd,hb⟩ := hp z hz
  refine ⟨Metric.closedBall d.c d.r, Metric.closedBall_mem_nhds _ d.pos, ?_⟩
  let k' := max k (h+1)
  have hhk : h < k' := lt_max_of_lt_right (lt_add_one _)
  have hdif : 0 < k' - h := sub_pos.mpr hhk
  filter_upwards [hs, hh, s.pos, s.tends.eventually (eventually_gt_atTop 0),
    hb ((ε/2) / (2 * (k'-h))) (by positivity)] with i hi hhi hm hn hb' y hy
  have hn' : (0:ℝ) < s.n i := Nat.cast_pos.mpr hn
  obtain ⟨a,ha,ha'⟩ := hb'
  have hmov : MovesOn S V (fun z => U z i) := ⟨hi.presented, hhi⟩
  have hw := (hP (L i) _ hmov _ (hmov.isShell hz)).mono hd
  refine (div_le_iff₀ (by positivity)).mpr ?_ |>.trans_lt (half_lt_self hε)
  refine (hw.isLUB_closed.1 ⟨y,hy,rfl⟩).trans ?_
  let e := {d with c := a}
  have eq : d.g = e.g := (gauss_congr ha).symm
  rw [eq]
  refine (hw _ (eq ▸ d.g_mem_closed)).extend_le_of_opened ?_
  intro b hb
  have hzb : pt b ∈ V := hd ((dist_triangle_max b a d.c).trans
    (max_le (show dist b a < d.r from hb).le ha))
  have hbnd u (hu : pt u ∈ V) :=
    ((hi.weaken le_rfl (mul_le_mul_of_nonneg_left (show k ≤ k' from le_max_left ..)
      hn'.le)).betweenOn hu).window (hmov.isShell hu)
  refine ((hbnd b hzb).dSq_upper (hbnd _ hz)
    (mul_le_mul_of_nonneg_left hhk.le hn'.le)).trans ?_
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity)).mp (ha' b hb)) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

end OAI.NumberTheory.Langlands.Digit
