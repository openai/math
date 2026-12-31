module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelMotion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PO -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRenew -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst

-- internal

/-!
# Symbol action on packets

Sample the symbol at position/frequency in aligned variables, against
a packet's comoving band decomposition (`cpOp`, `cpOpT`).
We have dust stability in each argument; under appropriate symbol
conditions this maps packets to packets (`Packed.cp`, `Roll.cp`).
The delicate part is retaining envelope, tail, narrow band.
Use value approximations via stamps (from Frozen), combined with
direct bounds and the renewal theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

open Ep (K H)

open PS (Join Z3 Z4)

variable [Epoch]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Join A E F] [Join.OK A E F]

open Gauge Net Parcel
open PO -- internal

section
variable [Cur] (b : Birth) (t : ℝ) (a a' : Z3 → A) (f g : X 3 → E) (x : X 3) (c : ℂ)

theorem cpOp_add_left :
    cpOp b t (fun z => a z + a' z) f x = cpOp b t a f x + cpOp b t a' f x := /-impl-/
  emit_add b.parcel (scan b t a) (scan b t a') f x

theorem cpOp_sub_left :
    cpOp b t (fun z => a z - a' z) f x = cpOp b t a f x - cpOp b t a' f x := /-impl-/
  emit_sub b.parcel (scan b t a) (scan b t a') f x

theorem cpOp_smul_left :
    cpOp b t (fun z => c • a z) f x = c • cpOp b t a f x := /-impl-/ by
  simp only [cpOp, Join.m_smul_left, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem cpOp_add_right :
    cpOp b t a (fun y => f y + g y) x = cpOp b t a f x + cpOp b t a g x := /-impl-/ by
  have e (k : Key) : b.parcel.hear (fun y => f y + g y) k = b.parcel.hear f k + b.parcel.hear g k :=
    (ear _ _).map_add f g
  simp only [cpOp, e, Join.m_add_right, smul_add, Finset.sum_add_distrib]

theorem cpOp_sub_right :
    cpOp b t a (fun y => f y - g y) x = cpOp b t a f x - cpOp b t a g x := /-impl-/ by
  have e (k : Key) : b.parcel.hear (fun y => f y - g y) k = b.parcel.hear f k - b.parcel.hear g k :=
    (ear _ _).map_sub f g
  simp only [cpOp, e, Join.m_sub_right, smul_sub, Finset.sum_sub_distrib]

theorem cpOp_smul_right :
    cpOp b t a (fun y => c • f y) x = c • cpOp b t a f x := /-impl-/ by
  have e (k : Key) : b.parcel.hear (fun y => c • f y) k = c • b.parcel.hear f k :=
    (ear _ _).map_smul c f
  simp only [cpOp, e, Join.m_smul_right, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

end

variable [Ladder]
  {b : ℋ Birth} {t : ℋ ℝ} {x : ℋ (X 3)}
  {a : ℋ (Z3 → A)} {m : ℝ}
  {f : ℋ (X 3 → E)} {s d : ℋ ℝ}

/-- Elementary bound directly from mode amplitudes. -/
theorem Packed.cp_bound (hf : Packed b.parcel f s) (hp : Shape b.parcel)
    (ha : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      K.g.Dom (a (b.pos t x, b.freq t (Net.eta k))) d) :
    K.g.Dom (cpOp b t a f x) (d * (s * H.val ^ 18)) := /-impl-/
  emit_bd (u := scan b t a) hf hp ha

theorem Packed.cp_left_dust (hf : Packed b.parcel f s) (hp : Shape b.parcel)
    (ha : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      K.Negl (a (b.pos t x, b.freq t (Net.eta k)))) :
    Dust (cpOp b t a f x) s := /-impl-/ by
  intro r
  refine (hf.cp_bound hp (fun k hk => (ha k hk (r-1)).dom)).trans (by dust [])

theorem cp_right_dust (hp : Shape b.parcel)
    (ha : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      K.Modt (a (b.pos t x, b.freq t (Net.eta k))))
    (hf : ∀ y : ℋ (X 3), Ev (y ∈ b.parcel.box) → Dust (f y) s) :
    Dust (cpOp b t a f x) s := /-impl-/ by
  unfold cpOp
  refine Dust.sum (band_modt _) (fun k hk => ?_)
  have h : Dust (b.parcel.hear f k) s :=
    fun r => hp.hear_dom (fun y hy => hf y hy r) k
  dust [ha k hk, h, m_bound (a (b.pos t x, b.freq t (eta k))) (b.parcel.hear f k), dom_plane k x]

theorem Packed.cp_id (hf : Packed b.parcel f s) (hp : Shape b.parcel)
    (t : ℋ ℝ) (hx : Ev (x ∈ b.parcel.box)) :
    Dust (cpOp b t (fun _ => (1 : ℂ)) f x - f x) s := /-impl-/ by
  simpa only [cpOp, Join.m_scalar, one_smul] using hf.play hp hx

variable [Fact (Source.Good Ep.cfg Ep.rates)]

/-- Outside the packet box but inside the large tile: symbol conditions
needed only at the point being observed. -/
theorem Packed.cp_off (hf : Packed b.parcel f s) (hp : Shape b.parcel) (ht : Air b t)
    (ha : ∀ ξ : ℋ (X 3), NearFreq b t ξ →
      K.g.Sym ⊤ a (b.pos t x, ξ) cpCaps (K.val ^ m))
    (hr : RayPoly b t a (b.pos t x))
    (hx : Ev (x ∈ Net.tile)) (ho : Ev (x ∉ b.parcel.box)) :
    Dust (cpOp b t a f x) s := /-impl-/ by
  intro r
  obtain ⟨_, g, _, he⟩ := (print_frozen hp ht ha hr (fun _ => True)).approximate hp hf r
  refine (he x trivial hx).congr ?_
  evt [hp.seal_off (f := g) (Ev.not_iff.mp ho)] with h
  rw [h.self_of_nhds, Pi.zero_apply, sub_zero]
  rfl

-- begin internal

private theorem cp_sym (hf : Packed b.parcel f s) (hp : Shape b.parcel) (ht : Air b t)
    (ha : SliceSym b t a m) (hx : Ev (x ∈ b.parcel.box)) :
    K.g.Sym ⊤ (cpOp b t a f) x (fun _ => fastT) (K.val ^ m * (s * H.val ^ 18)) := by
  have hw : K.g.Dom (∑ k ∈ b.parcel.band, |‖b.parcel.hear f k‖|) (s * H.val ^ 18) := by
    simpa using hf.sum_hear hp
  unfold cpOp
  refine sym_hsum (fun k hk => ?_)
    ((weight_mul hw (B := K.val ^ m)).trans (by dust []))
  exact ((plane_fast hk).smul (m_sym ((pull_pos_sym ht _ _
    (ha _ _ (ht.near_pos hp hx) (ht.near_freq hp hk))).cost (fun _ => by dust [fastT_mag]))
    (Sym.const Dom.self_norm))).mono (by dust [])

-- end internal

/-- Packet preserved under symbol action. -/
theorem Packed.cp (hf : Packed b.parcel f s) (hp : Shape b.parcel) (ht : Air b t)
    (ha : SliceOK b t a m) :
    Packed b.parcel (cpOp b t a f) (K.val ^ m * (s * H.val ^ 18)) := /-impl-/ by
  refine Packed.of_approx hp (s := 3*Ep.z) (m := 0)
    (fun _ hx => (cp_sym hf hp ht ha.sym hx).mono (by dust []))
    (fun _ hx => (cp_sym hf hp ht ha.sym hx).val) ?_
  intro r
  obtain ⟨c, g, hg, he⟩ := (print_scan hp ht ha).approximate hp hf (m+r)
  refine ⟨c-m, _, (hg.seal hp).mono (by dust []), fun x hx => ?_⟩
  exact (he x hx (by evt [hx, hp.box_tile] with hx h; exact h hx)).trans (by dust [])

/-- Rolling preserved under symbol action (on thick time intervals). -/
theorem Roll.cp {I : ℋ (Set ℝ)} (hi : Thick I fastT)
    {a : ℋ (Z4 → A)} {f : ℋ (X 4 → E)}
    (hf : ∀ u : ℋ ℝ, Ev (u ∈ I) → Roll b.parcel f u fastT s)
    (hp : Shape b.parcel) (h : ∀ u : ℋ ℝ, Ev (u ∈ I) → Air b u)
    (ha : ∀ u : ℋ ℝ, Ev (u ∈ I) → FlightOK b u a m) (ht : Ev (t ∈ I)) :
    Roll b.parcel (cpOpT b a f) t fastT (K.val ^ m * (s * H.val ^ 18)) := /-impl-/ by
  refine Roll.of_slices hp hi (s := 3*Ep.z) (m := 1) (fun u hu => ?_)
    (fun u hu _ => cpT_sym (ha u hu) hp (h u hu) (hf u hu)) ht
  simp only [cpOpT, X.cons_zero, X.tail_cons]
  exact (hf u hu).slice.cp hp (h u hu) ((ha u hu).slice (h u hu) hp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
