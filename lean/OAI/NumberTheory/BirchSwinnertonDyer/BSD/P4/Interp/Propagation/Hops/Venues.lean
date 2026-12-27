module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Jump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Harnack

/-!
# Uniform Harnack graph for deep interpolation
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops

open Common Scene Ad.RS Set Metric Filter
open scoped BSD.Common.Analytic Topology

variable {T : Tower} {C : Scene T} {U : DivTable T} {N : C.Mark U}
  {σ : Emb} {L : Link T C.τ σ} {n : ℕ+}
open Dipole

lemma finite_hull {X : Type} [TopologicalSpace X] {s : Set X}
    (h : IsPathConnected s) {t : Set X} (ht : t.Finite) (h' : t ⊆ s) :
    ∃ K, t ⊆ K ∧ IsCompact K ∧ IsPreconnected K ∧ K ⊆ s := by
  obtain ⟨x, -, hx⟩ := h
  have : Finite t := ht
  choose p hp using (fun y : t => hx (h' y.prop))
  refine ⟨⋃ y, range (p y), fun y hy => mem_iUnion_of_mem (⟨y, hy⟩ : t) ⟨_, (p _).target⟩,
    isCompact_iUnion (fun y => isCompact_range (p y).continuous), ?_, ?_⟩
  · exact isPreconnected_iUnion ⟨x, mem_iInter.mpr (fun y => ⟨_, (p y).source⟩)⟩
      (fun y => isPreconnected_range (p y).continuous)
  · exact iUnion_subset (fun y => range_subset_iff.mpr (hp y))

def outside (N : C.Mark U) : Set C.D :=
  C.foot ⁻¹' (range fun a => low N a 0)ᶜ

lemma eventually_clear {H : Set C.D} (hc : IsCompact H) (h : H ⊆ outside N) :
    ∀ᶠ r in 𝓝[>] 0, H ⊆ clear N r := by
  let F : Set ((T.C.bc C.τ).pts ℂ) := C.foot '' H
  have hF : IsOpen Fᶜ := (show IsCompact F from hc.image (foot_continuous C)).isClosed.isOpen_compl
  have h' : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a, MapsTo (low N a) (closedBall 0 (r/2)) Fᶜ := by
    refine eventually_all.mpr fun a => ?_
    have ha : low N a 0 ∈ Fᶜ := by
      rintro ⟨_, hx, e⟩; exact h hx ⟨a, e.symm⟩
    have hcont := (low_continuous a).continuousAt (ball_mem_nhds _ N.pos)
    obtain ⟨s, hs, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hcont (hF.mem_nhds ha))
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    exact (closedBall_subset_closedBall ((half_le_self hr.1.le).trans hr.2.le)).trans h
  filter_upwards [h'] with r hr x hx a
  rintro ⟨_, hz, e⟩; exact hr a hz ⟨x, hx, e.symm⟩

structure Chain (N : C.Mark U) (r : ℝ) (K : Set C.D) (p : C.D) : Prop where
  compact : IsCompact K
  connected : IsPreconnected K
  safe : K ⊆ clear N r
  rim (a) {z} : ‖z‖ = r → N.d a z ∈ K
  mem : p ∈ K
  jump : JumpSet p K

lemma chain {s : ℝ} (hc : IsCoveringMap C.π) (hs : Room N s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ K p, Chain N r K p := by
  have ho : IsPathConnected (outside N) := foot_remove hc (by rw [compl_compl]; exact finite_range _)
  obtain ⟨p, hp⟩ := ho.nonempty
  obtain ⟨S, jS, fS, pp, hS⟩ := jump_set hc p
  have hSo : S ⊆ outside N := by
    intro q hq
    rw [outside, mem_preimage, foot, hS q hq]
    exact hp
  obtain ⟨R, hR, hRs⟩ := exists_between hs.pos
  have hm : ‖(R:ℂ)‖ = R := by simp [abs_of_pos hR]
  let pin (a) := N.d a R
  have hm' : range pin ⊆ outside N := by
    rintro _ ⟨a, rfl⟩ ⟨b, e⟩
    have hab : (R:ℂ) ∈ ball 0 s := by rwa [mem_ball_zero_iff, hm]
    have := (hs.sep (b:=a) (mem_ball_self hs.pos) hab e).2
    rw [← this, norm_zero] at hm
    exact hR.ne hm
  obtain ⟨H, hH, hc, hconn, ho⟩ := finite_hull ho (fS.union (finite_range _)) (union_subset hSo hm')
  filter_upwards [eventually_clear hc ho, Ioo_mem_nhdsGT hR] with r hclear hr
  let A := {z : ℂ | ‖z‖ ∈ Icc r R}
  have hcA : IsCompact A := (isCompact_closedBall 0 R).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
    (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)
  have hA : IsConnected A :=
    annulus (isConnected_Icc hr.2.le) (fun _ hz => lt_of_lt_of_le hr.1 hz.1)
  have sub : A ⊆ ball 0 s := fun _ hz =>
    mem_ball_zero_iff.mpr (hz.2.trans_lt hRs)
  have cont a := (N.plot a).cont.mono (sub.trans (ball_subset_ball hs.le))
  let K := ⋃ a, H ∪ N.d a '' A
  have hK : S ⊆ K := fun _ hx =>
    mem_iUnion_of_mem (Classical.ofNonempty : U.I) (.inl (hH (.inl hx)))
  refine ⟨K, p, isCompact_iUnion (fun a => hc.union (hcA.image_of_continuousOn (cont a))),
    ?_, iUnion_subset (fun a => union_subset hclear ?_), ?_, hK pp, ?_⟩
  · refine isPreconnected_iUnion ⟨p, mem_iInter.mpr (fun _ => .inl (hH (.inl pp)))⟩ (fun a => ?_)
    refine IsPreconnected.union (pin a) (hH (.inr ⟨a, rfl⟩)) ⟨_, ?_, rfl⟩ hconn
      (hA.image _ (cont a)).isPreconnected
    exact ⟨hr.2.le.trans hm.ge, hm.le⟩
  · rintro _ ⟨z, hz, rfl⟩ b ⟨w, hw, e⟩
    have hh := half_lt_self hr.1
    obtain ⟨-, rfl⟩ := hs.sep (b:=a)
      (closedBall_subset_ball ((hh.trans hr.2).trans hRs) hw) (sub hz) e
    exact hh.not_ge (hz.1.trans (mem_closedBall_zero_iff.mp hw))
  · exact fun a _ hz => mem_iUnion_of_mem a (.inr ⟨_, ⟨hz.ge, hz.le.trans hr.2.le⟩, rfl⟩)
  · exact fun σ L n r t j => jS σ L n r t (fun q hq => j q (hK hq))

open Relation

/-- Every jump in the chain produces graph edges between lifted disks
hit by the corresponding rides. -/
lemma graph {r : ℝ} {K : Set C.D} {p} (hr : 0 < r)
    (hc : Chain N r K p) {m : ℝ} (hm : 1 ≤ m)
    (h : ∀ u, Test N r u → ∀ x ∈ K, ∀ y ∈ K, u x ≤ m * u y)
    {B : Bowl U σ n} (hb : Matches N r L B)
    (hn : Aligned N L) : ConnectedHarnack B (m*m) := by
  let R (G H : Ride C L n) :=
    ∀ a b, G.Hits N a → H.Hits N b → ReflTransGen (Edge B (m*m)) a b
  suffices ∀ G H, R G H by
    intro a b
    obtain ⟨G, hG⟩ := Ride.thru hn a
    obtain ⟨H, hH⟩ := Ride.thru hn b
    exact this G H a b hG hH
  apply hc.jump σ L n R
  · intro G F H r₁ r₂ a b ba bb
    obtain ⟨j, -, hj⟩ := F.hit hn a.base
    exact (r₁ a j ba hj).trans (r₂ j b hj bb)
  intro q hq G H e a b ha hb'
  apply ReflTransGen.single
  intro u hu nn x hx y hy
  have step (F : Ride C L n) {j} (hj : F.Hits N j) {z}
      (hz : z ∈ K) {x} (hx : x ∈ (B.hole j).edge) :
      u x ≤ m * u (F.g z) ∧ u (F.g z) ≤ m * u x := by
    have bnd := h _ (test_lift hr hb hu nn F)
    obtain ⟨w, hw, rfl⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hw
    have hz' := hc.rim j.base (z := (r:ℂ)*w) (by simp [hw, abs_of_pos hr])
    rw [hb.eq hj]
    exact ⟨bnd _ hz' _ hz, bnd _ hz _ hz'⟩
  have step' {x} (hx : x ∈ (B.hole a).edge ∪ (B.hole b).edge) :
      u x ≤ m * u (G.g q) ∧ u (G.g q) ≤ m * u x := by
    rcases hx with hx | hx
    · exact step G ha hq hx
    · rw [e]; exact step H hb' hc.mem hx
  rw [mul_assoc]
  exact (step' hx).1.trans
    (mul_le_mul_of_nonneg_left (step' hy).2 (zero_le_one.trans hm))

/-- Across a venue, a single radius and a single Harnack bound suffice. -/
public lemma harnack_venues (hc : IsCoveringMap C.π) (hn : Radial N) :
    ∃ r > 0, r ≤ 1 ∧ r < N.r ∧ ∃ K ≥ 1,
    ∀ σ (L : Link T C.τ σ), L.Sync U → ∀ n,
      ∃ B : Config (((T.X n).bc σ).pts ℂ) (U.Index n),
        ConnectedHarnack B K ∧
        ∀ a, ∃ G : Ride C L n, G.Hits N a ∧
          ∀ z, (B.hole a).map z = G.g (N.d a.base ((r:ℂ)*z)) := by
  obtain ⟨s, hs⟩ := room hn
  obtain ⟨r, ⟨hr, hr'⟩, K, p, h⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min one_pos hs.pos)) (chain hc hs)).exists
  obtain ⟨hr₁, hrs⟩ := lt_min_iff.mp hr'
  have hrN := hrs.trans_le hs.le
  obtain ⟨m, hm, ht⟩ := test_global hrN h.compact h.connected h.safe
  refine ⟨r, hr, hr₁.le, hrN, m*m, one_le_mul_of_one_le_of_one_le hm hm, ?_⟩
  intro σ L hl n
  have ha : Aligned N L := ⟨hn, hl⟩
  obtain ⟨B, hB⟩ := rings ha hs hr hrs n
  exact ⟨B, graph hr h hm ht hB ha, hB⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops
