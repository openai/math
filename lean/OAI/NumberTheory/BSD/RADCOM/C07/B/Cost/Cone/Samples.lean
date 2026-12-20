module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Scale
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Deck

import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Grid
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD

/-!
# Expansion over a common index of grid rectangles

`X` is an exact intersection; `Y` is sandwiched by strip tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones.CostProof.Case
open Sheet

variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {ι : Type}
  (k : Case W Ps E ι)

abbrev Points (l : ℕ) := k.I → E.grid (2 ^ k.n l)

variable {l : ℕ}

/-- Grid label tuple, extended arbitrarily (here by zero). -/
def label (g : k.Points l) (i : ℕ) : E.dyadic :=
  if h : i ∈ k.I then PacketGrid.label (g ⟨i,h⟩) else 0

theorem label_mem (g : k.Points l) (i : ℕ) :
    (k.label g i : E.Point KB) ∈ E.grid (2 ^ k.n l) := by
  unfold label
  split
  next h => exact (g ⟨i,h⟩).property
  exact (E.grid _).zero_mem

theorem exists_label {g : ℕ → E.dyadic} (hg : ∀ i ∈ k.I, g i ∈ k.sites l) :
    ∃ g' : k.Points l, ∀ i ∈ k.I, k.label g' i = g i := by
  choose g' _ h using fun i : k.I => Finset.mem_map.mp (hg _ i.property)
  exact ⟨g', fun i hi => by rw [label, dite_eq_left hi]; exact h ⟨i,hi⟩⟩

/-- Horizontal deck shift tuple. -/
def shift (g : k.Points l) (j : ℕ) : E.dyadic :=
  k.label g (Function.invFunOn k.j k.I j)

theorem shift_j (g : k.Points l) {i} (hi : i ∈ k.I) :
    k.shift g (k.j i) = k.label g i := by
  rw [shift, k.p.bij.injOn.leftInvOn_invFunOn hi]

abbrev fan := fun i => k.q.axes k.A' i k.B k.w

abbrev cell (l : ℕ) : k.Points l → W.G.Cut :=
  PacketGrid.cell ⊥ k.A'.diagonal k.fan k.I (k.n l)

abbrev vertical (A : HMat ℕ) (u : ℝ) (g : k.Points l) :=
  k.q.yRect A k.B k.w (k.box u) k.I (k.label g) (k.D l)

theorem vertical_eq (u : ℝ) (g : k.Points l) :
    k.vertical k.A' u g = k.pre u ⊔ k.cell l g := by
  apply eq_of_forall_ge_iff
  intro x
  rw [vertical, PacketRF.yRect, packetRect, fjoin_le_iff,
    sup_le_iff, cell, PacketGrid.cell_le_iff, and_iff_right bot_le]
  refine and_congr Iff.rfl ?_
  refine ⟨fun h i => ?_,fun h i hi => ?_⟩
  · have := h i i.property
    rw [label, dite_eq_left i.property] at this
    exact this
  · rw [label, dite_eq_left hi]
    exact h ⟨i,hi⟩

theorem fanFam : IsFanFam ⊥ k.Vg'.full k.I k.A'.diagonal k.fan :=
  (k.full.fam k.p.enlarged.wallPD.valid k.p.enlarged.pd k.p.enlarged.diag ..).subset k.p.left

theorem cellPart (l : ℕ) : KernelPart ⊥ k.Vg'.full (k.cell l) :=
  k.fanFam.gridCell _

theorem vertical_bound (u) (g : k.Points l) :
    k.vertical k.A' u g ≤ k.Vg'.full := by
  rw [k.vertical_eq]
  exact sup_le (k.pre_bound u) ((k.cellPart l).mem g).2

theorem le_pre [PacketRF.RetrofitTheory] [W.TorComplete]
    {u} {x} (hx : x ≤ k.Vg'.full)
    (h : ∀ g : k.Points l, x ≤ k.vertical k.A' u g) :
    x ≤ k.pre u := by
  have stable := k.fanFam.gridCell_stable
    ((PacketRF.RetrofitTheory.box_stable k.full k.p.enlarged k.B (k.box u) k.w).subset k.p.left)
    (k.n l)
  refine le_trans ?_ ((k.cellPart l).upper stable).univ.le
  exact le_fmeet hx (fun g _ => (h g).trans_eq (k.vertical_eq u g))

structure Sample (l : ℕ) (t : ℝ) where
  u : k.Ages
  a : ι
  g : k.Points l
  d : ℕ → ℝ
  ha : a ∈ k.s
  nd : ∀ i ∈ k.z, 0 ≤ d i
  hd : ∑ i ∈ k.z, d i ≤ t - k.L * u

variable {t : ℝ}

abbrev horiz (τ : ℕ → E.dyadic) (d : ℕ → ℝ) (a : ι) :=
  k.Zg.cross k.Mg (hzRect W E k.C k.z τ d) (k.U a)

def xRect (s : k.Sample l t) :=
  k.Vg'.cross k.Hg (k.vertical k.A' s.u s.g) (k.horiz (k.τ s.a) s.d s.a)

theorem X_le (s : k.Sample l t) : k.X t ≤ k.xRect s := by
  rw [xRect, k.vertical_eq]
  exact le_trans (meets_le _ _ s.u)
    (Ob.cross_mono _ _ le_sup_left
      (Ob.horizontalTest_le _ _ _ _ _ _ s.ha s.nd s.hd))

theorem horiz_bound [Coh.HJetAPI] (τ d) {a} (ha : a ∈ k.s) :
    k.horiz τ d a ≤ k.Hg.full :=
  Ob.cross_le_full (hzRect_bound W E k.p.horiz k.p.axes ..) (k.ub ha)

theorem le_X [Coh.HJetAPI] [PacketRF.RetrofitTheory] [W.TorComplete]
    (l) {x} (hx : x ≤ (k.Vg' * k.Hg).full)
    (h : ∀ s : k.Sample l t, x ≤ k.xRect s) : x ≤ k.X t := by
  refine le_meets hx (fun u => ?_)
  obtain ⟨v,hv,rv⟩ := Ob.exists_le_cross_left hx (k.test_bound (t - k.L * u))
  rw [rv (k.pre_bound u)]
  refine k.le_pre hv fun g : k.Points l => (rv (k.vertical_bound u g)).mp ?_
  obtain ⟨y,hy,ry⟩ := Ob.exists_le_cross_right hx (k.vertical_bound u g)
  rw [ry (k.test_bound _)]
  exact Ob.le_horizontalTest
    (fun _ hi _ _ => W.hjet_le E k.p.horiz hi (k.p.axes _ hi) _ _)
    (fun _ ha => k.ub ha) hy
    (fun a ha d nd hd =>
      (ry (k.horiz_bound _ _ ha)).mp (h ⟨u,a,g,d,ha,nd,hd⟩))

abbrev strip (τ : ℕ → E.dyadic) (u : ℝ) (g : k.Points l) (d : ℕ → ℝ) :=
  k.net.rect (k.pair τ) k.I (.strip k.B (k.pair τ) (k.D l) u (k.label g) d)

theorem strip_eq (τ u) (g : k.Points l) (d) :
    k.strip τ u g d =
      k.Vg.cross k.Zg (k.vertical k.A u g)
        (hzRect W E k.C k.z (k.shift g + τ) d) := by
  apply eq_of_forall_ge_iff
  intro x
  rw [strip, Net.rect_le_iff, Ob.cross, sup_le_iff, vertical, PacketRF.yRect, packetRect,
    map_fjoin (· * k.Zg.full) (fun _ _ => Cut.sup_mul_cut ..), fjoin_le_iff, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [hzRect, fjoin_bot, Cut.mul_finset_sup, Finset.sup_le_iff]
  change (∀ i ∈ k.I, k.Vg.full * W.hdy E .E k.C (k.j i)
    (k.label g i + τ (k.j i)) (d (k.j i)) ≤ x) ↔ _
  constructor
  · rintro h j hj
    obtain ⟨i,hi,rfl⟩ := k.p.bij.surjOn hj
    rw [Pi.add_apply, k.shift_j _ hi]
    exact h i hi
  · intro h i hi
    rw [← k.shift_j _ hi]
    exact h _ (k.p.bij.mapsTo hi)

def yRect (s : k.Sample l t) :=
  k.ambient.cross k.Mg (k.strip (k.τ s.a) s.u s.g s.d) (k.U s.a)

theorem yRect_eq (s : k.Sample l t) :
    k.yRect s =
      k.Vg.cross k.Hg (k.vertical k.A s.u s.g) (k.horiz (k.shift s.g + k.τ s.a) s.d s.a) := by
  rw [yRect, k.ambient_eq, k.strip_eq, Ob.cross_assoc]

variable [LoomTheory] [W.TorComplete]

theorem Y_le (s : k.Sample l t) : k.Y (t + k.δ l) ≤ k.yRect s :=
  fmeet_le_of_le s.ha <| Ob.cross_mono _ _
    ((k.law _).cone_le_strip k.p.bij.surjOn (k.slack l)
      (k.D_nn l) k.L_nn s.u.property s.nd s.hd) le_rfl

theorem le_Y [PairedThm.{0,1}] (ht : t ≤ k.T)
    {x} (hx : x ≤ (k.ambient * k.Mg).full)
    (h : ∀ s : k.Sample l t, x ≤ k.yRect s) :
    x ≤ k.Y (t - k.δ l) := by
  refine le_fmeet hx fun a ha => ?_
  obtain ⟨z,hz,rz⟩ := Ob.exists_le_cross_left hx (k.ub ha)
  rw [rz (k.cone_bound ..)]
  have law := k.law (k.τ a)
  refine law.strip_le_cone k.p.bij.surjOn (k.slack l) law.paired k.p.slope
    (k.budget l _ ht) hz fun u hu g hg d nd hd => ?_
  obtain ⟨g',hg'⟩ := k.exists_label hg
  have bound : k.strip (k.τ a) u g' d ≤ k.ambient.full :=
    (law.rect_mem' (Finset.Subset.refl _) (k.box_le hu)).2
  exact ((rz bound).mp (h ⟨⟨u,hu⟩,a,g',d,ha,nd,hd⟩)).trans_eq
    (Net.rect_congr rfl hg' (fun _ _ => rfl) (fun _ _ => rfl))

end OAI.NumberTheory.BSD.RADCOM.Cones.CostProof.Case
