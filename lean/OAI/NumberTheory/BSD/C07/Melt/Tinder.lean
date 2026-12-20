module
public import OAI.NumberTheory.BSD.C07.Melt.Fog
public import OAI.NumberTheory.BSD.C07.Melt.Airlock.Spec

public import OAI.NumberTheory.BSD.C07.Melt.Insulate
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.C04.Slot.API

import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
import OAI.NumberTheory.BSD.C07.Melt.Lift
import OAI.NumberTheory.BSD.C07.Melt.Endpoint
import OAI.NumberTheory.BSD.C07.Horiz.Packets.Many
import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C14.Tape.DMap
import OAI.NumberTheory.BSD.C14.Box.Point

/-! Basic properties of a frozen trial. -/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open AC

section
variable [RFClosed] {ι : Type} [Finite ι]
    {S : ArithSys} {E : Geo} {d : Dial} {m : PktMode} {c K : ℝ}
    {T : Thermos S E ι} {R : Recipe S E d}
    {X : RDiag S.A (goodPrimes E)}

namespace Nook
variable (n : Nook T R X)
variable (B : Box) (w : ℝ) (P : S.A.Point)

theorem pushAt_embed : Embed R.fuel.rank (n.pushAt B w P) :=
  P.hoist_embed _

theorem push_embed : Embed R.fuel.rank (n.push B w) :=
  n.pushAt_embed B w S.A.genPoint

theorem dspec_push (x) :
    P.dspec _ (n.push B w x) = n.pushAt B w P (P.dspec _ x) :=
  P.dspec_hoist ..

theorem push_slot {b : Box} (hb : b ≤ B) :
    n.push B w ((T.X n.a).slotCut B w b) = X.slotCut B w b :=
  Point.hoist_slotCut n.iso hb w

theorem res_push {b : Box} (hb : b ≤ B) (x) :
    (X.res hb w).fiber.dmap (n.push b w x) =
      n.push B w (((T.X n.a).res hb w).fiber.dmap x) :=
  S.A.genPoint.hoist_nat (n.slot B w) (n.slot b w) (n.iso.hom.natural_res hb w) x

theorem wingAt_some (e : ℝ) (k) :
    n.wingAt B w P e k =
      n.wingAt B w P none k ⊓
        P.tug (n.slot B w) (R.fogAt T n.i n.τ n.a B w P e) :=
  P.tug_inf ..

theorem wing_le_endpoint (e) (k) : n.wing B w e k ≤ n.wing B w none k := by
  cases e with
  | none => exact le_rfl
  | some e => rw [wing, wingAt_some]; exact inf_le_left

theorem wing_mono (k) {e e' : ℝ} (he : e ≤ e') :
    n.wing B w e k ≤ n.wing B w e' k := by
  rw [wing, wingAt_some, wingAt_some]
  exact inf_le_inf le_rfl <| (Point.tug_embed ..).mono <|
    (Recipe.spray_embed ..).mono <| diagCut_mono le_rfl le_rfl he

theorem chain (k) (e e') :
    n.wing B w e k ≤ n.wing B w e' k ∨ n.wing B w e' k ≤ n.wing B w e k := by
  rcases e with _ | e
  · exact Or.inr (n.wing_le_endpoint ..)
  rcases e' with _ | e'
  · exact Or.inl (n.wing_le_endpoint ..)
  exact (le_total e e').imp (n.wing_mono B w k) (n.wing_mono B w k)

theorem shield (e : ℝ) (k) :
    n.wingAt B w P e k =
      n.wingAt B w P none k ⊓
        diagCut B (fun b => P.dspec _ (X.slotCut B w b))
          (fun g r s => P.dspec _ (n.vp B w g r) ⊓ P.dspec _ (n.hp B w (g + n.τ) s)) d.ell e := by
  rw [n.wingAt_some]
  apply congrArg (n.wingAt B w P none k ⊓ ·)
  rw [(T.lens d n.i n.a B w).fogAt_eq R]
  refine embed_diagCut (P.tug_embed _) rfl ?_ ?_ _ _
  · intro b hb
    rw [← Point.dspec_tug, ← n.push_slot B w hb]
    rfl
  · intro g r s
    rw [Point.tug_inf, ← Point.dspec_tug, ← Point.dspec_tug]
    rfl

namespace Basic
variable {n B P}

theorem dspec_fog [BoardAPI] (h : n.Basic m c K)
    (hP : P.Good (S.goodEnv E).place) {e} (he : d.Good B e) :
    P.dspec _ (R.fogAt T n.i n.τ n.a B w S.A.genPoint e) =
      R.fogAt T n.i n.τ n.a B w P e := by
  rw [Recipe.fogAt, Recipe.fogAt, Recipe.dspec_spray]
  refine congrArg _ <| (h.board B w).dspec_diag hP (m.column_axis n.i) () n.τ he.slope ?_
  rw [h.crit]
  have := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp he.quarter
  exact (le_mul_of_one_le_right he.pos.le (by norm_num : (1:ℝ) ≤ 4)).trans this

theorem dspec_wing_le [BoardAPI] (h : n.Basic m c K)
    (hP : P.Good (S.goodEnv E).place) {e} (he : d.Legal B e) (k) :
    P.dspec _ (n.wing B w e k) ≤ n.wingAt B w P e k := by
  have eq := n.dspec_endpoint h.full h.recipe B w P k
  rcases e with _|e
  · exact eq.le
  have good : d.Good B e := by simpa using he
  rw [wingAt_some, ← eq, ← h.dspec_fog w hP good, ← Point.dspec_tug, wing, wingAt_some]
  exact (P.dspec_mono _).map_inf_le ..

theorem armor_of_exact [SlotAPI] [BarePlace.EvalGap] (h : n.Basic m c K)
    (hK : X.DegreeBound K)
    (exactness : ∀ {P : S.A.Point}, P.Good (S.goodEnv E).place →
      ∀ {B e}, d.Legal B e → ∀ w k, P.dspec _ (n.wing B w e k) = n.wingAt B w P e k) :
    n.Armor m c K where
  toBasic := h
  full := h.full
  degree := hK
  cost := n.cost_endpoint h.full h.recipe
  cross p _ _ _ _ _ hc := n.cross_endpoint h.full h.recipe p hc.spec
  shield p t ht B e he w k := by
    intro sp
    let v := (S.goodEnv E).place p
    have hg := n.shield B w (v.point t ht) e k
    have good := Place.point_good (S.goodEnv E).place p t ht
    rw [← exactness good (by simpa using he), ← exactness good (d.legal_none _)] at hg
    apply (v.dcutK t _).injective
    simp only [diagCut, triCut, map_iSup, map_inf]
    exact hg

theorem insulation [Horiz.PktPanelAPI] [LocalPanel.TensorAPI]
    (h : n.Basic m c K) {s : Set (X.slot B w).DCut}
    (hs : ∀ x ∈ s, ∃ y, (h.therm.panel h.pos B w n.i).Stable y ∧ n.push B w y = x) :
    (∀ g r, Insulates s (n.vp B w g r)) ∧
    (∀ g r, Insulates s (n.hp B w g r)) := by
  refine ⟨insulates_image_pkt (n.push_embed B w) (h.therm.panel h.pos B w n.i) hs, ?_⟩
  have hf := (horizPkt_localPanel S E (c := fun _ : Unit => d.cq)
    (Set.Subset.refl _) () d.cq_pos).left R.aux
  refine insulates_image_pkt (S.A.genPoint.tug_embed (n.slot B w)) (hf.right (T.Y n.a B w)).panel ?_
  intro x hx
  obtain ⟨y, _, rfl⟩ := hs _ hx
  exact ⟨_, hf.right_stable _ hf.panel.stable_top y, rfl⟩
end Basic
end Nook
end

/-! ## Single moments under restriction -/

theorem Single.embed {L M : Type*} [RankLat L] [RankLat M]
    {slot : Box → L} {slot' : Box → M} {B : Box} {d : Dial} {e : ℝ} {z : Sig → L}
    {f : L → M} {r : ℝ}
    (h : Single B slot d e z) (emb : Embed r f)
    (hs : ∀ b ≤ B, f (slot b) = slot' b) :
    Single B slot' d e (fun k => f (z k)) := by
  have ht : total M = r * total L := by
    change len (⊤ : M) = r * len (⊤ : L)
    rw [← emb.top, emb.len_eq]
  intro b hb q
  simp_rw [← hs _ hb, ← emb.inf, emb.len_eq]
  rw [← Finset.mul_sum, h hb, ht, mul_div_assoc, mul_left_comm (2:ℝ) r, mul_assoc r]

section
variable {A : AC} {pr : Set Nat.Primes} {X : RDiag A pr} {w : ℝ}

/-- Rolling measurements as the base box changes. -/
structure Roll (X : RDiag A pr) (w : ℝ) (d : Dial)
    (z : (B : Box) → Wing (X.slot B w).DCut) : Prop where
  single {B e} (he : d.Good B e) : Single B (X.slotCut B w) d e (z B e)
  res {b B} (hb : b ≤ B) (e k) : (X.res hb w).fiber.dmap (z b e k) ≤ z B e k

namespace Roll
variable [A.Tensor] {V : PlaceEnv A pr} {d d' : Dial}
  {z z' : (B : Box) → Wing (X.slot B w).DCut} {B b : Box} {e e' : ℝ}

theorem total_slot (hX : X.Pre V) (B w) :
    total (X.slot B w).DCut / B.m = X.rho := by
  rw [DCut.total_dcut, ← Bundle.rank, hX.slot_rank, mul_div_cancel_right₀ _ B.m_pos.ne']

private theorem mass (hX : X.Pre V) (b B w) :
    total (X.slot b w).DCut / b.m = total (X.slot B w).DCut / B.m := by
  rw [total_slot hX, total_slot hX]

variable [SlotAPI]

private theorem inj (hX : X.Pre V) (hb : b ≤ B) (w) :
    Function.Injective (X.res hb w).fiber.dapply :=
  Hom.injective_dapply.mpr (hX.res_fiber_surjective hb w)

theorem subbox (h : Roll X w d z) (hX : X.Pre V)
    (he : d.Good B e) (hb : b ≤ B) (k) :
    (X.res hb w).fiber.dmap (z b e k) = X.slotCut B w b ⊓ z B e k := by
  refine Single.subbox hb (mass hX ..) (h.single he) (h.single (he.mono hb he.pos le_rfl))
    (hX.boxLaw b w) (Hom.len_dmap_of_injective (inj hX hb w)) ?_ k
  intro k'
  refine le_inf ?_ (h.res hb e k')
  rw [X.slotCut_eq hb]
  exact Hom.dmap_le_drange ..

theorem pair (h : Roll X w d z) (h' : Roll X w d' z') (hX : X.Pre V)
    (he : d.Good B e) (he' : d'.Good B e') (hb : b ≤ B)
    (joint : d.Good b e → d'.Good b e' →
      PairEq d e d' e' (total (X.slot b w).DCut / b.m) b
        (fun k k' => len (z b e k ⊓ z' b e' k'))) :
    PairEq d e d' e' (total (X.slot B w).DCut / B.m) b
      (fun k k' => len (X.slotCut B w b ⊓ (z B e k ⊓ z' B e' k'))) :=
  pair_of_subbox (mass hX ..) (joint (he.mono hb he.pos le_rfl) (he'.mono hb he'.pos le_rfl))
    (Hom.len_dmap_of_injective (inj hX hb w)) (Hom.dmap_inf_of_injective (inj hX hb w))
    (h.subbox hX he hb) (h'.subbox hX he' hb)

end Roll
end

variable [RFClosed] {ι : Type} [Finite ι]
    {S : ArithSys} {E : Geo} {d d' : Dial}
    {T : Thermos S E ι} {R : Recipe S E d}
    {X : RDiag S.A (goodPrimes E)}

theorem Nook.push_roll (n : Nook T R X)
    {w : ℝ} {z : (B : Box) → Wing (T.Y n.a B w).DCut}
    (h : Roll (T.X n.a) w d' z) :
    Roll X w d' (fun B e k => n.push B w (z B e k)) where
  single he := Single.embed (h.single he) (n.push_embed ..) (fun _ hb => n.push_slot _ _ hb)
  res hb e k := by rw [n.res_push]; exact (n.push_embed ..).mono (h.res hb e k)

end OAI.NumberTheory.BSD.C07.Trial
