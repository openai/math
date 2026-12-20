module

public import OAI.NumberTheory.BSD.C06.Diagonal.Test
public import OAI.NumberTheory.BSD.C04.Packet.Sys
import OAI.NumberTheory.BSD.C06.Diagonal.TestExact
import OAI.NumberTheory.BSD.Cat.Cyl.CorrLink

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Marked
open RankCircuits.EC ShaFiniteness Stage Obj HeckeWeil.AR OrderDual

structure Zone (α β : Type) where
  e : α ↪ β
  inc : Herm α ℚ →+ Herm β ℚ
  inc_eq : ∀ H, inc H = H.pad e
  preserves : Herm β ℚ → Herm β ℚ → Col β → Prop

def split (α : Type) : Zone α (α ⊕ α) where
  e := .inl
  inc := Herm.padAdd .inl
  inc_eq _ := rfl
  preserves A B v := ∃ l m r w, A = Herm.block l r ∧ B = Herm.block m r ∧ v = Col.pad w .inr

def whole (α : Type) : Zone α α where
  e := .refl _
  inc := .id _
  inc_eq H := H.pad_refl.symm
  preserves _ _ _ := True

variable [RFClosed] {α β : Type} [Finite α] [Finite β]
  {S : ArithSys} {E : Geo}

structure Probe (M : MarkAlg) (z : Zone α β) where
  A : Herm β ℚ
  B : Herm β ℚ
  a : M.Lbl α
  h : A + a.wt.pad z.e = B
  pa : A.PD
  pb : B.PD
  v : Col β
  allowed : v.Allowed
  hv : z.preserves A B v
  b : Box
  w : ℝ
  g : Dyad
  t : Thick ℚ

abbrev Test (M : MarkAlg) (z : Zone α β) := RawActs.Test M z.e ⊕ Probe M z

abbrev slotFun (S : ArithSys) (E : Geo) (b : Box) (w : ℝ) : AddFun (S.R E) S.A.G :=
  rfG (S.goodEnv E) (.slot b w)

/-- Packet in primal convention. -/
def primal (X : PacketSys S E β) (A : Herm β ℚ) (b : Box) (w : ℝ)
    (v : Col β) (g : Dyad) (d : ℝ) : ((slotFun S E b w).obj (X.W A)).Cut :=
  ofDual (X.Y A b w v g d)

abbrev Raw (X : PacketSys S E β) (M : MarkAlg) (z : Zone α β) :=
  RawActs M z.e X.W

variable {M : MarkAlg} {z : Zone α β}

def Probe.cut (p : Probe M z) (X : PacketSys S E β) (A : Herm β ℚ) :=
  primal X A p.b p.w p.v p.g p.t.val

def Probe.rel (p : Probe M z) (X : PacketSys S E β) (r : Raw X M z) :=
  (slotFun S E p.b p.w).corr (Corr.ofCut (r p.a p.h))

/-- Preservation error. We intersect the packet with the relation's domain. -/
def Probe.loss (p : Probe M z) (X : PacketSys S E β) (r : Raw X M z) : ℝ :=
  let R := p.rel X r
  gap (p.cut X p.A ⊓ R.dom) (R.comap (p.cut X p.B))

def cost (X : PacketSys S E β) (r : Raw X M z) : Test M z → ℝ
  | .inl t => r.err X.D (fun _ c => (S.kRF E).map _ c) t
  | .inr p => p.loss X r

theorem cost_nonneg (X : PacketSys S E β) (r : Raw X M z) (t : Test M z) :
    0 ≤ cost X r t := by
  cases t
  · exact r.err_nonneg ..
  · exact gap_nonneg _ _

def Approximates (S : ArithSys) (E : Geo) (M : MarkAlg) (K : ℝ) (z : Zone α β) : Prop :=
  ∀ (ts : Finset (Test M z)) {ε : ℝ}, 0 < ε →
    ∃ (X : PacketSys S E β) (c : ℝ) (r : Raw X M z),
      X.Valid .full c K ∧ 0 < c ∧ ∀ t ∈ ts, cost X r t ≤ ε * c

structure Sound (z : Zone α β) (X : PacketSys S E β) (m : MarkerAct M z.inc X.W) : Prop where
  linear : m.Linear (S.kRF E)
  commutes : m.Commutes X.D
  cover : m.Cover
  preserved (a A B b w v g d) (hv : z.preserves A B v) :
    ((slotFun S E b w).map ((m a).run A B)).map (primal X A b w v g d) ≤
      primal X B b w v g d

def Achieved (S : ArithSys) (E : Geo) (M : MarkAlg) (K : ℝ) (z : Zone α β) : Prop :=
  ∃ X : PacketSys S E β, X.Valid .full 1 K ∧ ∃ m : MarkerAct M z.inc X.W, Sound z X m

theorem Sound.markValid {X : PacketSys S E β} {m : X.Mark M}
    (h : Sound (whole β) X m) : X.MarkValid m :=
  ⟨h.linear, h.commutes, h.cover, fun a A B b w v g d => h.preserved a A B b w v g d trivial⟩

variable {X : PacketSys S E β}

open scoped HeckeWeil.AR.DualLen
open Filter Topology

omit [RFClosed] in
/-- Extend single-column packet preservation from nonnegative rational depths.
Continuity argument as in the le_pkt proof in BSD.C07.Pair.One.Proof. -/
theorem preserves_rat {C : Stage} [C.Strict] {X Y : C.Obj}
    (P : Panel X.DCut Dyad) (Q : Panel Y.DCut Dyad)
    (f : X ⟶ₒ Y) (g : Dyad)
    (h : ∀ t : Thick ℚ, ofDual (P.pkt g t.val) ≤ f.comap (ofDual (Q.pkt g t.val))) (d : ℝ) :
    ofDual (P.pkt g d) ≤ f.comap (ofDual (Q.pkt g d)) := by
  rcases le_total d 0 with hn | hn
  · rw [Q.pkt_of_nonpos g hn, ofDual_bot, Hom.comap_top]
    exact le_top
  let v := toDual (f.comap (ofDual (Q.pkt g d)))
  change v ≤ P.pkt g d
  rw [← gap_eq_zero, gap_eq_sup]
  refine sub_eq_zero.mpr (le_antisymm ?_ (len_mono le_sup_right))
  have hc : Continuous (fun t => len (P.pkt g t)) := by
    simp_rw [P.len_pkt]; fun_prop
  have ht : Tendsto _ (𝓝[>] d) (𝓝 (len (P.pkt g d))) :=
    hc.continuousAt.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin ?_)
  intro r (hr : d < r)
  refine len_mono (sup_le ?_ (P.mono g hr.le))
  obtain ⟨t, hl, hu⟩ := exists_rat_btwn hr
  have hp : (0:ℚ) ≤ t := by exact_mod_cast hn.trans hl.le
  refine le_trans ?_ (P.mono g hu.le)
  change ofDual (P.pkt g t) ≤ _
  exact le_trans (h ⟨t, hp⟩) (f.comap_mono <| Q.mono g hl.le)

theorem Probe.of_zero (p : Probe M z) (r : Raw X M z) (hz : cost X r (.inr p) = 0)
    (f : X.W p.A ⟶ₒ X.W p.B) (h : r p.a p.h = f.graph) :
    p.cut X p.A ≤ ((slotFun S E p.b p.w).map f).comap (p.cut X p.B) := by
  have hrel : p.rel X r = ((slotFun S E p.b p.w).map f).corr := by
    rw [rel, h]; exact AddFun.corr_hom ..
  change gap (p.cut X p.A ⊓ (p.rel X r).dom) ((p.rel X r).comap (p.cut X p.B)) = 0 at hz
  rwa [hrel, Hom.corr_dom, Hom.corr_comap, inf_top_eq, gap_eq_zero] at hz

theorem exact_of_zero {K : ℝ}
    (hX : X.Valid .full 1 K) (r : Raw X M z) (h : ∀ t, cost X r t = 0) :
    Achieved S E M K z := by
  obtain ⟨m, h₁, h₂, h₃, hm⟩ :=
    r.exists_marker X.D (S.kRF E) (fun t => h (.inl t)) z.inc z.inc_eq
  refine ⟨X, hX, m, h₁, h₂, h₃, ?_⟩
  intro a A B b w v g d hv
  by_cases hv' : PktMode.full.Column v
  swap
  · rw [primal, primal, hX.off hv' B]; exact le_top
  by_cases hb : PktMode.full.PD B
  swap
  · exact le_of_eq <| (show Subsingleton (((slotFun S E b w).obj (X.W B)).Cut)
      from hX.subslot hb b w).elim ..
  apply (Hom.gc _ _ _).mpr
  by_cases ha : PktMode.full.PD A
  swap
  · exact le_of_eq <| (show Subsingleton (((slotFun S E b w).obj (X.W A)).Cut)
      from hX.subslot ha b w).elim ..
  by_cases hw : A + a.wt.pad z.e = B
  swap
  · rw [GOp.off _ (by rwa [m.deg, z.inc_eq]), AddFun.map_zero, Hom.zero_comap]
    exact le_top
  refine preserves_rat (hX.law ha hv' b w).panel (hX.law hb hv' b w).panel
    ((slotFun S E b w).map ((m a).run A B)) g ?_ d
  intro t
  let p : Probe M z := ⟨A, B, a, hw, PktMode.pd_full.mp ha, PktMode.pd_full.mp hb, v,
    PktMode.column_full.mp hv', hv, b, w, g, t⟩
  exact p.of_zero r (h (.inr p)) _ (hm a hw)

class Cross : Prop where
  move {S : ArithSys} {E : Geo} {M : MarkAlg} {K : ℝ} {I : Type} [Finite I] :
    Achieved S E M K (split I) → Approximates S E M K (whole I)

end OAI.NumberTheory.BSD.C06.Marked
