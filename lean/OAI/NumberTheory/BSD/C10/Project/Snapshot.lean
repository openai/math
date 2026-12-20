module
public import OAI.NumberTheory.BSD.C10.Project.Grow
public import OAI.NumberTheory.BSD.C10.Project.Develop
import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.C10.Loss.Stage
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Recovery from stage snapshots

Local target `Snapshot`: sharp extension with lower bound on trace
and upper bound on rank distance to any given old formula. Allows
error controlled by a small-parameter shift loss on that formula.

Here we do the global construction. This loss on a fixed early
template can be made small *even though* we apply the local result
to a different late template chosen after fixing the parameter.
-/

set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Transport OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Matrix Quaternion Matrix.Norms.Frobenius
open scoped Transport.External

namespace OAI.NumberTheory.BSD.C10

open Project

variable {e : Engine} {E : e.External} {Ω : Sample} {I J : Idx}

@[expose] public section
namespace XStage

variable (r : XStage I Ω)

def rhoDist (V W : Formula e r.cfg E) : ℝ :=
  2 * r.rho 0 (V ⊔ W) - r.rho 0 V - r.rho 0 W

def totalF (V : Formula e r.cfg E) (u : ℝ) : ℝ :=
  ∑ i : I, r.F 0 (QCol.e i) V u u

def cost (κ C u w : ℝ) (V : Formula e r.cfg E) : ℝ :=
  bill κ C u w E.lim.vol (r.totalF V)

/-- Response to `V` at budget `b`. -/
structure Snapshot (κ s : ℝ) (V : Formula e r.cfg E) (b : ℝ) where
  t : XStage I Ω
  f : r.Emb t
  keeps : r.Keeps t f.emb
  G : e.External
  mem (S : Supply e) : S.Has G
  vol : G.lim.vol = 1
  U : Formula e t.cfg (E ⊗ₓ G)
  Q : QHerm I
  sharp : t.Sharp U Q
  trace : -b ≤ (1 - 2 * κ) * Q.trace
  dist (W : Formula e r.cfg E) :
    t.rhoDist U ((W.tr f.hom).cyl G) ≤ r.rhoDist V W + s * b +
      2 * (r.rho 0 W - r.rho (s • 1) W)

end XStage

/-- Snapshot existence, stage-local. -/
def Snapshots (e : Engine) : Prop :=
  ∀ (I : Idx) κ, 0 < κ → 2 * κ < 1 → ∃ C, 0 ≤ C ∧ ∀ u, 0 ≤ u →
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ w ≥ u, ∀ Ω (r : XStage I Ω) E (V : Formula e r.cfg E),
      Nonempty (r.Snapshot κ s V (r.cost κ C u w V))

end

namespace XStage

variable (r : XStage I Ω)

theorem rhoDist_nonneg (V W : Formula e r.cfg E) : 0 ≤ r.rhoDist V W := by
  have h₁ : r.rho 0 V ≤ r.rho 0 (V ⊔ W) := r.rho_mono _ (by exact le_sup_left)
  have h₂ : r.rho 0 W ≤ r.rho 0 (V ⊔ W) := r.rho_mono _ (by exact le_sup_right)
  unfold rhoDist
  cash

theorem transport_dist {L : Type*} [RankLat L] (g : Formula e r.cfg E → L)
    (hs : ∀ V W, g (V ⊔ W) = g V ⊔ g W) (hl : ∀ V, len (g V) = r.rho 0 V)
    (V W : Formula e r.cfg E) :
    dist (g V) (g W) = r.rhoDist V W := by
  rw [dist_eq_d1, d1_eq_sub, rhoDist, ← hl, ← hl, ← hl, hs]
  cash only [len_val (g V) (g W)]

section
variable [DSL] [QueryAPI] [Decouple] [e.Good] [e.N.Master] [e.Queryable]

theorem eval_rhoDist (V W : Formula e r.cfg E) {Q} (h : r.Sharp V Q) (x : QCol I)
    (u : ℝ) (hu : 0 ≤ u) :
    Q.eval x ≤ -r.F 0 x W u u + u * r.rhoDist V W := by
  have hc := (r.W_ok r.legal_zero x).capCost_abs_sub_le V W hu
  have he : Q.eval x ≤ -r.F 0 x V u u :=
    (h.eval_le x).trans (neg_le_neg ((r.capFinite r.legal_zero V x).le hu))
  have hd : r.rhoDist V W =
      (r.rho 0 V - r.rho 0 (V ⊓ W)) + (r.rho 0 W - r.rho 0 (V ⊓ W)) := by
    unfold rhoDist; cash only [r.rho_val 0 V W]
  rw [← hd] at hc
  unfold F at he ⊢
  cash only [hc, he]

namespace Snapshot

variable {r} {κ s b : ℝ} {V : Formula e r.cfg E} (g : r.Snapshot κ s V b)

def gap (W : Formula e r.cfg E) : ℝ :=
  g.t.rhoDist g.U ((W.tr g.f.hom).cyl g.G)

theorem eval (W : Formula e r.cfg E) (x : QCol I) (u : ℝ) (hu : 0 ≤ u) :
    g.Q.eval x ≤ -r.F 0 x W u u + u * g.gap W := by
  have h := g.t.eval_rhoDist g.U ((W.tr g.f.hom).cyl g.G) g.sharp x u hu
  have hF := capCost_transport_mul _ _ (fun V => g.t.rho_cyl 0 V g.G)
    (g.t.W_cyl g.t.legal_zero x g.G) (W.tr g.f.hom) u u
  have hF' := capCost_transport _ (g.f.rho_tr g.t.legal_zero)
    (g.f.W_tr g.t.legal_zero x) W u u
  rw [F,hF,hF',g.vol,mul_one] at h
  exact h

end Snapshot
end

/-- Change probe links. -/
@[implicit_reducible] def steer (B : Matrix r.A J ℍ) : XStage J Ω :=
  ⟨r.p,B,r.X,r.cont,r.ok⟩

def turn (Y : Matrix I J ℍ) : XStage J Ω := r.steer (r.B * Y)

set_option backward.isDefEq.respectTransparency false in
theorem rhoDist_turn (Y : Matrix I J ℍ) (V W : Formula e r.cfg E) :
    (r.turn Y).rhoDist V W = r.rhoDist V W := by
  simp only [rhoDist, rho_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem F_turn (Y : Matrix I J ℍ) (x) (V : Formula e r.cfg E) (u) :
    (r.turn Y).F 0 x V u u = r.F 0 (Y * x) V u u := by
  simp only [F_eq,varX_zero,← Matrix.mul_assoc]
  rfl

theorem rho_turn (Y : Matrix I J ℍ) (Z) (V : Formula e r.cfg E) :
    (r.turn Y).rho Z V = r.rho (Z.cong Y) V := by
  simp only [rho,varX,QHerm.cong_cong]
  rfl

def toll (s : ℝ) (W : Formula e r.cfg E) : ℝ :=
  2 * (r.rho 0 W - r.rho (s • 1) W)

theorem toll_small [DSL] [e.Good] [e.N.Master]
    (W : Formula e r.cfg E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), r.toll s W ≤ δ := by
  have ht : Tendsto (fun s : ℝ => s • (1 : QHerm I)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.smul_const (1 : QHerm I)) :
        Tendsto (fun s : ℝ => s • (1 : QHerm I)) (𝓝[>] 0) _)
  have h := (((r.rho_continuousAt W r.legal_zero).tendsto.comp ht).const_sub
    (r.rho 0 W)).const_mul 2
  rw [sub_self,mul_zero] at h
  exact h.eventually (ge_mem_nhds hδ)

end XStage

namespace XSystem

variable (X : XSystem e Ω) [DSL] [e.Good] [e.N.Master]

theorem toll_lift {i j : X.Sel} (le : i ≤ j) (Y : Matrix I J ℍ)
    {s : ℝ} (hs : 0 ≤ s) (W : X.Tpl i I E) :
    ((X.space j I).turn Y).toll s (X.lift le W) = ((X.space i I).turn Y).toll s W := by
  simp only [XStage.toll, XStage.rho_turn, QHerm.cong_zero]
  rw [X.rho_lift le (X.space j I).legal_zero, X.rho_lift le]
  exact (X.space j I).legal_of_nonneg
    (QHerm.cong_nonneg (smul_nonneg hs QHerm.pd_one.nonneg) Y)

end XSystem

variable {X : XSystem e Ω} {M : Stage} [M.Tensor] [M.Full] {P : Carrier e.L M}

namespace Outer

variable (O : Outer X P)

/-- Capture request to use at snapshots. -/
def Wants (Y : Matrix I J ℍ) (want : (P.base I E).Cut → QHerm J → Prop) : Prop :=
  ∀ (i : X.Sel) B, B = (X.space i I).B * Y →
    ∀ (V W : X.Tpl i I E) κ s b (g : ((X.space i I).steer B).Snapshot κ s V b),
      ∃ a, want a g.Q ∧ dist a (O.embed i W) ≤ g.gap W

theorem wants_true (Y : Matrix I J ℍ) : O.Wants (E := E) Y (fun _ _ => True) := by
  intro i B _ V W κ s b g
  refine ⟨O.embed i W,trivial,?_⟩
  rw [dist_self]
  exact g.t.rhoDist_nonneg ..

variable [O.Good]

theorem dist_embed_gap (i : X.Sel) (V W : X.Tpl i I E) :
    dist (O.embed i V) (O.embed i W) = (X.space i I).rhoDist V W :=
  (X.space i I).transport_dist _ (O.embed_sup i) (O.len_embed i) V W

variable [DSL] [e.Good] [e.N.Master] [Nonempty I]

theorem capture_snap (i : X.Sel) (V W : X.Tpl i I E) (κ s b : ℝ)
    (g : (X.space i I).Snapshot κ s V b) :
    ∃ a, O.WantSharp I E a g.Q ∧ dist a (O.embed i W) ≤ g.gap W := by
  obtain ⟨loc,hl,ht⟩ := g.keeps (X.split_space i I)
  obtain ⟨w⟩ := X.widen g.f loc ht hl g.G (g.mem _) (g.vol.symm ▸ zero_lt_one)
  refine ⟨_,⟨_,_,rfl,w.sharp_capture g.vol g.sharp⟩,?_⟩
  rw [← O.embed_lift w.le W, ← w.capture_under W, O.dist_embed_gap]
  apply le_of_eq
  unfold XStage.Snapshot.gap XStage.rhoDist
  rw [← map_sup w.capture]
  simp only [w.rho_capture (X.space w.j I).legal_zero, g.vol, div_one]

theorem wants_sharp : O.Wants 1 (O.WantSharp I E) := by
  intro i B h
  rw [Matrix.mul_one] at h
  subst B
  exact O.capture_snap i

variable {O}

namespace Works

variable {B : P.Beam} (h : O.Works B)
include h

omit [DSL] [e.Good] [e.N.Master] in
set_option backward.isDefEq.respectTransparency false in
theorem cost_embed (Y : Matrix I J ℍ) (κ C u w : ℝ) (i : X.Sel) (V : X.Tpl i I E) :
    ((X.space i I).turn Y).cost κ C u w V =
      bill κ C u w E.lim.vol (capSum (B.W I E.lim) Y (O.embed i V)) := by
  rw [XStage.cost,X.total_vol]
  congr 1
  funext z
  exact Finset.sum_congr rfl fun j _ =>
    ((X.space i I).F_turn Y (QCol.e j) V z).trans (h.F_embed i _ V z z).symm

variable [e.Queryable] [QueryAPI] [Decouple]
variable {Y : Matrix I J ℍ} {want : (P.base I E).Cut → QHerm J → Prop}

theorem glint (hw : O.Wants Y want) {κ s b δ : ℝ} (i : X.Sel) (V W : X.Tpl i I E)
    (g : ((X.space i I).turn Y).Snapshot κ s V b)
    (hδ : ((X.space i I).turn Y).toll s W ≤ δ) :
    ∃ a Q d, Glint (B.W I E.lim) Y want κ b (O.embed i W)
      (dist (O.embed i V) (O.embed i W) + s * b + δ) a Q d := by
  obtain ⟨a,ha,hne⟩ := hw i _ rfl V W κ s b g
  refine ⟨a,g.Q,g.gap W,ha,g.trace,g.sharp.nonpos,?_,hne,?_⟩
  · intro x u hu
    have he := g.eval W x u hu
    rw [XStage.F_turn,← h.F_embed] at he
    exact he
  · rw [O.dist_embed_gap,← (X.space i I).rhoDist_turn Y]
    exact (g.dist W).trans (add_le_add le_rfl hδ)

theorem shots (hs : Snapshots e) (hy : O.Wants Y want) :
    Shots (B.W I E.lim) Y want (O.image I E) E.lim.vol := by
  intro κ hk hk'
  obtain ⟨C,hC,hp⟩ := hs J κ hk hk'
  refine ⟨C,hC,?_⟩
  intro u hu z hz δ hδ
  obtain ⟨i,W,rfl⟩ := Set.mem_iUnion.mp hz
  filter_upwards [hp u hu, ((X.space i I).turn Y).toll_small W hδ, self_mem_nhdsWithin]
    with s hs hδ hs0
  obtain ⟨w,hw,hg⟩ := hs
  refine ⟨w,hw,?_⟩
  intro a ha
  obtain ⟨j,V,rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨k,h₁,h₂⟩ := exists_ge_ge i j
  obtain ⟨g⟩ := hg _ ((X.space k I).turn Y) _ (X.lift h₂ V)
  rw [← O.embed_lift h₁ W,← O.embed_lift h₂ V,← h.cost_embed Y κ C u w]
  exact h.glint hy k _ (X.lift h₁ W) g
    ((X.toll_lift h₁ Y (Set.mem_Ioi.mp hs0).le W).trans_le hδ)

public theorem of_snapshots (hs : Snapshots e) :
    ∃ D, O.Film ⟨B, D⟩ := h.develop {
  list _ _ _ _ _ Y := h.shots hs (O.wants_true Y)
  sharp _ _ _ := h.shots hs O.wants_sharp
}

end Works
end Outer
end OAI.NumberTheory.BSD.C10
