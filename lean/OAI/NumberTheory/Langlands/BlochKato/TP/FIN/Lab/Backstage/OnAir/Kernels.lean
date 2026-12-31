module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Relight

/-!
# Kernel construction and static properties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local Filter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [Ring R] {K : Kit p ι} {J : Finset ℕ} (G : Pilot R K J)

namespace Backstage.OnAir

variable {G} {B : Backstage G} {d : Panel p} {W : K.Wing}
variable (h : B.OnAir d W)

def noise (x) : Submodule R (G.X x) where
  __ := (d.display K).kernel (B.vertex x)
  smul_mem' r _ m := (h.fire x).lines.kernel_smul m r

def out (e) : Submodule R (G.Y e) where
  __ := ((d.display K).obs (B.paid e)).comap (across (G.pay e)).toAddMonoidHom
  smul_mem' r v m := by
    change across (G.pay e) (r • v) ∈ (d.display K).obs (B.paid e)
    rw [map_smul]
    exact (h.lineX e).obs_smul (h.lineY e) m r

include h

lemma good : (d.display K).Good := d.good h.sound.under.toBasic h.sound.under.toDecodes

lemma mem_out (e v) :
    v ∈ h.out e ↔ across (G.pay e) v ∈ (d.display K).obs (B.paid e) := Iff.rfl

lemma vertex (x a) : G.v0 d x a ∈ h.noise x := by
  rw [Pilot.v0,(h.fire x).restore]
  exact h.good.contains _ (mem_ran _ _)

lemma tate_vertex (t : K.Tate) (x) :
    h.noise x ≤ LinearMap.range (G.v0 d x) := by
  intro v hv
  obtain ⟨a,rfl⟩ := (h.good.kernel_tate (B.vertex x) (d.tate t)).le hv
  exact ⟨a,(h.fire x).restore d K a⟩

lemma low (x a) : Gauge.low p (G.z d x) (d.bass K.w) a ∈ h.noise x := by
  rw [Pilot.z,(h.fire x).fast]
  exact h.good.kernel_pow _ (d.bass_low K.w)
    (low_range d (h.fire x).lines LinearMap.id _ (fun _ => rfl) _ a)

lemma shut (x) : (G.g x).Shut (h.noise x) := by
  have fast := h.fast x
  rw [(h.fire x).fast] at fast
  intro v hv
  choose u ok near using fun n : ℕ => hv n
  refine vertex_closed d K (h.stable x) (h.fire x).lines
    (h.complete x) (h.sep x) fast ?_ ok
  intro i k
  filter_upwards [eventually_ge_atTop k.toNat] with n ge
  rw [← neg_sub]
  exact neg_mem ((G.gauge x).ball_mono (by omega : k ≤ n) ((Gauge.pi_ball ..).mp (near n) i))

variable (e : Edge J)

lemma crossed : h.out e ≤ LinearMap.range (G.r d e) := by
  intro a ha
  obtain ⟨v,rfl⟩ := (h.good.cross_eq (B.root e)).le
    (h.good.cross_reflect (v := a) (h.pay e) (((h.mem_out ..).mp ha).2))
  exact ⟨v,(h.fireX e).next d K v⟩

lemma paid_r (v) :
    across (G.pay e) (G.r d e v) =
      (d.display K).up (B.paid e).x (across (G.pay e) v) := by
  rw [Pilot.r,(h.fireX e).next]
  exact map_mv _ _ _ (h.pay e).sync _ v

lemma root (a) : G.r0 d e a ∈ h.out e := by
  rw [Pilot.r0,LinearMap.comp_apply,(h.fireX e).restore,h.mem_out,h.paid_r]
  exact h.good.root_obs _ (Scope.kernel_send (h.pay e).sync
    (h.good.contains _ (mem_ran _ _)))

lemma leaf (b) : G.t0 d e b ∈ h.out e := by
  obtain ⟨r,ok,_⟩ := h.receives e
  rw [Pilot.t0,LinearMap.comp_apply,(h.fireY e).restore,h.mem_out]
  exact r.link.leaf_obs h.good (ok _)
    (Scope.kernel_send (h.spend e) (h.good.contains _ (mem_ran _ _)))

lemma tate_edge (t : K.Tate) :
    h.out e ≤ LinearMap.range (G.r0 d e) ⊔ LinearMap.range (G.t0 d e) := by
  obtain ⟨r,ok,_⟩ := h.receives e
  intro v hv
  obtain ⟨a,b,hv⟩ := r.link.tate_sum h.good (d.tate t)
    (h.pay e) (h.spend e) (h.spend_deep e) (G.move e) ok v hv
  refine Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,?_⟩
  simpa only [Pilot.r0,Pilot.t0,Pilot.r,LinearMap.comp_apply,
    (h.fireX e).next,(h.fireX e).restore,(h.fireY e).restore] using hv

lemma paidX (a : G.X e.x) :
    across (G.pay e) (across (G.vx e) a) =
      col (B.sendX e) (col (B.lift _) a) :=
  funext fun _ => h.squareX e _

lemma paidY (b : G.X e.y) :
    col (B.spend e) (across (G.vy e) b) =
      col (B.sendY e) (col (B.lift _) b) :=
  funext fun _ => h.squareY e _

lemma valid : ∀ a ∈ h.noise e.x, ∀ b ∈ h.noise e.y, G.diff d e a b ∈ h.out e := by
  intro a ha b hb
  obtain ⟨r,ok,_⟩ := h.receives e
  rw [Pilot.diff,h.mem_out,map_sub,h.paid_r,h.paidX]
  apply sub_mem
  · apply r.link.leaf_obs h.good (ok _)
    rw [h.paidY]
    exact Scope.kernel_send (h.sendY e) (Scope.kernel_send (h.lift _).sync hb)
  · exact h.good.root_obs _ (Scope.kernel_send (h.sendX e)
      (Scope.kernel_send (h.lift _).sync ha))

end Backstage.OnAir

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
