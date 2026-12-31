module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Backstage.OnAir.Horizon

/-!
# Period descent; proof of abstract Eye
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

variable (e : Edge J)

abbrev seed (B : Backstage G) (e : Edge J) (t : G.T) :=
  col (B.sendX e) (across (G.ins _) t)

include h in
lemma seedY (t) : seed B e t = col (B.sendY e) (across (G.ins _) t) :=
  funext fun _ => h.nom e _

lemma spinX (t) :
    col (B.sendX e) (h.spin _ t) = h.program.P.spin (B.paid e).x (seed B e t) :=
  map_mv _ _ _ (h.sendX e) _ _

lemma spinY (t) :
    col (B.sendY e) (h.spin _ t) = h.program.P.spin (B.paid e).y (seed B e t) := by
  rw [h.seedY]
  exact map_mv _ _ _ (h.sendY e) _ _

lemma turnX (t n) :
    h.program.P.Turn (B.paid e).x (seed B e t) n
      (across (G.pay e) (across (G.vx e) (h.u _ t n))) := by
  rw [h.paidX]
  exact (h.turn _ t n).send (h.sendX e)

lemma turnY (t n) :
    h.program.P.Turn (B.paid e).y (seed B e t) n
      (col (B.spend e) (across (G.vy e) (h.u _ t n))) := by
  rw [h.paidY,h.seedY]
  exact (h.turn _ t n).send (h.sendY e)

abbrev target := G.wx e ∘ₗ h.spin _ - G.wy e ∘ₗ h.spin _

structure Lands (t : G.T) (β : G.Y e) : Prop where
  eqn : pad (across (G.pay e) β) = h.target e t
  obs : β ∈ h.out e
  jets : ∀ k : ℕ, ∀ᶠ n in atTop,
    G.diff d e (h.u _ t n) (h.u _ t n) - β ∈ LinearMap.range (G.zx d e ^ k)

lemma lands (t) : ∃ β, h.Lands e t β := by
  obtain ⟨r,move,over⟩ := h.receives e
  have clear := over (h.spin _ t)
  rw [h.spinY] at clear
  have target :
      h.target e t =
        (d.display W.over).up (B.paid e).x (h.program.P.spin (B.paid e).x (seed B e t)) -
        G.wy e (h.spin _ t) := by
    rw [OnAir.target,LinearMap.sub_apply,LinearMap.comp_apply,h.wx,h.spinX]
    rfl
  let u n := G.diff d e (h.u _ t n) (h.u _ t n)
  have near (k : ℕ) : ∀ᶠ n in atTop, pad (across (G.pay e) (u n)) - h.target e t ∈
      ran (col ((B.paid e).x (Panel.depth p ^ k))) := by
    have lim := r.limit_paid h.sound (h.paid_inj e) clear (h.turnX e t) (h.turnY e t)
      (fun n => move _) k
    simpa only [u,Pilot.diff,map_sub,h.paid_r,target] using lim
  obtain ⟨β,eqn,lim⟩ := (h.pay e).limit (h.paid_sep e) (h.target e t) u near
  refine ⟨β,eqn,r.obs h.sound clear (eqn.trans target),fun k => ?_⟩
  exact (limit_fast d lim k).mono fun _ => (h.fireX e).pow_range d k

lemma period : ∃ β : G.T →ₗ[R] G.Y e, ∀ t, h.Lands e t (β t) := by
  choose b ok using h.lands e
  have top (t i) : G.pay e (b t i) = h.target e t (.inl i) :=
    congrFun (ok t).eqn (.inl i)
  have inj : Function.Injective (G.pay e) := (h.pay e).inj
  refine ⟨⟨⟨b,fun t u => ?_⟩,fun a t => ?_⟩,ok⟩
  · funext i; apply inj; rw [Pi.add_apply,map_add,top,top,top,map_add]; rfl
  · funext i
    change b (a • t) i = a • b t i
    apply inj
    rw [map_smul,top,top,map_smul]; rfl

include h in
theorem eye : G.Eye d := by
  choose β ok using h.period
  refine ⟨⟨h.noise,h.out,β,h.spin,h.u⟩,?_⟩
  exact {
    vertex := h.vertex
    root := h.root
    leaf := h.leaf
    tate_vertex := h.tate_vertex
    tate_edge := fun t e => h.tate_edge e t
    crossed := h.crossed
    valid := h.valid
    low := h.low
    shut := h.shut
    obs := fun e t => (ok e t).obs
    proj := h.proj
    period := fun e t => (ok e t).eqn.symm
    growth := h.growth
    deep := h.deep
    jets := fun e t => (ok e t).jets
    nominal := h.nominal
    separate := h.separate
    horizontal := h.horizontal
  }

end Backstage.OnAir

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
