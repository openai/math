module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Backstage.OnAir.Concert

/-!
# The horizontal equation and nominal readings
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

abbrev read (B : Backstage G) (d : Panel p) {x} (a : G.X x) : ι → G.U x :=
  mv (B.normal x) (d.display K).low.D (col (B.lift x) a)

lemma criterion (x t n) (a : G.X x) :
    a - h.u x t n ∈ h.noise x ↔ ∀ i : K.Pos,
      read B d a i - G.ins x ((p ^ W.L : ℕ) • t i)
        ∈ ran (B.normal x (d.low ^ short K i)) := by
  simp_rw [map_nsmul]
  refine Iff.trans ?_ ((h.turn x t n).criterion h.sound (col (B.lift x) a))
  rw [← map_sub]
  exact ⟨fun ok => Scope.kernel_send (h.lift _).sync ok,
    fun ok => h.good.kernel_reflect (h.lift _) ok⟩

lemma nominal (x t n) : h.u x t n - h.u x t 0 ∈ h.noise x := by
  rw [h.criterion,← h.criterion x t n,sub_self]
  exact zero_mem _

include h in
lemma consensus (i : K.Pos) : B.Accord d (short K i) :=
  h.accord _ (by have := i.2; unfold short; omega)
    (h.good.bound i)

lemma separate (t t') (e : ∀ x, h.u x t 0 - h.u x t' 0 ∈ h.noise x) : t = t' := by
  funext i
  obtain ⟨x⟩ := h.nonempty
  have a := (h.criterion ..).mp (h.nominal x t 0) i
  have b := (h.criterion ..).mp (e x) i
  have := sub_mem b a
  rw [sub_sub_sub_cancel_left] at this
  exact (h.invert _).1 ((h.consensus i).1 x _ _ this)

abbrev Pulp (G : Pilot R K J) (d : Panel p) (e : Edge J) (b c : G.Y e) :=
  Gauge.low p (G.zx d e) (d.bass K.w) b +
    Gauge.low p (G.zy d e) (d.bass K.w) c

include h in
lemma pulp_lo (e b c) :
    across (G.pay e) (Pulp G d e b c) ∈ (d.display K).lo (B.paid e) := by
  rw [Pulp,map_add]
  apply h.good.lo_pow _ (d.bass_low K.w)
  apply AddSubgroup.add_mem_sup
  · rw [Pilot.zx,(h.fireX e).fast]
    exact low_range d (h.lineX e) _ _ ((h.pay e).sync _) _ _
  · apply low_range d (h.lineY e)
    intro v
    rw [h.second,d.ignite_beat]

lemma agree (e : Edge J) {a : G.X e.x} {t : G.X e.y} {b c}
    (o : G.diff d e a t + Pulp G d e b c ∈ h.out e) (i : ι) :
    B.Joint d (short K i) e (read B d a i) (read B d t i) := by
  obtain ⟨r,ok,_⟩ := h.receives e
  rw [h.mem_out,map_add,Pilot.diff,map_sub,h.paid_r,h.paidX] at o
  have low := ((d.display K).lo (B.paid e)).sub_mem o.1 (h.pulp_lo e b c)
  rw [add_sub_cancel_right] at low
  have clear := ok (across (G.vy e) t)
  rw [h.paidY] at clear
  have := r.link.agree h.good clear low i
  rw [← map_mv _ _ _ (h.sendX e),← map_mv _ _ _ (h.sendY e)] at this
  exact this

lemma horizontal (a : ∀ x, G.X x) (b c : ∀ e, G.Y e)
    (o : ∀ e, G.diff d e (a _) (a _) + Pulp G d e (b e) (c e) ∈ h.out e) :
    ∃ t, ∀ x, a x - h.u x t 0 ∈ h.noise x := by
  choose s hs using fun i : K.Pos =>
    (h.consensus i).2 (fun x => read B d (a x) i) (fun e => h.agree e (o e) i)
  choose t ht using fun i => (h.invert W.L).2 (s i)
  refine ⟨t,fun x => (h.criterion ..).mpr fun i => ?_⟩
  dsimp only at ht
  rw [ht i]
  exact hs i x

end Backstage.OnAir

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
