module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Triples
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-! # Kinematics in subpower families

Subpower control under the `Reg` conditions. In particular:

* `Step.Reg.bd_of_proj`: control a spacetime displacement by two label
  projections.
* Bounds for `back`, and on (affine) times given bounds on final labels and
  on the result of `back`.
* `Triple.Reg`: bounds on displacement matrices.
* `Clear.collision`: rows at admissible gate give regular collisions.

Fixed good kinematic data are of course regular (`Ok.reg` lemmas).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {K : Scale} {a : ℝ}

open Scale.Bd (pi coord cons)

private lemma vec3 {E : Type*} [NormedAddCommGroup E] {x y z : ℋ E}
    (hx : K.Bd a x) (hy : K.Bd a y) (hz : K.Bd a z) :
    K.Bd a ![x, y, z] :=
  hx.vecCons (hy.vecCons hz.singleton)

namespace Label

lemma Ok.reg (K : Scale) {L : Label} (h : L.Ok) : Reg K L where
  ok := Ev.all h
  freq := K.const_mag h.freq_ne

namespace Reg

variable {L : ℋ Label} (h : Reg K L)
include h

lemma rows : K.Bd 0 L.rows :=
  (K.const_bd (1 : ℝ)).mono_left (h.ok.mono fun e => e.2.norm_le.trans (le_abs_self _))
lemma e₁ : K.Bd 0 L.e₁ := coord h.rows 0
lemma e₂ : K.Bd 0 L.e₂ := coord h.rows 1
lemma dir : K.Bd 0 L.dir := coord h.rows 2

lemma cov : K.Mag 0 L.cov where
  left := cons h.freq.1.neg ((h.freq.1.smul h.dir).mono (by norm_num))
  right := h.freq.2.neg.mono_left (Ev.all (norm_le_pi_norm L.cov 0))

lemma ray : K.Mag 0 L.ray where
  left := cons h.freq.1 ((h.freq.1.smul h.dir).mono (by norm_num))
  right := h.freq.2.mono_left (Ev.all (norm_le_pi_norm L.ray 0))

lemma proj : K.Bd 0 L.proj :=
  vec3 (cons .zero h.e₁) (cons .zero h.e₂) h.cov.1

lemma lift : K.Bd 0 L.lift :=
  (vec3 (cons .zero h.e₁) (cons .zero h.e₂)
    (cons .zero ((h.freq.2.inv.smul h.dir).mono (by norm_num)))).tp

lemma rayAt {y : ℋ (X 3)} {t : ℋ ℝ} (hy : K.Bd a y) (ht : K.Bd a t) :
    K.Bd a (L.rayAt y t) :=
  (h.lift.mv₀ hy).add ((ht.smul h.ray.1).mono (add_zero _).le)

lemma bil_cov {M : ℋ Label} (g : Reg K M) (hs : K.Lo 0 (L.dir - M.dir)) :
    K.Lo 0 ((mink 3).bil L.cov M.cov) := by
  have he := hs.len
  have ha := ((h.freq.mul g.freq).div (K.const_mag (by norm_num : (2 : ℝ) ≠ 0))).2
  apply Scale.Lo.congr ((ha.neg.mul (he.pow 2)).mono (by norm_num))
  evt [h.ok, g.ok] with hL hM
  exact (hL.bil_cov hM).symm

end Reg
end Label

namespace Tx

lemma Ok.reg (K : Scale) {m : Tx} (h : m.Ok) : Reg K m :=
  ⟨Ev.all h, K.const_bd _, K.const_bd _, K.const_bd _⟩

namespace Reg
variable {m : ℋ Tx} (h : Reg K m) {x : ℋ (X 3)}
include h

lemma det : K.Lo 0 m.A.det :=
  h.inverse.det_lo (h.ok.mono fun e => e.det_ne)

lemma go (hx : K.Bd a x) (ha : 0 ≤ a := by exact le_rfl) : K.Bd a (m.go x) :=
  (h.linear.mv₀ hx).add (h.offset.mono ha)

lemma back (hx : K.Bd a x) (ha : 0 ≤ a := by exact le_rfl) : K.Bd a (m.back x) :=
  h.inverse.mv₀ (hx.sub (h.offset.mono ha))

end Reg
end Tx

namespace Collision

variable {n : ℕ}

lemma Ok.reg (K : Scale) {P : Collision n} (h : P.Ok) : Reg K P where
  ok := Ev.all h
  freq i := K.const_mag (h.atLeg i).freq_ne
  sep _ _ hij := (K.const_mag (sub_ne_zero.mpr (h.dir_ne hij))).2

namespace Reg

variable {P : ℋ (Collision n)} (h : Reg K P)
include h

lemma atLeg (i) : Label.Reg K (P.atLeg i) :=
  ⟨h.ok.mono (fun e => e.atLeg _), h.freq i⟩

lemma out : Label.Reg K P.out := h.atLeg none
lemma leaf (i) : Label.Reg K (P.leaf i) := h.atLeg (some i)

end Reg

end Collision

namespace Far
namespace Step

lemma Ok.reg (K : Scale) {s : Step} (h : s.Ok) : Reg K s :=
  ⟨h.minus.reg _, h.plus.reg _, (K.const_mag (sub_ne_zero.mpr h.2.2)).2⟩

namespace Reg
variable {s : ℋ Step} (h : Reg K s)
include h

lemma ok : Ev s.Ok := by
  evt [h.minus.ok, h.plus.ok, h.sep.ne_zero] with hm hp hs
  exact ⟨hm, hp, sub_ne_zero.mp hs⟩

lemma swap : Reg K s.swap :=
  ⟨h.plus, h.minus, h.sep.neg.congr (Ev.all (neg_sub ..))⟩

lemma A : K.Bd 0 s.A :=
  h.minus.proj.mm₀ h.plus.lift

lemma v_last : K.Lo 0 (s.v 2) :=
  (h.minus.bil_cov h.plus h.sep).congr (Ev.all s.v_two.symm)

lemma v : K.Mag 0 s.v :=
  ⟨h.minus.proj.mv₀ h.plus.ray.1, h.v_last.mono_left (Ev.all (norm_le_pi_norm ..))⟩

lemma back {y : ℋ (X 3)} {t : ℋ ℝ} (hy : K.Bd a y) (ht : K.Bd a t) :
    K.Bd a (s.back y t) :=
  h.minus.proj.mv₀ (h.plus.rayAt hy ht)

lemma time {y : ℋ (X 3)} {t : ℋ ℝ} (hy : K.Bd a y) (hb : K.Bd a (s.back y t)) :
    K.Bd a t := by
  apply ((coord (hb.sub (h.A.mv₀ hy)) 2).div h.v_last).mono (sub_zero a).le |>.congr
  evt [h.v_last.ne_zero] with hv
  rw [back_eq, add_sub_cancel_left]
  exact mul_div_cancel_right₀ _ hv

lemma bd_of_proj {x : ℋ (X 4)}
    (hm : K.Bd a (s.minus.proj.mv x)) (hp : K.Bd a (s.plus.proj.mv x)) :
    K.Bd a x := by
  have ht : K.Bd a (x 0 / s.plus.freq) := by
    apply h.time hp
    apply hm.congr
    evt [h.plus.ok] with e
    rw [Step.back, e.rayAt_proj]
  exact (h.plus.rayAt hp ht).congr (h.plus.ok.mono fun e => e.rayAt_proj _)

end Reg
end Step

namespace Triple

lemma Ok.reg (K : Scale) {T : Triple} (h : T.Ok) : Reg K T :=
  ⟨h.p.reg _, h.q.reg _, h.r.reg _, h.pq.reg _, h.qr.reg _, (K.const_mag h.det_ne).2⟩

namespace Reg
variable {T : ℋ Triple} (h : Reg K T)
include h

lemma ok : Ev T.Ok := by
  evt [h.p.ok, h.q.ok, h.r.ok, h.pq.ok, h.qr.ok, h.det.ne_zero] with hp hq hr hpq hqr hd
  exact ⟨hp, hq, hr, hpq, hqr, hd⟩

lemma pqA : K.Bd 0 T.pqA :=
  h.p.A.mm₀ h.pq.inverse

lemma qrA : K.Bd 0 T.qrA :=
  h.q.A.mm₀ h.qr.inverse

lemma A : K.Bd 0 T.A :=
  h.pqA.mm₀ (h.qrA.mm₀ h.r.A)

lemma B : K.Bd 0 T.B :=
  (vec3 h.p.v.1 (h.pqA.mv₀ h.q.v.1) (h.pqA.mv₀ (h.qrA.mv₀ h.r.v.1))).tp

lemma invB : K.Bd 0 T.B.inv :=
  h.B.mat_inv₀ h.det

lemma back {y t : ℋ (X 3)} (hy : K.Bd a y) (ht : K.Bd a t) (ha : 0 ≤ a := by exact le_rfl) :
    K.Bd a (T.back y t) :=
  h.p.back (h.pq.back (h.q.back
    (h.qr.back (h.r.back hy (coord ht 2)) ha) (coord ht 1)) ha) (coord ht 0)

lemma time {y t : ℋ (X 3)} (hy : K.Bd a y) (hb : K.Bd a (T.back y t))
    (ha : 0 ≤ a := by exact le_rfl) : K.Bd a t := by
  apply (h.invB.mv₀ (hb.sub (h.back hy .zero ha))).congr
  evt [h.det.ne_zero] with he
  rw [back_eq _ y t, back_eq _ y 0, Mat.mv_zero, add_zero, add_sub_add_left_eq_sub,
    add_sub_cancel_left, Mat.inv_mv_mv he]

lemma adjust {y : ℋ (X 3)} (hy : K.Bd a y) : K.Bd a (T.adjust y) :=
  (h.invB.mv₀ (h.A.mv₀ hy)).neg

lemma dr : K.Bd 0 T.dr := by
  unfold Triple.dr
  refine .tp (pi fun i => h.r.plus.rayAt ?_ ?_)
  · exact K.const_bd _
  · exact (h.adjust (K.const_bd _)).coord _

lemma dq : K.Bd 0 T.dq := by
  unfold Triple.dq
  refine .tp (pi fun i => h.q.plus.rayAt ?_ ?_)
  · exact h.qr.inverse.mv₀ (h.r.minus.proj.mv₀ (h.dr.tp.coord i))
  · exact (h.adjust (K.const_bd _)).coord _

lemma dp : K.Bd 0 T.dp := by
  unfold Triple.dp
  refine .tp (pi fun i => h.p.plus.rayAt ?_ ?_)
  · exact h.pq.inverse.mv₀ (h.q.minus.proj.mv₀ (h.dq.tp.coord i))
  · exact (h.adjust (K.const_bd _)).coord _

end Reg
end Triple

namespace Clear
variable {c : ℋ Recipe} {ins outs : ℋ (Finset Addr)} {L : ℋ (Addr → Label)}
  (h : Clear K c ins outs L)
include h
open Finset

lemma label {u : ℋ Addr} (hu : Ev (u ∈ ins ∪ outs)) : Label.Reg K (L u) where
  ok := by evt [hu, h.ok] with hu e; exact e _ hu
  freq := h.freq u hu

lemma step {u v : ℋ Addr} (hu : Ev (u ∈ ins)) (hv : Ev (v ∈ outs)) :
    Step.Reg K ⟨L u, L v⟩ := by
  have h₁ : Ev (u ∈ ins ∪ outs) := hu.mono fun e => mem_union_left _ e
  have h₂ : Ev (v ∈ ins ∪ outs) := hv.mono fun e => mem_union_right _ e
  have h₃ : Ev (u ≠ v) := by
    evt [hu, hv, h.wf] with hu hv e
    exact ne_of_mem_of_not_mem hu (disjoint_right.mp e.disjoint hv)
  exact ⟨h.label h₁, h.label h₂, h.sep _ _ (h₁.and (h₂.and h₃))⟩

lemma dir_inj : Ev (∀ u v, u ∈ ins ∪ outs ∧ v ∈ ins ∪ outs ∧ u ≠ v →
    (L u).dir ≠ (L v).dir) := by
  rw [Ev.forall_iff]
  intro u
  rw [Ev.forall_iff]
  intro v
  rw [Ev.imp_iff]
  exact fun huv => (h.sep u v huv).ne_zero.mono fun e => sub_ne_zero.mp e

lemma collisions_ok : Ev (∀ i ∈ c.keys, ((c.row i).collision L).Ok) := by
  evt [h.dir_inj, h.wf, h.ok, h.resonant] with hi hw ho hr
  intro i hi'
  have e := hw.row i hi'
  have el : ∀ j, (c.row i).leaf j ∈ ins ∪ outs := fun j => mem_union_left _ (e.in_mem j)
  have eo : (c.row i).out ∈ ins ∪ outs := mem_union_right _ e.out_mem
  refine ⟨e.arity, fun j => ho _ (el j), ho _ eo, ?_, ?_, hr i hi'⟩
  · intro j j' hj
    apply e.inj
    by_contra hh
    exact hi _ _ ⟨el j, el j', hh⟩ hj
  · intro j
    exact hi _ _ ⟨el j, eo,
      ne_of_mem_of_not_mem (e.in_mem j) (disjoint_right.mp hw.disjoint e.out_mem)⟩

lemma collision {n : ℕ} {leaf : ℋ (Fin n → Addr)} {out i : ℋ Addr}
    (hi : Ev (i ∈ c.keys)) (he : Ev (c.row i = ⟨n, leaf, out⟩)) :
    Collision.Reg K ⟨fun j => L (leaf j), L out⟩ := by
  have hok : Ev (Collision.mk (fun j => L (leaf j)) (L out)).Ok := by
    evt [h.collisions_ok, hi, he] with hc hi he
    have e := hc i hi
    rw [he] at e
    exact e
  have hm : Ev (∀ j : RayId n, j.elim out leaf ∈ ins ∪ outs) := by
    evt [h.wf, hi, he] with hw hi he
    have e := hw.row i hi
    rw [he] at e
    exact Option.rec (mem_union_right _ e.out_mem) (fun j => mem_union_left _ (e.in_mem j))
  have eq (j : RayId n) [Cur] :
      (Collision.mk (fun j => L (leaf j)) (L out)).atLeg j = L (j.elim out leaf) := by
    cases j <;> rfl
  refine ⟨hok, ?_, ?_⟩
  · intro j
    simp only [eq]
    exact h.freq _ (hm.mono fun e => e j)
  · intro j j' hj
    simp only [eq]
    apply h.sep
    evt [hok, hm]
    refine ⟨hm j, hm j', ?_⟩
    have hne := hok.dir_ne hj
    rw [eq, eq] at hne
    exact ne_of_apply_ne (fun u => (L u).dir) hne

end Clear
end Far

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
