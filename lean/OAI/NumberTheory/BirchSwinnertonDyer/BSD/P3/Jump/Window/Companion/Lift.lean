module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Collapse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.WittLift.WittLift

/-! # Lifting late to higher coefficients

* `scalar`: Witt action. Late ring is commutative; reduction kernel
  is nilpotent, and the range includes the low late scalar action
  by `lift_power` and perfectness. Hence the Witt universal property
  lifts the latter to an action here. This is our Teichmüller lifting.
* `time`: time events. Idempotents lift by taking powers, uniquely
  and continuously among idempotents by rank comparison.
* Depth. We first pay the loss up to p, using exactness inside each
  trench. Thus without loss by rooting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Topology CategoryTheory.Limits
open scoped RankMetric

namespace Window.Companion
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} {n : ℕ} (c : W.Companion n)


lemma comm {a b} (ha : a ∈ W.late) (hb : b ∈ W.late) : Commute a b :=
  (W.neutral ha).comm (W.neutral hb)

local instance : CommRing W.late :=
  { (inferInstance : Ring W.late) with
    mul_comm := fun a b => Subtype.ext (comm a.property b.property).eq }

def settle : W.late →+* End c.lo.room := c.rho.comp W.late.subtype

local instance : CommRing c.settle.range :=
  { (inferInstance : Ring c.settle.range) with
    mul_comm := by
      rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
      exact Subtype.ext (show (c.settle a) * _ = _ by rw [← map_mul,mul_comm,map_mul]; rfl) }

private lemma complete_of_power {R : Type*} [CommRing R] {I : Ideal R} {k : ℕ}
    (h : I^k = 0) : IsAdicComplete I R where
  haus' x hx := by simpa [SModEq.sub_mem,h] using hx k
  prec' f hf := by
    refine ⟨f k,fun i => ?_⟩
    rcases le_total i k with hi|hi
    · exact hf hi
    have e : f k = f i := by simpa [SModEq.sub_mem,h,sub_eq_zero] using hf hi
    rw [e]



lemma settle_nil : (RingHom.ker c.settle.rangeRestrict)^n = 0 := by
  let I := RingHom.ker c.settle.rangeRestrict
  have step (k : ℕ) :
      ∀ a ∈ I^k, ∀ x, a.val ❯ x ∈ layer W.room p k := by
    induction k with
    | zero => simp [layer_zero]
    | succ k ih =>
      rw [pow_succ]
      intro a ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro a ha b hb x
        have bz : c.rho b.val = 0 :=
          congrArg Subtype.val (RingHom.mem_ker.mp hb)
        obtain ⟨y,hy⟩ := c.drop_div (x := b.val ❯ x) (by rw [c.rho_links,bz,zero_act])
        obtain ⟨z,hz⟩ := mem_reach.mp (ih a ha y)
        exact mem_reach.mpr ⟨z,by
          rw [pow_succ',mul_act,hz,(Nat.cast_commute _ _).acts,hy]
          exact (mul_act ..).symm⟩
      · intro a b ha hb x
        simpa using Subobject.add_mem _ (ha x) (hb x)
  refine bot_unique (fun a ha => ?_)
  change a = 0
  refine Subtype.ext (act_ext fun x => ?_)
  simpa [layer_killed c.room_killed le_rfl] using step n a ha x


lemma has_scalar : ∃ t : AInf p →+* End W.room,
    (∀ a, t a ∈ W.late) ∧ ∀ a, c.rho (t a) = c.air.tune (AInf.red a) := by
  have hrange (a) : c.air.tune a ∈ c.settle.range := by
    obtain ⟨b,rfl⟩ := (phi n).surjective a
    rw [phi_nat,map_pow]
    obtain ⟨z,hz,e⟩ := c.lift_power (c.air.tune_late b)
    exact ⟨⟨z,hz⟩,e⟩
  have := complete_of_power c.settle_nil
  obtain ⟨g,hg⟩ := WittLift.existence (p := p) c.settle.rangeRestrict
    c.settle.rangeRestrict_surjective (c.air.tune.codRestrict _ hrange)
  refine ⟨W.late.subtype.comp (g.comp AInf.toWitt.toRingHom),
    fun a => (g _).property,fun a => ?_⟩
  rw [← AInf.constantCoeff_toWitt]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (AInf.toWitt a))

def scalar := c.has_scalar.choose

lemma scalar_late (a) : c.scalar a ∈ W.late := c.has_scalar.choose_spec.1 _

lemma rho_scalar (a) : c.rho (c.scalar a) = c.air.tune (AInf.red a) :=
  c.has_scalar.choose_spec.2 _

lemma rho_teich (a) : c.rho (c.scalar (AInf.teich a)) = c.air.tune a := by
  rw [rho_scalar,AInf.red_teich]

lemma scalar_neutral (a) : W.Neutral (c.scalar a) := W.neutral (c.scalar_late a)


lemma power_eq {a b} (h : Commute a b) (e : c.rho a = c.rho b) :
    a^(p^n : ℕ) = b^(p^n : ℕ) :=
  dist_le_zero.mp (by simpa [e] using c.power_bound h le_rfl)

lemma point_exists (B) :
    ∃ a ∈ W.late, IsIdempotentElem a ∧ c.rho a = c.air.time B := by
  obtain ⟨b,hb,e⟩ := c.lift_power (c.air.time_late B)
  have ee := c.air.time.idempotent B
  have ne : (p^n : ℕ) ≠ 0 := (pow_pos p.prop.pos _).ne'
  rw [ee.pow_eq ne] at e
  refine ⟨b^(p^n : ℕ),pow_mem hb _,?_,by rw [map_pow,e,ee.pow_eq ne]⟩
  rw [IsIdempotentElem,← (Commute.refl b).mul_pow]
  exact c.power_eq (comm (mul_mem hb hb) hb) (by rw [map_mul,e,ee.eq])

def point (B) := (c.point_exists B).choose

lemma point_late (B) : c.point B ∈ W.late := (c.point_exists B).choose_spec.1

lemma point_idem (B) : IsIdempotentElem (c.point B) := (c.point_exists B).choose_spec.2.1

lemma point_rho (B) : c.rho (c.point B) = c.air.time B :=
  (c.point_exists B).choose_spec.2.2


lemma point_eq {B a} (ha : a ∈ W.late) (hi : IsIdempotentElem a)
    (hr : c.rho a = c.air.time B) : c.point B = a := by
  have ne : (p^n : ℕ) ≠ 0 := (pow_pos p.prop.pos _).ne'
  simpa only [(c.point_idem B).pow_eq ne,hi.pow_eq ne] using
    c.power_eq (comm (c.point_late B) ha) ((c.point_rho B).trans hr.symm)

def time : Events ℝ (End W.room) where
  toFun := c.point
  not_measurable' h := c.point_eq (zero_mem _) .zero (by rw [map_zero,Events.not_measurable _ h])
  univ' := c.point_eq (one_mem _) .one (by rw [map_one,Events.univ])
  compl' h := c.point_eq (sub_mem (one_mem _) (c.point_late _))
    (c.point_idem _).one_sub (by rw [map_sub,map_one,c.point_rho,Events.compl _ h])
  inter' {s t} hs ht := by
    have hc := comm (c.point_late s) (c.point_late t)
    exact c.point_eq (mul_mem (c.point_late s) (c.point_late t))
      (by rw [IsIdempotentElem,mul_assoc,← mul_assoc (c.point t),hc.symm.eq,mul_assoc,
              (c.point_idem t).eq,←mul_assoc,(c.point_idem s).eq])
      (by rw [map_mul,c.point_rho,c.point_rho,Events.inter _ hs ht])


lemma time_late (B) : c.time B ∈ W.late := c.point_late B

lemma time_neutral (B) : W.Neutral (c.time B) := W.neutral (c.time_late B)

lemma rho_time (B) : c.rho (c.time B) = c.air.time B := c.point_rho B

lemma range : c.time (strip p) = 1 :=
  c.point_eq (one_mem _) .one (c.rho.map_one.trans c.air.time_range.symm)

lemma countable : c.time.IsCountablyAdditive := by
  have ne : (p^n : ℕ) ≠ 0 := (pow_pos p.prop.pos _).ne'
  intro B hb hm
  have ht := tendsto_iff_dist_tendsto_zero.mp (c.air.countable hb hm)
  have ht' := ht.const_mul (n:ℝ)
  rw [mul_zero] at ht'
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => ?_) ht')
  simpa only [(c.time.idempotent _).pow_eq ne,c.rho_time] using
    c.power_bound (c.time.commute (B i) (⋃ i, B i)) le_rfl


lemma central (a B) : Commute (c.scalar a) (c.time B) := comm (c.scalar_late _) (c.time_late _)

lemma trench_exact (t) :
    (W.trench t).push (p : End W.room).coeHom =
      W.trench t ⊓ kernelSubobject c.drop := by
  rw [← map_natCast (amp.const W.V),Window.trench,← amp.sub_push,c.tail_exact,
    amp.sub_inf,drop,← amp.cut_kernel]
  rfl

lemma trench_split {s t} (hle : s ≤ t) {x} (hx : x ∈ W.trench s)
    (hd : ap c.drop x ∈ c.lo.trench t) :
    ∃ y ∈ W.trench t, ∃ z ∈ W.trench s, x = y + (p : End W.room) ❯ z := by
  rw [← c.trench_drop,mem_push] at hd
  obtain ⟨y,hy,he⟩ := hd
  have hz : x - y ∈ (W.trench s).push (p : End W.room).coeHom := by
    rw [c.trench_exact,FM.mem_inf,mem_kernelSubobject,map_sub,he]
    exact ⟨Subobject.sub_mem _ hx (mem_of_le (W.trench_anti hle) hy),sub_self _⟩
  obtain ⟨z,hz,e⟩ := (mem_push ..).mp hz
  exact ⟨y,hy,z,hz,(eq_sub_iff_add_eq'.mp e).symm⟩


lemma trench_iterate {A} (ha : A ∈ W.late) {g} (hg : 0 ≤ g)
    (h : ∀ t, Sends (c.rho A) (c.lo.trench t) (c.lo.trench (t+g))) (k : ℕ) (d) :
    Sends (A^k) (W.trench d) (W.trench (d+k*g-n*g)) := by
  let F := fun t => W.trench (-t)
  have mono : Monotone F := fun _ _ h => W.trench_anti (neg_le_neg h)
  have step {r x} (hx : x ∈ W.trench r) :
      ∃ y ∈ W.trench (r+g), ∃ z ∈ W.trench r, A ❯ x = y + (p : End W.room) ❯ z := by
    refine c.trench_split (by linarith) (W.trench_late ha r hx) ?_
    rw [c.rho_links]
    exact h r (by rw [← c.trench_drop,mem_push];exact ⟨x,hx,rfl⟩)
  have hit := iterated_cost c.room_killed mono A (neg_nonpos.mpr hg)
    (fun {r x} hx => by simpa [F,add_comm] using step hx) k (-d)
  simpa [F,sub_eq_add_neg,add_comm] using hit


lemma depth_root (B : Set ℝ) {a : TiltInt p} {g} (hg : 0 ≤ g)
    (hd : ∀ x ∈ B, ↑(g * Real.exp x) ≤ Tilt.v a.val)
    {k : ℕ} (hk : k ≠ 0) (d) :
    Sends (c.scalar (AInf.teich (a^k)) * c.time B) (W.trench d)
      (W.trench (d+k*g-n*g)) := by
  rw [map_pow,map_pow,← (c.time.idempotent B).pow_eq hk,← (c.central ..).mul_pow]
  refine c.trench_iterate (mul_mem (c.scalar_late _) (c.time_late _)) hg
    (fun t x hx => ?_) k d
  rw [map_mul,rho_teich,rho_time,mul_act]
  exact c.air.depth a B hd t (FM.mem_inf.mpr ⟨act_mem_reach ..,
    c.lo.trench_late (c.air.time_late B) _ hx⟩)

lemma depth (a : TiltInt p) (B : Set ℝ) {g} (hg : 0 ≤ g)
    (hd : ∀ x ∈ B, ↑(g * Real.exp x) ≤ Tilt.v a.val)
    (d) :
    Sends (c.scalar (AInf.teich a) * c.time B) (W.trench d) (W.trench (d+g)) := by
  by_cases hz : a = 0
  · intro x; simp [hz]

  obtain ⟨v,hv⟩ := mark_exists hz
  refine sends_push.mpr (W.trench_close fun ε he => sends_push.mp ?_)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (n*g/ε) (prime_large p)
  let b := phi (-(j:ℤ)) a
  have eb : b ^ (p^j : ℕ) = a := by
    unfold b; rw [←phi_nat,←phi_add,add_neg_cancel,phi,zpow_zero];rfl
  have hp := pow_pos (prime_pos p) j
  rw [← eb]
  refine (c.depth_root B (div_nonneg hg hp.le) ?_ (pow_pos p.prop.pos j).ne' d).mono
    le_rfl (W.trench_anti ?_)
  · intro x hx
    rw [(hv.root j).val,WithTop.coe_le_coe,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (WithTop.coe_le_coe.mp ((hd x hx).trans hv.val.le)) hp.le

  · push_cast
    rw [mul_div_cancel₀ _ hp.ne',← mul_div_assoc]
    have hi : n*g/(p^j : ℝ) < ε :=
      (div_lt_iff₀' hp).mpr ((div_lt_iff₀ he).mp hj)
    linarith

lemma vanish (a B) (hd : ∀ x ∈ B, ↑(W.D * Real.exp x) ≤ Tilt.v a.val) :
    c.scalar (AInf.teich a) * c.time B = 0 := by
  have h := c.depth a B W.D_nonneg hd 0
  rw [W.trench_zero,zero_add,W.trench_D] at h
  exact act_ext fun x => by simpa using h (mem_top x)


lemma return_depth (hn : n = 1) (a B d) {t} (ht : t ≤ W.D)
    (hd : ∀ x ∈ B, Tilt.v a.val ≤ ↑((t-d)*Real.exp x)) :
    reach (c.time B) ⊓ (W.trench t).pull (c.scalar (AInf.teich a)).coeHom ≤ W.trench d := by
  rcases le_total d 0 with hd0|hd0
  · exact le_trans (by rw [W.trench_zero]; exact le_top) (W.trench_anti hd0)
  refine FM.le_iff.mpr fun {x} hx => ?_
  obtain ⟨hx,hz⟩ := FM.mem_inf.mp hx
  have he := (c.rho_links _).reach_mem hx
  rw [c.rho_time] at he
  have h : ap c.drop x ∈ c.lo.trench d := by
    refine mem_of_le (c.air.return_depth a B (by rwa [c.d_eq]) hd)
      (FM.mem_inf.mpr ⟨he,(mem_pull ..).mpr ?_⟩)
    change c.air.tune a ❯ ap c.drop x ∈ c.lo.trench t
    rw [← c.rho_teich, ← c.rho_links, ← c.trench_drop, mem_push]
    exact ⟨_,(mem_pull ..).mp hz,rfl⟩
  obtain ⟨y,hy,z,-,e⟩ := c.trench_split hd0 (by rw [W.trench_zero];exact mem_top _) h
  have hp := c.room_killed
  rw [hn, pow_one] at hp
  simpa [e,hp] using hy

end Window.Companion
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
