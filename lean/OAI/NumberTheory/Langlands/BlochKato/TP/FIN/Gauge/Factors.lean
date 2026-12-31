module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Gauge.Weight

/-!
Products of low and high factors in the phase-power operator `z`.
Low factors `z - p*c`, high factors `z^k - p`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

namespace Gauge

open Function

variable {R : Type} [Ring R] {X Y : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

def low (p : ℕ) (z : Module.End R X) : List ℕ → Module.End R X
  | [] => 1
  | c :: l => (z - (p*c) • 1) * low p z l

def high (p : ℕ) (z : Module.End R X) : List ℕ → Module.End R X
  | [] => 1
  | k :: l => (z^k - p • 1) * high p z l

variable {p : ℕ} {A : Gauge R p X} {z : Module.End R X}


lemma Gain.pow_one (h : A.Gain A 1 z) (n : ℕ) : A.Gain A n (z^n) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero]
    exact A.iso_id.gain
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    exact ih.comp h

lemma gain_pn (A : Gauge R p X) (n : ℕ) :
    A.Gain A 1 ((p*n) • (1 : Module.End R X)) := by
  intro x hx
  change (p*n) • x ∈ _
  rw [mul_smul, ← A.scale_one, scale_mem_ball_iff, sub_self, ball_zero]
  exact A.unit.toAddSubmonoid.nsmul_mem hx n

lemma IsoBall.sub {B : Gauge R p Y} {f g : X →ₗ[R] Y}
    (h : A.IsoBall B f) (k : A.Gain B 1 g) :
    A.IsoBall B (f-g) := by
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := A.cover x
    rw [← A.scale_nat, scale_mem_unit_iff] at hn
    induction n with
    | zero => simpa [ball_zero] using hn
    | succ n ih =>
      apply ih
      rw [← h.ball]
      rw [← ball_zero] at hx
      rw [show f x = (f-g) x + g x by simp]
      exact Submodule.add_mem _ (B.ball_mono (by omega) hx) (B.ball_mono (by omega) (k.ball hn))
  · intro hx
    rw [← ball_zero]
    exact (h.gain.sub (k.mono (by decide))) hx


lemma low_nil : low p z [] = 1 := by rw [low]
lemma low_cons (l c) : low p z (c::l) = (z - (p*c) • 1) * low p z l := by rw [low]
lemma high_nil : high p z [] = 1 := by rw [high]
lemma high_cons (l k) : high p z (k::l) = (z^k - p • 1) * high p z l := by rw [high]

lemma low_iso (h : A.IsoBall A z) (l) : A.IsoBall A (low p z l) := by
  induction l with
  | nil => rw [low_nil]; exact A.iso_id
  | cons c l ih =>
    rw [low_cons]
    exact (h.sub (A.gain_pn c)).comp ih

lemma high_iso (h : A.IsoBall A z) (l) : A.IsoBall A (high p z l) := by
  have hp := A.gain_pn 1
  rw [mul_one] at hp
  induction l with
  | nil => rw [high_nil]; exact A.iso_id
  | cons k l ih =>
    rw [high_cons]
    exact ((h.pow k).sub hp).comp ih

lemma low_comm (p : ℕ) {w : Module.End R Y}
    (f : X →ₗ[R] Y) (h : ∀ x, f (z x) = w (f x)) (l x) :
    f (low p z l x) = low p w l (f x) := by
  induction l with
  | nil => rw [low_nil,low_nil]; rfl
  | cons c l ih =>
    rw [low_cons, low_cons, Module.End.mul_apply, Module.End.mul_apply]
    change f (z _ - (p*c) • _) = w _ - (p*c) • _
    simp only [Module.End.one_apply]
    rw [map_sub,h,map_nsmul,ih]


lemma high_comm (p : ℕ) {w : Module.End R Y}
    (f : X →ₗ[R] Y) (h : ∀ x, f (z x) = w (f x)) (l x) :
    f (high p z l x) = high p w l (f x) := by
  have hw (k : ℕ) (v) : f ((z^k) v) = (w^k) (f v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]
  induction l with
  | nil => rw [high_nil,high_nil]; rfl
  | cons k l ih =>
    rw [high_cons, high_cons, Module.End.mul_apply, Module.End.mul_apply]
    change f ((z^k) _ - p • _) = (w^k) _ - p • _
    simp only [Module.End.one_apply]
    rw [map_sub,hw,map_nsmul,ih]

/-- Disk high factors are invertible with controlled loss. -/
lemma high_inv (h : A.Gain A 1 z) (sa : A.Sep) (ha : A.Complete)
    (l : List ℕ) (hl : ∀ k ∈ l, 2 ≤ k) :
    Bijective (high p z l) ∧
    ∀ x i, high p z l x ∈ A.ball i ↔ x ∈ A.ball (i-l.length) := by
  induction l with
  | nil =>
    rw [high_nil]
    refine ⟨bijective_id, ?_⟩
    simp
  | cons k l ih =>
    obtain ⟨hb, hm⟩ := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    have hk := hl k List.mem_cons_self
    let g := (A.scale (-1)).toLinearMap ∘ₗ z^k

    obtain ⟨b,iso⟩ := neumann sa ha g
      (((A.gain_scale _).comp (h.pow_one k)).mono (by omega))
    let q := (LinearMap.id : Module.End R X) - g
    have e (x) : high p z (k::l) x = -A.scale 1 (q (high p z l x)) := by
      rw [high_cons,Module.End.mul_apply]
      change (z^k) _ - p • high p z l x =
        - A.scale 1 (high p z l x - A.scale (-1) ((z^k) _))
      rw [map_sub,scale_right,neg_sub,scale_one]
    constructor
    · have he : ⇑(high p z (k::l)) = Neg.neg ∘ A.scale 1 ∘ q ∘ high p z l := funext e
      rw [he]
      exact (neg_involutive.bijective).comp ((A.scale 1).bijective.comp (b.comp hb))
    · intro x i
      rw [e, Submodule.neg_mem_iff, scale_mem_ball_iff]
      have iso' : A.IsoBall A q := iso
      rw [iso'.ball,hm,List.length_cons, Nat.cast_add,Nat.cast_one,
        show i-1-l.length = i-(l.length + 1) by omega]



private lemma mod_step (c : ℕ) {x}
    (hx : x ∈ (A.weight z).unit) :
    ∃ y ∈ A.unit, ∃ v ∈ (A.weight z).ball (-1), x = y + (z v - (p*c) • v) := by
  let d : Module.End R X := z - (p*c) • 1
  change ∃ y ∈ A.unit, ∃ v ∈ _, x = y + d v
  refine A.weight_induction z hx ?_ ?_
  · intro k x hx
    induction k with
    | zero =>
      exact ⟨_, hx, 0, Submodule.zero_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨y,hy,v,hv,h⟩ := ih
      let w := (A.weight z).scale (-1) (((A.beta z)^k) x)
      have hw : w ∈ (A.weight z).ball (-1) := by
        rw [scale_mem_ball_iff,sub_self,ball_zero]
        exact A.beta_mem z _ hx
      refine ⟨c • y,A.unit.toAddSubmonoid.nsmul_mem hy _, w+c • v,
        Submodule.add_mem _ hw (Submodule.toAddSubmonoid _ |>.nsmul_mem hv _),?_⟩
      have e : ((A.beta z)^(k+1)) x = z w := by
        rw [pow_succ', Module.End.mul_apply,beta_apply]
        exact (map_scale (A.weight z) A (-1) z _).symm
      have hw' : p • w = y + d v := by
        rw [← h, ← (A.weight z).scale_one]
        exact scale_right _ _ _
      rw [e,map_add,map_nsmul,add_left_comm,←smul_add,← hw']
      change z w = z w - (p*c) • w + _
      rw [←mul_smul,mul_comm,sub_add_cancel]

  · rintro _ _ ⟨y,hy,v,hv,rfl⟩ ⟨y',hy',v',hv',rfl⟩
    exact ⟨_, Submodule.add_mem _ hy hy', _, Submodule.add_mem _ hv hv',
      by rw [map_add, add_add_add_comm]⟩

lemma mod_low (hz : A.IsoBall A z) (l) {k x} (hx : x ∈ (A.weight z).ball k) :
    ∃ y ∈ A.ball (k-l.length), ∃ v ∈ (A.weight z).ball (k-l.length), x = y + low p z l v := by
  induction l generalizing k x with
  | nil =>
    simpa only [List.length_nil,Nat.cast_zero,sub_zero] using
      (show ∃ y ∈ A.ball k, ∃ v ∈ (A.weight z).ball k, x = y + low p z [] v from
        ⟨_, Submodule.zero_mem _, _,hx, by simp [low_nil]⟩)
  | cons c l ih =>
    let d : Module.End R X := z - (p*c) • 1
    obtain ⟨y,hy,v,hv,e⟩ := mod_step c ((mem_ball _ _).mp hx)
    change _ = y + d v at e
    have hw : A.scale k v ∈ (A.weight z).ball (k-1) := by
      rw [scale_indep _ (A.weight z), scale_mem_ball_iff, show k-1-k = -1 by omega]
      exact hv
    obtain ⟨y',hy',w,hw,ew⟩ := ih hw
    have hd : A.IsoBall A d := hz.sub (A.gain_pn _)
    rw [List.length_cons, Nat.cast_add,Nat.cast_one,
      show k - (l.length+1) = k-1-l.length by omega, low_cons]

    refine ⟨A.scale k y + d y', Submodule.add_mem _ ?_ ((hd.ball _).mpr hy'), w,hw,?_⟩
    · apply A.ball_mono (show _ ≤ k by omega)
      rwa [scale_mem_ball_iff, sub_self,ball_zero]
    · rw [Module.End.mul_apply]
      change x = _ + d _
      rw [add_assoc,←map_add,←ew,map_scale A A,←map_add,←e,scale_indep (A.weight z) A,
        scale_right]


/-- Power shift on the disk. -/
def turn (A : Gauge R p X) (z : Module.End R X) : Module.End R (A.Disk z) :=
  (A.weight z).map (A.weight z) z

lemma turn_gain (A : Gauge R p X) (z) :
    (A.weight z).hat.Gain (A.weight z).hat 1 (A.turn z) :=
  (A.z_gain z).map

lemma inc_turn (A : Gauge R p X) (z x) :
    (A.weight z).inc (z x) = A.turn z ((A.weight z).inc x) :=
  (map_inc (A.z_gain z).bound _).symm

lemma inc_low (A : Gauge R p X) (z l x) :
    (A.weight z).inc (low p z l x) = low p (A.turn z) l ((A.weight z).inc x) :=
  low_comm _ _ (A.inc_turn z) _ _

lemma low_gain (hz : A.Gain A 1 z) (l : List ℕ) :
    A.Gain A l.length (low p z l) := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.cast_zero,low_nil]
    exact A.iso_id.gain
  | cons c l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm,low_cons]
    exact (hz.sub (A.gain_pn _)).comp ih

open Filter

lemma low_in_disk (hz : A.IsoBall A z) (ha : A.Complete) (l)
    {k} {x : A.Disk z} (hx : x ∈ (A.weight z).hat.ball k) :
    ∃ y ∈ A.ball (k-l.length), ∃ w : A.Disk z,
      x = (A.weight z).inc y + low p (A.turn z) l w := by
  let B := A.weight z

  have approx (n : ℕ) : ∃ a, (n = 0 → a = 0) ∧ x - B.inc a ∈ B.hat.ball (k+n) := by
    by_cases h : n = 0
    · exact ⟨0, fun _ => rfl, by simpa [h,B] using hx⟩
    · obtain ⟨a,ha⟩ := B.approx x (k+n)
      exact ⟨_, fun h' => (h h').elim, ha⟩
  choose a a0 hap using approx
  have gap (n : ℕ) : a (n+1) - a n ∈ B.ball (k+n) := by
    rw [← B.iso_inc.ball,map_sub]
    simpa using Submodule.sub_mem _ (hap n) (B.hat.ball_mono (by omega) (hap (n+1)))
  choose y hy v hv e using fun n => mod_low hz l (gap n)
  let u : ℕ → X := Nat.rec 0 (fun n z => z + y n)
  let w : ℕ → X := Nat.rec 0 (fun n z => z + v n)
  have hu (n) : u n ∈ A.ball (k-l.length) := by
    induction n with
    | zero => exact Submodule.zero_mem _
    | succ n ih => exact Submodule.add_mem _ ih (A.ball_mono (by omega) (hy n))
  obtain ⟨s,hs⟩ := ha u fun j => by
    refine (eventually_ge_atTop (j+l.length-k).toNat).mono fun n hn => ?_
    change u n + y n - u n ∈ _
    rw [add_sub_cancel_left]
    exact A.ball_mono (by omega) (hy n)
  have cw : B.Cauchy w := fun j => by
    refine (eventually_ge_atTop (j+l.length-k).toNat).mono fun n hn => ?_
    change w n + v n - w n ∈ _
    rw [add_sub_cancel_left]
    exact B.ball_mono (by omega) (hv n)

  let t := B.pack ⟨w,cw⟩
  refine ⟨s, (hs.ball_iff _).mp (.of_forall hu), t, ?_⟩
  have hw : B.hat.To (B.inc ∘ w) t := B.to_pack _
  have gain : A.Gain B.hat 0 B.inc := by
    intro _ h
    rw [B.iso_inc.ball,ball_zero]
    exact A.weight_le _ h
  have conv := (hs.map gain.bound).add
    (hw.map (low_gain (A.turn_gain z) l).bound)
  have eu (n) : u n + low p z l (w n) = a n := by
    induction n with
    | zero =>
      change 0 + low p z l 0 = _
      rw [a0 _ rfl,map_zero,zero_add]
    | succ n ih =>
      change u n + y n + low p z l (w n + v n) = _
      rw [map_add, add_add_add_comm,ih, ← e, add_sub_cancel]
  refine To.unique ?_ conv B.hat_sep
  intro j
  refine (eventually_ge_atTop (j-k).toNat).mono fun n hn => ?_
  change (A.weight z).inc (u n) +
    low p (A.turn z) l ((A.weight z).inc (w n)) - x ∈ _
  rw [← inc_low, ← map_add, eu]
  simpa using B.hat.ball_mono (show j ≤ k+n by omega)
    (Submodule.neg_mem _ (hap n))


lemma low_reflect (hz : A.IsoBall A z) (ha : A.Complete) (sa : A.Sep)
    {l} {y} {w : A.Disk z} (hw : (A.weight z).inc y = low p (A.turn z) l w) :
    ∃ x, y = low p z l x := by
  let B := A.weight z
  have aux (n : ℕ) : ∃ x, low p z l x - y ∈ A.ball n := by
    obtain ⟨x,hx⟩ := B.approx w n
    have h : y - low p z l x ∈ (A.weight z).ball (l.length + (n : ℤ)) := by
      rw [← (A.weight z).iso_inc.ball,map_sub, hw,inc_low,←map_sub]
      exact (low_gain (A.turn_gain z) l).ball hx
    obtain ⟨e,he,v,_,eq⟩ := mod_low hz l h
    rw [add_sub_cancel_left] at he
    refine ⟨v+x,?_⟩
    rw [map_add,sub_eq_iff_eq_add.mp eq,add_assoc]
    simpa using Submodule.neg_mem _ he
  choose u hu using aux
  obtain ⟨x,hx⟩ := (low_iso hz l).mem_range_of_to ha sa u y
    (fun j => (eventually_ge_atTop j.toNat).mono fun n hn =>
      A.ball_mono (by omega) (hu n))
  exact ⟨_,hx.symm⟩

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
