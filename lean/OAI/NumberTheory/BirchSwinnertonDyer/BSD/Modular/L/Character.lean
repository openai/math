module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Borel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Echo

/-!
# Finite character computation for the typhoon

We isolate the hypothesis `Tone` that will come from the geometric
input at full level q. Compute characters on any irreducible subrep.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Module Auto Auto.GL2
open scoped Classical

/-- The two generator choices. -/
structure Fork (q : Nat.Primes) where
  a : (ZMod q)ˣ
  n : GL2 (ZMod q)
  generates (b) : ∃ j : ℕ, a^j=b
  singer : Singer n

variable {q : Nat.Primes} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (ρ : GL2 (ZMod q) →* End K V) (F : Fork q) (z : Kˣ)

local notation "k" => ZMod q
local notation "G" => GL2 k

def NoFixed : Prop := ∀ x, (∀ g, ρ g x = x) → x = 0

/-- Information from the local geometry. -/
structure Tone : Prop where
  mild : voice z ≠ -2
  central : Central ρ
  nofixed : NoFixed ρ
  split (x : V) (w : Kˣ) : x ≠ 0 → Ufix ρ x → ρ (D F.a) x = w.val • x →
    voice w = voice z
  super (x : V) (w : Kˣ) : x ≠ 0 → (∀ g, chant ρ (ρ g x) = 0) →
    ρ F.n x = w.val • x →
    z^(q.val+1)=1 ∧ z^(q.val-1)≠1 ∧ z≠w ∧ z⁻¹≠w

/-- Desired character conclusions. The upper and lower trace formulas are
given in adjusted form (subtracting a constant irrelevant for the peak
operator). -/
structure Chart : Prop where
  central : Central ρ
  one : rpeak ρ = 1
  upper (j : ℕ) :
    halfTrace ρ (F.a^j) - character ρ (GL2.upper 1) =
      if z^(q.val-1)=1 then voice (z^j) - 1 else 1
  lower (j : ℕ) : ¬ q.val+1 ∣ j →
    character ρ (F.n^j) - character ρ (GL2.upper 1) =
      if z^(q.val-1)=1 then -1 else 1 - voice (z^j)
  borel : z=1 → ∃ x, x ≠ 0 ∧ Bfix ρ x

variable {ρ F z}

lemma Tone.stable (h : Tone ρ F z) {S} (hs : Stable ρ S) : Tone hs.act F z where
  mild := h.mild
  central b := LinearMap.ext fun x => Subtype.ext (by rw [hs.act_apply,h.central]; rfl)
  nofixed x hx := Subtype.ext (h.nofixed x.val (fun g => congrArg Subtype.val (hx g)))
  split x w hx hu he := h.split x.val w
    (fun e => hx (Subtype.ext e)) (fun _ => congrArg Subtype.val (hu _)) (congrArg Subtype.val he)
  super x w hx hu he := h.super x.val w (fun e => hx (Subtype.ext e))
    (fun g => (hs.act_chant _).symm.trans (congrArg Subtype.val (hu g))) (congrArg Subtype.val he)

private lemma order_d (ρ : G →* End K V) (a : kˣ) : (ρ (D a))^(q.val-1)=1 := by
  have e : a ^ Fintype.card kˣ = 1 := pow_card_eq_one
  rw [Fintype.card_units,ZMod.card] at e
  rw [← map_pow, ← map_pow,e,map_one,map_one]

private lemma order_n (F : Fork q) (hc : Central ρ) : (ρ F.n)^(q.val+1)=1 := by
  rw [← map_pow,F.singer.period,hc]

private lemma dfixed (F : Fork q) {x} (h : ρ (D F.a) x = x) (b) : ρ (D b) x = x := by
  obtain ⟨j,rfl⟩ := F.generates b
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,map_mul,map_mul,End.mul_apply,h,ih]

private lemma flat_zero (h : Flat ρ) (hc : Central ρ) (hn : NoFixed ρ)
    {x} (hd : ∀ b, ρ (D b) x = x) : x = 0 := by
  refine hn _ fun g => ?_
  obtain ⟨b,e⟩ := h.affine hc g
  rw [e,hd]

private lemma voice_neg : voice (-1 : Kˣ) = -2 := by
  simp [voice]; ring

lemma Tone.flat_zero (h : Tone ρ F z) (hf : Flat ρ) (x : V) : x = 0 := by
  apply L.flat_zero hf h.central h.nofixed
  apply dfixed F
  by_contra ne
  let y := ρ (D F.a) x - x
  have e := hf.square h.central F.a
  have hs : ρ (D F.a) y = (-1 : Kˣ).val • y := by
    rw [show (-1 : Kˣ).val = -1 from rfl,neg_one_smul]
    unfold y
    rw [map_sub, ← End.mul_apply, ← sq,e,End.one_apply,neg_sub]
  have he := h.split y (-1) (sub_ne_zero.mpr ne) (fun a => by rw [hf]; rfl) hs
  exact h.mild (he.symm.trans voice_neg)

lemma Tone.ufix_zero (h : Tone ρ F z) (x : V) (hx : ∀ g, Ufix ρ (ρ g x)) : x = 0 := by
  let H := stable_orbit ρ x
  have hf : Flat H.act := by
    intro a
    have hl := orbit_le (S := LinearMap.ker (ρ (upper a)-1)) (ρ := ρ) (x := x)
      (fun g => by rw [LinearMap.mem_ker, LinearMap.sub_apply, hx g a,End.one_apply,sub_self])
    exact LinearMap.ext fun v => Subtype.ext (sub_eq_zero.mp (hl v.prop))
  exact congrArg Subtype.val ((h.stable H).flat_zero hf ⟨x,mem_orbit ρ x⟩)

local notation "tr" => LinearMap.trace K V

variable [CharZero K] [IsAlgClosed K]

private lemma tone_induct (h : Tone ρ F z) {P : V → Prop} (hp : P 0)
    (ha : ∀ a b, P a → P b → P (a+b))
    (he : ∀ x (w : Kˣ), x ≠ 0 → Ufix ρ x → ρ (D F.a) x = w.val • x →
      voice w = voice z → w^(q.val-1)=1 → P x)
    (v : V) : P (avg ρ v) := by
  have : NeZero (q.val-1) := ⟨Nat.sub_ne_zero_of_lt q.prop.one_lt⟩
  let T := ρ (D F.a)
  rw [← End.one_apply (R := K) (avg ρ v), ← beam_sum (m := q.val-1) T, LinearMap.sum_apply]
  apply Finset.sum_induction _ P ha hp
  intro w hw
  let B := beam (q.val-1) T w
  let x := B (avg ρ v)
  change P x
  by_cases hx : x = 0
  · rwa [hx]
  have hu : Ufix ρ x := by
    have c : Commute (avg ρ) B := beam_comm _ _ (D_avg ρ _).symm
    rw [show x = avg ρ (B v) by rw [← End.mul_apply,c.eq]; rfl]
    exact ufix_avg ρ _
  have e : T x = w.val • x :=
    congrArg (fun t : End K V => t (avg ρ v)) (beam_left (order_d ρ _) hw)
  exact he x w hx hu e (h.split x w hx hu e) (mem_phases.mp hw)

omit [CharZero K] [IsAlgClosed K] in
private lemma dinv {x : V} {a : kˣ} {w : Kˣ} (e : ρ (D a) x = w.val • x) :
    ρ (D a⁻¹) x = (w⁻¹).val • x := by
  apply smul_right_injective _ w.ne_zero
  dsimp only
  rw [smul_smul,w.mul_inv,one_smul, ← map_smul,← e, ← End.mul_apply, ← map_mul, ← map_mul,
    inv_mul_cancel,map_one,map_one,End.one_apply]

private lemma tone_sum (h : Tone ρ F z) (j : ℕ) :
    (ρ (D (F.a^j)) + ρ (D (F.a^j)⁻¹)) * avg ρ = voice (z^j) • avg ρ := by
  refine LinearMap.ext fun v => ?_
  rw [End.mul_apply,LinearMap.smul_apply]
  refine tone_induct h (P := fun x => (ρ (D (F.a^j)) + ρ (D (F.a^j)⁻¹)) x = voice (z^j) • x) ?_ ?_ ?_ v
  · simp
  · intro x y hx hy
    rw [map_add,hx,hy,smul_add]
  · intro x w _ _ e he _
    have pow (i : ℕ) : ρ (D (F.a^i)) x = (w^i).val • x := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ',map_mul,map_mul,End.mul_apply,ih,map_smul,e,smul_smul,pow_succ,Units.val_mul]
    have e' : voice (w^j) = voice (z^j) := by rw [voice_pow,voice_pow,he]
    rw [LinearMap.add_apply,pow,dinv (pow j), ← add_smul, ← e']
    rfl

variable [FiniteDimensional K V]

private lemma tone_trace (h : Tone ρ F z) (j : ℕ) :
    2 * halfTrace ρ (F.a^j) = voice (z^j) * (rU ρ : K) := by
  have e := congrArg (tr) (tone_sum h j)
  rw [add_mul,map_add, ← halfTrace, ← halfTrace,half_inv _ h.central,
    ← two_mul,map_smul,trace_avg] at e
  exact e

omit [IsAlgClosed K] in
private lemma scalar_half {x : V} (hx : x ≠ 0) (hu : Ufix ρ x)
    (hm : rU ρ = 1) {a : kˣ} {w : K} (e : ρ (D a) x = w • x) : halfTrace ρ a = w := by
  have h := sandwich (avg_idem ρ) hm (ρ (D a))
  rw [(D_avg ρ a).symm.eq] at h
  have ht := congrArg (fun t : End K V => t x) h
  simp only [End.mul_apply,LinearMap.smul_apply,hu.avg,e] at ht
  exact smul_left_injective K hx ht.symm

private lemma saturate (F : Fork q) (hc : Central ρ) (hs : simple ρ)
    (hf : ¬ Flat ρ) (A : Finset Kˣ) (ha : A ⊆ phases K (q.val+1))
    (hn : ∀ w ∈ A, ∀ x, ρ F.n x = w.val • x → x = 0)
    (hm : 2 ≤ rU ρ + A.card) :
    rpeak ρ = 1 ∧ rU ρ + A.card = 2 ∧
    character ρ (upper 1) = (rU ρ : K) - 1 ∧
    ∀ j, ¬ q.val+1 ∣ j → character ρ (F.n^j) = - ∑ w ∈ A, w.val^j := by
  obtain ⟨s,h₁,h₂⟩ := F.singer.gelfand
  have ho := order_n F hc
  obtain ⟨hd,htr⟩ := beam_bound ho (fun _ hw => hs.multiplicity ho hw s h₁ h₂) A ha hn
  have hp := rpeak_pos ρ hf
  have hq := q.prop.two_le
  have hv := dimension ρ
  have h : rpeak ρ = 1 := by
    by_contra ne
    have ht := Nat.mul_le_mul_left (q.val-1) (show 2 ≤ rpeak ρ by omega)
    omega
  rw [h,mul_one] at hv
  refine ⟨h,by omega,?_,fun j hj => ?_⟩
  · rw [char_upper,h,hv,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]; ring
  · rw [character,map_pow]
    exact htr (by omega) _ hj

omit [IsAlgClosed K] [FiniteDimensional K V] in
private lemma missing_one (F : Fork q) (hc : Central ρ) (hs : simple ρ)
    (hn : NoFixed ρ) {x} (hx : x ≠ 0) (hb : Bfix ρ x)
    (y) (hy : ρ F.n y = y) : y = 0 := by
  let N := q.val+1
  let P := beam N (ρ F.n) 1
  have ho := order_n F hc
  have h1 : (1 : Kˣ) ∈ phases K (q.val+1) := mem_phases.mpr (one_pow _)
  have ep (g) : P (ρ g x) = P x := by
    obtain ⟨j,b,hb',rfl⟩ := F.singer.factor g
    rw [map_mul,End.mul_apply,hb b hb',map_pow,← End.mul_apply]
    have e := beam_right_pow ho h1 j
    rw [Units.val_one,one_pow,one_smul] at e
    rw [show P * _ = P from e]
  obtain ⟨a,ha⟩ : ∃ a, ρ a x ≠ x := by
    by_contra! f
    exact hx (hn x f)
  have hPy : P y = 0 :=
    hs _ (sub_ne_zero.mpr ha) P.ker (fun g => by
      rw [LinearMap.mem_ker,map_sub,map_sub, ← End.mul_apply (ρ g), ← map_mul,ep,ep,sub_self]) y
  have hey (j : ℕ) : ((ρ F.n)^j) y = y := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',End.mul_apply,ih,hy]
  simp only [P,N,beam,inv_one,Units.val_one,one_smul,LinearMap.smul_apply,
    LinearMap.sum_apply,hey,Finset.sum_const,Finset.card_range] at hPy
  rwa [← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (NeZero.ne _)] at hPy

/-- Computation given a Borel-fixed vector, also usable to construct
a Steinberg chart in the absence of a tone. -/
lemma borel_chart (F : Fork q) (hc : Central ρ) (hs : simple ρ)
    (hn : NoFixed ρ) {x} (hx : x ≠ 0) (hb : Bfix ρ x) :
    Chart ρ F 1 := by
  have hf : ¬ Flat ρ := fun h => hx (flat_zero h hc hn hb.diagonal)
  have hm : rU ρ ≠ 0 := by
    rw [Ne,rU,rank_zero]
    intro he
    exact hx (by rw [← hb.ufix.avg,he]; rfl)
  obtain ⟨hr,hm',hu,ht⟩ := saturate F hc hs hf {1}
    (by simp [mem_phases]) (by
      simpa only [Finset.mem_singleton,forall_eq, Units.val_one,one_smul] using
        missing_one F hc hs hn hx hb)
    (by rw [Finset.card_singleton]; omega)
  have m : rU ρ = 1 := by simpa using hm'
  have hh (b) : halfTrace ρ b = 1 :=
    scalar_half hx hb.ufix m (by rw [hb.diagonal,one_smul])
  refine ⟨hc,hr,fun j => ?_,fun j hj => ?_,fun _ => ⟨_,hx,hb⟩⟩
  · norm_num [hh,hu,m,voice_one]
  · norm_num [ht j hj,hu,m]

private lemma split_case (h : Tone ρ F z) (hs : simple ρ)
    (hf : ¬ Flat ρ) (hm : rU ρ ≠ 0) : Chart ρ F z := by
  obtain ⟨x,w,hx,hu,e,he,hp⟩ : ∃ (x : V) (w : Kˣ), x ≠ 0 ∧ Ufix ρ x ∧
      ρ (D F.a) x = w.val • x ∧ voice w = voice z ∧ w^(q.val-1)=1 := by
    by_contra he
    apply hm
    rw [rU,rank_zero]
    exact LinearMap.ext fun v => tone_induct h (P := (· = 0)) rfl
      (by simp) (fun _ _ hx hu e h' hw => (he ⟨_,_,hx,hu,e,h',hw⟩).elim) v
  by_cases hz : z = 1
  · subst z
    have hw : w=1 := by simpa using voice_eq.mp he
    rw [hw,Units.val_one,one_smul] at e
    exact borel_chart F h.central hs h.nofixed hx (hu.borel h.central (dfixed F e))
  have hm' : rU ρ ≠ 1 := by
    intro hm'
    have eq : w.val = (w⁻¹).val :=
      calc
        _ = halfTrace ρ F.a := (scalar_half hx hu hm' e).symm
        _ = _ := by rw [← half_inv ρ h.central]; exact scalar_half hx hu hm' (dinv e)
    have e2 : w.val^2 = 1^2 := by
      rw [sq,one_pow]; nth_rw 2 [eq]; exact w.mul_inv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with h₁|h₁
    · rw [show w = 1 from Units.ext h₁] at he
      exact hz (by simpa using voice_eq.mp he.symm)
    · rw [show w = -1 from Units.ext h₁,voice_neg] at he
      exact h.mild he.symm
  have hpz : z^(q.val-1)=1 := by
    rcases voice_eq.mp he.symm with he'|he'
    · rw [he',hp]
    · rw [he',inv_pow,hp,inv_one]
  obtain ⟨hr,m,t,t'⟩ :=
    saturate F h.central hs hf ∅ (by simp) (by simp) (by omega)
  simp only [Finset.card_empty,add_zero] at m
  refine ⟨h.central,hr,fun j => ?_,fun j hj => ?_,fun h₀ => (hz h₀).elim⟩
  · have e' := tone_trace h j
    rw [m,Nat.cast_ofNat,mul_comm _ (2:K)] at e'
    rw [t,m,Nat.cast_ofNat, mul_left_cancel₀ (by norm_num) e',_root_.ite_eq_left hpz]
    ring
  · rw [t,t' j hj,m,Nat.cast_ofNat,Finset.sum_empty,_root_.ite_eq_left hpz]
    ring

theorem Tone.chart [Nontrivial V] (h : Tone ρ F z) (hs : simple ρ) :
    Chart ρ F z := by
  have hf : ¬ Flat ρ := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact fun h₀ => hx (h.flat_zero h₀ x)
  by_cases hm : rU ρ = 0
  swap
  · exact split_case h hs hf hm
  have ha : avg ρ = 0 := rank_zero.mp hm
  have hc : chant ρ = 0 :=
    (smul_eq_zero.mp ha).resolve_left (inv_ne_zero (qne _))
  have he x w hx := h.super x w hx (fun _ => by rw [hc]; rfl)
  obtain ⟨t,v,hv,e⟩ := eigen (ρ F.n)
  have ht : t ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at e
    have e' : (ρ F.n⁻¹ * ρ F.n) v = 0 := by rw [End.mul_apply,e,map_zero]
    exact hv (by simpa [← map_mul] using e')
  obtain ⟨hz,hz',-⟩ := he v (Units.mk0 t ht) hv e
  have hne : z ≠ z⁻¹ := by
    intro h₀
    have e2 : z^2=1 := by rw [sq]; nth_rw 2 [h₀]; group
    exact hz' (by
      rw [← mul_one (z^(q.val-1)), ← e2, ← pow_add,
        show q.val-1+2=q.val+1 by have := q.prop.two_le; omega, hz,e2])
  have hw : ∀ w ∈ ({z,z⁻¹} : Finset Kˣ), ∀ x, ρ F.n x = w.val • x → x = 0 := by
    intro w hw x hx
    by_contra ne
    obtain ⟨_,_,a,b⟩ := he x w ne hx
    simp [Ne.symm a,Ne.symm b] at hw
  obtain ⟨hr,-,t₁,t₂⟩ := saturate F h.central hs hf {z,z⁻¹}
    (by simp [Finset.insert_subset_iff,mem_phases,hz,inv_pow]) hw (by simp [hne,hm])
  refine ⟨h.central,hr,fun j => ?_,fun j hj => ?_,fun hz => (hne (by simp [hz])).elim⟩
  · simp [halfTrace,ha,t₁,hm,hz']
  · rw [t₁,hm,t₂ j hj,_root_.ite_eq_right hz',Finset.sum_pair hne]
    simp only [Nat.cast_zero,voice, ← inv_pow,Units.val_pow_eq_pow_val]
    ring

def regular (K : Type*) [Field K] : G →* End K (G → K) where
  toFun g :=
    { toFun := fun f a => f (a*g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => funext fun a => congrArg f (mul_one a)
  map_mul' g h := LinearMap.ext fun f =>
    funext fun a => (congrArg f (mul_assoc a g h)).symm

theorem steinberg (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (F : Fork q) :
    ∃ (S : Submodule K (G → K)) (h : Stable (regular K) S),
      Nontrivial S ∧ FiniteDimensional K S ∧ simple h.act ∧ Chart h.act F 1 := by
  let : Fintype G := Fintype.ofFinite _
  let B : Subgroup G :=
    { carrier := {g | g 1 0 = 0}
      one_mem' := by simp
      mul_mem' := triangle_mul
      inv_mem' := triangle_inv }
  let f : G → K := fun g => if g ∈ B then 1 else 0
  let R := regular (q := q) K
  let e := f - R swap f
  have ne : e ≠ 0 := by
    have ns : swap ∉ B := by change (swap : G) 1 0 ≠ 0; simp
    intro h
    have h0 : f 1 - f (1*swap) = 0 := congrFun h 1
    simp [f,ns] at h0
  obtain ⟨S,h,hle,hnt,hfd,hs⟩ := simple_sub R ne
  have sum0 (x : S) : ∑ g, x.val g = 0 := by
    have := hle x.prop
    generalize x.val = y at *
    induction this using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨g,rfl⟩ := hy
      have sumf (a : G) : ∑ b, f (b*a) = ∑ b, f b := Equiv.sum_comp (Equiv.mulRight a) f
      change ∑ b, (f (b*g) - f (b*g*swap)) = 0
      simp only [mul_assoc,Finset.sum_sub_distrib,sumf,sub_self]
    | zero => simp
    | add _ _ _ _ i j => simp [Finset.sum_add_distrib,i,j]
    | smul _ _ _ i => simp only [Pi.smul_apply, ← Finset.smul_sum,i,smul_zero]
  have left {b} (hb : b ∈ B) (a) (x : S) : x.val (b*a) = x.val a := by
    have := hle x.prop
    generalize x.val = y at *
    induction this using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨g,rfl⟩ := hy
      change f (b*a*g) - f (b*a*g*swap) = f (a*g) - f (a*g*swap)
      simp only [mul_assoc,f,B.mul_mem_cancel_left hb]
    | zero => rfl
    | add _ _ _ _ i j => simp [i,j]
    | smul _ _ _ i => simp [i]
  have hc : Central h.act := by
    intro z
    refine LinearMap.ext fun x => Subtype.ext (funext fun a => ?_)
    change x.val (a*scalar z) = x.val a
    rw [← (scalar_commute ..).eq]
    exact left (by change scalar z 1 0 = 0; simp) a x
  have hn : NoFixed h.act := by
    intro x hx
    have ex (g) : x.val g = x.val 1 := by
      nth_rw 1 [← one_mul g]
      exact congrFun (congrArg Subtype.val (hx g)) 1
    have e' : (∑ _g : G, x.val 1) = 0 :=
      (Finset.sum_congr rfl (fun g _ => (ex g).symm)).trans (sum0 x)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e'
    exact Subtype.ext (funext fun g => (ex g).trans ((mul_eq_zero.mp e').resolve_left (NeZero.ne _)))
  obtain ⟨x,hx⟩ := exists_ne (0 : S)
  obtain ⟨a,ha⟩ : ∃ a, x.val a ≠ 0 := by
    by_contra! m
    exact hx (Subtype.ext (funext m))
  let y := ∑ b : B, h.act (b*a) x
  have hy : y ≠ 0 := by
    suffices y.val 1 ≠ 0 from fun e => this (by rw [e]; rfl)
    have hh (b : B) : (h.act (b*a) x).val 1 = x.val a := by
      change x.val (1*_) = _
      rw [one_mul,left b.prop]
    simp only [y,Submodule.coe_sum, Finset.sum_apply,hh,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    exact mul_ne_zero (NeZero.ne _) ha
  have hb : Bfix h.act y := by
    intro g hg
    unfold y
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨g,hg⟩ : B)) _ _ fun b => by
      rw [← End.mul_apply, ← map_mul, ← mul_assoc]; rfl
  exact ⟨S,h,hnt,hfd,hs,borel_chart F hc hs hn hy hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
