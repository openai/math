module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.Cofree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Power
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Ihara

/-!
# Stage spaces in H

* Pool: auxiliary level conditions (outside S and at p).
* Pier: pool ∩ box conditions; has divisibility, and finiteness with
  torsion bound.
* Stage space: pier with stage torsion bound.
* Safe: pool with stage torsion and a shallow depth bound; independent
  of box conditions.

Here we show the structural properties, independent of Galois.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Route

open Auto Filter
open Nat (Primes)

variable {p : Primes} {S : Finset Primes} {m : ℕ} (R : Route p S m)
    {t : Packet p} {x y : H t} {b : Box}

/-- Auxiliary level conditions. -/
structure Ready (x : H t) : Prop where
  base : FixedAt p (base p m) x
  low q (h : q ∈ R.Q) : FixedAt q (R.ticket q h).low x
  other q : q ∉ S → q ∉ R.Q → FixedAt q ⊤ x

def pool : AddSubgroup (H t) where
  carrier := {x | R.Ready x}
  zero_mem' := ⟨.zero, fun _ _ => .zero, fun _ _ _ => .zero⟩
  add_mem' {x y} hx hy := by
    change R.Ready x at hx; change R.Ready y at hy
    exact ⟨hx.base.add hy.base,
      fun q h => (hx.low q h).add (hy.low q h),
      fun q a h => (hx.other q a h).add (hy.other q a h)⟩
  neg_mem' {x} hx := by
    change R.Ready x at hx
    exact ⟨hx.base.neg, fun q h => (hx.low q h).neg, fun q a h => (hx.other q a h).neg⟩

/-- Deck action operators (on all of H; action laws only on the stage). -/
def a (d : R.D) : AddMonoid.End (H t) := shift (R.rep d)

lemma a_apply (d : R.D) (x : H t) : R.a d x = R.rep d • x := rfl

/-- Whole space at stage level with box conditions. -/
def pier (b : Box) : AddSubgroup (H t) :=
  R.pool ⊓ b.vectors p S

/-- Subgroup killed by an integer. -/
def killed (n : ℕ) : AddSubgroup (H t) :=
  (n • AddMonoidHom.id (H t)).ker

/-- Stage space for patching. -/
def space (b : Box) : AddSubgroup (H t) :=
  R.pier b ⊓ killed (p.val ^ m)

/-- Auxiliary stage conditions independent of the box. -/
def safe (n : ℕ) : AddSubgroup (H t) :=
  R.pool ⊓ killed (p.val ^ m) ⊓ B.depth p R.a n

lemma mem_pier : x ∈ R.pier b ↔ R.Ready x ∧ b.Has p S x := Iff.rfl

lemma mem_space : x ∈ R.space b ↔ x ∈ R.pier b ∧ p.val ^ m • x = 0 := Iff.rfl

lemma mem_safe {n} : x ∈ R.safe n ↔
    (R.Ready x ∧ p.val ^ m • x = 0) ∧ B.Shallow p R.a n x := Iff.rfl

lemma safe_box {n} : x ∈ R.safe n ∧ b.Has p S x ↔
    x ∈ R.space b ∧ B.Shallow p R.a n x := by
  rw [mem_safe, mem_space, mem_pier]
  tauto

lemma ready_of_fixed (hx : Fixed (R.level b) x) : R.Ready x :=
  ⟨hx.fixedAt R.level_base, fun _ h => hx.fixedAt (R.level_ticket h),
    fun _ a h => hx.fixedAt (R.level_else a h)⟩

lemma fixed (hx : x ∈ R.pier b) : Fixed (R.level b) x := by
  obtain ⟨h,h'⟩ := R.mem_pier.mp hx
  apply x.smooth.fixed_iff.mpr
  intro q
  by_cases e : q = p
  · subst q; rw [R.level_base]; exact h.base
  by_cases hq : q ∈ S
  · rw [R.level_inside hq e]; exact (h'.fixed q hq e).center x.central
  by_cases hq' : q ∈ R.Q
  · rw [R.level_ticket hq']; exact h.low q hq'
  rw [R.level_else hq hq']; exact h.other q hq hq'

private lemma mem_pier' : x ∈ R.pier b ↔ Fixed (R.level b) x ∧
    ∀ q σ, b.fresh = some (q, σ) → NewAt q x ∧ weyl q • x = σ • x :=
  ⟨fun h => ⟨R.fixed h, (R.mem_pier.mp h).2.fresh⟩,
   fun h => R.mem_pier.mpr ⟨R.ready_of_fixed h.1, fun _ a e =>
     (h.1.fixedAt (R.level_inside a e)).mono (LocalLevel.le_center _), h.2⟩⟩

lemma pier_none (he : b.fresh = none) : x ∈ R.pier b ↔ Fixed (R.level b) x := by
  simp [mem_pier', he]

lemma pier_some {q σ} (he : b.fresh = some (q, σ)) :
    x ∈ R.pier b ↔ Fixed (R.level b) x ∧ NewAt q x ∧ weyl q • x = σ • x := by
  simp [mem_pier', he]

lemma finite_killed (b : Box) (n : ℕ) :
    Set.Finite {x : H t | x ∈ R.pier b ∧ p.val ^ n • x = 0} :=
  (H.finite_fixed_killed t _ n).subset fun _ h => ⟨R.fixed h.1, h.2⟩

lemma finite (b : Box) : Finite (R.space (t := t) b) :=
  R.finite_killed b m

lemma divisible (hb : b.Valid p S) (hx : x ∈ R.pier b) :
    ∃ y ∈ R.pier b, p.val • y = x := by
  have hi := R.le_neat hb
  match he : b.fresh with
  | none =>
    simp only [R.pier_none he] at hx ⊢
    exact H.divisible hi hx
  | some (q, σ) =>
    obtain ⟨_,_,h3,_,hs⟩ := hb.fresh q σ he
    obtain ⟨f,n,s⟩ := (R.pier_some he).mp hx
    obtain ⟨y,h,i,j,e⟩ := H.divisible_sign hi h3 (R.level_fresh hb he) hs f n s
    exact ⟨y,(R.pier_some he).mpr ⟨h,i,j⟩,e⟩

lemma divide (hb : b.Valid p S) (hx : x ∈ R.pier b) (i : ℕ) :
    ∃ y ∈ R.pier b, p.val ^ i • y = x := by
  induction i with
  | zero => exact ⟨x,hx,by simp⟩
  | succ i ih =>
    obtain ⟨y,hy,rfl⟩ := ih
    obtain ⟨z,hz,rfl⟩ := R.divisible hb hy
    exact ⟨z,hz,by rw [pow_succ,mul_smul]⟩

lemma lift (hb : b.Valid p S) (i : ℕ) (hi : i < m) (hx : x ∈ R.space b)
    (hk : p.val • x = 0) :
    ∃ y ∈ R.space b, p.val ^ i • y = x := by
  obtain ⟨y,hy,rfl⟩ := R.divide hb (R.mem_space.mp hx).1 i
  refine ⟨y,R.mem_space.mpr ⟨hy,?_⟩,rfl⟩
  rw [← Nat.sub_add_cancel hi, pow_add, pow_succ', mul_smul, mul_smul, hk, smul_zero]

lemma action (hb : b.Valid p S) : B.Action (R.space (t := t) b) R.a where
  mem d x hx := by
    obtain ⟨h,hk⟩ := R.mem_space.mp hx
    have hw := (R.fixed h).translate ((R.cosets b).normal d)
    exact R.mem_space.mpr ⟨R.mem_pier.mpr ⟨R.ready_of_fixed hw,
      (R.mem_pier.mp h).2.translate hb _ fun _ => R.rep_inside d⟩,
      by rw [← map_nsmul,hk,map_zero]⟩
  one x _ := by rw [a_apply, R.rep_one, one_smul]
  mul d e x hx := by
    rw [a_apply,a_apply,a_apply,← mul_smul]
    exact (R.fixed (R.mem_space.mp hx).1).smul_eq ((R.cosets b).mul d e)

private lemma deck (b) : Deck (R.level b).sub R.rep where
  nonempty := ⟨1⟩
  normal := (R.cosets b).normal
  inj := (R.cosets b).inj
  mul d e := ⟨_,(R.cosets b).mul d e⟩

private lemma average [Fintype R.D] (hb : b.Valid p S) :
    ∃ f : AddMonoid.End (H t), (∀ x, f x ∈ R.pier b) ∧
      ∀ x ∈ R.pier b, ∑ d, R.rep d • f ((R.rep d)⁻¹ • x) = x := by
  match he : b.fresh with
  | none =>
    simp only [R.pier_none he]
    exact H.average t (R.le_neat hb) R.centered (R.deck b) R.rep_neat
  | some (q, σ) =>
    obtain ⟨hq,ne,h3,_,hs⟩ := hb.fresh q σ he
    simp only [R.pier_some he, and_imp]
    exact H.average_sign t (R.le_neat hb) R.centered h3 (R.level_fresh hb he) hs
      (R.deck b) R.rep_neat fun d => R.rep_inside d hq ne

lemma averaging (hb : b.Valid p S) : B.Averaging (R.space (t := t) b) R.a := by
  intro inst
  obtain ⟨f,h,e⟩ := R.average (t := t) hb
  have hf (x : R.space (t := t) b) : f x ∈ R.space b := R.mem_space.mpr
    ⟨h _,by rw [← map_nsmul,(R.mem_space.mp x.property).2,map_zero]⟩
  refine ⟨(f.comp (R.space b).subtype).codRestrict _ hf, fun x _ => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (e x (R.mem_space.mp x.property).1)
  change R.rep d • f (R.a d⁻¹ x) = R.rep d • f _
  have : (R.rep d)⁻¹ • x.val = R.a d⁻¹ x := by
    rw [inv_smul_eq_iff, ← a_apply, ← (R.action hb).mul _ _ _ x.property, mul_inv_cancel,
      (R.action hb).one _ x.property]
  rw [this]

lemma pier_map (hx : x ∈ R.pier b) (f : AddMonoid.End (H t))
    (hf : ∀ (g : G) (x), f (g • x) = g • f x) :
    f x ∈ R.pier b := by
  have h : Fixed (R.level b) (f x) := fun g hg => by rw [← hf,R.fixed hx g hg]
  exact R.mem_pier.mpr ⟨R.ready_of_fixed h,(R.mem_pier.mp hx).2.map f hf⟩

lemma intertwines (b) (f : AddMonoid.End (H t))
    (hf : ∀ (g : G) (x), f (g • x) = g • f x) :
    B.Intertwines (R.space b) R.a f where
  mem x hx := R.mem_space.mpr ⟨R.pier_map (R.mem_space.mp hx).1 f hf,
    by rw [← map_nsmul,(R.mem_space.mp hx).2,map_zero]⟩
  comm d x _ := hf (R.rep d) x

/-! ### Safety and depth -/

/-- Factor the deck action into its p-component and TW component. -/
private lemma factor (d : R.D) :
    R.rep d = hereK p (baseRep d.1) * G.cut R.Q (R.rep d) := by
  apply G.ext; intro q
  by_cases h : q ∈ R.Q
  · simp [h,R.ne h]
  by_cases e : q = p
  · subst q
    simp [h,rep,R.pieces_base]
  · simp [h,e,rep,R.pieces_else _ e h]

variable {n : ℕ}

lemma safe_map (hx : x ∈ R.safe n) (f : AddMonoid.End (H t))
    (hp : LocalComm p f) (hout : ∀ q ∉ S, LocalComm q f) :
    f x ∈ R.safe n := by
  obtain ⟨⟨h,k⟩,w⟩ := R.mem_safe.mp hx
  refine R.mem_safe.mpr ⟨⟨⟨hp.fixed h.base,
    fun q a => (hout q (R.outside a)).fixed (h.low q a),
    fun q a b => (hout q a).fixed (h.other q a b)⟩, by rw [← map_nsmul,k,map_zero]⟩,
    w.map f fun d y => ⟨d,?_⟩⟩
  have hw : ∀ z, f (G.cut R.Q (R.rep d) • z) = G.cut R.Q (R.rep d) • f z :=
    G.cut_induction (P := fun g => ∀ z, f (g • z) = g • f z) (by simp)
      (fun ha hb z => by rw [mul_smul,mul_smul,ha,hb])
      R.Q.finite_toSet fun q a => hout q (R.outside a) _
  rw [a_apply,a_apply,R.factor,mul_smul,mul_smul]
  exact ((hp.map_hereK _ _).trans (congrArg (_ • ·) (hw y))).symm

section Old

variable {q : Primes}

private lemma old_zero (hx : FixedAt q ⊤ x) (hy : FixedAt q ⊤ y)
    (f : AddMonoid.End (H t)) (hf : LocalComm q f)
    (h : f (x + weyl q • y) = 0) : f x = 0 ∧ f y = 0 := by
  rw [map_add,hf.map_weyl] at h
  exact H.ihara_pair (hf.fixed hx) (hf.fixed hy) h

private lemma diff_comm (f : AddMonoid.End (H t)) (hf : LocalComm q f) :
    LocalComm q (f - 1) := by
  intro g z
  change f (_ • z) - here q g • z = _ • (f z - z)
  rw [hf,smul_sub]

private lemma old_fixed (hx : FixedAt q ⊤ x) (hy : FixedAt q ⊤ y)
    {r : Primes} (e : q ≠ r) {L}
    (h : FixedAt r L (x + weyl q • y)) : FixedAt r L x ∧ FixedAt r L y := by
  suffices ∀ g ∈ L.sub, hereK r g • x = x ∧ hereK r g • y = y from
    ⟨fun g hg => (this g hg).1, fun g hg => (this g hg).2⟩
  intro g hg
  rw [← sub_eq_zero, ← sub_eq_zero (a := _ • y)]
  exact old_zero hx hy (shift (hereK r g) - 1)
    (diff_comm _ (LocalComm.of_shift _ (by simp [e]))) (sub_eq_zero.mpr (h g hg))

private lemma nsmul_comm (n : ℕ) :
    LocalComm q (n • AddMonoidHom.id (H t)) :=
  fun _ _ => (smul_comm _ n _).symm

private lemma old_shallow (hq : q ∈ S) (hne : q ≠ p)
    (hx : FixedAt q ⊤ x) (hy : FixedAt q ⊤ y)
    (h : B.Shallow p R.a n (x + weyl q • y)) :
    B.Shallow p R.a n x ∧ B.Shallow p R.a n y := by
  induction n generalizing x y with
  | zero =>
    simp only [B.shallow_zero] at h ⊢
    exact H.ihara_pair hx hy h
  | succ n ih =>
    simp only [B.shallow_succ_diff] at h ⊢
    rw [← forall_and]
    intro i
    have hi : LocalComm q (B.diff p (R.a (t := t)) i) := by
      cases i with
      | none => exact nsmul_comm _
      | some d => exact diff_comm _ (LocalComm.of_shift _ (R.rep_inside d hq hne))
    apply ih (hi.fixed hx) (hi.fixed hy)
    rw [← hi.map_weyl, ← map_add]
    exact h i

lemma safe_old (hq : q ∈ S) (hne : q ≠ p)
    (hx : FixedAt q ⊤ x) (hy : FixedAt q ⊤ y)
    (h : x + weyl q • y ∈ R.safe n) :
    x ∈ R.safe n ∧ y ∈ R.safe n := by
  obtain ⟨⟨h,k⟩,w⟩ := R.mem_safe.mp h
  have a := old_fixed hx hy hne h.base
  have b r hr := old_fixed hx hy (ne_of_mem_of_not_mem hq (R.outside hr)) (h.low r hr)
  have c r hr h' := old_fixed hx hy (ne_of_mem_of_not_mem hq hr) (h.other r hr h')
  have d := old_zero hx hy _ (nsmul_comm (p.val ^ m)) k
  have e := R.old_shallow hq hne hx hy w
  rw [mem_safe, mem_safe]
  exact ⟨⟨⟨⟨a.1,fun _ _ => (b ..).1,fun r s t => (c r s t).1⟩,d.1⟩,e.1⟩,
    ⟨⟨a.2,fun _ _ => (b ..).2,fun r s t => (c r s t).2⟩,d.2⟩,e.2⟩

end Old

lemma ball_shallow (hb : b.Valid p S) (hx : x ∈ R.space b)
    (h : B.Shallow p R.a n x) : B.Shallow p (ballAct p) n x := by
  refine h.map_on _ hx (R.action hb).mem (.id _) ?_
  intro g y hy
  refine ⟨(B.Jet.proj p m g,1),?_⟩
  have hf := (R.mem_pier.mp (R.mem_space.mp hy).1).1.base
  simp only [AddMonoidHom.id_apply,a_apply,R.rep_jet,ballAct_apply]
  rw [← inv_smul_eq_iff,← mul_smul,← map_inv,← map_mul]
  exact hf _ (base_rep_proj g)

/-- Conversely for vectors spherical outside S, deck depth is bounded
by ball depth, since the diamond action is trivial. -/
private lemma deck_shallow (hx : ∀ q ∉ S, FixedAt q ⊤ x)
    (h : B.Shallow p (ballAct p) n x) : B.Shallow p R.a n x := by
  let F : AddSubgroup (H t) :=
    { carrier := {x | ∀ q ∉ S, FixedAt q ⊤ x}
      zero_mem' := fun _ _ => .zero
      add_mem' hu hv q h := (hu q h).add (hv q h)
      neg_mem' hu q h := (hu q h).neg }
  refine h.map_on F hx (fun g y hy q hq => (hy q hq).away ?_) (.id _) ?_
  · simp [show q ≠ p from (ne_of_mem_of_not_mem R.hp hq).symm]
  intro d y hy
  have e : G.cut R.Q (R.rep d) • y = y := G.cut_induction (P := fun g => g • y = y)
    (one_smul ..) (fun h i => by rw [mul_smul,i,h]) R.Q.finite_toSet
    fun q hq => (hy q (R.outside hq)).spherical (R.pieces d q)
  exact ⟨⟨_,baseRep_mem d.1⟩,by
    rw [AddMonoidHom.id_apply,a_apply,R.factor,mul_smul,e]
    rfl⟩

/-- Eventual safety. We index the system over stage heights m+1. -/
lemma eventually_safe (route : ∀ m, Route p S (m+1))
    (hx : ∀ q ∉ S, FixedAt q ⊤ x) :
    ∃ n, ∀ᶠ m in atTop, x ∈ (route m).safe n := by
  obtain ⟨L,hL⟩ := x.smooth
  obtain ⟨i,hi⟩ := (L p).exists_ball_le
  obtain ⟨j,hj⟩ := x.primary
  let b : Box := ⟨fun q => L q ⊓ neat q,none⟩
  have hb : b.Valid p S := ⟨fun _ => inf_le_right, by simp [b]⟩
  have hb' : b.Has p S x := ⟨fun q _ _ => (hL.here q).mono inf_le_left, by simp [b]⟩
  have ew : ∀ᶠ m in atTop, x ∈ (route m).space b := by
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with m him hjm
    rw [mem_space, mem_pier]
    exact ⟨⟨⟨((hL.here p).mono ((LocalLevel.ball_anti (by omega)).trans hi)).center x.central,
      fun q h => (hx q ((route m).outside h)).mono le_top,
      fun q h _ => hx q h⟩,hb'⟩,
      (addOrderOf_dvd_iff_nsmul_eq_zero).mp
        (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj)
          (pow_dvd_pow _ (by omega)))⟩
  obtain ⟨m,hm⟩ := ew.exists
  have := (route m).finite (t := t) b
  obtain ⟨n,hn⟩ := ((route m).action (t := t) hb).exhaust
    (B.Deck.pGroup p _ _) (fun y _ => y.primary)
  have hs := (route m).ball_shallow hb hm (hn _ hm)
  exact ⟨n, ew.mono fun r hr => ((route r).safe_box.mpr ⟨hr,(route r).deck_shallow hx hs⟩).1⟩

/-- Consequence of the depth bound when killed by p. -/
lemma ball_fixed (hb : b.Valid p S) (hx : x ∈ R.space b)
    (h : B.Shallow p R.a (p.val ^ n) x) (hk : p.val • x = 0) :
    FixedAt p (LocalLevel.ball p (n+2)) x := by
  have hs := R.ball_shallow hb hx h
  have hw := (R.mem_pier.mp (R.mem_space.mp hx).1).1.base.mono (LocalLevel.le_center _)
  intro g hg
  have he := LocalLevel.le_def.mp (LocalLevel.ball_anti (by omega : 2 ≤ n + 2)) hg
  exact B.Shallow.fixed_ball' (m := m+2) (a := ballAct p) hs hk
    (fun h hh => hw h hh) ⟨g,he⟩ hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Route
