module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Harbor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Route.Stages
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Manin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Packets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Patch

/-!
# Applying finite patching

An auxiliary route is *sound* if it avoids new vectors, and each
diamond difference squares to zero under an inertia tr=2 condition.
At sound stages we verify the stage-space hypotheses, with the size
bounds controlled uniformly in height. The bounds:

* Smallness of the socle: descent at Q to a fixed level.
* Thinness over a residual trace: descent to a tame level, using
  GK dimension for a suitable depth at p.

Also here: descent of a restored eigensymbol.

Then we choose routes (auxiliary levels) and show soundness using
spectral compatibility. The lighting condition of Harbor transfers
to the one for finite patching via spectral support. We conclude
the existence of a Harbor.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Modular.Bridge.Route

open Auto Descent
open Nat (Primes)

variable {p : Primes} {S : Finset Primes} {m : ℕ} {X : Start p}
  (R : Route p S m) {b : Box} {x : X.H}

structure Sound (X : Start p) : Prop where
  clear : Clear X.H R.Q
  good (q) (hq : q ∈ R.Q) (x : X.H) :
    FixedAt q (R.ticket q hq).low x →
    (∀ g ∈ Iq q, X.t (loc q g) x = x + x) →
    (R.ticket q hq).Good x

private lemma outsideQ {q} (h : q ∈ S) : q ∉ R.Q := fun a => R.outside a h

private lemma descend_level (hb : b.Valid p S) (hx : x ∈ R.space b) {f}
    (hf : Based R.Q f) (hs : Sph R.Q (f x)) :
    b.Has p S (f x) ∧ ∀ q ∉ S, FixedAt q ⊤ (f x) := by
  obtain ⟨hw,hy⟩ := R.mem_pier.mp (R.mem_space.mp hx).1
  refine ⟨hy.map_on hb f (fun _ h _ => hf.away (R.outsideQ h)),fun q h => ?_⟩
  by_cases e : q ∈ R.Q
  · exact hs q e
  · exact (hf.away e).fixed (hw.other q h e)

private lemma commute_t {Q} {f : AddMonoid.End X.H} (hf : Based Q f) (g) (x) :
    X.t g (f x) = f (X.t g x) :=
  hf _ (fun _ _ _ _ => X.t_translate ..) _

private lemma inertia_trace {C : Type*} [CommRing C] [TopologicalSpace C]
    {ρ : GRep Gℚ C} {q} (h : ρ.UnramAt q) {g} (hg : g ∈ Iq q) :
    ρ.tr (loc q g) = 2 := by
  rw [← GRep.loc_tr,GRep.tr,h g hg]
  simp

lemma descend (h : R.Sound X) (hb : b.Valid p S) (hx : x ∈ R.space b)
    (ρ : GRep Gℚ ℤ_[p]) (hu : ∀ q ∉ S, ρ.UnramAt q) {n r : ℕ}
    (hr : 0 < r) (hs : B.Shallow p R.a n x)
    (ho : addOrderOf x = p.val ^ (r * 2 ^ R.Q.card))
    (he : ∀ g, X.t g x = ρ.tr g • x) :
    ∃ y, b.Has p S y ∧ addOrderOf y = p.val^r ∧
      (∀ g, X.t g y = ρ.tr g • y) ∧
      (∀ q ∉ S, FixedAt q ⊤ y) ∧ B.Shallow p (ballAct p) n y := by
  have hw := (R.mem_pier.mp (R.mem_space.mp hx).1).1
  have ht q hq := h.good q hq x (hw.low q hq) fun _ hg => by
    rw [he,inertia_trace (hu q (R.outside hq)) hg,two_smul]
  obtain ⟨f,hf,hsp,hfo⟩ := order h.clear R.ticket ht p hr ho
  obtain ⟨hb',hw'⟩ := R.descend_level hb hx hf hsp
  exact ⟨_,hb',hfo,fun g => by rw [commute_t hf,he,hf.smul],hw',
    shallow_ball_map (R.ball_shallow hb hx hs) _ (hf.away (R.outsideQ R.hp))⟩

private lemma square (h : R.Sound X) (hu : ∀ q ∉ S, X.r.UnramAt q)
    (q : R.Q) (hx : x ∈ R.space b) (he : B.Fiber X.t X.r.tr x) :
    ((R.a (B.diamond p m q) - 1) ^ 2 : AddMonoid.End X.H) x = 0 := by
  obtain ⟨q,hq⟩ := q
  have hw := (R.mem_pier.mp (R.mem_space.mp hx).1).1
  have hg := h.good q hq x (hw.low q hq) fun _ hg => by
    rw [he.2,inertia_trace (hu q (R.outside hq)) hg,
      show (2 : ZMod p).val = 2 from ZMod.val_ofNat_of_lt X.two_lt,two_smul]
  rw [a,R.rep_diamond]
  exact hg.2

private lemma iw (hx : x ∈ R.space b)
    (hd : ∀ d, R.a (1,d) x = x) : Iw R.Q x := by
  intro q hq
  have hw := (R.mem_pier.mp (R.mem_space.mp hx).1).1
  apply (R.ticket q hq).iw_fixed (hw.low q hq)
  rw [← R.rep_diamond,← a_apply]
  exact hd _

private def tame (S : Finset Primes) (b : Box) : Level where
  coord q := if q ∈ S then b.K q else ⊤
  full := (eventually_not S).mono (by simp +contextual)

private def target (p : Primes) (S : Finset Primes) (b : Box) (v : ℕ) : Level :=
  (tame S b).update p (LocalLevel.ball p v)

/-- After descent we're in a level that is fixed independently of the stage. -/
private lemma fixed_target (hb : b.Valid p S) (hx : x ∈ R.space b) (hk : p.val • x = 0)
    {n} (hs : B.Shallow p R.a (p.val ^ n) x)
    {f} (hf : Based R.Q f) (hsp : Sph R.Q (f x)) :
    Fixed (target p S b (n+2)) (f x) := by
  obtain ⟨hb',hw'⟩ := R.descend_level hb hx hf hsp
  apply (f x).smooth.fixed_iff.mpr
  intro q
  rw [target]
  by_cases e : q = p
  · subst q
    rw [Level.update_self]
    exact (hf.away (R.outsideQ R.hp)).fixed (R.ball_fixed hb hx hs hk)
  by_cases h : q ∈ S
  · simpa [tame,e,h] using hb'.fixed q h e
  · simpa [tame,e,h] using hw' q h

private lemma finite_level (L : Level) : Finite {x : X.H // Fixed L x ∧ p.val • x = 0} :=
  show Set.Finite {x : X.H | Fixed L x ∧ p.val • x = 0} by
    simpa using H.finite_fixed_killed X.packet L 1

private lemma small (h : R.Sound X) (hb : b.Valid p S) :
    Nat.card {x : X.H // x ∈ R.space b ∧ B.Shallow p R.a 1 x} ≤
      Nat.card {x : X.H // Fixed (target p S b 2) x ∧ p.val • x = 0} ^ (2 ^ R.Q.card) := by
  simp only [B.shallow_one]
  refine card h.clear _ (finite_level _) (fun x hw => R.iw hw.1 fun _ => hw.2.2 _) ?_
  rintro x ⟨hx,hk,hd⟩ f hf hsp
  exact ⟨R.fixed_target hb hx hk (n := 0) (by rw [pow_zero,B.shallow_one]; exact ⟨hk,hd⟩) hf hsp,
    by rw [← map_nsmul,hk,map_zero]⟩

private lemma finite_residual (L : Level) : Finite {x // X.Residual x ∧ Fixed L x} := by
  have : Set.Finite {x : X.H | Fixed L x ∧ p.val • x = 0} := finite_level L
  exact this.subset (show {x | X.Residual x ∧ Fixed L x} ⊆ _ from fun _ hw => ⟨hw.2,hw.1.1⟩)

private lemma thin (h : R.Sound X) (hb : b.Valid p S) (k : ℕ) :
    Nat.card {x // x ∈ R.space b ∧ B.Fiber X.t X.r.tr x ∧
      (∀ d, R.a (1,d) x = x) ∧ B.Shallow p R.a (2 * p.val ^ k) x} ≤
      Nat.card {x // X.Residual x ∧ Fixed (target p S b (k+3)) x} ^ (2 ^ R.Q.card) := by
  refine card h.clear _ (finite_residual _) (fun x hw => R.iw hw.1 hw.2.2.1) ?_
  rintro x ⟨hx,he,_,hs⟩ f hf hsp
  refine ⟨Start.Residual.map he f (fun g => (commute_t hf g x).symm),
    R.fixed_target hb hx he.1 (n := k+1) (hs.mono ?_) hf hsp⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ p.property.two_le

private lemma growth (X : Start p) (S : Finset Primes) (b : Box) (D : ℕ) :
    ∃ k : ℕ, Nat.card {x // X.Residual x ∧ Fixed (target p S b (k+3)) x} ^ D <
      2 ^ (p.val ^ k * p.val ^ k) := by
  obtain ⟨v,hv,h⟩ := X.gk_bound (tame S b) (D * (p.val ^ 3 * p.val ^ 3)) 3
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hv
  rw [pow_mul,pow_add,mul_mul_mul_comm (p.val^k),pow_mul (2 : ℕ)] at h
  exact ⟨k,lt_of_not_ge fun h' => h.not_ge (Nat.pow_le_pow_left h' _)⟩

/-- The stages satisfy B's module-space hypotheses, with bounds
depending only on X, S, the box, and the number of TW primes. -/
theorem uniform (X : Start p) (S : Finset Primes) (hu : ∀ q ∉ S, X.r.UnramAt q)
    (b : Box) (hb : b.Valid p S) (count : ℕ) :
    ∃ size N, ∀ m (R : Route p S m), R.Sound X → R.Q.card = count →
      B.Stage (R.space b) R.a X.t X.r.tr size N := by
  obtain ⟨k,hk⟩ := growth X S b (2 ^ count)
  exact ⟨Nat.card {x : X.H // Fixed (target p S b 2) x ∧ p.val • x = 0} ^ (2 ^ count),
    p.val ^ k,fun _ R h hc =>
    { action := R.action hb
      finite := R.finite b
      killed := fun _ hx => (R.mem_space.mp hx).2
      averaging := R.averaging hb
      lift := fun i hi _ => R.lift hb i hi
      trace := fun g => R.intertwines b _ (X.t_translate g)
      small := by rw [← hc]; exact R.small h hb
      square := fun q _ => R.square h hu q
      thin := (R.thin h hb k).trans_lt (by rw [hc]; exact hk) }⟩

/-! ## The spectral input -/

private lemma good_ticket (X : Start p) {q : Primes} (hp : q ≠ p) (h3 : q ≠ prime3)
    {n : ℕ} (hd : n ∣ q.val - 1) (hn : 1 < n) :
    ∃ T : Ticket q n, ∀ x : X.H, FixedAt q T.low x →
      (∀ g ∈ Iq q, X.t (loc q g) x = x + x) → T.Good x := by
  obtain ⟨τ,ht⟩ := exists_isTameGen q
  obtain ⟨g,hg⟩ := reduceK_surjective (GL2.diag (tameCyclo q τ) 1)
  obtain ⟨T,rfl⟩ := exists_ticket hd hn _ (fun u => by
    obtain ⟨k,rfl⟩ := ht.tameCyclo_gen u
    exact Subgroup.npow_mem_zpowers _ _) g hg
  have le : proIw q ≤ T.low := LocalLevel.le_def.mpr fun r hr => by
    obtain ⟨b,e⟩ := (mem_proIw _).mp hr
    exact T.unip _ _ e.symm
  refine ⟨T,fun x hx he => ⟨hx,?_⟩⟩
  have eq := X.t_diagonal_hereK hp h3 ht hg (hx.mono le)
  rw [he τ ht.mem] at eq
  have eq' := congrArg (hereK q T.step • ·) eq
  rw [smul_add,smul_add,smul_inv_smul] at eq'
  rw [sq,end_mul_apply,Ticket.diff_apply,Ticket.diff_apply,smul_sub]
  exact sub_eq_zero.mpr (sub_eq_sub_iff_add_eq_add.mpr eq'.symm)

lemma exists_sound (hp : p ∈ S) (h3 : prime3 ∈ S)
    {Q} (hm : 0 < m) (ht : B.TW X S Q m) :
    ∃ R : Route p S m, R.Q = Q ∧ R.Sound X := by
  have hp' (q) (h : q ∈ Q) := ne_of_mem_of_not_mem h (Finset.disjoint_left.mp ht.disjoint hp)
  have h3' (q) (h : q ∈ Q) := ne_of_mem_of_not_mem h (Finset.disjoint_left.mp ht.disjoint h3)
  choose tickets good using fun q h => good_ticket X (hp' q h) (h3' q h)
    (ht.dvd q h) (one_lt_pow₀ p.property.one_lt hm.ne')
  exact ⟨⟨hp,h3,Q,ht.disjoint,tickets⟩,rfl,
    fun q h => X.no_new (hp' q h) (h3' q h) (by
      rw [ht.mod_p q h,show (1 + 1 : ZMod p) ^ 2 = 4 by norm_num]
      exact ht.regular q h),good⟩

lemma stage_lit (hb : b.Valid p S) {n c}
    (hs : x ∈ R.safe n) (hx : b.Has p S x)
    {F} (hF : Selector X S b c F) (he : F.op X.t x ≠ 0) :
    B.Lit X S R.Q m c (R.space b) R.a X.t n := by
  obtain ⟨Z,hZ,hsupp⟩ := X.support_select (R.pier b) (R.level b)
    (fun _ => R.fixed) (fun _ => R.divisible hb)
    (fun g _ h => R.pier_map h _ (X.t_translate g)) F
  obtain ⟨hx,hs⟩ := R.safe_box.mp ⟨hs,hx⟩
  have hi := R.intertwines b _ (X.op_translate F)
  refine ⟨_,hi,⟨hi.mem,fun g x _ => X.op_map F _ (X.t_gal g) x⟩,
    ⟨x,hx,hs,he⟩,Z,?_,fun P h x hx => hsupp P h x (R.mem_space.mp hx).1⟩
  intro ρ h
  obtain ⟨ho,hne⟩ := hZ ρ h
  refine ⟨ho.lift,ho.finite_tr,?_,
    hF ρ (ho.mono fun x hx => (R.mem_pier.mp hx).2) hne⟩
  intro q hq hq'
  exact ho.spherical (ne_of_mem_of_not_mem R.hp hq).symm fun x hx =>
    (R.mem_pier.mp hx).1.other q hq hq'

/-! ## Assembly -/

open Filter

def safes (X : Start p) (route : ∀ m, Route p S (m+1)) (m d : ℕ) : AddSubgroup X.H :=
  (route m).safe d

lemma eventual_output (hu : ∀ q ∉ S, X.r.UnramAt q)
    (route : ∀ m, Route p S (m+1)) (hs : ∀ m, (route m).Sound X)
    {count} (hc : ∀ m, (route m).Q.card = count)
    {cost} (hf : ∀ m, B.Fills X S (route m).Q (m+1) cost)
    (hb : b.Valid p S) {c} (hv : ModesValid X S c)
    (hl : Lit X S (safes X route) b c) :
    ∃ C, ∀ r, 0 < r → ∀ᶠ m in atTop,
      B.Output X S (route m).Q (m+1) c ((route m).space b) (route m).a X.t r (C*r) := by
  obtain ⟨d,hd⟩ := hl
  obtain ⟨size,N,hbnd⟩ := uniform X S hu b hb count
  refine ⟨cost size N d,fun r hr => ?_⟩
  filter_upwards [hd,eventually_ge_atTop (cost size N d * r)]
    with m ⟨x,hsafe,hx,F,hF,he⟩ hm
  exact hf m (hbnd _ _ (hs m) (hc m)) hv ((route m).stage_lit hb hsafe hx hF he) r hr
    (le_trans hm (Nat.le_succ _))

end BSD.Modular.Bridge.Route

namespace BSD.Modular.Bridge

open Auto Filter

public theorem harbor_impl {p : Nat.Primes} (X : Start p) (S : Finset Nat.Primes)
    (hp : p ∈ S) (h3 : prime3 ∈ S) (hu : ∀ q ∉ S, X.r.UnramAt q) :
    Nonempty (Harbor X S) := by
  obtain ⟨count,cost,_,patch⟩ := B.patch X S hp hu
  have ex (m : ℕ) : ∃ R : Route p S (m+1),
      R.Sound X ∧ R.Q.card = count ∧ B.Fills X S R.Q (m+1) cost := by
    obtain ⟨Q,hc,_,ht,hf⟩ := patch (m+1) ∅
    obtain ⟨R,rfl,hs⟩ := Route.exists_sound hp h3 (Nat.succ_pos m) ht
    exact ⟨R,hs,hc,hf⟩
  choose route hs hc hf using ex
  refine ⟨{
    safe := Route.safes X route
    map := fun {m} => (route m).safe_map
    old := fun {m _ _} h e => (route m).safe_old h e
    eventually := Route.eventually_safe route
    synthetic := ?_
    restore := ?_ }⟩
  · intro b c hb hv hl y hy ha r hr
    obtain ⟨C,h⟩ := Route.eventual_output hu route hs hc hf hb hv hl
    refine ⟨C*r,(h r hr).mono fun m hm => ?_⟩
    obtain ⟨x,hx,hs',ho,hmini⟩ := hm.synthetic y hy ha
    obtain ⟨hsafe,hbox⟩ := (route m).safe_box.mpr ⟨hx,hs'⟩
    exact ⟨x,hsafe,hbox,ho,hmini⟩
  · intro b c hb hv hl ρ hρ hu' ha
    obtain ⟨C,h⟩ := Route.eventual_output hu route hs hc hf hb hv hl
    refine ⟨C * 2^count,fun r hr => ?_⟩
    obtain ⟨m,hm⟩ := (h (r * 2^count) (by positivity)).exists
    obtain ⟨x,hx,hs',ho,he⟩ := hm.restore ρ hρ hu' ha
    rw [mul_assoc,mul_comm _ r]
    exact (route m).descend (hs m) hb hx ρ hu' hr hs' (by rw [hc m]; exact ho) he

end BSD.Modular.Bridge

end OAI.NumberTheory.BirchSwinnertonDyer
