module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Add

/-!
# Routing, emission and completion

Expand the symbol at the root to a fixed depth; each term
has emitted powers of u and v, and the residual factor (edge
scalars, terminal symbols, local residuals and corrections).
For the term we have statistics encoding a distribution
of chips across the binomial indices. This uses completion
of lost shares and optimal assignment of terminal shares.
Thus the exponents of u and v in the statistics are at least
the emitted ones; the deficit is small; and we can pay for
the residual factor at the price of that deficit plus the
scalar statistic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

variable {s : Scale} {I K : Type} [Fintype K] {P : K → Pencil}
  {R : Type*} [CommRing R] [Algebra ℚ R] {v : Hall s I P R}

def Flow (d : Scene s P) (b : v.Ledger) (J : Node s.n) (q loss : ℕ)
    (F : ℝ) (x : R) : Prop :=
  Sums (fun y => ∃ l r a c p, Stats J q (l+a) (r+c) p ∧ a+c ≤ loss ∧
    ∃ z, y = v.chip d.u.s ^ l * v.chip d.v.s ^ r * z ∧
      Covers b (p+a*d.A+c*d.B) ((a+c) • d.w) F z) x

variable {d : Scene s P} {b : v.Ledger} {J : Node s.n} {j q loss : ℕ} {F F' : ℝ} {x y : R}

namespace Flow

lemma zero : Flow d b J q loss F 0 := Sums.zero

lemma add (hx : Flow d b J q loss F x) (hy : Flow d b J q loss F y) :
    Flow d b J q loss F (x+y) := Sums.add hx hy

lemma mono {loss'} (hx : Flow d b J q loss F x) (hl : loss ≤ loss') (hf : F ≤ F') :
    Flow d b J q loss' F' x :=
  Sums.mono hx fun _ ⟨_,_,_,_,_,h,le,_,e,c⟩ =>
    ⟨_,_,_,_,_,h,le.trans hl,_,e,c.mono le_rfl le_rfl hf⟩

lemma mul {q' loss'} (hx : Flow d b J q loss F x) (hy : Flow d b J q' loss' F' y) :
    Flow d b J (q+q') (loss+loss') (F+F') (x*y) := by
  refine Sums.mul hx hy ?_
  rintro _ _ ⟨l,r,a,c,p,h,le,z,rfl,cz⟩ ⟨l',r',a',c',p',h',le',z',rfl,cz'⟩
  refine ⟨l+l',r+r',a+a',c+c',p+p',?_,by omega,z*z',by ring,?_⟩
  · convert h.add h' using 1 <;> omega
  · convert cz.mul cz' using 1
    · push_cast; ring
    · rw [← add_smul,add_add_add_comm]

lemma land (hx : Covers b (q*d.H J) (q • d.W J) F x) (hl : q*J.dia ≤ loss) :
    Flow d b J q loss F x := by
  obtain ⟨a,c,p,h,e⟩ := Stats.land J q d.A d.B
  refine Sums.term ⟨0,0,a,c,p,by simpa,h.size.trans_le hl,x,by simp,?_⟩
  rw [e,h.size,mul_smul]; exact hx

lemma lost (hx : Covers b 0 0 F x) (hl : q*J.dia ≤ loss) :
    Flow d b J q loss F x :=
  land (hx.mono (mul_nonneg (Nat.cast_nonneg _) d.H0) (fun _ => Nat.zero_le _) le_rfl) hl

lemma adjust (hx : Flow d b J q loss F x) (e : Correction b y x) :
    Flow d b J q loss (F+1) y := by
  obtain ⟨z,rfl,c⟩ := e
  have g : Flow d b J 0 0 1 z := lost c (by simp)
  simpa using hx.mul g

private lemma up {t} (hx : Flow d b (J.kid t) q loss F x)
    (hy : Covers b (q*Real.log (J.pay t)) 0 F' y) :
    Flow d b J q loss (F'+F) (y*x * (v.chip (d.z t).s ^ J.emit t)^q) := by
  let z := v.chip (d.z t).s
  refine Sums.elim (Q:=fun x => Flow d b J q loss (F'+F) (y*x * (z ^ J.emit t)^q))
    hx (by rw [mul_zero,zero_mul]; exact zero)
    (fun _ _ h g => by rw [mul_add,add_mul]; exact h.add g) ?_
  rintro _ ⟨l,r,a,c,p,h,le,w,rfl,cw⟩
  refine Sums.term ⟨q*J.dx t + l,q*J.dy t + r,a,c,_,by rw [add_assoc,add_assoc]; exact h.edge,
    le,y*w,?_,by simpa [add_assoc] using hy.mul cw⟩
  rw [← pow_mul,mul_comm (J.emit t),
    show z = cond t (v.chip d.u.s) (v.chip d.v.s) by cases t <;> rfl,
    J.proceeds]; ring

end Flow

namespace Scale

def rent (s : Scale) (L : ℕ) := visits L * (s.t:ℝ)^7


lemma rent_base (s : Scale) (L) : (s.t:ℝ)^6 ≤ s.rent L :=
  (pow_le_pow_right₀ s.t1 (show 6 ≤ 7 by decide)).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast visits_pos L))

lemma rent_next (s : Scale) (L) :
    ((s.t:ℝ)^6 + s.rent L) + ((s.t:ℝ)^6 + s.rent L) + 3*s.t ≤ s.rent (L+1) := by
  unfold rent; rw [visits_succ]; push_cast
  linarith [le_self_pow₀ s.t1 (by decide : 6 ≠ 0),
    mul_le_mul_of_nonneg_right s.big' (show 0 ≤ (s.t:ℝ)^6 by positivity)]

lemma rent_cap {L} (h : visits L ≤ s.t) : s.rent L ≤ (s.t:ℝ)^8 := by
  rw [rent,pow_succ' _ 7]; gcongr

lemma fee_local (hq : q*s.n ≤ s.t*s.D) (hf : F ≤ s.n * (s.t:ℝ)^5) :
    q*F ≤ (s.t:ℝ)^6 * s.D :=
  calc
    _ ≤ q * (s.n * (s.t:ℝ)^5) := by gcongr
    _ ≤ (s.t*s.D) * (s.t:ℝ)^5 := by rw [← mul_assoc]; gcongr 1; exact_mod_cast hq
    _ = _ := by ring

lemma local_extra (hq : q*s.n ≤ s.t*s.D) :
    (q:ℝ) * s.t / s.D ≤ (s.t:ℝ)^2 / s.N := by
  rw [div_le_div_iff₀ s.D0 s.N0,mul_right_comm (q:ℝ),pow_two,mul_right_comm (s.t:ℝ)]
  gcongr 1
  exact_mod_cast (Nat.mul_le_mul_left q s.lo).trans hq

end Scale

lemma Scene.Row.land (hx : d.Row J j b) (hs : Slot s J j) (hq : q*s.n ≤ s.t*s.D) :
    Flow d b J q (q*J.dia) ((s.t:ℝ)^6) (v.chip (d.tree J)^q) :=
  .land (Rated.cover hx q ((d.safe hs).mono (d.low_le hs)) (Scale.local_extra hq)
    (Scale.fee_local hq (d.work_small hs))) le_rfl

lemma Flow.edge {t} (hx : Flow d b (J.kid t) q loss F (v.chip (d.tree (J.kid t))^q))
    (hp : Tolls J t b) (hq : q*s.n ≤ s.t*s.D) :
    Flow d b J q loss ((s.t:ℝ)^6+F) (v.stem d J t ^ q) := by
  have low : 3*s.n ≤ s.n * (s.t:ℝ)^5 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((show (3:ℝ) ≤ s.t by linarith [s.big']).trans
      (le_self_pow₀ s.t1 (by decide))) s.n0.le
  rw [Hall.stem,mul_pow,mul_pow]
  apply hx.up
  simpa using Rated.clean hp (.nat (J.pay_pos _)) q (Scale.fee_local hq low)

variable {W u L : ℕ}

def Passage (d : Scene s P) (J : Node s.n) (W u L : ℕ) (b : v.Ledger) : Prop :=
  ∀ m ≤ s.n, Flow d b J (u*m) (s.loss W L u (u*m)) (s.rent L) (v.chip (d.tree J)^(u*m))

namespace Passage

lemma last (hx : d.Catalog b J j) (hs : Slot s J j)
    (hu : u*s.n*s.n ≤ s.t*s.D) (hd : J.dia ≤ W) :
    Passage d J W u L b :=
  fun m hm => (hx.row.land hs (le_trans (by gcongr) hu)).mono
    ((Nat.mul_le_mul_left _ hd).trans (Nat.le_add_right ..)) (s.rent_base L)

lemma empty (hx : d.tree J = 0) : Passage d J W u L b := by
  intro m _
  rw [hx,v.chip_zero]
  rcases Nat.eq_zero_or_pos (u*m) with e|e
  · rw [e,pow_zero]
    apply Flow.lost _ (by simp)
    exact Covers.one.mono le_rfl le_rfl (by unfold Scale.rent; positivity)
  · rw [zero_pow e.ne']; exact .zero

lemma split (hu : u*s.n*s.n ≤ s.t*s.D)
    (pass : ∀ t, Tolls J t b ∧ Passage d (J.kid t) W u L b)
    (send : ∀ m ≤ s.n, Burst d b J u m (2*s.t) (3*s.t)) :
    Passage d J W u (L+1) b := by
  have edge (t) (m) (hm : m ≤ s.n) :=
    ((pass t).2 m hm).edge (pass t).1 (le_trans (by gcongr) hu)
  intro m hm
  refine Sums.elim (send m hm) Flow.zero (fun _ _ => Flow.add) ?_
  rintro _ ⟨l,r,le,ge,z,rfl,c⟩
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le le
  have lost : Flow d b J (u*p) (u*p*s.n) (3*s.t) z :=
    Flow.lost c (Nat.mul_le_mul_left _ J.dia_le)
  rw [mul_add,mul_add]
  exact (((edge false l (by omega)).mul (edge true r (by omega))).mul lost).mono
    (Scale.loss_next (Nat.mul_le_mul_left u (by omega))) (s.rent_next L)

end Passage

namespace Plan
variable (d)

private lemma passage (hs : Slot s J j) (hd : J.dia ≤ W * 2^L)
    (hu : 0 < u) (hq : u*s.n*s.n ≤ s.t*s.D) :
    Plan (6*s.n*visits L) (fun b : v.Ledger => d.Catalog b J j)
      (Passage d J W u L) := by
  induction L generalizing j J with
  | zero => exact free fun _ h => .last h hs hq (by simpa using hd)
  | succ L ih =>
    rcases Nat.eq_zero_or_pos J.dia with leaf | hJ
    · exact free fun _ h => .last h hs hq (by omega)
    by_cases hx : d.tree J = 0
    · exact free fun _ _ => .empty hx
    cases j with
    | zero => exact (hJ.ne' hs.leaf).elim
    | succ j =>
      have recs (t) : Plan (6*s.n*visits L) (fun b : v.Ledger => d.Catalog b J (j+1))
          (Passage d (J.kid t) W u L) := by
        refine (ih (hs.down t) ?_).pre (fun _ h => (h.next hJ hx t).2)
        rw [pow_succ,← mul_assoc] at hd
        have := J.shorter t; omega
      rw [visits_succ,mul_add,mul_add,mul_one]
      refine (((recs false).pair (recs true)).pair (bursts d hs hJ hx hu hq)).map ?_
      rintro b h ⟨⟨l,r⟩,send⟩
      exact .split hq (fun t => ⟨(h.next hJ hx t).1,by cases t <;> assumption⟩) send


lemma route (hu : 0 < u) (hq : u*s.n*s.n ≤ s.t*s.D)
    (hs : visits L ≤ s.t) (hd : W * 2^L = s.n) :
    Plan (s.N*s.t^9) (d.Input (v:=v)) fun b =>
      Flow d b (Node.top s.n) (u*s.n) (s.loss W L u (u*s.n)) ((s.t:ℝ)^9)
        (v.d.T d.x (s.coin (u*s.n*s.n))) := by
  have print := v.chip_root d.x s.n (u*s.n)
  rw [← d.root] at print
  refine ((((root_catalog d).cut (passage d (W:=W) (L:=L) (s.slot _) ?_ hu hq)).pair
    ((v.printed _ _).adjust print)).map ?_).mono ?_
  · rw [hd,Node.dia_top]
  · rintro b _ ⟨g,c⟩
    exact ((g s.n le_rfl).adjust c).mono le_rfl (by
      linarith [Scale.rent_cap hs,
        mul_le_mul_of_nonneg_left s.big' (show 0 ≤ (s.t:ℝ)^8 by positivity),
        one_le_pow₀ s.t1 (n:=8)])
  · have h : 6*s.n*visits L ≤ 12*(s.N*s.t^8) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by linarith [s.hi]) (hs.trans (Nat.le_self_pow (by decide) _))
    have : 0 < s.N*s.t^8 := Nat.mul_pos s.Npos (pow_pos s.tpos _)
    linarith [Nat.mul_le_mul_left (s.N*s.t^8) s.big]

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
