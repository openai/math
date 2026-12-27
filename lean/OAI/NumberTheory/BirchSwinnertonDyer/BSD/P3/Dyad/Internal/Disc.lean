module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Digit

/-!
# Ball families

Families at nearly constant exponential radius. They can buffer the
addition of a lower level. With the subexponential rank bound we also
verify all clauses of finiteness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

open Real
variable {X Y Z : Obj G P} {c : Width} {a b : ℝ}
  {s t : G.I → ℝ}

/-! ## How packs present -/

namespace Pack

def Shows (S : Pack X) (A : Set (Elt X)) : Prop :=
  ∀ ⦃x⦄, x ∈ S.body → ∃ ξ ∈ A, Rep x ξ
def Contains (S : Pack X) (A : Set (Elt X)) : Prop :=
  ∀ ⦃ξ⦄, ξ ∈ A → ∀ ⦃x⦄, Rep x ξ → x ∈ S.body
def Lifts (S : Pack X) (A : Set (Elt X)) : Prop :=
  ∀ ⦃ξ⦄, ξ ∈ A → ∃ x ∈ S.body, Rep x ξ

def view (x : Pre X) : Elt X := Classical.epsilon (Rep x)

variable {S T : Pack X} {A B : Set (Elt X)}

theorem view_eq {x : Pre X} {ξ} (r : Rep x ξ) : view x = ξ :=
  (Classical.epsilon_spec (p := Rep x) ⟨_,r⟩ : Rep x (view x)).unique r

namespace Shows

theorem mem (h : S.Shows A) : Set.MapsTo view S.body A :=
  fun _ hx => let ⟨_,a,r⟩ := h hx; (view_eq r).symm ▸ a

theorem rep (h : S.Shows A) {x} (hx : x ∈ S.body) : Rep x (view x) :=
  let ⟨_,_,r⟩ := h hx; (view_eq r).symm ▸ r

theorem plot (h : S.Shows A) : Plot S view :=
  ⟨view_eq Rep.zero,fun u _ hx => view_eq ((h.rep hx).op u)⟩

theorem subset (h : S.Shows A) (k : T.Contains A) : S.body ⊆ T.body :=
  fun _ hx => k (h.mem hx) (h.rep hx)

theorem mono (h : S.Shows A) (he : A ⊆ B) : S.Shows B :=
  fun _ hx => ⟨_,he (h.mem hx),h.rep hx⟩

theorem add (h : S.Shows A) (k : T.Shows B) : (S+T).Shows (A+B) := by
  intro _ hx
  rw [add_body] at hx
  obtain ⟨_,hx,_,hy,rfl⟩ := hx
  exact ⟨_,Set.add_mem_add (h.mem hx) (k.mem hy),(h.rep hx).add (k.rep hy)⟩

theorem neg (h : S.Shows A) : (-S).Shows (-A) := by
  intro x hx
  have hx : -x ∈ S.body := by simpa using hx
  exact ⟨_,Set.neg_mem_neg.mpr (h.mem hx),by simpa using (h.rep hx).neg⟩

theorem image (h : S.Shows A) {p : Raw X Y} {f} (d : Direct p f) :
    (S.image p).Shows (f '' A) := by
  intro _ hx
  rw [image_body] at hx
  obtain ⟨_,hx,rfl⟩ := hx
  exact ⟨_,⟨_,h.mem hx,rfl⟩,d (h.rep hx)⟩

end Shows

theorem Contains.lifts (h : S.Contains A) : S.Lifts A :=
  fun ξ hx => let ⟨_,r⟩ := exists_rep ξ; ⟨_,h hx r,r⟩

theorem Contains.mono (h : S.Contains A) (he : B ⊆ A) : S.Contains B :=
  fun _ hx => h (he hx)

theorem Contains.add (h : S.Contains A) (k : T.Lifts B) : (S+T).Contains (A+B) := by
  rintro _ ⟨ξ,hx,η,hy,rfl⟩ z r
  obtain ⟨y,hy,q⟩ := k hy
  have w : Rep (z-y) ξ := by simpa using r.sub q
  rw [add_body]
  exact ⟨_,h hx w,_,hy,sub_add_cancel _ _⟩

theorem Lifts.via (h : S.Lifts A) : A ⊆ view '' S.body :=
  fun _ hx => let ⟨_,a,r⟩ := h hx; ⟨_,a,view_eq r⟩

theorem Lifts.image (h : S.Lifts A) {p : Raw X Y} {f} (d : Direct p f) :
    (S.image p).Lifts (f '' A) := by
  rintro _ ⟨ξ,hx,rfl⟩
  obtain ⟨_,a,r⟩ := h hx
  exact ⟨_,run_mem p a,d r⟩

end Pack

/-! ## Dials -/

def Width.step (c : Width) (i : G.I) : ℝ := exp (-(2*c.c*i.T))
def Width.η (c : Width) (i : G.I) : ℝ := 2 * exp (-(c.c*i.T))

theorem Width.η_le (c : Width) (i : G.I) : c.η i ≤ 2 :=
  (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_pos c.pos i.T_pos).le)) (by norm_num)).trans (mul_one _).le

namespace Dial
variable (j : Dial G c)

def warp (i : G.I) : ℝ := j i * c.step i

theorem warp_up (i) : j.up.warp i = j.warp i + c.step i := by
  simp [warp,up,add_mul]

theorem warp_bound : ∀ᶠ i in G.F, |j.warp i| ≤ c.η i := by
  obtain ⟨K,h⟩ := j.bound
  filter_upwards [h,G.large c.pos (K+1)] with i hi hk
  have b : -(K:ℝ) ≤ j i := by exact_mod_cast hi.1
  have a : (j i : ℝ) ≤ c.stop i + (K:ℝ) := by exact_mod_cast hi.2
  have v : |(j i : ℝ)| ≤ 2 * exp (c.c*i.T) := by
    simp only [Width.stop,Int.cast_add,Int.cast_one] at a
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (exp (c.c*i.T)), exp_pos (c.c*i.T)]
  rw [warp,Width.step,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right v (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add, show _ + _ = -(c.c*i.T) by ring]
  exact le_rfl

theorem warp_small : ∀ᶠ i in G.F, -2 ≤ j.warp i ∧ j.warp i ≤ 2 :=
  j.warp_bound.mono fun i hi => abs_le.mp (hi.trans (c.η_le i))

def rad (s : G.I → ℝ) (i) := s i + j.warp i
def ball (X : Obj G P) (s) := X.std.pack (j.rad s)

end Dial

def slope (G : Grid) (a : ℝ) (i : G.I) := a*i.T

structure Rate (s : G.I → ℝ) (a b : ℝ) : Prop where
  lo {x} : x < a → ∀ᶠ i in G.F, x*i.T ≤ s i
  hi {x} : b < x → ∀ᶠ i in G.F, s i ≤ x*i.T

theorem Rate.of_le (h : ∀ᶠ i in G.F, a*i.T ≤ s i ∧ s i ≤ b*i.T) : Rate s a b :=
  ⟨fun hx => h.mono fun i hi => (mul_lt_mul_of_pos_right hx i.T_pos).le.trans hi.1,
    fun hx => h.mono fun i hi => hi.2.trans (mul_lt_mul_of_pos_right hx i.T_pos).le⟩

theorem rate (G) (a) : Rate (slope G a) a a :=
  Rate.of_le (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

open Pack

def Disc (X : Obj G P) (s : G.I → ℝ) (c) : Strip (Elt X) c :=
  fun j => view '' (j.ball X s).body

def disc (X : Obj G P) (a : ℝ) : Strip (Elt X) narrow := Disc X (slope G a) narrow

namespace Rate

variable (h : Rate s a b)
include h
variable {x : ℝ}

theorem adjust (C : ℝ) (he : ∀ᶠ i in G.F, |t i - s i| ≤ C) : Rate t a b where
  lo hx := by
    obtain ⟨_,hy,hya⟩ := exists_between hx
    filter_upwards [h.lo hya,G.big_gap hy C,he] with i hi hg he
    linarith [(abs_le.mp he).1]
  hi hx := by
    obtain ⟨_,hby,hy⟩ := exists_between hx
    filter_upwards [h.hi hby,G.big_gap hy C,he] with i hi hg he
    linarith [(abs_le.mp he).2]

theorem rad (j : Dial G c) : Rate (j.rad s) a b :=
  h.adjust 2 (j.warp_small.mono fun i hi => by simpa [Dial.rad] using abs_le.mpr hi)

theorem level {u : Pre X} (lt : b < x) (hu : u ∈ (X.std.pack s).body) :
    X.std.Level x u :=
  let ⟨_,l,k⟩ := exists_between lt
  ⟨_,k,X.std.pack_mono (h.hi l) hu⟩

theorem mem {u : Pre X} (hu : X.std.Level a u) : u ∈ (X.std.pack s).body :=
  let ⟨_,l,u⟩ := hu; X.std.pack_mono (h.lo l) u

variable (X)

theorem shows (lt : b < x) : (X.std.pack s).Shows (lvl (Elt X) x) :=
  fun _ hu =>
    let l := h.level lt hu
    let ⟨_,r⟩ := l.bdd.rep
    ⟨_,r.level.mpr l,r⟩

theorem shows_ball (j : Dial G c) : (j.ball X s).Shows (Disc X s c j) :=
  fun _ hu => ⟨_,⟨_,hu,rfl⟩, ((h.rad j).shows X (lt_add_one b)).rep hu⟩

theorem lifts_ball (j : Dial G c) : (j.ball X s).Lifts (Disc X s c j) := by
  rintro _ ⟨_,hu,rfl⟩; exact ⟨_,hu,(h.shows_ball X j).rep hu⟩

/-- Cellwise buffer for any lower slope. -/
theorem growth (j : Dial G c) (hx : x < a - 2*c.c) :
    ∀ᶠ i in G.F, exp (j.rad s i) + exp (x*i.T) ≤ exp (j.up.rad s i) := by
  filter_upwards [(h.rad j).lo (show x+2*c.c < a by linarith)] with i hi
  have e : j.up.rad s i = j.rad s i + c.step i := by simp [Dial.rad,j.warp_up,add_assoc]
  rw [e,exp_add]
  calc
    _ ≤ exp (j.rad s i) + exp (j.rad s i + -(2*c.c*i.T)) :=
      add_le_add le_rfl (exp_monotone (by linarith))
    _ = exp (j.rad s i) * (c.step i + 1) := by rw [exp_add, Width.step]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

variable {X}

theorem slide {j : Dial G c} {u v : Pre X} (hu : u ∈ (j.ball X s).body)
    (hv : X.std.Level (a - 2*c.c) v) :
    u+v ∈ (j.up.ball X s).body := by
  obtain ⟨y,hy,hv⟩ := hv
  refine body_mono' (T := j.up.ball X s) (S := j.ball X s + X.std.ball y)
    ((h.growth j hy).mono fun i hi => (X.std i).plus hi) ?_
  rw [add_body]; exact Set.add_mem_add hu hv

variable (X)

theorem contains_next (j : Dial G c) : (j.up.ball X s).Contains (Disc X s c j) := by
  intro ξ hξ u r
  obtain ⟨v,hv,q⟩ := h.lifts_ball X j hξ
  simpa using h.slide hv (r.sub_tiny q _)

theorem contains_ball (j : Dial G c) : (j.ball X s).Contains (Disc X s c j.dn) := by
  simpa using h.contains_next X j.dn

theorem buffer (c) : Buffer (Disc X s c) (a - 2*c.c) where
  presentation := by
    refine ⟨X,_,_,((rate G (b+1)).shows X (lt_add_one _)).plot,
      ⟨fun k => X.std.pack (fun i => s i + k * c.step i)⟩,
      fun j => ⟨?_,rfl⟩⟩
    exact X.std.pack_mono ((h.rad j).hi (lt_add_one _))
  step := by
    intro j ξ hξ
    obtain ⟨u,r⟩ := exists_rep ξ
    exact ⟨_,h.contains_next X j hξ r,view_eq r⟩
  slide := by
    intro j ξ η hξ l
    obtain ⟨_,hu,r⟩ := h.lifts_ball X j hξ
    obtain ⟨_,q⟩ := exists_rep η
    exact ⟨_,h.slide hu (q.level.mp l),view_eq (r.add q)⟩

theorem fits (c) (lt : b < x) : Fits (Disc X s c) x := by
  rintro j _ ⟨_,hu,rfl⟩
  exact ((h.rad j).shows X lt).mem hu

end Rate

theorem disc_buffer (X : Obj G P) (a) : Buffer (disc X a) (a-1) :=
  ((rate G a).buffer X narrow).mono (by simp [narrow]; linarith)

theorem disc_fits (X : Obj G P) (lt : a < b) : Fits (disc X a) b :=
  (rate G a).fits X narrow lt

/-! ## Finiteness -/

def tEnv : Envelope :=
  ⟨fun n => 2^n, fun _ => by positivity, by
    simpa [Envelope.poly,show ∀ n : ℕ, (0:ℝ) ≤ 2^n by intro; positivity] using
      (Envelope.poly Bound.Growth.id).below⟩

theorem modEnv (p : Envelope) : Moderate (rep (fun i : G.I => p i.n)) :=
  Moderate.of_bound fun ε he => (G.tendsto_n.eventually (p.below ε he)).mono fun i hi =>
    by rw [abs_of_nonneg (p.nonneg _)]; exact hi

variable [P.Saturated]

private theorem cost_ball (hx : SubexpRank X) (a b : ℝ) :
    ∃ x : H G, Moderate x ∧ (X.std.ball a).cost (X.std.ball b) ≤ x.val := by
  obtain ⟨p,hp⟩ := hx
  let q := Envelope.const 1 + Envelope.const (a-b) * tEnv
  refine ⟨_,modEnv (p * q),offer_mono (Eventually.of_forall fun i => ?_)⟩
  have k : log (1 + exp (a*i.T) / exp (b*i.T)) ≤ q i.n := by
    rw [← exp_sub, ← sub_mul,log_le_iff_le_exp (by positivity)]
    change _ ≤ exp (|1| + |a-b| * i.T)
    rw [abs_one,exp_add]
    have w := add_one_le_exp 1
    have u := exp_monotone (mul_le_mul_of_nonneg_right (le_abs_self (a-b)) i.T_pos.le)
    have r : 1 ≤ exp (|a-b| * i.T) := one_le_exp (mul_nonneg (abs_nonneg _) i.T_pos.le)
    nlinarith
  beta_reduce
  rw [← ENNReal.toReal_ofReal ((p*q).nonneg i.n), EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
    EReal.coe_ennreal_le_coe_ennreal_iff, Envelope.mul_apply,ENNReal.ofReal_mul (p.nonneg _)]
  exact ((X i).h_ball_upper (exp_pos _) (exp_pos _)).trans
    (mul_le_mul' (hp i) (ENNReal.ofReal_le_ofReal k))

open Raw in
theorem SubexpRank.finiteSpace (hx : SubexpRank X) : FiniteSpace (Elt X) where
  recognize b := by
    refine ⟨_,(sub_one_lt b).le,fun L S φ p => ?_⟩
    obtain ⟨V,s,k⟩ := joint (fun u v => Rep v (φ u)) (fun _ _ => exists_rep _)
      (S := S) (fun _ hu _ r o => by rw [p.op _ hu]; exact r.op o)
    refine ⟨(V ⊓ (X.std.ball (b-1)).preimage p2).image p1, ?_⟩
    rw [image_body,inf_body,preimage_body]
    constructor
    · intro _ hu
      obtain ⟨z,hz,rfl⟩ := s.ge hu
      exact fun l => ⟨z,⟨hz,((k z hz).level.mp l).mem⟩,rfl⟩
    · rintro _ _ ⟨z,⟨hz,h⟩,rfl⟩
      exact (k z hz).level.mpr ⟨_,sub_one_lt _,h⟩
  bounds a b := by
    obtain ⟨x,m,h⟩ := cost_ball hx a (b-1)
    refine ⟨x,m,Upper.by_plot ((rate G a).shows X (lt_add_one _)).plot ?_ _ h ?_⟩
    · intro ξ l
      obtain ⟨_,r⟩ := exists_rep ξ
      exact ⟨_, (r.level.mp l).mem, view_eq r⟩
    · exact fun _ _ h => ((rate G (b-1)).shows X (sub_one_lt b)).mem h
  high c a := ⟨_, ((rate G (a+2*c.c)).buffer X c).mono (by simp)⟩
  low c a := ⟨_,((rate G (a-1)).buffer X c).belt,(rate G (a-1)).fits X c (sub_one_lt a)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
