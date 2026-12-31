module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Sails

/-!
# A Display model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Kaleid Kaleid.Air Film Plan Filter
open Real (log exp)
set_option autoImplicit false
variable {O : Type} [CommRing O] {P : Params O}

variable {j : Job P} {X : Type} {g : ℝ} {S T : State j X}

/-- Make the entire binning in one plan. -/
lemma bins (h : GoodSize j g) {x : Pic P X} (hx : Cable S (exp g) x) (i b)
    (first : ∀ t, S.sees t → Palm t.tube i (rung j.μ b 0) b (t.ev x)) :
    ∃ T, Run S T (exp (-g)) (1600*g) ∧
      ∃ n : ℕ, n ≤ exp (3*g) ∧
        ∃ y : ℕ → Pic P X, (∀ k, Cable T (exp (1600*g)) (y k)) ∧
          ∀ t, T.sees t → Portion j.μ t.tube i b (t.ev x) n (fun k => t.ev (y k)) := by
  let n := ⌈exp (2*g)⌉₊
  have n₀ : 0 < n := by unfold n; positivity
  have l := h.large
  have u := Real.add_one_le_exp g
  have v := Real.add_one_le_exp (2*g)
  have n₁ : n ≤ exp (3*g) := by
    refine (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_
    rw [show 3*g = 2*g+g by ring,Real.exp_add]
    nlinarith
  have n₂ : (n:ℝ)*exp (-(4*g)) ≤ exp (-g) := by
    rw [show -g = 3*g + -(4*g) by ring,Real.exp_add]
    gcongr

  have f : g ≤ 4*g := by linarith
  let d := 200*(4*g)
  have d₀ : g ≤ d := by unfold d; linarith
  obtain ⟨T,r,e⟩ := batch (c := exp (-(4*g))) (g := d) (s := Finset.range n) (S := S)
    (p := fun k => Cleaved i (rung j.μ b k) d x) (fun k _ U hu => by
      obtain ⟨W,r,w⟩ := cleave (h.up f) ((hx.grow hu).more (Real.exp_le_exp.mpr f)) i _
        (rung_far j.pos.le j.le b k)
      exact ⟨W,r,fun _ => w.grow⟩)
  have x' := (hx.grow r.grow).more (Real.exp_le_exp.mpr d₀)
  have cuts (k) : ∃ y : Bool → Pic P X, (∀ c, Cable T (exp d) (y c)) ∧
      (∀ t, T.sees t → Cleave t.tube i (rung j.μ b k) (t.ev x) (fun c => t.ev (y c))) ∧
      (k = 0 → y b = x) ∧ (n ≤ k → y b = 0) := by
    by_cases hk : k = 0
    · subst k
      obtain ⟨y,c,a,-,b⟩ := fixed x' fun t m => first _ (r.grow.2 t m)
      exact ⟨y,c,b,fun _ => a,fun l => (n₀.not_ge l).elim⟩
    rcases lt_or_ge k n with p|p
    · obtain ⟨y,c,v⟩ := e T le_rfl k (by simpa)
      exact ⟨y,c,v,fun h => (hk h).elim,fun l => (p.not_ge l).elim⟩

    have km : exp g ≤ k*(j.μ/2) := by
      calc
        _ = exp (2*g) * exp (-g) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul ((Nat.le_ceil _).trans (Nat.cast_le.mpr p))
          h.fine (by positivity) (by positivity)
    have bound t (m : T.sees t) : Palm t.tube i (rung j.μ b k) (!b) (t.ev x) := by
      have a := hx.clip t (r.grow.2 t m) i
      cases b
      · exact a.1.above (by rw [rung]; linarith [j.le])
      · exact a.2.below (by rw [rung]; linarith)
    obtain ⟨y,c,-,a,q⟩ := fixed x' bound
    exact ⟨y,c,q,fun h => (hk h).elim,fun _ => by simpa using a⟩
  choose z c cl a last using cuts
  rw [Finset.card_range] at r
  refine ⟨T,(r.paid n₂).up (by unfold d; linarith),n,n₁,
    fun k => z k b - z (k+1) b,fun k => ((c k b).sub (c _ b)).more ?_,?_⟩
  · rw [show 1600*g = 2*d by unfold d; ring]
    exact add_exp_le (l.trans d₀)
  intro t m
  simp only [map_sub]
  exact portion j.pos.le (fun k => cl k t m) (by rw [a 0 rfl])
    (fun k l => by rw [last k l,map_zero])

abbrev Troupe (j : Job P) (X : Type) := @Theatre.tube _ _ P j X
abbrev Scene' (j : Job P) (X : Type) := Scene (Troupe j X)

def lit (j : Job P) (x : Pic P X) : Lampion (Troupe j X) := fun t => t.ev x

def Shows (S : State j X) (r : ℝ) (f : Scene' j X) :=
  ∃ x, Cable S r x ∧ Match S.sees f (lantern (lit j x))

variable {a b : ℝ} {f f' : Scene' j X}

namespace Shows

lemma grow (h : Shows S a f) (l : S ≤ T) : Shows T a f := by
  obtain ⟨x,c,m⟩ := h
  exact ⟨x,c.grow l,m.mono fun _ e t ht => e t (l.2 t ht)⟩

lemma more (h : Shows S a f) (l : a ≤ b) : Shows S b f := by
  obtain ⟨x,c,m⟩ := h
  exact ⟨x,c.more l,m⟩

lemma like (h : Shows S a f') (l : T ≤ S) (e : Match T.sees f f') : Shows S a f := by
  obtain ⟨x,c,m⟩ := h
  refine ⟨x,c,?_⟩
  filter_upwards [e,m] with _ i p t ht w b
  exact (i t (l.2 t ht) w b).trans (p t ht w b)

lemma zero : Shows S 0 0 := by
  refine ⟨0,.zero le_rfl,.of_forall fun _ _ _ _ _ => ?_⟩
  simp [lantern,lit]


lemma add (h : Shows S a f) (k : Shows S b f') : Shows S (a+b) (f+f') := by
  obtain ⟨x,c,m⟩ := h
  obtain ⟨y,d,e⟩ := k
  refine ⟨x+y,c.add d,?_⟩
  filter_upwards [m,e] with _ i p t ht w b
  simp only [Pi.add_apply,map_add,i t ht w b,p t ht w b]
  simp only [lantern,lit,map_add]

lemma neg (h : Shows S a f) : Shows S a (-f) := by
  obtain ⟨x,c,m⟩ := h
  refine ⟨-x,c.neg,?_⟩
  filter_upwards [m] with _ i t ht w b
  simp only [Pi.neg_apply,map_neg,i t ht w b]
  simp only [lantern,lit,map_neg]

lemma sum {F : ℕ → Scene' j X} {n} (h : ∀ i ∈ Finset.range n, Shows S a (F i)) :
    Shows S (n*a) (∑ i ∈ Finset.range n, F i) := by
  induction n with
  | zero => simpa using zero (S := S)
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih fun i m => h i (Finset.range_mono (Nat.le_succ _) m)).add (h n (by simp))

end Shows

def fuel (d : ℕ) : ℝ := 4000^d
lemma fuel_large (d) : 1 ≤ fuel d := one_le_pow₀ (by norm_num)

def Paint (S : State j X) (a : ℝ) (d : ℕ) (f : Scene' j X) :=
  ∀ T ≥ S, ∀ r ≥ a, ∃ U, Run T U (exp (-r)) (fuel d*r) ∧ Shows U (exp (fuel d*r)) f


variable {d : ℕ}

namespace Paint

lemma weaken (h : Paint S a d f) (l : S ≤ T) (u : a ≤ b) : Paint T b d f :=
  fun _ k _ v => h _ (l.trans k) _ (u.trans v)

lemma neg (h : Paint S a d f) : Paint S a d (-f) := by
  intro T l r u
  obtain ⟨U,c,v⟩ := h T l r u
  exact ⟨U,c,v.neg⟩

lemma step (size : GoodSize j a)
    (h : ∀ T ≥ S, ∀ r ≥ a, GoodSize j r →
      ∃ U, Run T U (exp (-r)) (1600*r) ∧
        ∃ n : ℕ, n ≤ exp (3*r) ∧
          ∃ F : ℕ → Scene' j X, (∀ k, Paint U (1600*r) d (F k)) ∧
            Match U.sees f (∑ k ∈ Finset.range n, F k)) :
    Paint S a (d+1) f := by
  intro T l r u
  have p := size.large.trans u
  have v : a ≤ 2*r := by linarith
  let z := 1600*(2*r)
  obtain ⟨U,o,n,b,F,w,e⟩ := h T l _ v (size.up v)
  obtain ⟨W,c,y⟩ := batch (s := Finset.range n) (S := U)
    (p := fun i W => Shows W (exp (fuel d*z)) (F i)) (c := exp (-z)) (g := fuel d*z)
    (fun i _ V l => by
      obtain ⟨W,c,y⟩ := w i V l z le_rfl
      exact ⟨W,c,fun _ => y.grow⟩)

  rw [Finset.card_range] at c
  have affordable : n * exp (-z) ≤ exp (-(2*r)) :=
    (mul_le_mul_of_nonneg_right b (by positivity)).trans (by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by unfold z; linarith))
  have l₁ : z ≤ fuel d*z := le_mul_of_one_le_left (by unfold z; linarith) (fuel_large _)
  have l₂ : 3*(2*r) + fuel d*z ≤ fuel (d+1)*r := by
    have := fuel_large d
    unfold z fuel at *
    rw [pow_succ]
    nlinarith
  refine ⟨W,(((o.up l₁).seq (c.paid affordable)).paid (afford p)).up (by linarith),
    ((Shows.sum (y W le_rfl)).like c.grow e).more ?_⟩
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans
    (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr l₂)

lemma next (size : GoodSize j a)
    (h : ∀ T ≥ S, ∀ r ≥ a, GoodSize j r →
      ∃ U, Run T U (exp (-r)) (1600*r) ∧ Paint U (1600*r) d f) :
    Paint S a (d+1) f := by
  refine step size fun T l r u g => ?_
  obtain ⟨U,o,w⟩ := h T l r u g
  exact ⟨U,o,1,by push_cast; exact Real.one_le_exp (by linarith [g.large]),
    fun _ => f,fun _ => w,.of_forall fun _ _ _ _ _ => by simp⟩


lemma add (size : GoodSize j a) (h : Paint S a d f) (k : Paint S a d f') :
    Paint S a (d+1) (f+f') := by
  refine step size fun T l r u g => ⟨T,.nil (by positivity),2, ?_,
    fun i => if i = 0 then f else f', fun i => weaken (a := a) (by dsimp; split <;> assumption) l
      (by linarith [g.large]),.of_forall fun _ _ _ _ _ => by simp [Finset.sum_range_succ]⟩
  push_cast
  linarith [Real.add_one_le_exp (3*r),g.large]

end Paint

def shop (S : State j X) (a : ℝ) : Room (Troupe j X) where
  sees := S.sees
  Wire y := ∃ x, Cable S (exp a) x ∧ lit j x = y
  Render := Paint S a

lemma grows (l : S ≤ T) (u : a ≤ b) : Grows (shop S a) (shop T b) :=
  ⟨l.2, by
    rintro _ ⟨x,c,e⟩
    exact ⟨x,(c.grow l).more (Real.exp_le_exp.mpr u),e⟩⟩

lemma workshop (S : State j X) (size : GoodSize j a) : Hall j.μ (shop S a) := by
  refine ⟨fun W => ∃ S a, GoodSize j a ∧ shop S a = W, ⟨S,a,size,rfl⟩, ?_⟩
  clear S size
  rintro _ ⟨S,a,size,rfl⟩
  constructor
  · rintro _ ⟨x,-,rfl⟩ t -
    exact t.rises _
  · rintro _ ⟨x,-,rfl⟩ t -
    exact t.hand _
  · exact ⟨0,.zero (by positivity),by ext; simp [lit]⟩

  · rintro _ ⟨x,c,rfl⟩ T l r u
    simp only [fuel,pow_zero,one_mul]
    exact ⟨_,.nil (by positivity),x,(c.grow l).more (Real.exp_le_exp.mpr u),
      .of_forall fun _ _ _ _ _ => rfl⟩
  · intro d f g h m T l r u
    obtain ⟨U,o,v⟩ := h T l r u
    exact ⟨U,o,v.like (l.trans o.grow) m⟩
  · intro d e f h p T l r u
    obtain ⟨U,o,v⟩ := h T l r u
    have t := mul_le_mul_of_nonneg_right
      (show fuel d ≤ fuel e from pow_le_pow_right₀ (by norm_num) p)
      (show 0 ≤ r by linarith [size.large])
    exact ⟨U,o.up t,v.more (Real.exp_le_exp.mpr t)⟩
  · exact Paint.add size
  · intro _ _ _ h k; rw [sub_eq_add_neg]; exact Paint.add size h (Paint.neg k)
  · rintro _ _ _ _ ⟨x,c,rfl⟩ ⟨y,k,rfl⟩ cont
    refine Paint.next size fun T l r u g => ?_
    have v : a ≤ 1600*r := by linarith [g.large]
    refine ⟨T,.nil (by positivity),cont _ ⟨_,_,size.up v,rfl⟩ (grows l v)
      ⟨x*y, ?_,by funext; simp [lit]⟩⟩
    exact ((c.mul k size).grow l).more (by
      exact Real.exp_le_exp.mpr (by linarith [g.large]))

  · rintro _ _ _ ⟨x,c,rfl⟩ i p h cont
    refine Paint.next size fun T l r u g => ?_
    have v : a ≤ 1600*r := by linarith [g.large]
    obtain ⟨U,o,y,w,e⟩ := cleave g ((c.grow l).more (Real.exp_le_exp.mpr u)) i p h
    have k : 200*r ≤ 1600*r := by linarith [g.large]
    exact ⟨U,o.up k,cont _ ⟨_,_,size.up v,rfl⟩ (grows (l.trans o.grow) v)
      (lit j ∘ y) (fun b => ⟨_,(w b).more (Real.exp_le_exp.mpr k),rfl⟩) e⟩
  · rintro _ _ _ ⟨x,c,rfl⟩ i b h cont
    refine Paint.step size fun T l r u g => ?_
    have v : a ≤ 1600*r := by linarith [g.large]
    obtain ⟨U,o,n,v',y,w,e⟩ := bins g ((c.grow l).more (Real.exp_le_exp.mpr u)) i b
      (fun t m => h t (l.2 t m))
    exact ⟨U,o,n,v',cont _ ⟨_,_,size.up v,rfl⟩ (grows (l.trans o.grow) v)
      n (lit j ∘ y) (fun b => ⟨_,w b,rfl⟩) e⟩

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
