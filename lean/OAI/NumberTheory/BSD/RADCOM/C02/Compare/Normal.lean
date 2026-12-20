module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Form

/-!
# The normal-form grammar

The size and validity conditions on actual queries are **not** part
of grammar eligibility: they are additional hypotheses when passing
to moving queries. Here we show this grammar admits arbitrary
composition and time dilation and takes all paid matrices and
allowed captions.
-/

noncomputable section

open Filter OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.BSD.RADCOM.CT

open Dusk Fan OAI.NumberTheory.HeckeWeil.G
open scoped Kronecker

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
variable [Fintype (Tape.Local F A)] {c : Camp F M A}

namespace Gala

variable (G : Gala c) (g : ℕ → Grid)

/-- Our grammar: exactly those paths admitting the normal form. -/
public def grammar : Grammar (world F M A) where
  OK _ fee x := Nonempty (Form G g fee x)

public lemma normal : (G.grammar g).Normal G g :=
  fun _ _ _ h => h

end Gala

/-! ### Captions -/

variable {G : Gala c} {g : ℕ → Grid}
variable {X Y : Rows ℕ} {a b : ℝ}

private lemma allowed_blank : Allowed G g 0 (blank F A) := by
  intro i e t H _ _ _
  apply Funded.const
  intro n u ι
  simp only [mul_zero]
  exact Clears.blank ..

private lemma cost_pair {S : Scene} {p : Nat.Primes} {α β : Type}
    [Finite α] [Finite β] [Nonempty α] [Nonempty β]
    {d : Day S p} {s : S.Site} {x : Ledger S p α} {y : Ledger S p β}
    (hx : cost d (x + stamp S p s id) = 0)
    (hy : cost d (y + stamp S p s id) = 0) :
    cost d (pre Prod.fst x + pre Prod.snd y + stamp S p s id) = 0 := by
  have q : pre Prod.fst (stamp S p s (@id α)) + pre Prod.snd (stamp S p s (@id β)) =
      stamp S p s id := by
    rw [pre_stamp, pre_stamp, stamp_add]
    rfl
  rw [← q, add_add_add_comm, ← map_add, ← map_add,
    cost_prod d _ _ (.inl (by simp [hx])) (.inl (by simp [hx])), hx,hy,add_zero]

private lemma pair_cash {S : Scene} {p : Nat.Primes} {α β : Type}
    {x a : Ledger S p α} {y b : Ledger S p β}
    (hx : ∃ r, x = a + cash r) (hy : ∃ r, y = b + cash r) :
    ∃ r, pre Prod.fst x + pre Prod.snd y = pre Prod.fst a + pre Prod.snd b + cash r := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  refine ⟨r+s, ?_⟩
  rw [map_add, pre_cash, map_add, pre_cash, map_add, add_add_add_comm]

-- Unfolding rule, avoiding proof-abstraction mismatch in large instances.
public lemma clears_iff (G : Gala c) (s u : ℝ) {α : Type} [Finite α] [Nonempty α]
    (x : Play c α) (b : ℝ) :
    Clears G s u x b ↔
      ∃ p : Play c α, Trade G s u p Eq b ∧
        (∀ l v, ∃ r, Play.get l v x = Play.get l v p + cash r) ∧
        (∀ l v d, cost (G.day v d) (Play.get l v p +
          stamp _ _ (c.deck.a.site (factor s l • harbor u)) id) = 0) := Iff.rfl

private lemma Clears.pair {α β : Type}
    [Finite α] [Finite β] [Nonempty α] [Nonempty β]
    {s u : ℝ} {x : Play c α} {y : Play c β}
    (hx : Clears G s u x a) (hy : Clears G s u y b) :
    Clears G s u (Play.pull Prod.fst x + Play.pull Prod.snd y) (a+b) := by
  rw [clears_iff] at hx hy ⊢
  obtain ⟨p,tx,ex,vx⟩ := hx
  obtain ⟨q,ty,ey,vy⟩ := hy
  refine ⟨Play.pull Prod.fst p + Play.pull Prod.snd q,
    ((tx.pull _).add (ty.pull _)).mono (fun _ _ h => Prod.ext h.1 h.2) le_rfl,
    fun l v => ?_, fun l v d => ?_⟩
  · simp only [map_add (Play.get l v), Play.get_pull]
    exact pair_cash (ex l v) (ey l v)
  · simp only [map_add (Play.get l v), Play.get_pull]
    exact cost_pair (vx l v d) (vy l v d)

private def Path.tensor (x : Path F A X) (y : Path F A Y) : Path F A (X.prod Y) :=
  fun i v t j => (x i v t j).tensor (y i v t j)

omit [Fintype (Tape.Local F A)] in
private lemma page_tensor (x : Path F A X) (y : Path F A Y) (i k t H n u ι) :
    page c (x.tensor y) i k t H n u ι =
      Play.pull Prod.fst (page c x i k t H n u ι) +
        Play.pull Prod.snd (page c y i k t H n u ι) := by
  refine Play.ext fun l v => ?_
  simp only [map_add, Play.get_pull, get_page]
  exact Flight.drops_tensor (α := X n) (β := Y n) (p := v.val.1) _ _ _ _
    (fun j => x (hop i l) v (cut k l * t) ⟨n,j⟩)
    (fun j => y (hop i l) v (cut k l * t) ⟨n,j⟩)

private lemma Allowed.tensor {x : Path F A X} {y : Path F A Y}
    (hx : Allowed G g a x) (hy : Allowed G g b y) :
    Allowed G g (a+b) (x.tensor y) := by
  intro i e t H he ht hH
  rw [mul_add, mul_add]
  refine (hx i he ht hH).add (hy i he ht hH) fun n u ι r s hr hs => ?_
  rw [page_tensor,mul_add]
  exact hr.pair hs

private def Path.dilate (x : Path F A X) (d : ℝ) : Path F A X :=
  fun i v t => x i v (t*d)

omit [Fintype (Tape.Local F A)] in
private lemma page_dilate (x : Path F A X) (d : ℝ) (i k t H n u ι) :
    page c (x.dilate d) i k t H n u ι = page c x i k (t*d) H n u ι := by
  refine Play.ext fun l v => ?_
  rw [get_page,get_page,← mul_assoc]
  rfl

private lemma Allowed.dilate {x : Path F A X} (hx : Allowed G g a x) {d} (hd : 0 < d) :
    Allowed G g (d*a) (x.dilate d) := by
  intro i e t H he ht hH
  have z (p q : ℝ) : p * (t / H) * (q * (d * a)) = p * (t*d / H) * (q * a) := by ring
  simpa only [page_dilate, z] using hx i he (mul_pos ht hd) hH

/-! ### Flight replay calculus -/

namespace Replays

variable {K : Type} [Field K]
variable {C R P C' R' P' : Type}
variable {x : Flight Plane (R → K)}
variable {m : Matrix C C K} {w : C → ℝ}
variable {z : Flight Plane (P → K)} {q : C × P ≃ R}

private lemma rows (hx : Replays x m w z q) (r : R ≃ R') :
    Replays (x.rows r.symm) m w z (q.trans r) := by
  obtain ⟨e,h,h₂,h₃⟩ := hx
  refine ⟨e,fun a b => ?_,h₂,h₃⟩
  change x.val _ (r.symm (r _)) = _
  rw [r.symm_apply_apply]
  exact h ..

private lemma tensor
    {x' : Flight Plane (R' → K)} {m' : Matrix C' C' K} {w' : C' → ℝ}
    {z' : Flight Plane (P' → K)} {q' : C' × P' ≃ R'}
    (hx : Replays x m w z q) (hy : Replays x' m' w' z' q') :
    Replays (x.tensor x') (m ⊗ₖ m') (fun i => w i.1 + w' i.2) (z.tensor z')
      ((Equiv.prodProdProdComm ..).trans (q.prodCongr q')) := by
  obtain ⟨e,h,u,k⟩ := hx
  obtain ⟨e',h',u',k'⟩ := hy
  refine ⟨(Equiv.prodProdProdComm ..).trans (e.prodCongr e'), ?_, ?_, ?_⟩
  · rintro ⟨⟨i,i'⟩,a,a'⟩ ⟨⟨j,j'⟩,b,b'⟩
    change x.val (e (i,a)) (q (j,b)) * x'.val (e' (i',a')) (q' (j',b')) = _
    rw [h,h']
    exact mul_mul_mul_comm ..
  · rintro ⟨⟨i,i'⟩,a,a'⟩
    change x.w (e (i,a)) + x'.w (e' (i',a')) = _
    rw [u,u']
    exact add_add_add_comm ..
  · rintro s ⟨⟨i,i'⟩,a,a'⟩ ⟨⟨j,j'⟩,b,b'⟩
    change x.loc.rel s (e (i,a)) (e (j,b)) ∧ x'.loc.rel s (e' (i',a')) (e' (j',b')) ↔
      (s = 0 → (i,i') = (j,j')) ∧ z.loc.rel s a b ∧ z'.loc.rel s a' b'
    rw [k,k', Prod.mk.injEq, imp_and, and_and_and_comm]

private lemma caption (z : Flight Plane (P → K))
    (m : Matrix Unit Unit K) (w : Unit → ℝ)
    (hm : m () () = 1) (hw : w () = 0) :
    Replays z m w z (.punitProd P) := by
  refine ⟨.punitProd _, ?_, ?_, fun _ _ _ => ⟨fun h => ⟨fun _ => rfl,h⟩, And.right⟩⟩
  · rintro ⟨⟨⟩,_⟩ ⟨⟨⟩,_⟩
    simp [hm]
  · rintro ⟨⟨⟩,_⟩
    simp [hw]

end Replays

/-! ### Closure and inclusion -/

namespace Gala

public lemma takes_paid (G : Gala c) (g : ℕ → Grid) : (G.grammar g).TakesPaid := by
  intro R fee x hx
  exact ⟨{
    B := R
    X := blanks
    air := fun _ v t y => .singleLeg 0 (fun a => t * x.score y a) ((x.mat y).map v.val.2)
    spin := x
    cap := blank F A
    gate := fun _ => .prodPUnit _
    trim := fun _ _ _ _ => rfl
    replay := fun _ _ _ _ => Replays.bare ..
    matrixFee := fee
    captionFee := 0
    fees := add_zero _
    paid := hx
    allowed := allowed_blank
  }⟩

public lemma takes_allowed {x : Path F A X} {fee : ℝ} (hx : Allowed G g fee x) :
    (G.grammar g).OK (rackReg X) fee (x.route M) := by
  refine ⟨{
    B := rackReg blanks
    X := X
    air := x
    spin := Spin.trivial _ _
    cap := x
    gate := fun _ => .punitProd _
    trim := fun _ _ _ _ => rfl
    replay := fun i v t y => Replays.caption (x i v t y) _ _ ?_ (mul_zero _)
    matrixFee := 0
    captionFee := fee
    fees := zero_add _
    paid := .light (Spin.light_trivial ..)
    allowed := hx
  }⟩
  simp [Spin.trivial]

variable {R S : frame} {x : Route (world F M A) R} {y : Route (world F M A) S}

private lemma tensor (hx : (G.grammar g).OK R a x) (hy : (G.grammar g).OK S b y) :
    (G.grammar g).OK (R ▣ S) (a+b) (Route.tensor x y) := by
  obtain ⟨f⟩ := hx
  obtain ⟨f'⟩ := hy
  refine ⟨{
    B := f.B ▣ f'.B
    X := f.X.prod f'.X
    air := fun i v t j => (f.air i v t j).tensor (f'.air i v t j)
    spin := f.spin.tensor f'.spin
    cap := f.cap.tensor f'.cap
    gate := fun j => (Equiv.prodProdProdComm ..).trans ((f.gate j).prodCongr (f'.gate j))
    trim := fun i v t j => by
      rw [Flight.gene_tensor, f.trim, f'.trim]
    replay := fun i v t j => ?_
    matrixFee := f.matrixFee + f'.matrixFee
    captionFee := f.captionFee + f'.captionFee
    fees := by rw [add_add_add_comm,f.fees,f'.fees]
    paid := f.paid.tensor f'.paid
    allowed := f.allowed.tensor f'.allowed
  }⟩
  unfold Spin.tensor
  simp only [mul_add]
  have e : (f.spin.mat j ⊗ₖ f'.spin.mat j).map v.val.2 =
      (f.spin.mat j).map v.val.2 ⊗ₖ (f'.spin.mat j).map v.val.2 :=
    Matrix.ext fun a b => map_mul v.val.2 (f.spin.mat j a.1 b.1) (f'.spin.mat j a.2 b.2)
  rw [e]
  exact (f.replay i v t j).tensor (f'.replay i v t j)

private lemma act (q : R ⟶ᵍ S) (hx : (G.grammar g).OK R a x) :
    (G.grammar g).OK S a (Route.act q x) := by
  obtain ⟨f⟩ := hx
  exact ⟨{ f with
    air := fun i v t j => (f.air i v t j).rows (q j).symm
    gate := fun j => (f.gate j).trans (q j)
    trim := fun i v t j => by rw [Flight.gene_rows, f.trim]
    replay := fun i v t j => (f.replay i v t j).rows _
  }⟩

private lemma dilate {d : ℝ} (hd : 0 < d) (hx : (G.grammar g).OK R a x) :
    (G.grammar g).OK R (d * a) (Route.dilate x d) := by
  obtain ⟨f⟩ := hx
  refine ⟨{ f with
    air := fun i v t => f.air i v (t*d)
    spin := f.spin.dilate d
    cap := f.cap.dilate d
    trim := fun i v t => f.trim i v (t*d)
    replay := fun i v t j => ?_
    matrixFee := d * f.matrixFee
    captionFee := d * f.captionFee
    fees := by rw [← mul_add, f.fees]
    paid := f.paid.dilate hd.le
    allowed := f.allowed.dilate hd
  }⟩
  simp only [Spin.dilate, ← mul_assoc]
  exact f.replay i v (t*d) j

private lemma spin_act_map {K L N : Type} [Field K] [Field L] [Field N]
    (x : Spin R K) (f : K →+* L) (h : L →+* N) :
    (x.map f).act h = x.act (h.comp f) := rfl

public lemma closed (G : Gala c) (g : ℕ → Grid) : (G.grammar g).Closed where
  tensor := tensor
  dilate := dilate
  act q := act q
  blend {R x} hx := by
    have e : Route.blend (w := world F M A) x =
        fun _ v => (x.map (Rat.castHom F)).act v.val.2 := by
      funext i v
      rw [spin_act_map]
      exact congrArg (x.act (L := Cp v.val.1)) (Subsingleton.elim _ _)
    rw [e]
    exact G.takes_paid g _ _ _ (.light (hx.map _))

end Gala

/-! ### Static captions -/

public lemma cash_both {X : Type*} [AddCommMonoid X] [PartialOrder X] [Purse X]
    {x y z : X} (hx : ∃ b, x = z + cash b) (hy : ∃ b, y = z + cash b) :
    ∃ r, x = y + cash r := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, by rw [add_assoc, ← map_add, add_sub_cancel]⟩

public lemma epsilon_cut {e : ℝ} (he : e ∈ Set.Ioc (0:ℝ) (1/4)) :
    e^2 / 2 ∈ Set.Ioc (0:ℝ) 1 := by
  obtain ⟨h,k⟩ := he
  exact ⟨by positivity, by nlinarith⟩

omit [Fintype (Tape.Local F A)] in
private lemma duo_of (c : Camp F M A) (α : Type)
    (s k : ℝ) (o d : Base) (ι : Tilt) (T : ℝ) (l v) :
    ∃ b, Play.get l v (Play.duo c s k o d (d + T • r ι) : Play c α) =
      postC c.deck _ id (factor s l * cut k l * T) ι
        (factor s l • (o + cut k l • d)) + cash b := by
  have eq : factor s l • (o + cut k l • (d + T • r ι)) =
      factor s l • (o + cut k l • d) + (factor s l * cut k l * T) • r ι := by
    simp only [smul_add, smul_smul, mul_assoc, add_assoc]
  unfold postC
  rw [←eq]
  exact ⟨_, rfl⟩

public lemma Path.Static.allowed [TradeAPI] {x : Path F A X} {w : ℝ}
    (hx : x.Static M c.deck w) : Allowed G g 0 x := by
  intro i e t H he ht _
  simp only [mul_zero]
  let k := e^2 / 2
  have hk := epsilon_cut he
  have hx' (l v) :
      ∀ᶠ n in Tape.limFilter, ∀ u ι, ∃ b,
        Play.get l v (page c x i k t H n u ι) =
          postC c.deck _ id (factor (stride i) l * cut k l * (Tape.n n * (t*w / rate i))) ι
            (factor (stride i) l • (harbor u + cut k l • aft M i n ι H)) + cash b := by
    filter_upwards [hx (hop i l) v (cut k l * t) (mul_pos (cut_pos hk.1 l) ht)] with n hn u ι
    rw [get_page, show factor (stride i) l * cut k l * (Tape.n n * (t*w / rate i)) =
      Tape.n n * (cut k l * t * w / rate (hop i l)) by rw [rate_hop, div_div_eq_mul_div]; ring]
    exact hn _ _
  have key : ∀ᶠ n in Tape.limFilter, ∀ u ι,
      Clears G (stride i) u (page c x i k t H n u ι) 0 := by
    filter_upwards [eventually_all.mpr (fun l => eventually_all.mpr (hx' l))] with n hn u ι
    rw [clears_iff]
    exact ⟨Play.duo c _ k (harbor u) (aft M i n ι H)
        (aft M i n ι H + (Tape.n n * (t*w / rate i)) • r ι),
      .duo hk ..,
      fun l v => cash_both (hn l v u ι) (duo_of ..),
      TradeAPI.duo_cost G (X n) (stride_pos i) hk.1 _ _ _⟩
  intro ε hε
  refine .of_forall fun _ => key.mono fun n hn => ⟨fun _ => 0, by simp [hε.le], fun j => ?_⟩
  simp only [mul_zero]
  exact hn ..

end OAI.NumberTheory.BSD.RADCOM.CT
