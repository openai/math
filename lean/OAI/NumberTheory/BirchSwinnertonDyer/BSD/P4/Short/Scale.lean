module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Rotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ErrorRate

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PoleHeight

/-!
# Combining length estimates along short edges

Having repeated by n copies, we suppose that n ε w contributes negligible
length. We work out the estimates for negligible lengths when the weights
in `Scale.turn` or `Scale.thin` are moderate at the old scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open P2 Log BSD.Bound Filter

variable {α β I : Type}

abbrev rate₀ (b : Budget α) := fun z : α × ℕ => b.u z.1

variable {b : Budget α} {E : Edge b.bump.u} {n : α × ℕ → ℕ}

def Gust (b : Budget α) (n : α × ℕ → ℕ) (E : Edge b.bump.u) : Prop :=
  b.error.Small (fun i => n i * ENNReal.ofReal (E.ε i * E.w i))

def Dust (b : Budget α) (n : α × ℕ → ℕ) (r : β → α × ℕ) (x : β → ENNReal) : Prop :=
  (b.error.pull r).Small (fun s => (n (r s) : ENNReal) * x s)

namespace Gust

lemma flip (h : Gust b n E) : Gust b n E.flip := h

lemma comp (h : Gust b n E) (r : β → α) :
    Gust (b.comp r) (fun i => n (r i.1,i.2)) (E.comp fun i : β × ℕ => (r i.1,i.2)) :=
  ErrorRate.Small.reindex h (fun i : β × ℕ => (r i.1,i.2)) (ErrorRate.pull_decay _).le

lemma weigh (h : Gust b n E) {r : β → α × ℕ} {w : β → ℝ}
    (hw : ExpLin (rate₀ b ∘ r) w)
    {x : β → ENNReal} (hx : ∀ s, x s ≤ ENNReal.ofReal
      (E.ε (r s) * E.w (r s) * w s)) :
    Dust b n r x := by
  have hw' : (b.error.pull r).Absorbs (fun s => ENNReal.ofReal (w s)) := by
    rw [Budget.error,ErrorRate.pull_decay]
    exact ErrorRate.decay_absorbs hw
  refine (hw' (ErrorRate.Small.comp h r)).of_le fun s => ?_
  refine (mul_le_mul' le_rfl (hx s)).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (E.ε_nonneg _) (E.w_nonneg _))]
  apply le_of_eq
  ring

lemma frequent (hn : ExpLin b.bump.u (fun i => (n i : ℝ))) (z : ℝ) :
    ∀ᶠ ε in tiny b.bump.u, ∀ E : Edge b.bump.u, E.ε = ε → E.Multiplies z →
      Gust b (fun i => n i * E.n i) E := by
  filter_upwards [tiny.mul_le (hn.mul (ExpLin.const _ z))
    (UnitScale.exp (Lin.refl _).neg)] with ε h E he hm
  subst ε
  refine b.near_bump_le_error ⟨1,zero_le_one,fun i => ?_⟩
  dsimp only
  rw [one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans ?_ (h i)
  rw [← hm i,Nat.cast_mul]
  apply le_of_eq
  ring

end Gust

section
variable {u : α → ℝ} {r : β → α}
    {A A' : β → Charge I}

structure Charge.Mild (v : β → ℝ) (A : β → Charge I) : Prop where
  c : ExpLin v (fun i => (A i).c)
  mean (j : I) : ExpLin v (fun i => (A i).mean j)

namespace Charge.Mild

private lemma prod {v : β → ℝ} [Finite I] {s : Set I} {f : β → I → ℝ}
    (h : ∀ j ∈ s, ExpLin v (fun i => f i j)) :
    ExpLin v (fun i => ∏ᶠ j ∈ s, f i j) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simpa using ExpLin.const v 1
  | @insert j s hn hs ih =>
    simp only [finprod_mem_insert _ hn hs]
    exact (h j (Set.mem_insert ..)).mul (ih fun k hk => h k (.inr hk))

variable {v : α → ℝ} {D : Tw u I}

lemma box [Finite I] (h : Charge.Mild (v ∘ r) A) (U : Set I)
    (hw : ∀ j ∉ U, Small v (D.width j)) :
    ExpLin (v ∘ r) (fun i => (A i).box (D.eval (r i)) U) := by
  simp only [Charge.box,Twist.width_eval]
  exact h.c.mul (prod fun j hj => (ExpLin.const _ 2).mul (ExpLin.comp (hw j hj) r))

end Charge.Mild

variable {o : Ends I}

def Ends.link (o : Ends I) (E : Edge u) (i : α) : Link I :=
  ⟨o.x,o.y,o.ne,⟨E.s i,E.nonneg i⟩, E.short.compact i⟩

lemma Ends.eval_cut (E : Edge u) (i : α) :
    (o.cut E).val.eval i = (o.link E i).cut.val := Twist.eval_pair ..

lemma Charge.Mild.yaw {v : β → ℝ} (h : Charge.Mild v A) (h' : Charge.Mild v A')
    (o : Ends I) (E : Edge u) (r : β → α) :
    ExpLin v (fun i => yaw (o.link E (r i)) (A i) (A' i)) :=
  ((ExpLin.const _ 3).mul ((ExpLin.const _ 20).add
    ((h'.mean o.x).sub (h.mean o.x)).abs)).add (ExpLin.const _ 2)

end

end BSD.P4.Short

/-!
# Scale interface to the length estimate

At an individual sensor we only need that *some* weights of absolute
value at most the pole height work in the charge formula for all words.
-/

namespace BSD.P4.Short
open P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat

variable {R : Realization} {p : Nat.Primes} {I : Type}

/-- Safety (charge upper price). -/
def safe (w : Wrd I) := w.margin Letter.poleHeight

structure Rates where
  weight : Letter → ℝ
  bound : ∀ a, |weight a| ≤ a.poleHeight

variable (S : Sense R p I)

def coeff (w : Wrd I) : ℝ :=
  (if S.n = 0 then 0 else 1) / R.b ^ Nat.card I * Fintype.card w.ι

theorem abs_margin_le (r : Rates) (w : Wrd I) (i) :
    |w.margin r.weight i| ≤ safe w i := by
  rw [abs_le,neg_le,← WW.margin_neg]
  exact ⟨w.margin_mono _ (fun _ _ _ => (neg_le_abs _).trans (r.bound _)),
    w.margin_mono _ (fun _ _ _ => (le_abs_self _).trans (r.bound _))⟩

def price (r : Rates) (w : Wrd I) : Charge I where
  c := coeff S w
  mean i := w.margin r.weight i
  hi := safe w
  nonneg := by
    unfold coeff
    have := R.b_pos
    split <;> positivity

def singleRail (p : Nat.Primes) : TMap (OrdTw I) (STw p I) :=
  TMap.ofHom ((STw.ofTT p).comp LegTwist.plain)

variable {α : Type}

theorem price_mild {p : α → Nat.Primes}
    (S : ∀ i, Sense R (p i) I) (r : α → Rates)
    {v : α → ℝ} {w : α → Wrd I} (hw : WrdCtrl v w) :
    Charge.Mild v (fun i => price (S i) (r i) (w i)) where
  c := by
    have hd := hw.shapes.image (fun x : BSD.Shape => |(Fintype.card x : ℝ)|)
    obtain ⟨m,h⟩ := hd.bddAbove
    have hc : ExpLin v (fun i => (Fintype.card (w i).ι : ℝ)) :=
      (ExpLin.const _ m).of_le' fun i => h ⟨_,⟨i,rfl⟩,rfl⟩
    dsimp only [price, coeff]
    simp only [div_eq_mul_inv]
    exact (((ExpLin.const _ 0).ite _ (ExpLin.const _ 1)).mul
      (ExpLin.const ..)).mul hc
  mean j := (hw.margin Letter.poleHeight (fun _ => j)).of_le' fun i =>
    abs_margin_le (r i) (w i) j

local notation "ι" => singleRail (I := I) p
open _root_.CategoryTheory CategoryTheory Limits

/-- Two pointwise length estimates. -/
structure Scale [R.World] [Finite I] [LinearOrder I] (r : Rates) : Prop where
  thin (x : Wrd I) {w ε : ℝ} {D : OrdTw I} (hw : D.WideWith (safe x))
    (i : I) (hi : (price S r x).wd D i ≤ 4 * ε * w) :
    S.len ((sections I _).obj ((S.X x).obj (ι D))) ≤
      ENNReal.ofReal (ε*w * (4 * (price S r x).box D {i}))
  turn {x y : Wrd I} {L : Link I} {w ε : ℝ} {D e : OrdTw I}
    {f : Sat (L.slot ι (S.X x)) (L.slot ι (S.X y)) ((ι).lin e)}
    (spin : Spin w ε L (price S r x) (price S r y) e)
    (hx : ReadsIso ι f L.x) (hy : ReadsIso ι f L.y)
    (hw : L.Outside (safe x) D) :
    Mono ((sections I _).map (f.app (ι D) _ le_rfl)) ∧
    S.len (cokernel ((sections I _).map (f.app (ι D) _ le_rfl))) ≤
      ENNReal.ofReal (ε*w * (yaw L (price S r x) (price S r y) *
        (price S r x).box D L.ends))

end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
