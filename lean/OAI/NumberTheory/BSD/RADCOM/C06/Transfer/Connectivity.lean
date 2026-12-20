module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
public import OAI.NumberTheory.BSD.RADCOM.HMat.Span
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanRat
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL

/-!
# Critical additive data have constant homogeneous properties on positive definite widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet WallDom


namespace Connectivity

variable {s : Finset ℕ} {T : Type*}

/-- Additive on critical splits. -/
def Splits (s : Finset ℕ) (op : T → T → T) (f : HMat ℕ → T) : Prop :=
  ∀ {A} {p q : Wall ℤ}, (rat s).Valid A → A.PosDefOn s →
    (rat s).Step p → (rat s).Step q → p.Alt q →
    p.t + q.t = A.span s p.v →
    f A = op (f (A - p.wt)) (f (A - q.wt))

private structure Homog (op : T → T → T) (times : ℕ → T → T) (good : T → Prop) : Prop where
  one (x) : times 1 x = x
  succ (x n) : 0 < n → times (n+1) x = op (times n x) x
  iff (x n) : 0 < n → (good (times n x) ↔ good x)

variable {op : T → T → T} {times : ℕ → T → T} {good : T → Prop}

/-- Any positive rationals are commensurable. -/
private lemma common {x y : ℝ} (rx : RatReal x) (ry : RatReal y) (hx : 0 < x) (hy : 0 < y) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n * x = m * y := by
  obtain ⟨q,e⟩ := rx.div ry
  have : 0 < q := by exact_mod_cast (show 0 < (q : ℝ) from e ▸ div_pos hx hy)
  have num : 0 < q.num := Rat.num_pos.mpr this
  refine ⟨q.den, q.num.toNat, q.den_pos, by omega, ?_⟩
  rw [← Int.cast_natCast (R := ℝ) q.num.toNat, Int.toNat_of_nonneg num.le]
  rw [Rat.cast_def] at e
  symm
  exact ((div_eq_div_iff (by positivity) hy.ne').mp e).trans (mul_comm _ _)

private lemma Homog.constant (h : Homog op times good) (g : ℝ → T)
    (add : ∀ a b, RatReal a → RatReal b → 0 < a → 0 < b → g (a + b) = op (g a) (g b))
    {x y : ℝ} (rx : RatReal x) (ry : RatReal y) (hx : 0 < x) (hy : 0 < y) :
    good (g x) ↔ good (g y) := by
  have scale {z : ℝ} (rz : RatReal z) (hz : 0 < z) (n : ℕ) (hn : 0 < n) :
      g (n * z) = times n (g z) := by
    induction n, hn using Nat.le_induction with
    | base => rw [Nat.cast_one, one_mul, h.one]
    | succ n hn ih =>
      rw [Nat.cast_succ, add_mul, one_mul,
        add _ _ ((RatReal.natCast n).mul rz) rz (by positivity) hz, ih, h.succ _ _ hn]
  obtain ⟨n,m,p,r,e⟩ := common rx ry hx hy
  rw [← h.iff _ _ p, ← scale rx hx n p, e, scale ry hy m r, h.iff _ _ r]

variable {A B : HMat ℕ} {f : HMat ℕ → T}

private lemma Splits.step (hf : Splits s op f) (h : Homog op times good) (a : (rat s).Valid A)
    (pd : A.PosDefOn s) {v} (r : (rat s).Ray v) {t} (rt : RatReal t) (ht : 0 ≤ t) :
    good (f A) ↔ good (f (A + t • v.sq)) := by
  let c := A.span s v
  have rc : RatReal c :=
    (show A.EntriesIn qRat from a.entries).ratReal_span r.entries _
  have hc : 0 < c := pd.span_pos r.cols r.ne
  let point (x : ℝ) := A - (c-x) • v.sq
  have add (x y : ℝ) (rx : RatReal x) (ry : RatReal y) (hx : 0 < x) (hy : 0 < y) :
      f (point (x+y)) = op (f (point x)) (f (point y)) := by
    have p : (rat s).Step (⟨v,0,y⟩ : Wall ℤ) := ⟨r,ry,hy.le⟩
    have q : (rat s).Step (⟨v,1,x⟩ : Wall ℤ) := ⟨r,rx,hx.le⟩
    have val : (rat s).Valid (point (x+y)) :=
      (rat_closed s).back' a r (rc.sub (rx.add ry))
    have lt : c-(x+y) < c := sub_lt_self _ (add_pos hx hy)
    have pos : (point (x+y)).PosDefOn s := (pd.posDefOn_sub_iff r.cols r.ne).mpr lt
    have e : y+x = (point (x+y)).span s v := by
      rw [pd.span_sub r.cols r.ne lt]
      change y+x = c - (c-(x+y))
      abel
    rw [hf val pos p q ⟨rfl,zero_ne_one⟩ e]
    dsimp [Wall.wt, point]
    rw [sub_sub, ← add_smul, show c-(x+y)+y = c-x by abel, sub_sub, ← add_smul,
      show c-(x+y)+x = c-y by abel]
  simpa [point] using h.constant (fun x => f (point x)) add rc (rc.add rt) hc
    (add_pos_of_pos_of_nonneg hc ht)

private lemma Splits.add (hf : Splits s op f) (h : Homog op times good)
    (a : (rat s).Valid A) (b : (rat s).Valid B) (pa : A.PosDefOn s) (pb : B.PosDefOn s) :
    good (f A) ↔ good (f (A+B)) := by
  have nn := pb.nonneg b.on
  have ratB : B.EntriesIn qRat := b.entries
  suffices ∀ u : Finset ℕ, u ⊆ s → ∀ X, (rat s).Valid X → X.PosDefOn s →
      (good (f X) ↔ good (f (X + ∑ i ∈ u, B.ldlD s i • (B.ldlRow s i).sq))) by
    simpa only [HMat.sum_ldl nn b.on] using this s le_rfl A a pa
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    intro sub X val pos
    rw [Finset.insert_subset_iff] at sub
    rw [Finset.sum_insert hi, ← add_assoc]
    have ne : B.ldlRow s i ≠ 0 := by
      intro eq
      have := B.ldlRow_self s i
      rw [eq] at this
      simp at this
    have r : (rat s).Ray (B.ldlRow s i) :=
      ⟨HMat.cols_ldlRow nn b.on sub.1, ratB.ldlRow s i, ne⟩
    have rt : RatReal (B.ldlD s i) := (scalar_iff false _).mpr (ratB.ldlD s i)
    have nt := HMat.ldlD_nonneg nn s i
    refine (hf.step h val pos r rt nt).trans (ih sub.2 _ ((rat_closed s).step' val r rt) ?_)
    rw [← sub_neg_eq_add, ← neg_smul, pos.posDefOn_sub_iff r.cols ne]
    exact (neg_nonpos.mpr nt).trans_lt (pos.span_pos r.cols ne)

private lemma Splits.global (hf : Splits s op f) (h : Homog op times good)
    (base : good (f (.diagId s))) (a : (rat s).Valid A) (pd : A.PosDefOn s) :
    good (f A) := by
  have b := valid_diagId s false
  have p := HMat.posDefOn_diagId s
  rwa [hf.add h a b pd p, add_comm, ← hf.add h b a p pd]

theorem Splits.truth {p : HMat ℕ → Prop} (hp : Splits s And p) (base : p (.diagId s))
    (a : (rat s).Valid A) (pd : A.PosDefOn s) : p A := by
  have h : Homog And (fun _ x => x) id := ⟨by simp, by simp, by simp⟩
  exact hp.global h base a pd

theorem Splits.eq {f g : HMat ℕ → ℝ} (hf : Splits s (·+·) f) (hg : Splits s (·+·) g)
    (base : f (.diagId s) = g (.diagId s))
    (a : (rat s).Valid A) (pd : A.PosDefOn s) : f A = g A := by
  have sub : Splits s (·+·) (fun X => f X - g X) := by
    intro X p q v pos hp hq alt e
    dsimp only
    rw [hf v pos hp hq alt e, hg v pos hp hq alt e]
    exact add_sub_add_comm ..
  have h : Homog (·+·) (fun n x => (n : ℝ) * x) (· = 0) := by
    constructor
    · simp
    · intros; rw [Nat.cast_succ, add_mul, one_mul]
    · intro x n hn
      simp [hn.ne']
  exact sub_eq_zero.mp (sub.global h (sub_eq_zero.mpr base) a pd)

end Connectivity
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
