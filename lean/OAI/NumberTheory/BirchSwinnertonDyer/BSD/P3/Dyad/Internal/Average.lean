module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Price

/-!
# Internal averages

An index runs over a list of exponential length in each cell.
We allow references a bounded number of steps outside the list,
simplifying endpoint management.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open Real

structure Width where
  c : ℝ
  pos : 0 < c

def narrow : Width := ⟨1/4,by norm_num⟩

variable {G : Grid} {c d : Width}

namespace Width
variable (c) (i : G.I)

def stop := ⌊exp (c.c*i.T)⌋ + (1 : ℤ)
theorem stop_pos : 0 < c.stop i := by unfold stop; positivity

def span : Finset ℤ := Finset.Ico 0 (c.stop i)
theorem nonempty : (c.span i).Nonempty := Finset.nonempty_Ico.mpr (c.stop_pos i)
theorem card : ((c.span i).card : ℝ) = c.stop i := by
  exact_mod_cast (show ((c.span i).card : ℤ) = c.stop i by simp [span,(c.stop_pos i).le])
theorem cast_pos : (0 : ℝ) < c.stop i := by exact_mod_cast c.stop_pos i

def av (f : ℤ → ℝ) : ℝ := (∑ k ∈ c.span i, f k) / c.stop i

theorem av_const (x : ℝ) : c.av i (fun _ => x) = x := by
  simp [av, c.card,(c.stop_pos i).ne']

theorem av_mono {f g} (h : ∀ k ∈ c.span i, f k ≤ g k) : c.av i f ≤ c.av i g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (c.cast_pos i).le

theorem av_add (f g) : c.av i (fun k => f k + g k) = c.av i f + c.av i g := by
  simp [av,Finset.sum_add_distrib,add_div]

theorem av_neg (f) : c.av i (fun k => -f k) = -c.av i f := by simp [av,neg_div]

theorem av_shift (f) :
    c.av i (fun k => f (k+1)) - c.av i f = (f (c.stop i) - f 0) / c.stop i := by
  rw [av,av,← sub_div, ← Finset.sum_sub_distrib, span]
  congr 1
  obtain ⟨n,hn⟩ : ∃ n : ℕ, c.stop i = n :=
    ⟨_,(Int.toNat_of_nonneg (c.stop_pos i).le).symm⟩
  rw [hn]; clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show Finset.Ico (0:ℤ) (n+1) = insert (n:ℤ) (Finset.Ico 0 (n:ℤ)) by
      ext; simp; omega, Finset.sum_insert (by simp), ih]
    abel

end Width

structure Dial (G : Grid) (c : Width) where
  k : G.I → ℤ
  bound : ∃ K, ∀ᶠ i in G.F, -K ≤ k i ∧ k i ≤ c.stop i + K

namespace Dial

instance : CoeFun (Dial G c) (fun _ => G.I → ℤ) := ⟨k⟩

@[ext] theorem ext {j j' : Dial G c} (h : ∀ i, j i = j' i) : j = j' := by
  cases j; cases j'; cases funext h; rfl

instance : Zero (Dial G c) :=
  ⟨⟨fun _ => 0,0, Eventually.of_forall fun i => by simp [(c.stop_pos i).le]⟩⟩

def last (G) (c) : Dial G c :=
  ⟨c.stop,0, Eventually.of_forall fun i => by simp [(c.stop_pos i).le]⟩

variable (j : Dial G c)

def up : Dial G c :=
  ⟨fun i => j i + 1, by
    obtain ⟨K,h⟩ := j.bound
    exact ⟨K+1,h.mono fun i hi => by omega⟩⟩

def dn : Dial G c :=
  ⟨fun i => j i - 1, by
    obtain ⟨K,h⟩ := j.bound
    exact ⟨K+1,h.mono fun i hi => by omega⟩⟩

@[simp] theorem dn_up : j.dn.up = j := ext fun _ => sub_add_cancel ..
@[simp] theorem up_dn : j.up.dn = j := ext fun _ => add_sub_cancel_right ..

end Dial

def avClass (c : Width) (p : G.I → ℤ → ℝ) := rep (fun i => c.av i (p i))

def readAt (p : G.I → ℤ → ℝ) (j : Dial G c) := rep (fun i => p i (j i))

/-- Has average x. -/
def Avg (f : Dial G c → H G) (x : H G) : Prop :=
  (∀ j, Moderate (f j)) ∧
    ∃ p, (∀ j, readAt p j = f j) ∧ avClass c p = x

namespace Avg

variable {f g : Dial G c → H G} {x y : H G}

theorem add (h : Avg f x) (k : Avg g y) :
    Avg (fun j => f j + g j) (x + y) := by
  obtain ⟨hf,p,hp,rfl⟩ := h
  obtain ⟨hg,q,hq,rfl⟩ := k
  refine ⟨fun j => (hf j).add (hg j),fun i t => p i t + q i t,fun j => ?_,?_⟩
  · dsimp only; rw [← hp,← hq]; exact map_add rep _ _
  · unfold avClass; simp only [Width.av_add]; exact map_add rep _ _

theorem neg (h : Avg f x) : Avg (fun j => -f j) (-x) := by
  obtain ⟨hf,p,hp,rfl⟩ := h
  refine ⟨fun j => (hf j).neg, fun i t => -p i t,fun j => ?_,?_⟩
  · dsimp only; rw [← hp]; exact map_neg rep _
  · unfold avClass; simp only [Width.av_neg]; exact map_neg rep _

theorem const (h : Moderate x) : Avg (fun _ : Dial G c => x) x := by
  obtain ⟨q,rfl⟩ := rep_surjective x
  exact ⟨fun _ => h,fun i _ => q i,fun _ => rfl,by simp [avClass,Width.av_const]⟩

theorem upper (h : Avg f x) : ∃ j, x ≤ f j := by
  obtain ⟨-,p,hp,rfl⟩ := h
  choose j hj le using fun i => Finset.exists_max_image _ (p i) (c.nonempty i)
  let k : Dial G c := ⟨j,0,Eventually.of_forall fun i => by
    have := Finset.mem_Ico.mp (hj i)
    omega⟩
  refine ⟨k, ?_⟩
  rw [← hp]
  exact rep_mono (Eventually.of_forall fun i =>
    le_trans (c.av_mono i (le i)) (c.av_const i _).le)

theorem lower (h : Avg f x) : ∃ j, f j ≤ x := by simpa using h.neg.upper

theorem moderate (h : Avg f x) : Moderate x := by
  obtain ⟨j,hj⟩ := h.lower
  obtain ⟨k,hk⟩ := h.upper
  exact (h.1 j).sandwich (h.1 k) hj hk

theorem mono (h : Avg f x) (k : Avg g y) (he : ∀ j, f j ≤ g j) : x ≤ y := by
  obtain ⟨j,hj⟩ := (h.add k.neg).upper
  exact sub_nonpos.mp <| le_trans (by simpa only [sub_eq_add_neg] using hj) (sub_nonpos.mpr (he j))

private theorem shift (p : G.I → ℤ → ℝ)
    (h : ∀ j : Dial G c, Moderate (readAt p j)) :
    avClass c (fun i k => p i (k+1)) = avClass c p := by
  have m := (h (.last G c)).sub (h 0)
  rw [readAt,readAt,← map_sub] at m
  refine rep_eq.mpr ((G.small_div (c := 2/c.c) (by have := c.pos; positivity)).mono ?_)
  filter_upwards [m.bound (half_pos c.pos)] with i hi
  rw [Width.av_shift,abs_div,abs_of_pos (c.cast_pos i)]
  refine ENNReal.ofReal_le_ofReal <| le_trans (div_le_div₀ (exp_pos _).le hi
    (exp_pos (c.c*i.T)) ?_) ?_
  · rw [Width.stop,Int.cast_add,Int.cast_one]
    exact (Int.lt_floor_add_one _).le
  · rw [← exp_sub, show c.c/2*i.T-c.c*i.T = -(c.c/2*i.T) by ring, exp_neg]
    have w := c.pos
    have t := i.T_pos
    field_simp
    linarith [add_one_le_exp (c.c*i.T/2)]

theorem up (h : Avg f x) : Avg (fun j => f j.up) x := by
  obtain ⟨m,p,hp,rfl⟩ := h
  exact ⟨fun _ => m _, _, fun j => hp j.up, shift p (fun j => by rw [hp]; exact m j)⟩

theorem dn (h : Avg f x) : Avg (fun j => f j.dn) x := by
  obtain ⟨m,p,hp,rfl⟩ := h
  refine ⟨fun _ => m _, fun i k => p i (k-1), fun j => hp j.dn, ?_⟩
  have w (j : Dial G c) : Moderate (readAt (fun i k => p i (k-1)) j) := by
    change Moderate (readAt p j.dn)
    rw [hp]
    exact m _
  simpa using (shift _ w).symm

end Avg

/-- Average over two lists, second argument innermost. -/
def Avg₂ (f : Dial G c → Dial G d → H G) (x : H G) : Prop :=
  ∃ u, (∀ j, Avg (f j) (u j)) ∧ Avg u x

namespace Avg₂

variable {f g : Dial G c → Dial G d → H G} {x y : H G}

theorem moderate (h : Avg₂ f x) : Moderate x := h.choose_spec.2.moderate

theorem mono (h : Avg₂ f x) (k : Avg₂ g y) (he : ∀ j l, f j l ≤ g j l) : x ≤ y := by
  obtain ⟨_,h,H⟩ := h
  obtain ⟨_,k,K⟩ := k
  exact H.mono K fun j => (h j).mono (k j) (he j)

theorem le (h : Avg₂ f x) (he : ∀ j l, f j l ≤ y) : x ≤ y := by
  obtain ⟨_,h,H⟩ := h
  obtain ⟨j,hj⟩ := H.upper
  obtain ⟨l,hl⟩ := (h j).upper
  exact hj.trans (hl.trans (he j l))

theorem ge (h : Avg₂ f x) (he : ∀ j l, y ≤ f j l) : y ≤ x := by
  obtain ⟨_,h,H⟩ := h
  obtain ⟨j,hj⟩ := H.lower
  obtain ⟨l,hl⟩ := (h j).lower
  exact (he j l).trans (hl.trans hj)

theorem add (h : Avg₂ f x) (k : Avg₂ g y) :
    Avg₂ (fun j l => f j l + g j l) (x+y) := by
  obtain ⟨_,h,H⟩ := h
  obtain ⟨_,k,K⟩ := k
  exact ⟨_,fun j => (h j).add (k j),H.add K⟩

theorem up₁ (h : Avg₂ f x) : Avg₂ (fun j => f j.up) x := by
  obtain ⟨_,h,H⟩ := h; exact ⟨_,fun j => h j.up,H.up⟩

theorem up₂ (h : Avg₂ f x) : Avg₂ (fun j l => f j l.up) x := by
  obtain ⟨_,h,H⟩ := h; exact ⟨_,fun j => (h j).up,H⟩

theorem dn₂ (h : Avg₂ f x) : Avg₂ (fun j l => f j l.dn) x := by
  obtain ⟨_,h,H⟩ := h; exact ⟨_,fun j => (h j).dn,H⟩

theorem exists_of_repr (p : G.I → ℤ → ℤ → ℝ)
    (h : ∀ j l, rep (fun i => p i ((j : Dial G c) i) ((l : Dial G d) i)) = f j l)
    (m : ∀ j l, Moderate (f j l)) :
    ∃ x, Avg₂ f x := by
  let q (j : Dial G c) i := p i (j i)
  have k (j) : Avg (f j) (avClass d (q j)) :=
    ⟨m j,q j,h j,rfl⟩
  exact ⟨_,_,k,fun j => (k j).moderate, fun i n => d.av i (p i n),fun _ => rfl,rfl⟩

section Triangle

variable {e : Width} {a : Dial G c → Dial G d → H G}
  {b : Dial G c → Dial G e → H G} {m : Dial G e → Dial G d → H G} {z : H G}

theorem le_add (ha : Avg₂ a x) (hb : Avg₂ b y) (hm : Avg₂ m z)
    (h : ∀ i j l, a i l ≤ b i j + m j l) : x ≤ y + z := by
  obtain ⟨_,ha,A⟩ := ha
  obtain ⟨_,hb,B⟩ := hb
  obtain ⟨_,hm,M⟩ := hm
  refine A.mono (B.add (.const M.moderate)) fun i => ?_
  refine (Avg.const (A.1 i)).mono ((hb i).add M) fun j => ?_
  exact (ha i).mono ((Avg.const ((hb i).1 j)).add (hm j)) (h i j)

theorem ge_add (ha : Avg₂ a x) (hb : Avg₂ b y) (hm : Avg₂ m z)
    (h : ∀ i j l, b i j + m j l ≤ a i l) : y + z ≤ x := by
  obtain ⟨_,ha,A⟩ := ha
  obtain ⟨_,hb,B⟩ := hb
  obtain ⟨_,hm,M⟩ := hm
  refine (B.add (.const M.moderate)).mono A fun i => ?_
  refine ((hb i).add M).mono (Avg.const (A.1 i)) fun j => ?_
  exact ((Avg.const ((hb i).1 j)).add (hm j)).mono (ha i) (h i j)

end Triangle
end Avg₂

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
