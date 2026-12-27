module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Falling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Wake

/-! # Interpolation on associated graded Lie words -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


namespace Profile

open Wake Classical
variable {G : Mesh} {h : ℕ} {H : Cord G}
variable {I J : Type} {P : Profile h H I} {Q : Profile h H J} {v : G.V}

/-- Induction for the graded pieces. -/
lemma sweep (S : ∀ n, Submodule ℚ (P.Gr n v))
    (one : ∀ x, P.handle v x ∈ S 1) (two : ∀ i x, P.hook i v x ∈ S 2)
    (more : ∀ {i j n} (e : i+j=n), ∀ x ∈ S i, ∀ y ∈ S j, P.join e v x y ∈ S n)
    (n) (x) : x ∈ S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases show n=0 ∨ n=1 ∨ n=2 ∨ 3 ≤ n by omega with rfl|rfl|rfl|high
    · obtain ⟨x,rfl⟩ := P.onto _ _ x
      rw [(P.gr_zero x).mpr (by rw [P.low]; trivial)]
      exact zero_mem _
    · obtain ⟨x,rfl⟩ := P.onto_handle _ x
      exact one x
    · have k : ⊤ ≤ S 2 := by
        refine (P.span v).trans (iSup_le fun i => ?_)
        rintro _ ⟨t,rfl⟩
        exact two i t
      exact k trivial
    · exact P.full high _ (fun k x y =>
        more k.total x (ih k.i k.lt.1 x) y (ih k.j k.lt.2 y)) x

lemma Sign.same {c p} {f g : P.steps Q v}
    (hf : P.Sign Q c p f) (hg : P.Sign Q c p g) (n) :
    grade n f = grade n g := by
  let s n := LinearMap.eqLocus (grade n f) (grade n g)
  refine LinearMap.ext (sweep s (fun x => (hf.one x).trans (hg.one x).symm)
    (fun i x => (hf.two i x).trans (hg.two i x).symm) ?_ n)
  intro i j n e x (hx : grade i f x = grade i g x) y (hy : grade j f y = grade j g y)
  change grade n f _ = grade n g _
  rw [hf.brackets,hg.brackets,hx,hy]

lemma Sign.copy {c p} {f g : P.steps Q v}
    (hf : P.Sign Q c p f) (e : ∀ n, grade n g = grade n f) :
    P.Sign Q c p g where
  brackets := by
    intro i j n eq x y
    rw [e,e,e,hf.brackets]
  one x := by rw [e,hf.one]
  two i x := by rw [e,hf.two]


/-- Words all of whose letters are the peripheral letter t. -/
inductive Tail (Q : Profile h H J) (t : J) : ∀ n, Q.Gr n v → Prop where
  | zero (n) : Tail Q t n 0
  | letter (x) : Tail Q t 2 (Q.hook t v x)

lemma Tail.bracket {i j n} (e : i+j=n) {x y t}
    (hx : Tail Q t i x) (hy : Tail Q t j y) :
    Tail Q t n (Q.join e v x y) := by
  subst n
  cases hx with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact .zero _
  | letter =>
    cases hy with
    | zero => rw [map_zero]; exact .zero _
    | letter => rw [Q.null]; exact .zero _


lemma Tail.dead {n t} {x : Q.Gr n v} (hx : Tail Q t n x) (high : 2 < n) :
    x = 0 := by cases hx <;> simp_all

def expansion (I : Type) (Q : Profile h H J) (v) (n) :
    Submodule ℚ (Deck I J h → Q.Gr n v) :=
  Submodule.span ℚ {r | ∃ b l z, (∀ d, r d = Deck.mono b l d • z) ∧
    b+2*l.length = n ∧
    (b = 0 → ∀ t, (∀ p ∈ l, p.2 = t) → Tail Q t n z)}

variable {i j n : ℕ}

lemma join_expansion (e : i+j=n)
    {x} (hx : x ∈ expansion I Q v i) {y} (hy : y ∈ expansion I Q v j) :
    (fun d => Q.join e v (x d) (y d)) ∈ expansion I Q v n := by
  induction hx, hy using Submodule.span_induction₂ with
  | zero_left | zero_right =>
    simp
    exact Submodule.zero_mem (expansion I Q v n)
  | add_left _ _ _ _ _ _ a b | add_right _ _ _ _ _ _ a b =>
    simp
    exact add_mem a b
  | smul_left c _ _ _ _ a | smul_right c _ _ _ _ a =>
    simp
    exact Submodule.smul_mem _ c a
  | mem_mem _ _ a b =>
    obtain ⟨b₁,l,x,f,m,r⟩ := a
    obtain ⟨b₂,l',y,g,m',r'⟩ := b
    refine Submodule.subset_span ⟨b₁+b₂,l++l',Q.join e v x y, fun d => ?_,
      by rw [List.length_append]; omega, fun h₀ t s => ?_⟩
    · dsimp only
      rw [f,map_smul,LinearMap.smul_apply,g,map_smul,← mul_smul]
      unfold Deck.mono Deck.flag
      rw [pow_add,Lottery.flag_append,mul_mul_mul_comm]
    exact Tail.bracket e (r (by omega) t (fun p hp => s p (List.mem_append_left _ hp)))
      (r' (by omega) t (fun p hp => s p (List.mem_append_right _ hp)))

variable [Fintype J]

lemma hook_expansion (s : I) (x : H.tensor H v) :
    (fun d => Q.hooks (Deck.pin d s) v x) ∈ expansion I Q v 2 := by
  let f t (d : Deck I J h) := Deck.mono 0 [(s,t)] d • Q.hook t v x
  have b : ∑ t, f t ∈ expansion I Q v 2 := by
    refine Submodule.sum_mem _ (fun t _ => Submodule.subset_span
      ⟨0,[(s,t)],Q.hook t v x,fun _ => rfl,rfl,fun _ u k => ?_⟩)
    rw [← k (s,t) (by simp)]
    exact .letter _
  have e : (∑ t, f t) = fun d => Q.hooks (Deck.pin d s) v x := by
    funext d
    rw [Finset.sum_apply]
    unfold Deck.pin
    cases a : Lottery.pin d.2 s with
    | none => simp [hooks,f,Deck.mono,Deck.flag,Lottery.flag,Lottery.Agrees,a]
    | some t => simp [hooks,f,Deck.mono,Deck.flag,Lottery.flag,Lottery.Agrees,a,ite_smul]
  rwa [e] at b


variable {f : Deck I J h → P.steps Q v}

lemma expand (hf : ∀ d, P.Sign Q d.scale d.pin (f d))
    (x : P.Gr n v) : (fun d => grade n (f d) x) ∈ expansion I Q v n := by
  let S n := (expansion I Q v n).comap (LinearMap.pi (fun d => grade n (f d)))
  have mem n x : x ∈ S n ↔ (fun d => grade n (f d) x) ∈ expansion I Q v n := .rfl
  refine sweep S ?_ ?_ ?_ n x
  · intro y
    rw [mem]
    refine Submodule.subset_span ⟨1, [], Q.handle v y, fun d => ?_, rfl, by simp⟩
    simpa [Deck.mono,Deck.flag,Lottery.flag_nil] using (hf d).one y
  · intro s y
    rw [mem, show (fun d => grade 2 (f d) (P.hook s v y)) =
      fun d => Q.hooks (Deck.pin d s) v y from funext fun d => (hf d).two ..]
    exact hook_expansion _ _
  · intro i j k e y hy z hz
    rw [mem, show (fun d => grade k (f d) (P.join e v y z)) =
      fun d => Q.join e v (grade i (f d) y) (grade j (f d) z)
      from funext fun d => (hf d).brackets e y z]
    exact join_expansion e hy hz

variable [Fintype I]

def blend (s : Seed I J) (f : Deck I J h → P.steps Q v) : P.steps Q v :=
  ∑ d, Deck.stamp s d • f d

lemma blend_grade (s : Seed I J) (x : P.Gr n v) :
    grade n (blend s f) x = ∑ d, Deck.stamp s d • grade n (f d) x := by
  simp [blend, LinearMap.sum_apply]

variable (room : Deck.Room I J h)
include room

lemma cancel (s : Seed I J) (high : s.target < n) {x} (hx : x ∈ expansion I Q v n) :
    ∑ d, Deck.stamp s d • x d = 0 := by
  rcases lt_or_ge h n with gt|le
  · exact Q.gr_trivial gt _
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ i j => simp [Finset.sum_add_distrib,i,j]
  | smul a _ _ i =>
    simp only [Pi.smul_apply]
    simp_rw [smul_comm _ a, ← Finset.smul_sum,i,smul_zero]
  | mem r g =>
    obtain ⟨b,l,z,e,k,q⟩ := g
    simp_rw [e,← mul_smul,← Finset.sum_smul]
    by_cases nz : ∑ d : Deck I J h, Deck.stamp s d * Deck.mono b l d = 0
    · rw [nz,zero_smul]
    obtain ⟨a,t,m,p⟩ := Deck.high s room _ _ (k.trans_le le) (high.trans_eq k.symm) nz
    rw [(q a t p).dead (by omega),smul_zero]

variable (hf : ∀ d, P.Sign Q d.scale d.pin (f d))
include hf

lemma killed (s : Seed I J) (high : s.target < n) (x : P.Gr n v) :
    grade n (blend s f) x = 0 := by
  rw [blend_grade]
  exact cancel room s high (expand hf x)


lemma keep_handle (low : 1 ≤ h) (x) :
    grade 1 (blend none f) (P.handle v x) = Q.handle v x := by
  have k : ∑ d : Deck I J h, Deck.stamp none d * d.scale = 1 := by
    simpa [Seed.coeff] using Deck.eval_plain none room Polynomial.X (by simpa using low)
  rw [blend_grade]
  simp_rw [fun d => (hf d).one,← mul_smul,← Finset.sum_smul,k,one_smul]

lemma keep_hook (i t x) :
    grade 2 (blend (some (i,t)) f) (P.hook i v x) = Q.hook t v x := by
  have k : ∑ d : Deck I J h, Deck.stamp (some (i,t)) d = 1 := by
    simpa [Seed.coeff] using Deck.eval_plain (some (i,t)) room 1 (by simp)
  rw [blend_grade]
  refine (Finset.sum_congr (g := fun d => Deck.stamp (some (i,t)) d • Q.hook t v x)
    rfl (fun d _ => ?_)).trans (by rw [← Finset.sum_smul,k,one_smul])
  by_cases a : Deck.stamp (some (i,t)) d = 0
  · rw [a,zero_smul,zero_smul]
  rw [(hf d).two, Deck.seed_pin _ _ d a]
  rfl

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
