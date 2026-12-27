module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Song

/-!
# Tunes at tagged labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open _root_.Filter Filter Topology MeasureTheory Model Approx P2.Count

variable {p : Nat.Primes} {D E : Type}

section
variable {K : Type} [NormedField K]

lemma tensor_pull {D' E' : Type} (x : Loop K D) (y : Loop K E)
    (d : D' ≃ D) (e : E' ≃ E) :
    (x.pull d).tensor (y.pull e) = (x.tensor y).pull (d.prodCongr e) := by
  ext
  simp

def peel [AddCommGroup E] (f : D → E) : Equiv.Perm (D × E) where
  toFun u := (u.1,u.2 + -f u.1)
  invFun u := (u.1,u.2 + f u.1)
  left_inv u := by simp
  right_inv u := by simp

/-- Criterion for shear emission, locally at a single-letter contraction. -/
def Link [Finite D] [Finite E] [AddCommGroup E]
    (x : Loop K D) (y : Loop K E) (f : D → E) : Prop :=
  (x.tensor y).Earn ((x.tensor y).pull (peel f)) 0

lemma tensor_copy (x : Loop K D) (y : Loop K E)
    (ι : Type) [Fintype ι] :
    (Loop.pi (fun _ : ι => x)).tensor (Loop.pi (fun _ : ι => y)) =
      (Loop.pi (fun _ : ι => x.tensor y)).pull (Equiv.arrowProdEquivProdArrow ι (fun _ => D) (fun _ => E)).symm := by
  ext
  simp [Finset.prod_mul_distrib]

lemma copy_pull (x : Loop K D) (e : E ≃ D) (ι : Type) [Fintype ι] :
    Loop.pi (fun _ : ι => x.pull e) =
      (Loop.pi (fun _ : ι => x)).pull (Equiv.piCongrRight (fun _ => e)) := by
  ext; simp

namespace Link

variable [Finite D] [Finite E] [AddCommGroup E]
  {x : Loop K D} {y : Loop K E} {f : D → E}

lemma copy (h : Link x y f) (ι : Type) [Fintype ι] :
    Link (Loop.pi (fun _ : ι => x)) (Loop.pi (fun _ : ι => y)) (fun u i => f (u i)) := by
  rw [Link,tensor_copy,Loop.pull_pull]
  have hc := (Loop.Earn.copy h ι).pull (Equiv.arrowProdEquivProdArrow ι (fun _ => D) (fun _ => E)).symm
  rw [copy_pull,Loop.pull_pull,mul_zero] at hc
  exact hc


lemma pull {D' E' : Type} [Finite D'] [Finite E'] [AddCommGroup E']
    (h : Link x y f) (d : D' ≃ D) (e : E' ≃+ E) :
    Link (x.pull d) (y.pull e.toEquiv) (fun a => e.symm (f (d a))) := by
  rw [Link,tensor_pull,Loop.pull_pull]
  have g := Loop.Earn.pull h (d.prodCongr e.toEquiv)
  rw [Loop.pull_pull] at g
  have eq :
      (peel (fun a => e.symm (f (d a)))).trans (d.prodCongr e.toEquiv) =
        (d.prodCongr e.toEquiv).trans (peel f) := by
    ext; simp [peel]; simp [peel]
  rwa [eq]

end Link
end

open P2 H2

abbrev Leaves (p : Nat.Primes) {σ : Scale} (D : CountCat σ) :=
  ∀ n, Loop (CPlus p) (D n)

variable {σ : Scale} {D E : CountCat σ}

/-- Tune at tagged label, from loops at the raw alphabet. -/
def edition (x : Leaves p D) : Tune p (tag D) :=
  fun n => (x n).pull (enc D n).symm.toEquiv

namespace Edition
variable {F : Level} {v : FPlace F} (z : Site v)
  {x y : Leaves v.p D} (hx : (x z.n).Act)
include hx

lemma act : (edition x z.n).Act := hx.pull _

lemma vol : vol (play σ z (edition x)) = 0 := vol_play _ _ (act z hx)


lemma dist_sq (hy : (y z.n).Act) {b} (h : (x z.n).Earn (y z.n) b) :
    dist (play σ z (edition x)) (play σ z (edition y)) ^ 2 = power σ z.n b :=
  (measure_play σ z (act z hx) (act z hy) (h.pull _)).2

lemma eq (hy : (y z.n).Act) (h : (x z.n).Earn (y z.n) 0) :
    play σ z (edition x) = play σ z (edition y) := by
  simpa using dist_sq z hx hy h

lemma emit {y : Leaves v.p E} {f : ∀ n, D n → E n}
    (hy : (y z.n).Act) (h : Link (x z.n) (y z.n) (f z.n)) :
    (assignment σ F).emits (play σ z (edition x)) (asTag D E f) (play σ z (edition y)) :=
  fix_play σ z (act z hx) (act z hy) (Label.S _)
    (h.pull (enc D z.n).symm.toEquiv (enc E z.n).symm)

end Edition

lemma edition_melody {x : ℝ → Leaves p D} {g : ℕ → ℝ}
    (h : ∀ n, Loop.Phrase (fun t => x t n) (g n)) :
    Melody (fun t => edition (x t)) g :=
  fun n => (h n).pull _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
