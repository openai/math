module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Hop
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Streak
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Cast

/-!
# Roll of stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K]
    {I C : Type} {U : UFrame ℕ} {X Y : ℕ → Stage K I C}

abbrev Negative (U : UFrame ℕ) (X : ℕ → Stage K I C) :=
  Roll U (fun n => (X n).L) (fun _ => 1)

namespace Negative

variable (P : Negative U X) (Q : Negative U Y)

def cast : Cast U X where
  L := P.L
  lit g := P.cls (fun n => (X n).lit g)
  map := P.cls
  plays _ := rfl
  rank x := by simpa using P.limit x

abbrev wall := P.cast.toStage

abbrev showCut (c : ∀ n, Light K → (X n).L) (F : Light K) : P.wall.L :=
  P.cls (fun n => c n F)

variable {c : ∀ n, Light K → (X n).L} {d : ∀ n, Light K → (Y n).L}
    {i j : I} {s t : ℝ}

def hop (h : ∀ n, (X n).Hop (Y n) i s t (c n) (d n)) (ht : 0 < t) :
    P.wall.Hop Q.wall i s t (P.showCut c) (Q.showCut d) :=
  let p : P.Lift Q :=
    { f := fun n => (h n).lift
      scale := s / t
      comm := by
        intro n x y
        rw [one_mul,one_mul,div_mul_eq_mul_div]
        exact (eq_div_iff ht.ne').mpr ((mul_comm ..).trans ((h n).gaps x y)) }
  { lift := p.lift
    gaps := fun x y => by
      change t * gap (p.lift x) (p.lift y) = s * gap (α := P.L) x y
      erw [p.gaps,← mul_assoc,mul_div_cancel₀ _ ht.ne']
    zero := (congrArg Q.cls (funext (fun n => (h n).zero))).trans Q.bot_cls.symm
    bot := by
      change p.lift ⊥ = (⊥ : Q.L)
      rw [P.bot_cls,p.lift_cls,Q.bot_cls]
      exact congrArg Q.cls (funext fun n => (h n).bot)
    top := by
      change p.lift ⊤ = _
      rw [P.top_cls,p.lift_cls]
      exact congrArg Q.cls (funext fun n => (h n).top)
    lit := fun g => by
      change p.lift (P.cls _) = Q.cls _ ⊓ p.lift ⊤
      rw [P.top_cls,p.lift_cls,p.lift_cls,Q.inf_cls]
      exact congrArg Q.cls (funext fun n => (h n).lit _)
    beam := fun F => by
      change p.lift (P.cls _) = Q.cls _ ⊓ p.lift ⊤
      rw [P.top_cls,p.lift_cls,p.lift_cls,Q.inf_cls]
      exact congrArg Q.cls (funext fun n => (h n).beam _) }

variable [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]

lemma stripe {w : Shape I} {v : Magazine C} {S}
    (h : ∀ n, (X n).Stripe w v i j S (c n)) :
    P.wall.Stripe w v i j S (P.showCut c) where
  mono hf hg le := P.cast.mono fun n => (h n).mono hf hg le
  packet hf k a A ha := P.cast.independent fun n => (h n).packet hf k a A ha
  free F x hx := by
    obtain ⟨y,hy,rfl⟩ := hx.script
    rw [P.cast.reads]
    exact P.cast.independent fun n => (h n).free F ((X n).built_read hy)
  slide a A F G ha hf hg l := by
    change P.cls _ ⊓ P.cls _ ≤ P.cls _ ⊔ P.cls _
    rw [P.inf_cls,P.sup_cls]
    exact P.cast.mono fun n => (h n).slide a A F G ha hf hg l

end Negative
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage
