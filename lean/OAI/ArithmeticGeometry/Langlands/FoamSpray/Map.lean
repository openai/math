module

public import OAI.ArithmeticGeometry.Langlands.FoamSpray.FoamBasic
public import OAI.NumberTheory.Langlands.WireSys.Echo.FlagEcho
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
import OAI.NumberTheory.Langlands.RankedMoments

/-! Spray foam is preserved by score transport. -/

public section

namespace OAI.ArithmeticGeometry.Langlands.FoamSpray

open NumberTheory.Langlands
open scoped Ac SG
open WireSys Filter

variable {Γ : SG} {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  {F : FoamSpray Γ C} {S T : WireSys C} [S.Complete] [T.Complete] {A : Γ}

private theorem norm_sq {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    [Ranked L] [Ranked M] [CutOK L] [CutOK M]
    {x : Score2 L} {y : Score2 M} (h : x.law = y.law) :
    dist x 0^2 = dist y 0^2 := by
  simp only [Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq,
    Score.pair_self_eq_integral, h]

variable [S.Independent] [T.Independent]

private theorem square_eq :
    F.Square S (A := A) = fun x ↦ ∀ n,
      S.trans ((F.square n).app A) (S.tensor (x (n+1)) (x (n+1))) = x n := rfl

theorem Square.spec {x} (h : F.Square S (A := A) x) (f : S.Spec T) :
    F.Square T (A := A) (fun n => f.flag (x n)) := by
  rw [square_eq] at h ⊢
  intro n
  rw [← f.flag_tensor, ← f.flag_trans, h]

theorem Foam.spec {x} (h : F.Foam S (A := A) x) (f : S.Spec T) :
    F.Foam T (A := A) (f.flag x) where
  roots := by
    obtain ⟨y, rfl, hy⟩ := h.roots
    exact ⟨_, rfl, hy.spec f⟩
  gauss := by rw [norm_sq (f.law_flag x), f.law_flag, h.gauss]
  split := by
    intro q r
    rw [Spec.ge_flag]
    exact f.inc _ (h.split q r)


variable {I : Type*} {l : Filter I} [CountableInterFilter l]

theorem Square.echo {x} (h : F.Square S (A := A) x) (f : S.Echo T l) :
    ∀ᶠ i in l, F.Square T (A := A) (fun n => f.flag (x n) i) := by
  rw [square_eq] at h
  simp only [square_eq, eventually_countable_forall]
  intro n
  let y := x (n+1)
  filter_upwards [f.flag_tensor y y, f.flag_trans (S.tensor y y) ((F.square n).app A)]
    with i h₁ h₂
  rw [← h₁, ← h₂, h]

omit [S.Independent] [T.Independent] in
theorem Split.echo {x} (h : F.Split S (A := A) x) (f : S.Echo T l) :
    ∀ᶠ i in l, F.Split T (A := A) (f.flag x i) := by
  simp only [Split, eventually_countable_forall]
  intro q r
  let a := (F.therm.m A).proj (Set.Ici (q:ℝ))
  filter_upwards [(f.cut _).score2_ge x r, f.map a (x.ge r),
    (f.cut _).le_iff (S.map a (x.ge r)) (x.ge r)] with i hg hp hl
  unfold Echo.flag
  rw [hg, ← hp, hl]
  exact h q r

theorem Foam.echo {x} (h : F.Foam S (A := A) x) (f : S.Echo T l) :
    ∀ᶠ i in l, F.Foam T (A := A) (f.flag x i) := by
  obtain ⟨y,rfl,hy⟩ := h.roots
  filter_upwards [hy.echo f, h.split.echo f, (f.cut _).score2_law (y 0)]
    with i hi hs hg
  exact ⟨⟨_, rfl, hi⟩, by rw [norm_sq hg, hg, h.gauss], hs⟩


omit [S.Independent] [T.Independent] in
theorem Split.back {x} (f : S.Emb T) (h : F.Split T (A := A) (f.flag x)) :
    F.Split S (A := A) x := by
  intro q r
  specialize h q r
  rw [f.ge_flag, ← f.app_map, f.app_le_app] at h
  exact h

theorem foam_back {x : ∀ n, S.Flag (F.rep n A)} (f : S.Emb T)
    (hs : F.Square T (A := A) (fun n => f.flag (x n)))
    (h : F.Foam T (A := A) (f.flag (x 0))) :
    F.Foam S (A := A) (x 0) where
  roots := by
    refine ⟨x, rfl, ?_⟩
    rw [square_eq] at hs ⊢
    intro n
    apply f.isometry_flag.injective
    rw [f.flag_trans, f.flag_tensor, hs]
  split := h.split.back f
  gauss := by
    have hg := (f.spec.law_flag (x 0)).symm
    rw [norm_sq hg, hg, f.spec_flag, h.gauss]

end OAI.ArithmeticGeometry.Langlands.FoamSpray
