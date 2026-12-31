module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Tied
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Tide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Sound
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Placed
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.ListenUL
import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
# Mission-side placement formulas

Here we read only along the straight excursion.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open FundamentalCurve WireSys Filter Nub

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} [L.CanFold]
  {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
  (r : Recording L D p)
  {I : Type} {U : UFrame I}

section
variable {J : Type} [Fintype J]
  {y : J} {k : I → J → ℤ} {z : I → Cyc.Pt p}

/-- Solo endpoint reads in disk campaigns. -/
lemma placed_tide [DecidableEq J] (h : Sound U y k z) :
    r.Placed (Emb.id _).spec 1 U (r.tide U y k z) (fun i => points y (k i) (z i)) :=
  .disk k y (fun i => r.solo y (k i)) z h.escape
    (fun Q hQ => h.after_k (fun k => Q k (r.solo y k))
      (hQ.mono fun _ hi => hi _ (r.solo_ok _ _)))
    (fun x => r.tide_rel _ _ _ _ x)

lemma tide_valid [RankQuotients.{0}] [T.SecantLaws] (h : Sound U y k z) :
    (r.tide U y k z).Valid U := by
  obtain ⟨_,⟨Q⟩⟩ := (bdd_const U D).exists_ul
  obtain ⟨e,_,_,he⟩ := r.disk_UL 1 h.escape_k h.curry Q
  have : r.tide U y k z = Junction.into Q e := by
    refine Junction.ext fun x a => ?_
    change _ ↔ Q.cls a = e x
    rw [he _ (r.solo_ok y) x, eq_comm, Q.eq_iff]
    rfl
  exact this.symm ▸ Junction.valid_into Q e
end

variable {J J₀ : Type} [Fintype J] [Fintype J₀] [DecidableEq J] [DecidableEq J₀]
  [RankQuotients.{0}] [T.SecantLaws]
  [HaveDiagFlat] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

/-- Child and parent read through one mission. -/
theorem tie_junction
    (e : J₀ ↪ J) (y : J) (merge : J → J₀)
    (he : ∀ j, j ∈ Set.range e ↔ j ≠ y)
    (hm : Function.LeftInverse merge e)
    (μ : (L.prod (Option J)).Spec (L.prod (Option J₀)))
    (hμ : ∀ j {X} (x : L.unary.pred X),
      μ.sp (L.axis j x) = L.axis (Option.map merge j) x)
    {k : I → J₀ → ℤ} (hk : Lags.Escapes U k) :
    ∃ c : (L.prod (Option J₀)).Junction (fun _ : I => D),
      c.Valid U ∧
      r.Placed (Emb.id _).spec 1 U c (fun i j => Cyc.base _ (k i j)) ∧
      r.Placed μ 1 U c (fun i j => Cyc.base _ (k i (merge j))) := by
  obtain ⟨_,⟨Q⟩⟩ := (bdd_const U D).exists_ul
  obtain ⟨u,root,lag⟩ := r.lags_UL 1 hk Q
  let c := Junction.into Q u
  have vc := Junction.valid_into Q u
  refine ⟨c,vc,?_,?_⟩
  · choose g hg using fun i => r.exists_lags 1 (k i)
    exact .lag k g hk (.of_forall hg) (fun x => (lag g hg x).symm)
  · choose f hf using fun i => r.exists_drop (k i (merge y))
    exact .stem (fun i => k i ∘ merge) y (fun i => r.solo y (k i ∘ merge)) f
      (tied_escape e y merge he hm hk)
      (.of_forall fun _ => r.solo_ok _ _) (.of_forall hf)
      (fun x => r.rel_tied e y merge he hm μ hμ vc (fun j _ z => (root j z).symm)
        (fun i => r.solo y (k i ∘ merge)) (fun _ => r.solo_ok _ _) f hf x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
