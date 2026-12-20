module
public import OAI.NumberTheory.EllipticRank.Particle.Round
public import OAI.NumberTheory.EllipticRank.Particle.Separate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}

open OAI.NumberTheory.RankCircuits.NSA

variable {I C : Type} [Fintype I]
  {R : ℕ} {e M : ℝ}

def compares (e : ℝ) (f g : X) : Cell X where
  zone := {x | x f ≤ (1+e)*x g}
  closed := isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _))
  convex := by
    intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

private theorem split {s : Finset (I × C)} (p : FProb s) :
    ∃ q : I → FMeasure C,
      (∀ i, (q i).supp.card ≤ s.card) ∧
      (∑ i, (q i).mass = 1) ∧
      ∀ w : I → C → ℝ,
        (∑ i, (q i).eval (w i)) = p.eval (fun x => w x.val.1 x.val.2) := by
  let q i := (p.toFMeasure.density
    (fun x => if x.val.1 = i then 1 else 0) (by intros; split <;> norm_num)).map (fun x => x.val.2)
  have e (w : I → C → ℝ) :
      (∑ i, (q i).eval (w i)) = p.eval (fun x => w x.val.1 x.val.2) := by
    unfold q
    simp only [FMeasure.eval_map,FMeasure.eval_density]
    rw [← p.eval_sum univ (fun x i => _)]
    exact p.congr (fun _ _ => by simp)

  refine ⟨q,?_,(e (fun _ _ => 1)).trans (p.eval_const 1),e⟩
  intro i
  have : ∀ c ∈ (q i).supp, c ∈ s.image Prod.snd :=
    on_supp _ fun _ h => by
      unfold q
      rw [FMeasure.eval_map,FMeasure.eval_density, ← p.eval_zero]
      refine p.congr (fun x _ => ?_)
      rw [h _ (mem_image_of_mem _ x.property),mul_zero]
  exact (card_le_card (fun c => this c)).trans card_image_le

variable (key : I → C → X)

private def clip (M : ℝ) (x : Point X) (i : I) (c : C) :=
  max 1 (min M (x (key i c)))

private theorem contest
    (ok : Budget e M (Fintype.card I) R)
    (v : D.Viable L R)
    (box : ∀ i c, D.Ded L (2*R) (fun x => x (key i c) ∈ Set.Icc 1 M))
    (a : I → C)
    (fail_a : ¬ D.Viable (L ∪ Set.range
      (fun k : I × C => compares e (key k.1 (a k.1)) (key k.1 k.2))) R) :
    ∃ q : I → FMeasure C, (∀ i, (q i).supp.card ≤ R) ∧
      (∑ i, (q i).mass = 1) ∧
      D.Ded L (R^5) (fun x =>
        (1+e)*(∑ i, (q i).eval (clip key M x i)) ≤
          ∑ i, (q i).mass * clip key M x i (a i)) := by
  obtain ⟨s,w,fs⟩ := fail fail_a
  let diff : Point X →ₗ[ℝ] (s → ℝ) := LinearMap.pi (fun k =>
    LinearMap.proj (key k.val.1 (a k.val.1)) - (1+e) • LinearMap.proj (key k.val.1 k.val.2))
  obtain ⟨p,h⟩ := separate diff
    (continuous_pi (fun _ => (continuous_apply _).sub
      (continuous_const.mul (continuous_apply _)))) v
    (fs.implies fun _ hf hi => hf fun k hk => sub_nonpos.mp (hi ⟨k,hk⟩))
  obtain ⟨q,num,one,ev⟩ := split p
  refine ⟨q,fun i => (num i).trans w,one,?_⟩
  have eq i c : D.Ded L (2*R) (fun x => clip key M x i c = x (key i c)) :=
    (box i c).implies (fun _ hx => by rw [clip,min_eq_right hx.2,max_eq_right hx.1])
  have g := gather (fun k : I × C => (eq k.1 (a k.1)).pair (eq k.1 k.2)) s
  refine (((h.pair g).weaken ?_).implies ?_)
  · calc
      _ ≤ R + R*(2*R+2*R) := by gcongr
      _ ≤ 5*R^2 := by nlinarith [ok.two]
      _ ≤ R^3 * R^2 := by
        gcongr
        exact (show 5 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left ok.two _)
      _ = _ := by ring

  · intro x hx
    simp_rw [← FMeasure.eval_const]
    rw [ev,ev (fun i _ => clip key M x i (a i)),← p.eval_mul,← sub_nonneg, ← p.eval_sub]
    refine hx.1.le.trans_eq (p.congr (fun k _ => ?_))
    rw [(hx.2 _ k.property).1,(hx.2 _ k.property).2]
    rfl

/-- The particle lemma for a sparse LP. There are simultaneous
picks, one per task; we can extend by all comparisons against each
rival. Uses box bounds (also allowed as sparse deductions). -/
theorem picks [Nonempty C] (T : ℕ) (enough : 2*M < (1+e)^T)
    (ok : Budget e M (Fintype.card I) R)
    (v : D.Viable L (R^(7 + 20*T)))
    (box : ∀ i c, D.Ded L (2*R) (fun x => x (key i c) ∈ Set.Icc 1 M)) :
    ∃ a : I → C, D.Viable (L ∪ Set.range
      (fun k : I × C => compares e (key k.1 (a k.1)) (key k.1 k.2))) R := by
  have vr : D.Viable L R :=
    v.weaken (le_self_pow₀ (by have := ok.two; omega) (by omega))
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨isEmptyElim,by rw [Set.range_eq_empty, Set.union_empty]; exact vr⟩
  | inr h =>
    by_contra! no
    choose q s one ded using fun a => contest key ok vr box a (no a)
    let g : Game := { I, C, R, e, M, ok, challenge := q, sparse := s, one }
    obtain ⟨d,small,bad⟩ := g.obstruct T enough
    have w : d.card * R^5 ≤ R^(7+20*T) := by
      refine (Nat.mul_le_mul_right _ (show d.card ≤ R^(2+20*T) from small)).trans ?_
      rw [← pow_add,show 2+20*T+5 = 7+20*T by omega]
    obtain ⟨x,hx⟩ := v.witness (gather ded d) w
    exact bad (clip key M x) (fun _ _ =>
      ⟨le_max_left ..,max_le ok.one (min_le_left ..)⟩) hx
