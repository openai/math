module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Oculus.ViewSymbol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.NullProof

/-!
# Descending nullity at a rooted test

Finite-free locality in nullity first suppressed by closedness.
The remaining locality in nullity is through principal covers only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}


namespace Oculus

variable [Points k] {d : Deco R} {r : Rooted d}

lemma map_restrict {v : Oculus R} (w : r.Lift v) (a : v.A) {x : R}
    (e : v.f a = x) (y : Expr w.dec) :
    Expr.map (w.localize a e).hom (y.restrict a) = (Expr.map w.hom y).restrict x := by
  rw [Expr.restrict, Expr.restrict, ← Expr.map_comp, ← Expr.map_comp]
  congr 2
  exact v.localView_comm a e

@[implicit_reducible] def planAway {v : Oculus R}
    {b : Budget R} (b' : Budget v.A) (eb : b'.map v.f = b)
    (a : v.A) {x} (e : v.f a = x) : (v.localView a e).Plan b (toAway R x) where
  T := v.A
  b' := b'
  g' := toAway _ a
  f := v.f
  comm := localView_comm _ _ _
  eq := eb

variable [Points.AccessAPI k] [HaveComponent k]

private def Shared (r : Rooted d) (x : Expr d) : Prop :=
  ∀ᶠ v in views R, ∀ (w : r.Lift v) (y), Expr.map w.hom y = x → NullRel False _ y

private lemma sees_page {b : Budget R} {N t} {x : Expr d} (p : Page d b N t)
    (h : ∀ i, Shared (r.localize _) (x.restrict (p.x i) - p.e i)) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (b' : Budget v.A), b'.map v.f = b →
      ∀ y, Expr.map w.hom y = x →
        ∃ q : Page w.dec b' N t, ∀ i, NullRel False _ (y.restrict (q.x i) - q.e i) := by
  unfold Shared at h
  filter_upwards [around p.span (fun i =>
    (h i).and (sees_tiny (r.localize _) (p.tiny i)))]
  rintro v ⟨a,e,ha,H⟩ w b' eb y rfl
  have aux i : ∃ z : Expr (w.dec.push (toAway _ (a i))),
      b'.Tiny (toAway _ (a i)) N z t ∧ NullRel False _ (y.restrict (a i) - z) := by
    obtain ⟨z,ez,hz⟩ := (H i).2 (w.localize _ _) (planAway b' eb _ _)
    refine ⟨z,hz,(H i).1 (w.localize _ _) _ ?_⟩
    rw [map_sub,map_restrict,ez]
  choose z hz J using aux
  exact ⟨{ ι := p.ι, card := p.card, x := a, span := ha, e := z, tiny := hz },J⟩

private lemma shared (r : Rooted d) {x} (h : NullRel False d x) : Shared r x := by
  unfold Shared
  induction h with
  | zero =>
    exact Eventually.of_forall fun _ w y e =>
      (expr_inj w (e.trans (map_zero _).symm)) ▸ NullRel.zero _
  | @add _ _ a b _ _ ih jh =>
    filter_upwards [sees_expr r a,sees_expr r b,ih r,jh r] with v A B H J w y e
    obtain ⟨a,rfl⟩ := A w
    obtain ⟨b,rfl⟩ := B w
    rw [← map_add] at e
    rw [expr_inj w e]
    exact .add (H w a rfl) (J w b rfl)
  | @smul _ _ a x _ ih =>
    filter_upwards [sees_expr r x,sees_real a,ih r]
    rintro v X ⟨a,rfl⟩ H w y e
    obtain ⟨z,rfl⟩ := X w
    rw [expr_inj w (e.trans (Expr.map_reals_smul _ _ _).symm)]
    exact .smul a (H w _ rfl)
  | free _ h => exact h.elim
  | approx h p _ ih =>
    filter_upwards [sees_budget r h,countably fun n =>
      sees_page (r := r) (p n) (fun i => ih n i _)] with v B H w y e
    obtain ⟨b',h',eb⟩ := B w
    choose q J using fun n => H n w b' eb y e
    exact .approx h' q J

lemma sees_null (r : Rooted d) {x} (h : Null d x) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (y), Expr.map w.hom y = x → Null _ y := by
  have H := shared r (NullRel.closed h r.closed)
  unfold Shared at H
  filter_upwards [H] with v J w y e
  exact (J w y e).mono False.elim

end Oculus
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
