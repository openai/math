module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Time
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR
open HX HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

theorem mid_dist (X Y A B : V.Flag) :
    (X.mid Y).d (A.mid B) ≤ (X.d A + Y.d B)/2 := by
  rw [Flag.mid, Flag.mid, Flag.d_scale,
    show max (G.res (1/2)) 0 = 1/2 by rtrop only]
  linarith only [X.d_add A Y B]

theorem d_via (X Y A B : V.Flag) :
    X.d Y ≤ X.d A + A.d B + Y.d B := by
  rw [Flag.d_comm Y]
  exact (X.d_triangle B Y).trans (add_le_add (X.d_triangle A B) le_rfl)

variable {n : ℕˢ} {I : NSA.Obj} [Testable I] {a b : ℕˢ → I → I}
variable {S : NSA.Obj} [Testable S] [HFinite S] [Nonempty S]

theorem consensus (mn : G.Mod n) {r : G.R} (nn : 0 ≤ r)
    (Y : ℕˢ → I → S → V.Flag) (ly : Legal Y) {X : I → V.Flag}
    (y0 : ∀ i s, Y 0 i s = X i)
    (step : ∀ t < n, ∀ i, ravg (fun s =>
      (Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s))) ≤ r) :
    ∃ σ : ℕˢ → I → S, Legal σ ∧
      (let Z := fun t i => Y t i (σ t i)
       ∀ t < n, ∀ i, (Z (t+1) i).d ((Z t (a t i)).mid (Z t (b t i))) ≤
         (1 + 4 * G.res n) * r) := by
  let g t i s := ravg (fun u => (Y t i s).d (Y t i u))
  have lg : Legal g := by legal
  have bound t (k : t ≤ n) i : ravg (g t i) ≤ 2 * G.res n * r := by
    have e := propagate mn (f := fun t i => ravg (g t i)) (a := 0) (r := 2*r)
      (fun i => by simp [g,y0]) ?_ t k i
    · have : G.res t ≤ G.res n := by
        have : 0 ≤ (t:ℝˢ) ∧ (t:ℝˢ) ≤ n := by standardize with k; simp [k]
        rtrop only [this,mn]
      nlinarith only [e,this,nn]
    · intro t l i p hp
      let m s := (Y t (a t i) s).mid (Y t (b t i) s)
      let q := ravg (fun s => (Y (t+1) i s).d (m s))
      have lM : Legal m := by legal
      calc
        _ ≤ q + (ravg (g t (a t i)) + ravg (g t (b t i)))/2 + q := by
          -- first q for outer, second held constant
          conv_rhs => lhs; lhs; unfold q
          focus_sum +prob
          intro s
          unfold q g
          focus_sum +prob
          intro u
          exact (d_via _ _ (m s) (m u)).trans
            (add_le_add (add_le_add le_rfl (mid_dist ..)) le_rfl)
        _ ≤ _ := by linarith only [hp (a t i), hp (b t i), show q ≤ r from step t l i]
  have := stamp_test mn
  obtain ⟨z,lz,e⟩ := Legal.choose_min
    (f := fun p : HFin (n+1) ×ᵢ I => g (hval (ifst p)) (isnd p))
    (by legal) (by legal)
  let σ t i := z (ipair (stamp n t) i)
  have w t (k : t ≤ n) i : g t i (σ t i) ≤ 2 * G.res n * r := by
    apply le_trans _ (bound t k i)
    focus_sum +prob
    intro s; simpa [σ,min_eq_left k] using e (ipair (stamp n t) i) s
  refine ⟨σ,by legal,?_⟩
  dsimp only
  intro t l i
  calc
    _ ≤ g (t+1) i (σ (t+1) i)
        + ravg (fun s => (Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s)))
        + (g t (a t i) (σ t (a t i)) + g t (b t i) (σ t (b t i)))/2 := by
      unfold g
      focus_sum +prob
      intro s
      exact (d_via _ _ _ _).trans (add_le_add le_rfl (mid_dist ..))
    _ ≤ _ := by
      linarith only [step t l i, w (t+1) (by standardize with l; omega) i,
        w t l.le (a t i), w t l.le (b t i)]

end OAI.NumberTheory.RankCircuits.XTR
