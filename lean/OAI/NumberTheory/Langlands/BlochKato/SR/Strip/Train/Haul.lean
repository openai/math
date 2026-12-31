module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Strip.Roof
public import OAI.NumberTheory.Langlands.BlochKato.SR.Reel

/-! # Haul: the recurrence estimate in its range -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Real Barrier Roller
open scoped RealInnerProductSpace

namespace Strip.Train

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {G : Ground} {p : Ports ι G} {T : Strip}
variable {n : ℝ}

structure Ready (T : Strip) (R : Spectrum ι) (k : ℕ) (δ c v n : ℝ) : Prop where
  small : Small k δ (v/n) n
  slack : exp (-δ*n) ≤ (v/n)^2
  huge : 2*T.M+1 ≤ exp (k*n)
  reel (l : ℕ) : 8 ≤ l → l ≤ k → ∀ (y : R.M.Space) B, 0 < B → ‖y‖ ≤ exp (2*k*n)*B →
    ∃ A : Reel R l δ c v n, ⟪R.M.vec A.F, y⟫ ≤ exp (-n)*B

variable {t : T.Train p n} {L : Layer R T.D}
variable {k : ℕ} {δ c v : ℝ}

/-- One spoke per thermal slot. -/
private lemma heat (hn : 0 < n) (lit : t.Lit L k δ c) {j l : ℕ}
    (hj : (j:ℝ)+1 ≤ n^3) {r} (ok : Lane k n l r)
    (op : Lane k n l (r+2)) (om : Lane k n l (r-2))
    (A : Reel R l δ c v n) {ε} (he : exp (-n) * exp (-(l:ℝ)*n) ≤ ε)
    (u : A.J) :
    ∃ pane : L.Pane (A.f u), Spoke ⟨A.f u,A.tile u,pane⟩
      (t.stop hn j l r) (t.stop hn j l (r+2)) (t.a j (r-2)) T.M ε := by
  have l8 : 8 ≤ (l:ℝ) := by exact_mod_cast ok.1.1
  have lk : (l:ℝ) ≤ k := by exact_mod_cast ok.1.2
  obtain ⟨a,b⟩ := A.band u
  obtain ⟨pane,hot⟩ := lit (A.ξ u) (by nlinarith only [l8,a,hn])
    (by nlinarith only [lk,b,hn]) _ (A.tile u) (A.color u) (A.pitch u) (A.thick u)
  refine ⟨pane, _, hot, exp (-A.ξ u - 10*n), ?_, fun z => ?_⟩
  · rw [← exp_add] at he
    exact (exp_le_exp.mpr (by linarith only [a,hn])).trans he
  · have g : ((j+1:ℕ):ℝ) ≤ n^3 := by simpa using hj
    exact ⟨⟨j+1,j+1,r+2,r,g,g,op.2.1,op.2.2,ok.2.1,ok.2.2,
        t.q_eq .., t.q_eq .., by ring⟩,
      ⟨j+1,j,r+2,r-2,g,by linarith only [hj],op.2.1,op.2.2,om.2.1,om.2.2,
        t.q_eq .., rfl, by ring⟩⟩

private lemma wind (hn : 0 < n) (lit : t.Lit L k δ c) (s : Ready T R k δ c v n)
    {j l : ℕ} (hj : (j:ℝ)+1 ≤ n^3) {r} (ok : Lane k n (l+1) r)
    (op : Lane k n (l+1) (r+2)) (om : Lane k n (l+1) (r-2)) {B : ℝ} (b : 1 ≤ B)
    (save : t.debt j l r ≤ exp (-3*δ*n) * B)
    {w : T.D.X → R.M.Space} (wtrace : HS.Trace T.D.d w 0) :
    let j₀ := t.stop hn j (l+1) r
    let j₁ := t.stop hn j (l+1) (r+2)
    let j₂ := t.stop hn j l r
    let x := t.a j (r-2)
    Roller j₀ j₁ j₂ x (noon n) T.M B →
      Nonempty (Axle L w j₀ j₁ j₂ x (noon n) T.M B (v/n)) := by
  intro j₀ j₁ j₂ x h
  have bp : 0 < B := zero_lt_one.trans_le b
  have lk : (l.succ:ℝ) ≤ k := by exact_mod_cast ok.1.2
  have ja : j₀.a ≤ 1 := exp_le_one_iff.mpr
    (show -(l.succ:ℝ)*n ≤ 0 by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  have jb : j₀.b ≤ 1 :=
    (div_le_one (by positivity : 0 < n^2)).mpr (one_le_pow₀ (by linarith [s.small.long]))
  let y := j₀.b • (w (m j₀ j₁) - w j₀.z)
  have small_y : ‖y‖ ≤ exp (2*k*n)*B := by
    apply le_of_mul_le_mul_left _ j₀.ha
    rw [← mul_assoc]
    calc
      _ ≤ 2*T.M+B := h.tone wtrace ja jb
      _ ≤ (2*T.M+1)*B := by nlinarith only [T.M_pos,b]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ bp.le
        refine s.huge.trans ?_
        change _ ≤ exp (-(l.succ:ℝ)*n) * _
        rw [← exp_add, exp_le_exp]
        nlinarith only [lk,hn]
  obtain ⟨A,charge⟩ := s.reel _ ok.1.1 ok.1.2 _ B bp small_y
  have err : exp (-n) ≤ (v/n)^2 := by
    have d : δ ≤ 1 := by nlinarith only [s.small.many,s.small.sparse,s.small.d]
    exact (exp_le_exp.mpr (by nlinarith only [d,hn])).trans s.slack
  have he : exp (-n)*j₀.a ≤ (v/n)^2*(j₀.a * B) :=
    mul_le_mul err (le_mul_of_one_le_right j₀.ha.le b) j₀.ha.le (sq_nonneg _)
  choose pane pulse using heat hn lit hj ok op om A he
  refine ⟨⟨A.J, fun u => ⟨A.f u,A.tile u,pane u⟩, A.disjoint, A.F, A.sum,
    exp (2*n), (exp_pos _).le, A.kernel, ?_, ?_, ?_, ?_, pulse, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_left A.hm j₀.ha.le).trans (le_trans ?_ err)
    change exp (-(l.succ:ℝ)*n) * _ ≤ _
    rw [← exp_add, exp_le_exp]
    linarith only [hn]
  · rw [A.vm]
    change (1/n^2) * (v*n) = v/n
    field_simp
  · calc
      _ ≤ j₀.b * exp (((l.succ:ℝ)-4)*n) * exp (2*n) * j₂.a := by
        have := j₀.hb
        have := j₂.ha
        gcongr
        exact A.hm
      _ = j₀.b * exp (-n) := by
        change _ * exp (-(l:ℝ)*n) = _
        rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, Nat.cast_succ]
        ring_nf
      _ ≤ _ := (mul_le_of_le_one_left (exp_pos _).le jb).trans err
  · rw [t.debt_eq hn] at save
    calc
      _ ≤ _ * (exp (-3*δ*n)*B) :=
        mul_le_mul_of_nonneg_left save (Nat.cast_nonneg _)
      _ ≤ exp (2*δ*n) * (exp (-3*δ*n)*B) :=
        mul_le_mul_of_nonneg_right A.card (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← exp_add, show 2*δ*n + -3*δ*n = -δ*n by ring]
        exact mul_le_mul_of_nonneg_right s.slack bp.le
  · rw [← real_inner_smul_right]
    exact charge.trans (mul_le_mul_of_nonneg_right err bp.le)

lemma table (hn : 0 < n) (lit : t.Lit L k δ c)
    (s : Ready T R k δ c v n) (roof : t.Roof hn k)
    {w} (resp : L.Responds w) :
    Table k δ (v/n) n t.debt where
  crude := roof.crude
  cold j l _ _ ok hr := ice t s.small.long j l ok.2.1 hr
  contract j l r B step prev ok om op b h0 hm hp save := by
    have hj : (j:ℝ) ≤ n^3 := by linarith
    have b0 : 0 ≤ B := zero_le_one.trans b
    have h2 := save.trans (mul_le_of_le_one_left b0
      (exp_le_one_iff.mpr (by nlinarith only [s.small.d, hn])))
    rw [t.debt_eq hn] at h0 hm hp h2
    let j₀ := t.stop hn j (l+1) r
    let j₁ := t.stop hn j (l+1) (r+2)
    let j₂ := t.stop hn j l r
    have plus (i : ℕ) : halfDist (t.a i r) (t.a i (r+2)) = 2*T.M := by
      rw [halfDist, t.speed]; ring
    have rr : Roller j₀ j₁ j₂ (t.a j (r-2)) (noon n) T.M B := by
      refine ⟨rfl, rfl, ?_, rfl, rfl, plus _, ?_, ?_,
        roof.ceiling _ _ _ hj ok, roof.ceiling _ _ _ hj op, roof.ceiling _ _ _ hj prev,
        b0,h0,hp,h2,hm⟩
      · apply exp_le_exp.mpr
        rw [Nat.cast_succ]
        linarith only [hn]
      · change halfDist (t.a _ _) _ = _
        rw [halfDist, t.speed]; ring
      · unfold j₀ j₁
        rw [q_eq, q_eq, plus]
    obtain ⟨axle⟩ := wind hn lit s step ok op om b save resp.1 rr
    obtain ⟨E⟩ := resp.2
    rw [t.next_eq hn, t.debt_eq hn, t.debt_eq hn]
    exact rr.contract axle s.small.theta s.small.tiny E

end Strip.Train
end OAI.NumberTheory.Langlands.BlochKato.SR
