module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Body

/-!
# Grid approximation on individual positive-radius cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)

open P3.Support
variable {R} {m : Type} [Finite m]
local notation "Y" => R.W.arch
local notation "W" => R.W.arch.pow m
local notation "G" => R.grid.tuple m

private theorem cut_grid {T} (h : (G).Good T) (r : m → ℝ) :
    (G).Good (T ⊓ cage R r) := by
  obtain ⟨n,hn,S,s,rfl⟩ := h
  rw [← Part.image_inf_preimage]
  refine ⟨_,hn,_,s.inf (Anchor.Exact.trace ?_),rfl⟩
  rw [cage, Grid.mesh_tuple, Part.preimage_piMap]
  exact Anchor.exact_pi _ (fun j => R.grid.mesh_ball hn _)

private theorem within {r : m → ℝ} {b : ℝ} (h : ∀ j, r j ≤ b) :
    cage R r ≤ (W).ball b := by
  rw [Ban.pi_ball_eq]
  exact Part.pi_mono fun j => (Y).gauge.ball_mono (h j)

private theorem precision {A B} {ε : ℝ}
    (h : (W).gauge.Prec A B ε)
    {r t : m → ℝ} (p : ∀ j, 0 ≤ r j) (q : ∀ j, r j + ε ≤ t j)
    {D} (d : D ≤ A) (s : D ≤ cage R r) :
    (W).gauge.Prec D (B ⊓ cage R t) ε := by
  refine (h.mono d le_rfl).tighten (inf_le_inf le_rfl ((add_le_add s le_rfl).trans ?_))
  change cage R r + (W).ball ε ≤ _
  rw [cage,Ban.pi_ball_eq,Part.pi_add_pi]
  exact Part.pi_mono fun j =>
    ((Y).gauge.add_ball (p j) h.nonneg).trans ((Y).gauge.ball_mono (q j))

private theorem contract {L : (W).obj.Part} (d : Linear R L)
    {r : m → ℝ} {a b : ℝ} (ha : 0 < a) (h : ∀ j, a*r j ≤ b) :
    L ⊓ cage R (fun j => (1+a)*r j) ≤ (L ⊓ cage R r) + (W).ball b := by
  have p : 0 < 1+a := by positivity
  have k := (W).dilate_add_factor_le (L ⊓ cage R r) 1 a
  rw [Ban.dilate_one, Ban.dilate_inf, Ban.dilate_inf,Linear.eq d p,
    cage_dilate _ p.le, cage_dilate _ ha.le] at k
  exact k.trans (add_le_add le_rfl (inf_le_of_right_le (within h)))

private theorem cage_table [Nonempty m]
    {L : (W).obj.Part} (d : Linear R L) (s : Standard R L)
    {r : m → ℝ} (p : ∀ j, 0 < r j) {η : ℝ} (hη : 0 < η) :
    ∃ T, (G).Good T ∧
      (W).gauge.Prec (L ⊓ cage R r) T η ∧
      (W).gauge.Prec T (L ⊓ cage R r) η := by
  obtain ⟨i,hi⟩ := Finite.exists_max r
  obtain ⟨k,hk⟩ := Finite.exists_min r
  let a := (η/2) / r i
  have ha : 0 < a := div_pos (half_pos hη) (p i)
  have e (j) : a*r j ≤ η/2 := calc
    _ ≤ a*r i := by gcongr; apply hi
    _ = _ := div_mul_cancel₀ _ (p i).ne'
  let ε := (a*r k)/2
  have u : 0 < ε := half_pos (mul_pos ha (p k))
  have v : ε ≤ η/2 := by unfold ε; linarith [e k]
  obtain ⟨T,g,y,z⟩ := s (p i) u
  refine ⟨_,cut_grid g (fun j => r j + ε),?_,?_⟩
  · exact (precision y (fun j => (p j).le) (fun _ => le_rfl)
      (inf_le_inf le_rfl (within hi)) inf_le_right).weaken (by linarith)
  · refine ((precision z (r:=fun j => r j + ε) (fun j => (add_pos (p j) u).le)
      ?_ inf_le_left inf_le_right).trans (.of_le_ball (half_pos hη).le
        (contract d ha e))).weaken (by linarith)
    intro j
    dsimp [ε]
    nlinarith [hk j]

theorem CutBounded.table {P : (Y).obj.Part} (h : CutBounded R P)
    {b η : ℝ} (hb : 0 ≤ b) (p : P ≤ (Y).ball b) (hη : 0 < η) :
    ∃ T, R.grid.Good T ∧ T ≤ (Y).ball (b+η) ∧
      (Y).gauge.Prec P T η ∧ (Y).gauge.Prec T P η := by
  obtain ⟨m,fin,L,i,r,d,s,pos,rfl⟩ := h
  have : Nonempty m := ⟨i⟩
  obtain ⟨T,g,y,z⟩ := cage_table d s pos hη
  have pr : (((Y).pow m).ball η).image (proj _ i) ≤ (Y).gauge.ball η := by
    rw [Ban.pi_ball_eq]
    apply Part.image_le_iff.mpr
    intro U x hx
    rw [Part.pi_apply] at hx
    exact hx i
  exact ⟨_,(R.grid.tables R.W.finite.isLC).cut (R.grid.good_proj g i) _, inf_le_right,
    (y.image _ pr le_rfl).bound p hb le_rfl, (z.image _ pr le_rfl).mono inf_le_left le_rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
