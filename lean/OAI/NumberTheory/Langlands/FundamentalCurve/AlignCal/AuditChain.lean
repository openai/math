module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Breath
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Promote
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots.RootTrace
public import OAI.NumberTheory.Langlands.FlagChain


@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac


open Var Pivot Fisher

variable {N C : Ac.{0}} [Abel N] [Measured N] [Abel C] [Measured C]
variable {n : ℕ} {σ : Type} [Finite σ]

/-- Synchrony of two chains mounted through N sectors. -/
def Tracking {X : σ → N} {Y : σ → C} (d : FlagChain (Sb (bipro X)) n)
    (e : FlagChain (Sb (bipro Y)) n) : Prop :=
  ∃ (F : AF N N) (G : AF N C) (R : Ward F G) (L : ∀ i, R.Link (X i) (Y i)),
    ∀ j, (Ward.Link.family L).Like (d.cut j) (e.cut j)

namespace Ward.Link
variable {F : AF N N} {G : AF N C} {R : Ward F G} {X : N} {Y : C}

def chain {L : R.Link X Y} {d : FlagChain (Sb X) n} {u : Fin (n+1) → Sb Y}
    (h : ∀ i, L.Like (d.cut i) (u i)) : FlagChain (Sb Y) n where
  cut := u
  mono _ _ e := ((h _).le_iff (h _)).mp (d.mono e)
  cut_zero := le_bot_iff.mp (((h _).le_iff (.bot _)).mp d.cut_zero.le)
  cut_last := top_le_iff.mp (((Like.top _).le_iff (h _)).mp d.cut_last.ge)

end Ward.Link

variable [Tensor N] [Tensor C] {K : Type} {D : Drive} {x : K → ℝ}
variable {M : ModeAlg} {S : Stage M N C} {O : Oracle S}

namespace Ink

variable {W : Finset K} {a : Ctx K}

variable [DecidableEq K]

private lemma audit_val (him : Finset.univ.image a.lab = W) (hi : Function.Injective a.lab)
    (g : M.Sq a.pos) (m : ℝ) :
    let w := a.relabel (D.echo x)
    M.eval g (Oracle.diag M fun i => D.ρ * speed w i) =
    D.rate M * traceBill M w g m + D.loc M W x * m := by
  let w := a.relabel (D.echo x)
  have hd : Oracle.diag M (fun i => D.ρ * speed w i) = D.ρ • Oracle.diag M (speed w) := by
    classical
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply, Oracle.diag, Matrix.diagonal_apply]
    split
    · rw [smul_smul]
    · rw [smul_zero]
  have hl : D.loc M W x = -(D.rate M * gas w) := by
    rw [Drive.loc, ← him, Finset.sum_image hi.injOn, gas, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rfl
  change M.eval g (Oracle.diag M fun i => D.ρ * speed w i) = _
  rw [hd, hl, map_smul, smul_eq_mul, traceBill_eq, Drive.rate]
  field_simp [M.a_pos.ne']
  ring

/-- Promote a whole chain. Archives can hold any masked family agreeing with
the original when moving only in W. The active tags lab are exactly W.
Dini bound charged to the centered trace and location score. -/
theorem audit_chain (ho : O.Valid) (hD : D.Valid)
    {mask : (K → Noise) → (K → Noise)}
    (he : ∀ y, (∀ k, k ∉ W → y k = D.echo x k) → mask y = y)
    (him : Finset.univ.image a.lab = W) (hi : Function.Injective a.lab)
    {X : (K → Noise) → σ → N} {d : ∀ y, FlagChain (Sb (bipro (X y))) n}
    {A : ∀ i, Ink O.slot a (fun y => X (mask y) i)} {fee : σ → Fee K}
    (h : ∀ i, (A i).Album (fee i))
    (hd : ∀ j, (pile A).Can fun y => (d (mask y)).cut j) :
    ∃ (Y : σ → C) (r : Roots S (a.relabel (D.echo x)) Y) (e : FlagChain (Sb (bipro Y)) n),
      r.Valid ∧
      (∀ i (z : K → ℝ), invoice M (r.mat i) (z ∘ a.lab) = fee i (D.echo x) z) ∧
      Tracking (d (D.echo x)) e ∧
      (∀ j, r.Regular (e.cut j)) ∧
      (core x → ∀ j, Dini (fun t : ℝ => (len N).sb ((d (D.echo (x + t • wind W))).cut j))
        (D.rate M * r.trace (e.cut j) + D.loc M W x * (len N).sb ((d (D.echo x)).cut j))) := by
  obtain ⟨Y,r,L,hr,hfee,h'⟩ := promote ho (D.echo x) h

  choose V like reg dini using (fun j => h' _ (hd j))
  let e := Ward.Link.chain (d := d (mask (D.echo x))) like
  have ht : Tracking (d (mask (D.echo x))) e := ⟨_,_,_,L,like⟩
  have he' := he _ (fun _ _ => rfl)
  rw [he'] at ht
  refine ⟨Y,r,e,hr,hfee,ht,reg,fun hx j => ?_⟩
  let path (t : ℝ) := D.echo (x + t • wind W)
  have hp (t) : mask (path t) = path t := he _ fun _ hk => Drive.echo_still hk _
  have hw (i) : a.lab i ∈ W := by rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let w := a.relabel (D.echo x)
  have bound := dini j path (fun i => D.ρ * speed w i) (by simp [path])
    (fun _ => mul_pos hD.pos (d_pos _)) (fun i => hD.speed hx (hw i))
  change Dini (fun t => (len N).sb ((d (mask (path t))).cut j))
    (M.eval (r.g (V j)) (Oracle.diag M (fun i => D.ρ * speed (a.relabel (D.echo x)) i))) at bound
  have heq : (fun t => (len N).sb ((d (mask (path t))).cut j)) =
      (fun t => (len N).sb ((d (path t)).cut j)) := by funext t; rw [hp]
  rw [heq] at bound
  rw [audit_val him hi (r.g (V j)) ((len C).sb (V j))] at bound
  have rk : (len N).sb ((d (mask (D.echo x))).cut j) = (len C).sb (V j) :=
    (like j).rank
  rw [he'] at rk
  rw [rk]
  exact bound

end Ink

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
