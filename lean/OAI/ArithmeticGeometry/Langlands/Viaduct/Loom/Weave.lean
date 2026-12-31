module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Bobbin
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law
import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Stage
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Coupler
import OAI.NumberTheory.Langlands.WireSys.Estimates
import Mathlib.Tactic.Linarith

/-! # Weave on sleeves

`weave` proves the loom's two outputs (for Mosaic and Badge),
once we can get good single-vertex reading data and put a good edge
between any such row and column. Place a whole Stage of these using
apart positions; use the abstract anchor arguments. For the sleeves
quantified over in `Arrives` transfer using Badge's rank equality
`rk_grid_same`.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open scoped Ac
open Badge Grid MeasureTheory

set_option autoImplicit false

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} {X Y : W}
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {v : Measure Ω} {E : Set Ω} {J : Joint H L Ω}
  {i : B.Emb H} {j : B.Emb L}

open Filter Mosaic

theorem pack (h : Packs B.mass) (F : Seat → W) (hm : ∀ a, B.mass (F a) = 1) :
    ∃ X, B.mass X = 1 ∧ Nonempty (Sleeve F X) := by
  let e : Seat ≃ ℕ := (nonempty_equiv_of_countable (α := Seat) (β := ℕ)).some
  obtain ⟨X, hx, ⟨u⟩⟩ := h (F ∘ e.symm) (fun _ => hm _)
  refine ⟨X, hx, ?_⟩
  have hf : (fun a => (F ∘ e.symm) (e a)) = F := by funext; simp
  rw [← hf]
  exact ⟨u.select e e.injective⟩

theorem defect_eq (z : B.pred (X ⊗ₒ Y)) (a : Bobbin L H X) (b : Bobbin H L Y)
    (hx : B.mass X = 1) :
    let d := (a.port (.inl X Y)).dye
    let x := (b.port (.inr X Y)).bead
    defect j a.dye.w a.dye.k z b.bead = slack d.w d.k (j z) x := by
  simp only [Bobbin.port, Dye.port, TensorPP.port_inl, TensorPP.port_inr,
    defect, slack, ink, L.rk_lcyl, emb_one j hx, one_mul, j.rk_app]
  rw [inf_left_comm (L.ten.cyl ..)]
  rfl

public theorem Twills.sticks {p : Bolts B} (h : Twills J i j v E p) :
    Sticks j p := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  obtain ⟨a, b, ha, _, l⟩ := hn
  refine ⟨a.dye.w, a.dye.k, a.dye.nonneg, ha.capped,
    le_trans ?_ ha.mass, b.bead, ?_⟩
  · linarith
  · rw [defect_eq _ _ _ (p.massR _)]
    exact l.row.trans (by linarith)

theorem from_bolts [H.Complete] [H.Independent] [L.Complete] [L.Independent]
    [OpensMeasurableSpace Ω] [IsProbabilityMeasure v]
    (hp : Packs B.mass) (hE : MeasurableSet E) (ha : J.Agree i j) (ht : J.Test i v)
    (p : Bolts B)
    {R : ∀ n, Bobbin L H (p.R n)}
    {C : ∀ n, Bobbin H L (p.C n)}
    (hr : ∀ n, (R n).Sound J.swap j v E (rate n / 8))
    (hc : ∀ n, (C n).Sound J i v E (rate n / 8))
    (hl : ∀ n m, Links i j ((R n).port (.inl ..)) ((C m).port (.inr ..))
                            (p.P n m) (rate n) (rate m)) :
    ∃ f, Fabric f (v.real E) ∧ Decorated f (v.real E) ∧ Arrives f p ∧ Twills J i j v E p := by
  obtain ⟨X, hx, ⟨u⟩⟩ := pack hp (fun a => p.R a.1) (fun _ => p.massR _)
  obtain ⟨Y, hy, ⟨w⟩⟩ := pack hp (fun a => p.C a.1) (fun _ => p.massC _)
  let s : Stage H L B (X ⊗ₒ Y) := {
    row := fun a => (R a.1).port ((u.p a).trans (.inl ..))
    col := fun b => (C b.1).port ((w.p b).trans (.inr ..))
    z := fun a b => B.ten.port ((u.p a).tensor (w.p b)) (p.P a.1 b.1) }
  have l : s.Layout (combine u w) Sum.inl Sum.inr := {
    inj_r := Sum.inl_injective
    inj_c := Sum.inr_injective
    apart := by simp
    row_pin := fun a => .single (combine u w) (.inl a) (R a.1).dye.w
    row_bead := fun a => .single (combine u w) (.inl a) (R a.1).bead
    col_pin := fun b => .single (combine u w) (.inr b) (C b.1).dye.w
    col_bead := fun b => .single (combine u w) (.inr b) (C b.1).bead
    edge := fun a b => placed_tensor u w a b _ (p.massC _) }
  have hxy := tensor_one hx hy
  have hr' a : (s.row a).Sound J.swap j v E (rate a.1 / 8) :=
    (hr _).port i _ hxy
  have hc' b : (s.col b).Sound J i v E (rate b.1 / 8) :=
    (hc _).port j _ hxy
  have hl' a b : Links i j (s.row a) (s.col b) (s.z a b) (rate a.1) (rate b.1) := by
    have h := (hl a.1 b.1).port ((u.p a).tensor (w.p b))
      (tensor_one (p.massR _) (p.massC _)) hxy
    rw [← Bobbin.port_trans, ← Bobbin.port_trans, Port.inl_trans_tensor, Port.inr_trans_tensor] at h
    exact h
  have crossed := l.cross hxy hr' hc' hl'
  refine ⟨_, crossed.fabric (l.dissociated j hxy),
    crossed.row.decorate (l.shimmers hxy hc' hl' ha ht hE), ?_, ?_⟩
  · intro q ε hε
    obtain ⟨N, hN⟩ := crossed.limit q hε
    refine ⟨N, ?_⟩
    intro a b ra cb X' Y' hx' hy' u' w'
    have h := hN a b ra cb
    rw [Stage.thread_eq, j.rk_app] at h
    unfold Bolts.read
    rw [rk_grid_same B (fun i j => p.P (a i) (b j)) u' w'
          (u.select _ (seat_inj a)) (w.select _ (seat_inj b)) hx' hy' hx hy q]
    exact h
  · intro ε hε
    filter_upwards [rate_tendsto.eventually (gt_mem_nhds hε)] with n hn
    have hn' : rate n / 8 ≤ ε := by linarith only [hε, hn]
    have hs := add_le_add hn.le hn.le
    exact ⟨R n, C n, (hr n).mono hn', (hc n).mono hn',
      (hl n n).row.trans hs, (hl n n).col.trans hs, (hl n n).deficit.trans hn.le⟩

public theorem weave [H.Complete] [H.Independent] [L.Complete] [L.Independent]
    [OpensMeasurableSpace Ω] [IsProbabilityMeasure v]
    (hp : Packs B.mass) (hE : MeasurableSet E) (ha : J.Agree i j) (ht : J.Test i v)
    (hr : ∀ δ > 0, ∃ X, ∃ a : Bobbin L H X, a.Sound J.swap j v E δ)
    (hc : ∀ δ > 0, ∃ Y, ∃ b : Bobbin H L Y, b.Sound J i v E δ)
    (hl : ∀ r s, 0 < r → 0 < s → ∀ {X Y} {a : Bobbin L H X} {b : Bobbin H L Y},
      a.Sound J.swap j v E (r/8) → b.Sound J i v E (s/8) →
      ∃ z, Links i j (a.port (.inl X Y)) (b.port (.inr X Y)) z r s) :
    ∃ p : Bolts B, ∃ f,
      Fabric f (v.real E) ∧ Decorated f (v.real E) ∧ Arrives f p ∧ Twills J i j v E p := by
  have hn n : 0 < rate n / 8 := by linarith only [rate_pos n]
  choose X a h₁ using fun n => hr _ (hn n)
  choose Y b h₂ using fun n => hc _ (hn n)
  choose P hP using fun n m => hl _ _ (rate_pos n) (rate_pos m) (h₁ n) (h₂ m)
  let p : Bolts B := ⟨X, Y, fun n => (h₁ n).unit, fun n => (h₂ n).unit, P⟩
  exact ⟨p, from_bolts hp hE ha ht p (R := a) (C := b) h₁ h₂ hP⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
