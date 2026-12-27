module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Wiring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Jac

/-! Assemble generator volume environment. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row Filter Topology
open scoped Classical


open Long Mat
open scoped _root_.Matrix Kronecker

variable {A B C : Slot} {g : Gauge}

theorem Place.Fits.tally_le_dim_error {p : Place} (h : p.Fits g A) {f f' : ℕ → ℝ}
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in p.u, f i ≤ f' i + Nat.card (A i) * ε) :
    p.tally g f ≤ p.tally g f' := by
  apply p.ζ_le.mpr
  intro ε hε
  obtain ⟨M,hMc,hpos⟩ : ∃ M, p.mass g A < M ∧ 0 < M :=
    ⟨_,lt_add_one _,by linarith [h.mass_nonneg]⟩
  filter_upwards [he (ε/M) (by positivity), (tendsto_order.mp h.tendsto).2 M hMc] with i hi hm
  rw [Nat.card_eq_fintype_card] at hi
  calc
    f i / g i ≤ (f' i + A.dim i * (ε/M)) / g i :=
      div_le_div_of_nonneg_right hi (g.nonneg i)
    _ < f' i / g i + ε := by
      rw [add_div, mul_div_right_comm, add_lt_add_iff_left]
      exact (mul_lt_mul_of_pos_right hm (by positivity)).trans_eq (mul_div_cancel₀ _ hpos.ne')

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Mat.Surj.full {f : Op A B} (h : f.Surj) (i) :
    Full (f i) := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,congrArg (fun f : Op A A => f i) e⟩

namespace Ambient

variable (a : Ambient)

def amount (d : Bool) (G : a.data.Gen A) (i : ℕ) :=
  (a.P i).mass d (G.lay.rack i) (G.row i)

theorem amount_zero (d) (G : a.data.Gen 0) :
    a.amount d G = 0 := by
  funext i
  simp [amount,Price.mass]

theorem amount_ten (d) (G : a.data.Gen A) (H : a.data.Gen B) :
    a.amount d (G.ten H) = B.dim * a.amount d G + A.dim * a.amount d H := by
  funext i
  have h := (a.fits i).sharp.mass_kron d (G.lay.rack i) (H.lay.rack i)
    (G.full.full i) (H.full.full i)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,mul_comm ((a.P i).mass ..)] at h
  exact h

theorem amount_push (d) (u : BasisChange B A) (G : a.data.Gen A) :
    a.amount d (G.push u.surj) = a.amount d G + a.jac u.mat := by
  funext i
  exact (a.fits i).sharp.mass_row d (G.lay.rack i) (G.full.full i)
    (u.mat i) (u.inv i) (congrArg (fun f : Op B B => f i) u.mi)
    (congrArg (fun f : Op A A => f i) u.im)

theorem amount_plus_i (d) (G : a.data.Gen A) (H : a.data.Gen B) (i) :
    a.amount d (G.plus H) i =
    (a.P i).mass d ((G.lay.rack i).sum (H.lay.rack i))
      (Matrix.fromBlocks (G.row i) 0 0 (H.row i)) :=
  congrArg ((a.P i).mass d ((G.lay.rack i).sum (H.lay.rack i)))
    (bidi_apply G.row H.row i)

theorem amount_plus (d) (h : a.Fits g (A+B))
    (G : a.data.Gen A) (H : a.data.Gen B) :
    a.tally g (a.amount d (G.plus H)) =
      a.tally g (a.amount d G) + a.tally g (a.amount d H) := by
  rw [← map_add]
  apply le_antisymm
  · apply h.tally_le_dim_error
    intro ε he
    filter_upwards [thin_tags G.lay H.lay (half_pos he)] with i hv
    have := (a.fits i).sharp.mass_sum_upper d _ _
      (G.full.full i) (H.full.full i) (by positivity) hv
    rw [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] at this
    rw [a.amount_plus_i]
    exact this
  · refine a.tally_mono g (Eventually.of_forall fun i => ?_)
    rw [a.amount_plus_i]
    exact (a.fits i).sharp.mass_sum_lower d (G.lay.rack i) (H.lay.rack i)
        (G.full.full i) (H.full.full i)

theorem amount_mono (d) (h : a.Fits g A) {G H : a.data.Gen A}
    (b : G.Below H) :
    a.tally g (a.amount d G) ≤ a.tally g (a.amount d H) := by
  obtain ⟨f,hf,e⟩ := (G.below_iff H).mp b
  apply h.tally_le_dim_error
  intro ε he
  filter_upwards [a.link_pass hf he] with i hi
  unfold amount
  apply (a.fits i).sharp.mass_slack d (G.full.full i) (H.full.full i)
  filter_upwards with t
  rw [e,Rack.tensor_scene,Rack.tensor_scene]
  exact hi _ _ _

theorem amount_triangular (d) (G : a.data.Gen A) (H : a.data.Gen B)
    (y : Op A H.col) (surj : (block G.row y 0 H.row).Surj) :
    a.tally g (a.amount d (G.plus H)) ≤
      a.tally g (a.amount d ⟨_, a.data.sum G.lay H.lay, _, surj⟩) := by
  refine a.tally_mono g (Eventually.of_forall fun i => ?_)
  rw [a.amount_plus_i]
  have hs := surj.full i
  change _ ≤ (a.P i).mass d ((G.lay.rack i).sum (H.lay.rack i)) (block G.row y 0 H.row i)
  rw [block_apply] at hs ⊢
  exact (a.fits i).sharp.mass_triangular d _ _ (G.full.full i) (H.full.full i) (y i) hs

/-! Teleport duality. -/

variable {R : a.toPlace.Sheet A}

/-- Tally of selected volume. -/
def points (d : Bool) (g : Gauge) (R : a.toPlace.Sheet A) (X : Op B A) :=
  a.tally g (fun i => (a.P i).mass d (R.rack i) (X i))

theorem points_push (d) (R : a.toPlace.Sheet A) {X : Op B A} (hx : X.Surj) :
    a.tally g (a.amount d (R.gen.push hx)) = a.points d g R X :=
  congrArg (a.points d g R) (mm_one X)

theorem flight_le (d) (h : a.Fits g A) (hr : R.Hall)
    {X : Op B A} {Y : Op C A} (hx : ∀ i, Tele.Linked (X i) (Y i)) :
    a.points (!d) g R Y ≤ a.points d g R X := by
  apply h.tally_le_dim_error
  intro ε he
  have hp : 0 < ε/8 := by positivity
  filter_upwards [a.resource (!d) hr hp,R.near _ hp,
    (tendsto_order.mp a.tendsto).2 _ hp] with i hres hv hl
  apply (Tele.compare (a.fits i) a.triv a.realizes (hx i) hres hp.le hv).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem flight (h : a.Fits g A) (hr : R.Hall)
    {X : Op B A} {Y : Op C A} (hx : ∀ i, Tele.Linked (X i) (Y i)) :
    a.points true g R X = a.points false g R Y :=
  le_antisymm (a.flight_le false h hr fun i => (hx i).symm) (a.flight_le true h hr hx)

theorem flight_one (h : a.Fits g A) (hr : R.Hall) :
    a.points true g R (1 : Op A A) = 0 := by
  rw [a.flight (Y := (0 : Op 0 A)) h hr]
  · simp [points, Price.mass]; exact map_zero (a.tally g)
  · intro i
    exact ⟨by simp, Matrix.ext fun i => isEmptyElim i, by simp, by simp⟩

theorem slot_size (u : BasisChange A B) (i) :
    Nat.card (A i) = Nat.card (B i) := by
  have small {A B : Slot} (u : BasisChange A B) :
      Fintype.card (A i) ≤ Fintype.card (B i) :=
    Matrix.card_le_of_rdet_pos ((u.mat i).rdet_pos_iff.mpr (u.surj.full i))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact le_antisymm (small u) (small u.symm)

theorem linked (u : BasisChange A (B+C)) (hu : u.Unitary) (i) :
    Tele.Linked ((Mat.snd B C ℂ ◆ u.inv) i) ((u.mat ◆ Mat.inl B C ℂ).tr i) := by
  let X := Mat.snd B C ℂ ◆ u.inv
  let W := u.mat ◆ Mat.inl B C ℂ
  have xx : X ◆ X.adj = 1 := by simp [X,hu.adj_inv]
  have ww : W.adj ◆ W = 1 := by simp [W,hu.adj_mat]
  have yy : W.tr ◆ W.adj.tr = 1 := by rw [← tr_mm,ww,tr_one]
  have xy : X ◆ W = 0 := by simp [X,W]
  exact ⟨congrArg (fun f : Op C C => f i) xx,congrArg (fun f : Op B B => f i) yy,
    congrArg (fun f : Op C B => f i) xy,by
      rw [slot_size u, add_comm]
      exact Nat.card_sum.symm⟩

theorem gen_plus (R : a.toPlace.Sheet A) (S : a.toPlace.Sheet B) :
    R.gen.plus S.gen = (R.sum S).gen := by
  simp only [Layers.Gen.plus, Place.Sheet.gen, bidi_one]
  rfl

theorem gen_ten (R : a.toPlace.Sheet A) (S : a.toPlace.Sheet B) :
    R.gen.ten S.gen = (R.prod S).gen := by
  simp only [Layers.Gen.ten, Place.Sheet.gen, kron_one]
  rfl

theorem impl_valid : a.data.Valid where
  layers := a.toPlace.lawful
  root_link h := (Place.Sheet.Simple.root h).link
  mono h _ _ b := a.amount_mono true h b
  change u G := a.amount_push true u G
  plus h G H := a.amount_plus true h G H
  triangular _ G H y hy := a.amount_triangular true G H y hy
  ten := a.amount_ten true
  empty := a.amount_zero true
  usc R i := (a.fits i).sharp.usc_mass true (R.rack i)
  disk R i := (a.fits i).sharp.disk_mass true (R.rack i)
  portal_base A := ⟨_,.leg A (fun _ => 0) tendsto_const_nhds,rfl⟩
  portal_plus := by
    rintro A B G H ⟨R,hR,rfl⟩ ⟨S,hS,rfl⟩
    exact ⟨_,hR.sum hS,a.gen_plus R S⟩
  portal_ten := by
    rintro A B G H ⟨R,hR,rfl⟩ ⟨S,hS,rfl⟩
    exact ⟨_,hR.prod hS,a.gen_ten R S⟩
  portal_zero := by
    rintro A g h G ⟨R,hR,rfl⟩
    exact a.flight_one h hR
  opp_ten := a.amount_ten false
  complement := by
    rintro A B C g u hu h G ⟨R,hR,rfl⟩
    exact (a.points_push true R _).trans
      ((a.flight h hR (linked u hu)).trans (a.points_push false R _).symm)

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
