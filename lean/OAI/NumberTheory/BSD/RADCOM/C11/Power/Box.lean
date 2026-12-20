module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.ShiftStack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureDefs
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box

/-!
# Passing product and cylinder laws to shifted direct sums

On a pair of shifted sums and their product (presented again as a shifted sum
over the product stack and cells), we transfer:

* boxed degree and strip identity from each pair of cells;
* cylinder identity by summing interval calls. Requires bounded scores (`Weak` here)
and zero shifts in the spectator.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart.ShiftStack
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset Set
variable {C : Sheet} [C.Length] {γ : Type} [Fintype γ]
    {S : Shell C} {c : Chart S ℝ} {a : γ → S.F} {s : γ → ℝ}
    {r : C.Stack γ} {D : Deg C.Cut ℝ}
    {X Y : C.Cut} (h : c.ShiftStack r a s D)


private theorem sSup_eq_sum (A : Set ℝ) (B : γ → Set ℝ)
    (hne : ∀ i, (B i).Nonempty) (hb : ∀ i, BddAbove (B i))
    (hin : ∀ x ∈ A, ∃ f : γ → ℝ, (∀ i, f i ∈ B i) ∧ x = ∑ i, f i)
    (hout : ∀ f : γ → ℝ, (∀ i, f i ∈ B i) → (∑ i, f i) ∈ A) :
    sSup A = ∑ i, sSup (B i) := by
  choose f hf using hne
  have b : ∀ x ∈ A, x ≤ ∑ i, sSup (B i) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hin x hx
    exact Finset.sum_le_sum fun i _ => le_csSup (hb i) (hg i)
  apply le_antisymm (csSup_le ⟨_, hout f hf⟩ b)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hp, hd⟩ : ∃ δ : γ → ℝ, (∀ i, 0 < δ i) ∧ (∑ i, δ i) ≤ ε := by
    refine ⟨fun _ => ε / (Fintype.card γ + 1 : ℝ), fun _ => by positivity, ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc,
        div_le_iff₀ (by positivity)]
    linarith
  choose g hg hi using fun i => exists_lt_of_lt_csSup ⟨f i, hf i⟩ (sub_lt_self (sSup (B i)) (hp i))
  apply le_trans _ (add_le_add (le_csSup ⟨_, b⟩ (hout g hg)) hd)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => (sub_lt_iff_lt_add.mp (hi i)).le

include h in
theorem score (hx : D.Reg X) (t) :
    D.score t X = ∑ i, (c.D (a i)).score (t - s i) ((r.pr i).map X) := by
  rw [Deg.score, h.deg hx, h.len_proj hx, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Deg.score Chart.deg
  ring

private theorem scoreI (D : Deg C.Cut ℝ) (t : ℝ) (x : Icc X Y) :
    (D.interval X Y).score t x = D.score t x.val - D.score t X := by
  change D.deg x.val - D.deg X - t * (len x.val - len X) = _
  unfold Deg.score
  ring

include h in
theorem H (w : c.Weak) (hx : D.Reg X) (hy : D.Reg Y) (hxy : X ≤ Y) (t) :
    (D.interval X Y).H t =
      ∑ i, ((c.D (a i)).interval ((r.pr i).map X) ((r.pr i).map Y)).H (t - s i) := by
  apply sSup_eq_sum
  · intro i
    exact ⟨_, ⟨⟨_, le_rfl, (r.pr i).map_mono hxy⟩, h.proj hx i, rfl⟩⟩
  · intro i
    refine ⟨(c.D (a i)).H (t - s i) - (c.D (a i)).score (t - s i) ((r.pr i).map X), ?_⟩
    rintro _ ⟨x, hr, rfl⟩
    rw [scoreI]
    exact sub_le_sub_right ((w (h.ok i)).feasible.score_le_H _ hr) _

  · rintro _ ⟨⟨x, lx, ux⟩, hr, rfl⟩
    change D.Reg x at hr
    rw [scoreI, h.score hr, h.score hx, ← sum_sub_distrib]
    exact ⟨_, fun i => ⟨⟨_, (r.pr i).map_mono lx, (r.pr i).map_mono ux⟩,
      h.proj hr i, scoreI ..⟩, rfl⟩
  · intro f hf
    choose x hr he using hf
    change ∀ i, c.Reg (a i) (x i).val at hr
    let u := r.box fun i => (x i).val
    have hu : D.Reg u := h.box hr
    have hm : ∀ i, (r.pr i).map u = (x i).val := r.map_pr_box (fun i => h.le (hr i))
    have lo := ((h.split hu).le_iff (h.split hx).le_full).mpr
      (fun i => by rw [hm]; exact (x i).property.left)
    have hi := ((h.split hy).le_iff (h.split hu).le_full).mpr
      (fun i => by rw [hm]; exact (x i).property.right)
    refine ⟨⟨u, lo, hi⟩, hu, ?_⟩
    rw [scoreI, h.score hu, h.score hx, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [hm, ← he, scoreI]

variable [C.Tensor] [C.Rectangle] {δ : Type} [Fintype δ]


variable {T R : Shell C} {d : Chart T ℝ} {e : Chart R ℝ} {P : S.Box T R}
    {r' : C.Stack δ} {b : δ → T.F} {s' : δ → ℝ} {E F : Deg C.Cut ℝ}
    (k : d.ShiftStack r' b s' E)
    (m : e.ShiftStack (r.tensor r') (fun ij => P.box (a ij.1) (b ij.2))
      (fun ij => s ij.1 + s' ij.2) F)
    (p : c.Boxed d e P)
include h k m p

private theorem product (hx : D.Reg X) (hy : E.Reg Y) :
    F.Reg (X * Y) ∧ ∀ ij, ((r.tensor r').pr ij).map (X * Y) =
      (r.pr ij.1).map X * (r'.pr ij.2).map Y := by
  have t := r.tensor_box r' (fun i => h.le (h.proj hx i)) (fun j => k.le (k.proj hy j))
  rw [(h.split hx).box_eq, (k.split hy).box_eq] at t
  have u (ij : γ × δ) := p.reg_mul (h.proj hx ij.1) (k.proj hy ij.2)
  rw [← t]
  exact ⟨m.box u, Stack.map_pr_box _ fun ij => m.le (u ij)⟩

theorem reg_mul (hx : D.Reg X) (hy : E.Reg Y) : F.Reg (X * Y) :=
  (h.product k m p hx hy).1


theorem deg_mul [C.ProductLength] (hx : D.Reg X) (hy : E.Reg Y) :
    F.deg (X * Y) = D.deg X * len Y + len X * E.deg Y := by
  have t := h.product k m p hx hy
  rw [m.deg t.1, Fintype.sum_prod_type, h.deg hx, k.deg hy,
    h.len_proj hx, k.len_proj hy, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [t.2, p.deg_mul (h.proj hx i) (k.proj hy j),
    Cut.len_mul (h.le (h.proj hx i)) (k.le (k.proj hy j))]
  ring

variable {U V : C.Cut}

theorem strips [C.PureRects] (hu : D.Reg U) (hx : D.Reg X) (lux : U ≤ X)
    (hv : E.Reg V) (hy : E.Reg Y) (lvy : V ≤ Y) :
    F.deg (U * V) + F.deg (U * Y ⊔ X * V) = F.deg (U * Y) + F.deg (X * V) := by
  have tuv := h.product k m p hu hv
  have tuy := h.product k m p hu hy
  have txv := h.product k m p hx hv
  rw [m.deg tuv.1, m.deg tuy.1, m.deg txv.1, m.deg (m.sup tuy.1 txv.1),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  rw [Arr.map_sup, tuv.2, tuy.2, txv.2, add_add_add_comm]

  have x := h.proj hx i
  have u := h.proj hu i
  have y := k.proj hy j
  have v := k.proj hv j
  have l := (r.pr i).map_mono lux
  have l' := (r'.pr j).map_mono lvy
  dsimp only
  conv_rhs => rw [add_add_add_comm, ← add_mul, ← len_val]
  rw [p.strips u x l v y l', ← add_mul,
    Cut.mul_inf_mul_cut (h.le u) (h.le x) (k.le y) (k.le v),
    inf_eq_left.mpr l, inf_eq_right.mpr l']

theorem cyl (hc : c.Weak) (he : e.Weak) (z : ∀ j, s' j = 0) (q : c.Cyl d e P)
    (hu : D.Reg U) (hx : D.Reg X) (lux : U ≤ X)
    (hv : E.Reg V) (hy : E.Reg Y) (lvy : V ≤ Y) (t : ℝ) :
    (F.interval (U * Y ⊔ X * V) (X * Y)).H t =
      (D.interval U X).H t * (len Y - len V) := by
  have a := h.product k m p hx hy
  have b := h.product k m p hu hy
  have f := h.product k m p hx hv
  rw [m.H he (m.sup b.1 f.1) a.1 (sup_le (mul_le_mul' lux le_rfl) (mul_le_mul' le_rfl lvy)),
    h.H hc hu hx lux, k.len_proj hy, k.len_proj hv, ← sum_sub_distrib,
    sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Arr.map_sup, a.2, b.2, f.2, z, add_zero]
  exact q (h.proj hu i) (h.proj hx i) ((r.pr i).map_mono lux)
    (k.proj hv j) (k.proj hy j) ((r'.pr j).map_mono lvy) _

end OAI.NumberTheory.BSD.RADCOM.Chart.ShiftStack
