module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.TariffBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks

/-!
# Packet costs: basic arithmetic

On a torus or the physical cylinder. Alongside the **bill** `t.Bill α p f A`
(absolute slice cost on a family of packets), we use deterministic
versions for pointwise and L² slice bounds: the **stamp** `Stamp α p f A`
and **slip** `Slip α p f A`. All three have versions with prefix C on
the cylinder.

Here `p` is frequency (a `Scale`), `A` amplitude/cost (a `Tame` magnitude
envelope), and the proposition `α` is a tightness flag. True: frequencies
of order `p` if separated by a power from frequency one, or just at
most order `p` if not separated. False: frequencies at most order `p`.
All with subpower slack; frequencies in the effective-support sense.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open Ultra Micro
open scoped FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ} {p q r A B : Hy ℝ} {b b' : Budget} {α β γ : Prop}

private theorem close_sum {X : Hy Type} [∀ [UIdx], AddCommMonoid X]
    {P : Family X → Prop} (zero : P 0) (add : ∀ {x y : Family X}, P x → P y → P (x + y))
    {ι : Type*} {s : Finset ι} {f : Family (ι → X)}
    (h : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem spot_map_ev (L : Hy (E →L[ℝ] F)) (j : Hy ℤ) (f : Hy (V n → E)) :
    Ev ((fun x => L (Cyl.spot j f x)) = Cyl.spot j (fun x => L (f x))) := by
  apply Ev.of_forall
  intro
  exact (Cyl.look_map _ _ _ L.toLinearMap).symm

/-! ## Cylinder packets -/

section

variable [Freq] {f g : Hy (V 4 → E)}

theorem CPacket.low (h : CPacket p f) : CLow p f :=
  ⟨h.zero, fun j => (h.spot j).low⟩

theorem CLow.mono (h : CLow p f) (hp : p ≲ₛ q) : CLow q f :=
  ⟨h.zero, fun j => (h.spot j).mono hp⟩

theorem CPacket.mono (h : CPacket p f) (hp : p ≐ₛ q) : CPacket q f :=
  ⟨h.zero, fun j => (h.spot j).mono hp⟩

namespace CLow

theorem congr (h : CLow p f) (e : Ev (f = g)) : CLow p g :=
  ⟨(h.zero.and e).mono fun ⟨h, e⟩ => e ▸ h,
    fun j => (h.spot j).congr (e.mono (congrArg _))⟩

theorem null : CLow p (0 : Hy (V 4 → E)) := by
  refine ⟨.of_forall rfl, fun j => ?_⟩
  simp only [map_zero]
  exact .zero

theorem add (h : CLow p f) (k : CLow p g) : CLow p (f + g) := by
  refine ⟨(h.zero.and k.zero).mono fun ⟨a, b⟩ => ?_, fun j => ?_⟩
  · rw [Pi.add_apply, a, b, add_zero]
  simp only [map_add]
  exact (h.spot j).add (k.spot j)

theorem neg (h : CLow p f) : CLow p (-f) := by
  refine ⟨h.zero.mono fun e => ?_, fun j => ?_⟩
  · rw [Pi.neg_apply, e, neg_zero]
  simp only [map_neg]
  exact (h.spot j).neg

theorem sub (h : CLow p f) (k : CLow p g) : CLow p (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem const_smul (h : CLow p f) (hr : r ≲[poly] 1) : CLow p (r • f) := by
  refine ⟨h.zero.mono fun e => ?_, fun j => ?_⟩
  · rw [Pi.smul_apply, e, smul_zero]
  simp only [map_smul]
  exact (h.spot j).const_smul hr

theorem map (L : E →L[ℝ] F) (h : CLow p f) : CLow p (fun x => L (f x)) :=
  ⟨h.zero.mono fun e => by rw [e, map_zero],
    fun j => ((h.spot j).map L).congr (spot_map_ev L j f)⟩

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (h : CLow p f) (hL : ‖L‖ ≲[poly] 1) : CLow p (fun x => L (f x)) :=
  ⟨h.zero.mono fun e => by rw [e, map_zero],
    fun j => ((h.spot j).clm_comp hL).congr (spot_map_ev L j f)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V 4 → E)}
    (h : ∀ i ∈ s, CLow p (f i)) : CLow p (∑ i ∈ s, f i) :=
  close_sum null add h

end CLow

namespace CPacket

theorem congr (h : CPacket p f) (e : Ev (f = g)) : CPacket p g :=
  ⟨(h.zero.and e).mono fun ⟨h, e⟩ => e ▸ h,
    fun j => (h.spot j).congr (e.mono (congrArg _))⟩

theorem null : CPacket p (0 : Hy (V 4 → E)) := by
  refine ⟨.of_forall rfl, fun j => ?_⟩
  simp only [map_zero]
  exact .zero

theorem add (h : CPacket p f) (k : CPacket p g) : CPacket p (f + g) := by
  refine ⟨(h.zero.and k.zero).mono fun ⟨a, b⟩ => ?_, fun j => ?_⟩
  · rw [Pi.add_apply, a, b, add_zero]
  simp only [map_add]
  exact (h.spot j).add (k.spot j)

theorem neg (h : CPacket p f) : CPacket p (-f) := by
  refine ⟨h.zero.mono fun e => ?_, fun j => ?_⟩
  · rw [Pi.neg_apply, e, neg_zero]
  simp only [map_neg]
  exact (h.spot j).neg

theorem sub (h : CPacket p f) (k : CPacket p g) : CPacket p (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem const_smul (h : CPacket p f) (hr : r ≲[poly] 1) : CPacket p (r • f) := by
  refine ⟨h.zero.mono fun e => ?_, fun j => ?_⟩
  · rw [Pi.smul_apply, e, smul_zero]
  simp only [map_smul]
  exact (h.spot j).const_smul hr

theorem map (L : E →L[ℝ] F) (h : CPacket p f) : CPacket p (fun x => L (f x)) :=
  ⟨h.zero.mono fun e => by rw [e, map_zero],
    fun j => ((h.spot j).map L).congr (spot_map_ev L j f)⟩

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (h : CPacket p f) (hL : ‖L‖ ≲[poly] 1) : CPacket p (fun x => L (f x)) :=
  ⟨h.zero.mono fun e => by rw [e, map_zero],
    fun j => ((h.spot j).clm_comp hL).congr (spot_map_ev L j f)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V 4 → E)}
    (h : ∀ i ∈ s, CPacket p (f i)) : CPacket p (∑ i ∈ s, f i) :=
  close_sum null add h

end CPacket
end

/-! ## Bundle -/

section

variable [Freq]

variable {f g : Hy (V n → E)}

theorem Low.bundle (h : Low p f) : Bundle False p f :=
  ⟨h, fun h => h.elim⟩

theorem Packed.bundle (h : Packet p f) : Bundle α p f :=
  ⟨h.low, fun _ _ => h⟩

namespace Bundle

theorem freq (h : Bundle α p f) (w : Widen α p β q) :
    Bundle β q f := by
  refine ⟨h.low.mono w.le, fun hb hq => ?_⟩
  obtain ⟨ha, hp, hqp⟩ := w.back hb hq
  exact (h.packet ha hp).mono ⟨w.le, hqp⟩

theorem loosen (h : Bundle α p f) (w : β → α) : Bundle β p f :=
  ⟨h.low, fun hb => h.packet (w hb)⟩

theorem broaden (h : Bundle α p f) (hp : p ≲ₛ q) : Bundle False q f :=
  (h.low.mono hp).bundle

theorem atBottom (h : Bundle α p f) (hp : ¬ High p) : Bundle β p f :=
  ⟨h.low, fun _ hi => (hp hi).elim⟩

theorem congr (h : Bundle α p f) (e : Ev (f = g)) : Bundle α p g :=
  ⟨h.low.congr e, fun a b => (h.packet a b).congr e⟩

theorem zero : Bundle α p (0 : Hy (V n → E)) :=
  ⟨.zero, fun _ _ => .zero⟩

theorem add (h : Bundle α p f) (k : Bundle α p g) : Bundle α p (f + g) :=
  ⟨h.low.add k.low, fun a b => (h.packet a b).add (k.packet a b)⟩

theorem neg (h : Bundle α p f) : Bundle α p (-f) :=
  ⟨h.low.neg, fun a b => (h.packet a b).neg⟩

theorem sub (h : Bundle α p f) (k : Bundle α p g) : Bundle α p (f - g) :=
  ⟨h.low.sub k.low, fun a b => (h.packet a b).sub (k.packet a b)⟩

theorem const_smul (h : Bundle α p f) (hr : r ≲[poly] 1) : Bundle α p (r • f) :=
  ⟨h.low.const_smul hr, fun a b => (h.packet a b).const_smul hr⟩

theorem map (L : E →L[ℝ] F) (h : Bundle α p f) : Bundle α p (fun x => L (f x)) :=
  ⟨h.low.map L, fun a b => (h.packet a b).map L⟩

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (h : Bundle α p f) (hL : ‖L‖ ≲[poly] 1) :
    Bundle α p (fun x => L (f x)) :=
  ⟨h.low.clm_comp hL, fun a b => (h.packet a b).clm_comp hL⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V n → E)}
    (h : ∀ i ∈ s, Bundle α p (f i)) : Bundle α p (∑ i ∈ s, f i) :=
  close_sum zero add h

end Bundle

end

section

variable [Freq]

variable {f g : Hy (V 4 → E)}

theorem CLow.bundle (h : CLow p f) : CBundle False p f :=
  ⟨h, fun h => h.elim⟩

theorem CPacket.bundle (h : CPacket p f) : CBundle α p f :=
  ⟨h.low, fun _ _ => h⟩

namespace CBundle

theorem freq (h : CBundle α p f) (w : Widen α p β q) :
    CBundle β q f := by
  refine ⟨h.low.mono w.le, fun hb hq => ?_⟩
  obtain ⟨ha, hp, hqp⟩ := w.back hb hq
  exact (h.packet ha hp).mono ⟨w.le, hqp⟩

theorem loosen (h : CBundle α p f) (w : β → α) : CBundle β p f :=
  ⟨h.low, fun hb => h.packet (w hb)⟩

theorem broaden (h : CBundle α p f) (hp : p ≲ₛ q) : CBundle False q f :=
  (h.low.mono hp).bundle

theorem atBottom (h : CBundle α p f) (hp : ¬ High p) : CBundle β p f :=
  ⟨h.low, fun _ hi => (hp hi).elim⟩

theorem congr (h : CBundle α p f) (e : Ev (f = g)) : CBundle α p g :=
  ⟨h.low.congr e, fun a b => (h.packet a b).congr e⟩

theorem zero : CBundle α p (0 : Hy (V 4 → E)) :=
  ⟨.null, fun _ _ => .null⟩

theorem add (h : CBundle α p f) (k : CBundle α p g) : CBundle α p (f + g) :=
  ⟨h.low.add k.low, fun a b => (h.packet a b).add (k.packet a b)⟩

theorem neg (h : CBundle α p f) : CBundle α p (-f) :=
  ⟨h.low.neg, fun a b => (h.packet a b).neg⟩

theorem sub (h : CBundle α p f) (k : CBundle α p g) : CBundle α p (f - g) :=
  ⟨h.low.sub k.low, fun a b => (h.packet a b).sub (k.packet a b)⟩

theorem const_smul (h : CBundle α p f) (hr : r ≲[poly] 1) : CBundle α p (r • f) :=
  ⟨h.low.const_smul hr, fun a b => (h.packet a b).const_smul hr⟩

theorem map (L : E →L[ℝ] F) (h : CBundle α p f) : CBundle α p (fun x => L (f x)) :=
  ⟨h.low.map L, fun a b => (h.packet a b).map L⟩

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (h : CBundle α p f) (hL : ‖L‖ ≲[poly] 1) :
    CBundle α p (fun x => L (f x)) :=
  ⟨h.low.clm_comp hL, fun a b => (h.packet a b).clm_comp hL⟩

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V 4 → E)}
    (h : ∀ i ∈ s, CBundle α p (f i)) : CBundle α p (∑ i ∈ s, f i) :=
  close_sum zero add h

theorem at_zero (h : CBundle α p f) : Ev (f 0 = 0) := h.low.zero

theorem spot (h : CBundle α p f) (j : Hy ℤ) : Bundle α p (Cyl.spot j f) :=
  ⟨h.low.spot j, fun a b => (h.packet a b).spot j⟩

theorem of_spot (h₀ : Ev (f 0 = 0)) (h : ∀ j : Hy ℤ, Bundle α p (Cyl.spot j f)) :
    CBundle α p f :=
  ⟨⟨h₀, fun j => (h j).low⟩, fun a b => ⟨h₀, fun j => (h j).packet a b⟩⟩

end CBundle

end

/-! ### Some helpers for norm estimates -/

namespace Pay

variable {X : Type} [NormedAddCommGroup X]

theorem add {x y : Hy X} (h : ‖x‖ ≲[b] A) (k : ‖y‖ ≲[b] A) :
    ‖x + y‖ ≲[b] A :=
  .trans (.of_le (.of_forall <| norm_nonneg _) (.of_forall <| norm_add_le _ _)) (h.add k)

theorem zero : ‖(0 : X)‖ ≲[b] A := by
  simp only [norm_zero]
  fgrow []

theorem neg {x : Hy X} (h : ‖x‖ ≲[b] A) : ‖-x‖ ≲[b] A := by
  simpa only [norm_neg]

variable {x : Hy E}

theorem rsmul (hr : r ≲[b] B) (h : ‖x‖ ≲[b] A) :
    ‖r • x‖ ≲[b] B * A := by
  simp only [norm_smul, Real.norm_eq_abs]
  fgrow [hr, h]

theorem app {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] B) (h : ‖x‖ ≲[b] A) :
    ‖L x‖ ≲[b] B * A :=
  .trans (.of_le (.of_forall <| norm_nonneg _) (.of_forall <| L.le_opNorm x)) (hL.mul h)

theorem map (L : E →L[ℝ] F) (h : ‖x‖ ≲[b] A) :
    ‖L x‖ ≲[b] A := by
  simpa only [one_mul] using app (L := L) (B := 1) (by fgrow []) h

variable [Freq]

theorem polyBound (h : r ≲ₛ B) (k : Tame B) : r ≲[poly] 1 :=
  (h.mono subpow_le_poly).trans k.1

end Pay

/-! ## Slice -/

namespace Slice

variable {f g : Hy (V (n+1) → E)}

theorem trans (h : Slice b f A) (hAB : A ≲[b] B) : Slice b f B :=
  fun L s => (h L s).trans hAB

theorem mono (h : Slice b f A) (hb : b ≤ b') : Slice b' f A :=
  fun L s => (h L s).mono hb

theorem congr (h : Slice b f A) (e : Ev (f = g)) : Slice b g A :=
  fun L s => (h L s).congr (e.mono fun e => by beta_reduce; rw [e])

theorem map (L : E →L[ℝ] F) (h : Slice b f A) : Slice b (fun x => L (f x)) A :=
  fun K => h (K.comp L)

theorem zero : Slice b (0 : Hy (V (n+1) → E)) A := by
  intro L s
  simp only [Pi.zero_apply, map_zero]
  change OBall b 1 (analyze (0 : V n → ℂ)) A
  simp only [map_zero]
  exact .zero

theorem add (h : Slice b f A) (k : Slice b g A) : Slice b (f + g) A := by
  intro L s
  simp only [Pi.add_apply, map_add]
  exact ((h L s).add (k L s)).congr (.of_forall <| (map_add analyze _ _).symm)

theorem neg (h : Slice b f A) : Slice b (-f) A :=
  h.map (-.id ℝ E)

theorem sub (h : Slice b f A) (k : Slice b g A) : Slice b (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : Slice b f A) (hr : r ≲[b] B) : Slice b (r • f) (B * A) := by
  intro L s
  simp only [Pi.smul_apply, map_smul]
  exact ((h L s).rsmul hr).congr (.of_forall <| (analyze.map_smul_of_tower _ _).symm)

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V (n+1) → E)}
    (h : ∀ i ∈ s, Slice b (f i) A) : Slice b (∑ i ∈ s, f i) A :=
  close_sum (X := V (n+1) → E) (P := fun x => Slice b x A) (f := f) (s := s) zero add h

theorem hsum {J : Hy (Type*)} [Testable J] {s : Family (Finset J)}
    {f : Family (J → V (n+1) → E)} (hs : ↑s.card ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → Slice b (f j) A) : Slice b (∑ j ∈ s, f j) A := by
  intro L t
  have hu := RBall.hsum (w := fun _ => A)
    (f := fun j => analyze (fun x => L (f j (tx t x))))
    (fun j hj => h j hj L t)
  refine (hu.trans ?_).congr (.of_forall ?_)
  · simp only [Finset.sum_const, nsmul_eq_mul]
    fgrow [hs]
  · intro
    rw [← map_sum]
    refine congrArg _ (funext fun x => ?_)
    simp only [Finset.sum_apply, map_sum]

theorem map₁ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : Hy (E →L[ℝ] F)}
    (h : Slice b f A) (hL : ‖L‖ ≲[b] 1) :
    Slice b (fun x => L (f x)) A := by
  refine bounded_induction (P := fun K : Hy (E →L[ℝ] F) => Slice b (fun x => K (f x)) A)
    ?_ ?_ (fun K => h.map K) hL
  · exact fun h k => h.add k
  · intro r K hr h
    have d := h.rsmul hr
    simp only [one_mul] at d
    exact d

theorem clm_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : Hy (E →L[ℝ] F)}
    (h : Slice b f A) (hL : ‖L‖ ≲[b] B) (hB : Ev (B ≠ 0)) :
    Slice b (fun x => L (f x)) (B * A) := by
  have hl : ‖B⁻¹ • L‖ ≲[b] 1 := by
    simp only [norm_smul, Real.norm_eq_abs]
    fgrow [hB, hL]
  refine ((h.map₁ hl).rsmul (.refl B)).congr (hB.mono fun hb => funext fun x => ?_)
  exact smul_inv_smul₀ hb _
end Slice

namespace CSlice

variable {f g : Hy (V 4 → E)}

theorem spot (h : CSlice b f A) (j : Hy ℤ) : Slice b (Cyl.spot j f) A := h j

theorem trans (h : CSlice b f A) (hAB : A ≲[b] B) : CSlice b f B :=
  fun j => (h j).trans hAB

theorem mono (h : CSlice b f A) (hb : b ≤ b') : CSlice b' f A :=
  fun j => (h j).mono hb

theorem congr (h : CSlice b f A) (e : Ev (f = g)) : CSlice b g A :=
  fun j => (h j).congr (e.mono (congrArg _))

theorem map (L : E →L[ℝ] F) (h : CSlice b f A) : CSlice b (fun x => L (f x)) A :=
  fun j => ((h j).map L).congr (spot_map_ev L j f)

theorem zero : CSlice b (0 : Hy (V 4 → E)) A := by
  intro j
  simp only [map_zero]
  exact .zero

theorem add (h : CSlice b f A) (k : CSlice b g A) : CSlice b (f + g) A := by
  intro j
  simp only [map_add]
  exact (h j).add (k j)

theorem neg (h : CSlice b f A) : CSlice b (-f) A :=
  h.map (-.id ℝ E)

theorem sub (h : CSlice b f A) (k : CSlice b g A) : CSlice b (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : CSlice b f A) (hr : r ≲[b] B) : CSlice b (r • f) (B * A) := by
  intro j
  simp only [map_smul]
  exact (h j).rsmul hr

theorem clm_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : Hy (E →L[ℝ] F)}
    (h : CSlice b f A) (hL : ‖L‖ ≲[b] B) (hB : Ev (B ≠ 0)) :
    CSlice b (fun x => L (f x)) (B * A) :=
  fun j => ((h j).clm_comp hL hB).congr (spot_map_ev L j f)

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V 4 → E)}
    (h : ∀ i ∈ s, CSlice b (f i) A) : CSlice b (∑ i ∈ s, f i) A := by
  intro j
  simp only [map_sum]
  exact Slice.sum fun i hi => h i hi j

end CSlice

/-! ## Cylinder costs -/

namespace Tariff.CCost

variable [Freq] {I : Hy Type} {ι : Type} {t : Tariff b I} {z : Hy ℂ}
  {f g : Family (I → V 4 → ι → ℂ)}

theorem nz (h : t.CCost f A) : Ev (A ≠ 0) := (h 0).nz

theorem spot (h : t.CCost f A) (j : Hy ℤ) :
    t.SliceCost (fun i => Cyl.spot j (f i)) A := h j

theorem trans (h : t.CCost f A) (hAB : A ≲[b] B) : t.CCost f B :=
  fun j => (h j).trans hAB

theorem congr (h : t.CCost f A) (e : Ev (f = g)) : t.CCost g A :=
  fun j => (h j).congr (e.mono fun e => by beta_reduce; rw [e])

theorem zero (hA : Ev (A ≠ 0)) : t.CCost (ι := ι) 0 A := by
  intro j
  simp only [Pi.zero_apply, map_zero]
  exact .zero hA

theorem add (h : t.CCost f A) (k : t.CCost g A) : t.CCost (f + g) A := by
  intro j
  simp only [Pi.add_apply, map_add]
  exact (h j).add (k j)

theorem neg (h : t.CCost f A) : t.CCost (-f) A := by
  intro j
  simp only [Pi.neg_apply, map_neg]
  exact (h j).neg

theorem sub (h : t.CCost f A) (k : t.CCost g A) : t.CCost (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : t.CCost f A) (hr : r ≲[b] B) (hB : Ev (B ≠ 0)) :
    t.CCost (r • f) (B * A) := by
  intro j
  simp only [Pi.smul_apply, map_smul]
  exact (h j).rsmul hr hB

theorem smul (h : t.CCost f A) (hz : ‖z‖ ≲[b] B) (hB : Ev (B ≠ 0)) :
    t.CCost (z • f) (B * A) := by
  intro j
  refine ((h j).smul hz hB).congr (.of_forall ?_)
  intro
  funext i x
  simp only [Pi.smul_apply, Cyl.spot, Cyl.look_apply]
  exact smul_comm ..

theorem hsum {J : Hy Type} [Testable J] {s : Family (Finset J)}
    {f : Family (J → I → V 4 → ι → ℂ)}
    {w : Family (J → ℝ)} (hA : Ev (A ≠ 0))
    (hw : (∑ j ∈ s, |w j|) ≲[b] A)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.CCost (f j) (w j)) :
    t.CCost (∑ j ∈ s, f j) A := by
  intro k
  refine (SliceCost.hsum (f := fun j i => Cyl.spot k (f j i)) hA hw
    (fun j hj => h j hj k)).congr (.of_forall ?_)
  intro
  funext i
  simp only [Finset.sum_apply, map_sum]

theorem hsum₁ {J : Hy Type} [Testable J] {s : Family (Finset J)}
    {f : Family (J → I → V 4 → ι → ℂ)}
    (hA : Ev (A ≠ 0)) (hs : ↑s.card ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.CCost (f j) A) :
    t.CCost (∑ j ∈ s, f j) A := by
  refine hsum (w := fun _ => A) hA ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

theorem sum {K : Type*} {s : Finset K} {f : Family (K → I → V 4 → ι → ℂ)}
    (hA : Ev (A ≠ 0)) (h : ∀ j ∈ s, t.CCost (f j) A) :
    t.CCost (∑ j ∈ s, f j) A :=
  close_sum (X := I → V 4 → ι → ℂ) (P := fun g => t.CCost g A)
    (f := f) (s := s) (zero hA) add h

end Tariff.CCost

/-! ## Costs -/

variable [Freq]

theorem Widen.atBottom (hp : Scale p) (h : ¬ High p) : Widen α p β p :=
  ⟨hp, .rfl, fun _ k => (h k).elim⟩

namespace Stamp

variable {f g : Hy (V n → E)}

theorem low (h : Stamp α p f A) : Low p f :=
  h.bundle.low

theorem trans (h : Stamp α p f A) (hAB : A ≲ₛ B) (hB : Tame B) :
    Stamp α p f B :=
  ⟨h.scale, hB, h.bundle, fun x => (h.sup x).trans hAB⟩

theorem adjust (h : Stamp α p f A) (hAB : A ≐ₛ B) : Stamp α p f B :=
  h.trans hAB.1 (h.tame.of_same hAB)

theorem freq (h : Stamp α p f A) (w : Widen α p β q) : Stamp β q f A :=
  ⟨w.scale, h.tame, h.bundle.freq w, h.sup⟩

theorem loosen (h : Stamp α p f A) (w : β → α) : Stamp β p f A :=
  h.freq (.flag h.scale w)

theorem broaden (h : Stamp α p f A) (hq : Scale q) (w : p ≲ₛ q) :
    Stamp False q f A :=
  h.freq (.low hq w)

theorem atBottom (h : Stamp α p f A) (hp : ¬ High p) : Stamp β p f A :=
  h.freq (.atBottom h.scale hp)

theorem congr (h : Stamp α p f A) (e : Ev (f = g)) : Stamp α p g A :=
  ⟨h.scale, h.tame, h.bundle.congr e,
    fun x => by
      have ex : Ev (‖f x‖ = ‖g x‖) := e.mono fun he => by rw [he]
      fgrow [ex, h.sup x]⟩

theorem zero (hp : Scale p) (hA : Tame A) :
    Stamp α p (0 : Hy (V n → E)) A :=
  ⟨hp, hA, .zero, fun _ => Pay.zero⟩

theorem add (h : Stamp α p f A) (k : Stamp α p g A) : Stamp α p (f + g) A :=
  ⟨h.scale, h.tame, h.bundle.add k.bundle,
    fun x => Pay.add (h.sup x) (k.sup x)⟩

theorem neg (h : Stamp α p f A) : Stamp α p (-f) A :=
  ⟨h.scale, h.tame, h.bundle.neg, fun x => Pay.neg (h.sup x)⟩

theorem sub (h : Stamp α p f A) (k : Stamp α p g A) : Stamp α p (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : Stamp α p f A) (hr : r ≲ₛ B) (hB : Tame B) :
    Stamp α p (r • f) (B * A) :=
  ⟨h.scale, hB.mul h.tame, h.bundle.const_smul (Pay.polyBound hr hB),
    fun x => Pay.rsmul hr (h.sup x)⟩

theorem rsmul₁ (h : Stamp α p f A) (hr : r ≲ₛ 1) : Stamp α p (r • f) A := by
  simpa only [one_mul] using h.rsmul hr .one

theorem sum {K : Type*} {s : Finset K} {f : Hy (K → V n → E)}
    (hp : Scale p) (hA : Tame A) (h : ∀ j ∈ s, Stamp α p (f j) A) :
    Stamp α p (∑ j ∈ s, f j) A :=
  close_sum (X := V n → E) (P := fun g => Stamp α p g A)
    (f := f) (s := s) (zero hp hA) add h

theorem map (L : E →L[ℝ] F) (h : Stamp α p f A) : Stamp α p (fun x => L (f x)) A :=
  ⟨h.scale, h.tame, h.bundle.map L, fun x => Pay.map L (h.sup x)⟩

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (h : Stamp α p f A) (hL : ‖L‖ ≲ₛ B) (hB : Tame B) :
    Stamp α p (fun x => L (f x)) (B * A) :=
  ⟨h.scale, hB.mul h.tame, h.bundle.clm_comp (Pay.polyBound hL hB),
    fun x => Pay.app hL (h.sup x)⟩

end Stamp

namespace CStamp

variable {f g : Hy (V 4 → E)}

theorem low (h : CStamp α p f A) : CLow p f :=
  h.bundle.low

theorem trans (h : CStamp α p f A) (hAB : A ≲ₛ B) (hB : Tame B) :
    CStamp α p f B :=
  ⟨h.scale, hB, h.bundle, fun x => (h.sup x).trans hAB⟩

theorem adjust (h : CStamp α p f A) (hAB : A ≐ₛ B) : CStamp α p f B :=
  h.trans hAB.1 (h.tame.of_same hAB)

theorem freq (h : CStamp α p f A) (w : Widen α p β q) : CStamp β q f A :=
  ⟨w.scale, h.tame, h.bundle.freq w, h.sup⟩

theorem loosen (h : CStamp α p f A) (w : β → α) : CStamp β p f A :=
  h.freq (.flag h.scale w)

theorem broaden (h : CStamp α p f A) (hq : Scale q) (w : p ≲ₛ q) :
    CStamp False q f A :=
  h.freq (.low hq w)

theorem atBottom (h : CStamp α p f A) (hp : ¬ High p) : CStamp β p f A :=
  h.freq (.atBottom h.scale hp)

theorem congr (h : CStamp α p f A) (e : Ev (f = g)) : CStamp α p g A :=
  ⟨h.scale, h.tame, h.bundle.congr e,
    fun x => by
      have ex : Ev (‖f x‖ = ‖g x‖) := e.mono fun he => by rw [he]
      fgrow [ex, h.sup x]⟩

theorem zero (hp : Scale p) (hA : Tame A) :
    CStamp α p (0 : Hy (V 4 → E)) A :=
  ⟨hp, hA, .zero, fun _ => Pay.zero⟩

theorem add (h : CStamp α p f A) (k : CStamp α p g A) : CStamp α p (f + g) A :=
  ⟨h.scale, h.tame, h.bundle.add k.bundle,
    fun x => Pay.add (h.sup x) (k.sup x)⟩

theorem neg (h : CStamp α p f A) : CStamp α p (-f) A :=
  ⟨h.scale, h.tame, h.bundle.neg, fun x => Pay.neg (h.sup x)⟩

theorem sub (h : CStamp α p f A) (k : CStamp α p g A) : CStamp α p (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : CStamp α p f A) (hr : r ≲ₛ B) (hB : Tame B) :
    CStamp α p (r • f) (B * A) :=
  ⟨h.scale, hB.mul h.tame, h.bundle.const_smul (Pay.polyBound hr hB),
    fun x => Pay.rsmul hr (h.sup x)⟩

theorem rsmul₁ (h : CStamp α p f A) (hr : r ≲ₛ 1) : CStamp α p (r • f) A := by
  simpa only [one_mul] using h.rsmul hr .one

theorem sum {K : Type*} {s : Finset K} {f : Hy (K → V 4 → E)}
    (hp : Scale p) (hA : Tame A) (h : ∀ j ∈ s, CStamp α p (f j) A) :
    CStamp α p (∑ j ∈ s, f j) A :=
  close_sum (X := V 4 → E) (P := fun g => CStamp α p g A)
    (f := f) (s := s) (zero hp hA) add h

theorem map (L : E →L[ℝ] F) (h : CStamp α p f A) : CStamp α p (fun x => L (f x)) A :=
  ⟨h.scale, h.tame, h.bundle.map L, fun x => Pay.map L (h.sup x)⟩

theorem clm_comp [FiniteDimensional ℝ E] {L : Hy (E →L[ℝ] F)}
    (h : CStamp α p f A) (hL : ‖L‖ ≲ₛ B) (hB : Tame B) :
    CStamp α p (fun x => L (f x)) (B * A) :=
  ⟨h.scale, hB.mul h.tame, h.bundle.clm_comp (Pay.polyBound hL hB),
    fun x => Pay.app hL (h.sup x)⟩

end CStamp

namespace Slip

variable {f g : Hy (V (n+1) → E)}

theorem low (h : Slip α p f A) : Low p f :=
  h.bundle.low

theorem trans (h : Slip α p f A) (hAB : A ≲ₛ B) (hB : Tame B) :
    Slip α p f B :=
  ⟨h.scale, hB, h.bundle, h.slice.trans hAB⟩

theorem adjust (h : Slip α p f A) (hAB : A ≐ₛ B) : Slip α p f B :=
  h.trans hAB.1 (h.tame.of_same hAB)

theorem freq (h : Slip α p f A) (w : Widen α p β q) : Slip β q f A :=
  ⟨w.scale, h.tame, h.bundle.freq w, h.slice⟩

theorem loosen (h : Slip α p f A) (w : β → α) : Slip β p f A :=
  h.freq (.flag h.scale w)

theorem broaden (h : Slip α p f A) (hq : Scale q) (w : p ≲ₛ q) :
    Slip False q f A :=
  h.freq (.low hq w)

theorem atBottom (h : Slip α p f A) (hp : ¬ High p) : Slip β p f A :=
  h.freq (.atBottom h.scale hp)

theorem congr (h : Slip α p f A) (e : Ev (f = g)) : Slip α p g A :=
  ⟨h.scale, h.tame, h.bundle.congr e,
    h.slice.congr e⟩

theorem zero (hp : Scale p) (hA : Tame A) :
    Slip α p (0 : Hy (V (n+1) → E)) A :=
  ⟨hp, hA, .zero, .zero⟩

theorem add (h : Slip α p f A) (k : Slip α p g A) : Slip α p (f + g) A :=
  ⟨h.scale, h.tame, h.bundle.add k.bundle, h.slice.add k.slice⟩

theorem neg (h : Slip α p f A) : Slip α p (-f) A :=
  ⟨h.scale, h.tame, h.bundle.neg, h.slice.neg⟩

theorem sub (h : Slip α p f A) (k : Slip α p g A) : Slip α p (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : Slip α p f A) (hr : r ≲ₛ B) (hB : Tame B) :
    Slip α p (r • f) (B * A) :=
  ⟨h.scale, hB.mul h.tame, h.bundle.const_smul (Pay.polyBound hr hB),
    h.slice.rsmul hr⟩

theorem rsmul₁ (h : Slip α p f A) (hr : r ≲ₛ 1) : Slip α p (r • f) A := by
  simpa only [one_mul] using h.rsmul hr .one

theorem sum {K : Type*} {s : Finset K} {f : Hy (K → V (n+1) → E)}
    (hp : Scale p) (hA : Tame A) (h : ∀ j ∈ s, Slip α p (f j) A) :
    Slip α p (∑ j ∈ s, f j) A :=
  close_sum (X := V (n+1) → E) (P := fun g => Slip α p g A)
    (f := f) (s := s) (zero hp hA) add h

theorem map (L : E →L[ℝ] F) (h : Slip α p f A) : Slip α p (fun x => L (f x)) A :=
  ⟨h.scale, h.tame, h.bundle.map L, h.slice.map L⟩

theorem clm_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : Hy (E →L[ℝ] F)}
    (h : Slip α p f A) (hL : ‖L‖ ≲ₛ B) (hB : Tame B) :
    Slip α p (fun x => L (f x)) (B * A) :=
  ⟨h.scale, hB.mul h.tame, h.bundle.clm_comp (Pay.polyBound hL hB),
    h.slice.clm_comp hL hB.nz⟩

end Slip

namespace CSlip

variable {f g : Hy (V 4 → E)}

theorem low (h : CSlip α p f A) : CLow p f :=
  h.bundle.low

theorem trans (h : CSlip α p f A) (hAB : A ≲ₛ B) (hB : Tame B) :
    CSlip α p f B :=
  ⟨h.scale, hB, h.bundle, h.slice.trans hAB⟩

theorem adjust (h : CSlip α p f A) (hAB : A ≐ₛ B) : CSlip α p f B :=
  h.trans hAB.1 (h.tame.of_same hAB)

theorem freq (h : CSlip α p f A) (w : Widen α p β q) : CSlip β q f A :=
  ⟨w.scale, h.tame, h.bundle.freq w, h.slice⟩

theorem loosen (h : CSlip α p f A) (w : β → α) : CSlip β p f A :=
  h.freq (.flag h.scale w)

theorem broaden (h : CSlip α p f A) (hq : Scale q) (w : p ≲ₛ q) :
    CSlip False q f A :=
  h.freq (.low hq w)

theorem atBottom (h : CSlip α p f A) (hp : ¬ High p) : CSlip β p f A :=
  h.freq (.atBottom h.scale hp)

theorem congr (h : CSlip α p f A) (e : Ev (f = g)) : CSlip α p g A :=
  ⟨h.scale, h.tame, h.bundle.congr e,
    h.slice.congr e⟩

theorem zero (hp : Scale p) (hA : Tame A) :
    CSlip α p (0 : Hy (V 4 → E)) A :=
  ⟨hp, hA, .zero, .zero⟩

theorem add (h : CSlip α p f A) (k : CSlip α p g A) : CSlip α p (f + g) A :=
  ⟨h.scale, h.tame, h.bundle.add k.bundle, h.slice.add k.slice⟩

theorem neg (h : CSlip α p f A) : CSlip α p (-f) A :=
  ⟨h.scale, h.tame, h.bundle.neg, h.slice.neg⟩

theorem sub (h : CSlip α p f A) (k : CSlip α p g A) : CSlip α p (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : CSlip α p f A) (hr : r ≲ₛ B) (hB : Tame B) :
    CSlip α p (r • f) (B * A) :=
  ⟨h.scale, hB.mul h.tame, h.bundle.const_smul (Pay.polyBound hr hB),
    h.slice.rsmul hr⟩

theorem rsmul₁ (h : CSlip α p f A) (hr : r ≲ₛ 1) : CSlip α p (r • f) A := by
  simpa only [one_mul] using h.rsmul hr .one

theorem sum {K : Type*} {s : Finset K} {f : Hy (K → V 4 → E)}
    (hp : Scale p) (hA : Tame A) (h : ∀ j ∈ s, CSlip α p (f j) A) :
    CSlip α p (∑ j ∈ s, f j) A :=
  close_sum (X := V 4 → E) (P := fun g => CSlip α p g A)
    (f := f) (s := s) (zero hp hA) add h

theorem map (L : E →L[ℝ] F) (h : CSlip α p f A) : CSlip α p (fun x => L (f x)) A :=
  ⟨h.scale, h.tame, h.bundle.map L, h.slice.map L⟩

theorem clm_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : Hy (E →L[ℝ] F)}
    (h : CSlip α p f A) (hL : ‖L‖ ≲ₛ B) (hB : Tame B) :
    CSlip α p (fun x => L (f x)) (B * A) :=
  ⟨h.scale, hB.mul h.tame, h.bundle.clm_comp (Pay.polyBound hL hB),
    h.slice.clm_comp hL hB.nz⟩

end CSlip

namespace Tariff.Bill

variable {I : Hy Type} {ι : Type} [Fintype ι] {t : Tariff subpow I}

variable {f g : Family (I → V (n+1) → ι → ℂ)}

theorem low (h : t.Bill α p f A) (i : Family I) : Low p (f i) :=
  (h.bundle i).low

theorem trans (h : t.Bill α p f A) (hAB : A ≲ₛ B) (hB : Tame B) :
    t.Bill α p f B :=
  ⟨h.scale, hB, h.bundle, h.cost.trans hAB⟩

theorem adjust (h : t.Bill α p f A) (hAB : A ≐ₛ B) : t.Bill α p f B :=
  h.trans hAB.1 (h.tame.of_same hAB)

theorem freq (h : t.Bill α p f A) (w : Widen α p β q) : t.Bill β q f A :=
  ⟨w.scale, h.tame, fun i => (h.bundle i).freq w, h.cost⟩

theorem loosen (h : t.Bill α p f A) (w : β → α) : t.Bill β p f A :=
  h.freq (.flag h.scale w)

theorem broaden (h : t.Bill α p f A) (hq : Scale q) (w : p ≲ₛ q) :
    t.Bill False q f A :=
  h.freq (.low hq w)

theorem atBottom (h : t.Bill α p f A) (hp : ¬ High p) : t.Bill β p f A :=
  h.freq (.atBottom h.scale hp)

theorem congr (h : t.Bill α p f A) (e : Ev (f = g)) : t.Bill α p g A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).congr (e.mono fun he => congrFun he _),
    h.cost.congr e⟩

theorem zero (hp : Scale p) (hA : Tame A) :
    t.Bill α p (0 : Family (I → V (n+1) → ι → ℂ)) A :=
  ⟨hp, hA, fun _ => .zero, .zero hA.nz⟩

theorem add (h : t.Bill α p f A) (k : t.Bill α p g A) : t.Bill α p (f + g) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).add (k.bundle i), h.cost.add k.cost⟩

theorem neg (h : t.Bill α p f A) : t.Bill α p (-f) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).neg, h.cost.neg⟩

theorem sub (h : t.Bill α p f A) (k : t.Bill α p g A) : t.Bill α p (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : t.Bill α p f A) (hr : r ≲ₛ B) (hB : Tame B) :
    t.Bill α p (r • f) (B * A) :=
  ⟨h.scale, hB.mul h.tame, fun i => (h.bundle i).const_smul (Pay.polyBound hr hB),
    h.cost.rsmul hr hB.nz⟩

theorem rsmul₁ (h : t.Bill α p f A) (hr : r ≲ₛ 1) : t.Bill α p (r • f) A := by
  simpa only [one_mul] using h.rsmul hr .one

theorem sum {K : Type*} {s : Finset K} {f : Family (K → I → V (n+1) → ι → ℂ)}
    (hp : Scale p) (hA : Tame A) (h : ∀ j ∈ s, t.Bill α p (f j) A) :
    t.Bill α p (∑ j ∈ s, f j) A :=
  close_sum (X := I → V (n+1) → ι → ℂ) (P := fun g => t.Bill α p g A)
    (f := f) (s := s) (zero hp hA) add h

end Tariff.Bill

namespace Tariff.CBill

variable {I : Hy Type} {ι : Type} [Fintype ι] {t : Tariff subpow I}

variable {f g : Family (I → V 4 → ι → ℂ)}

theorem low (h : t.CBill α p f A) (i : Family I) : CLow p (f i) :=
  (h.bundle i).low

theorem trans (h : t.CBill α p f A) (hAB : A ≲ₛ B) (hB : Tame B) :
    t.CBill α p f B :=
  ⟨h.scale, hB, h.bundle, h.cost.trans hAB⟩

theorem adjust (h : t.CBill α p f A) (hAB : A ≐ₛ B) : t.CBill α p f B :=
  h.trans hAB.1 (h.tame.of_same hAB)

theorem freq (h : t.CBill α p f A) (w : Widen α p β q) : t.CBill β q f A :=
  ⟨w.scale, h.tame, fun i => (h.bundle i).freq w, h.cost⟩

theorem loosen (h : t.CBill α p f A) (w : β → α) : t.CBill β p f A :=
  h.freq (.flag h.scale w)

theorem broaden (h : t.CBill α p f A) (hq : Scale q) (w : p ≲ₛ q) :
    t.CBill False q f A :=
  h.freq (.low hq w)

theorem atBottom (h : t.CBill α p f A) (hp : ¬ High p) : t.CBill β p f A :=
  h.freq (.atBottom h.scale hp)

theorem congr (h : t.CBill α p f A) (e : Ev (f = g)) : t.CBill α p g A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).congr (e.mono fun he => congrFun he _),
    h.cost.congr e⟩

theorem zero (hp : Scale p) (hA : Tame A) :
    t.CBill α p (0 : Family (I → V 4 → ι → ℂ)) A :=
  ⟨hp, hA, fun _ => .zero, .zero hA.nz⟩

theorem add (h : t.CBill α p f A) (k : t.CBill α p g A) : t.CBill α p (f + g) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).add (k.bundle i), h.cost.add k.cost⟩

theorem neg (h : t.CBill α p f A) : t.CBill α p (-f) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).neg, h.cost.neg⟩

theorem sub (h : t.CBill α p f A) (k : t.CBill α p g A) : t.CBill α p (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : t.CBill α p f A) (hr : r ≲ₛ B) (hB : Tame B) :
    t.CBill α p (r • f) (B * A) :=
  ⟨h.scale, hB.mul h.tame, fun i => (h.bundle i).const_smul (Pay.polyBound hr hB),
    h.cost.rsmul hr hB.nz⟩

theorem rsmul₁ (h : t.CBill α p f A) (hr : r ≲ₛ 1) : t.CBill α p (r • f) A := by
  simpa only [one_mul] using h.rsmul hr .one

theorem sum {K : Type*} {s : Finset K} {f : Family (K → I → V 4 → ι → ℂ)}
    (hp : Scale p) (hA : Tame A) (h : ∀ j ∈ s, t.CBill α p (f j) A) :
    t.CBill α p (∑ j ∈ s, f j) A :=
  close_sum (X := I → V 4 → ι → ℂ) (P := fun g => t.CBill α p g A)
    (f := f) (s := s) (zero hp hA) add h

end Tariff.CBill

/-! ## Complex scalars -/

section

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {z : Hy ℂ}

theorem Bundle.csmul {f : Hy (V n → E)}
    (h : Bundle α p f) (hz : ‖z‖ ≲[poly] 1) :
    Bundle α p (z • f) :=
  h.clm_comp (Pay.map (ContinuousLinearMap.lsmul ℝ ℂ) hz)

theorem CBundle.csmul {f : Hy (V 4 → E)}
    (h : CBundle α p f) (hz : ‖z‖ ≲[poly] 1) :
    CBundle α p (z • f) :=
  h.clm_comp (Pay.map (ContinuousLinearMap.lsmul ℝ ℂ) hz)

namespace Stamp

variable {f g : Hy (V n → E)}

theorem smul (h : Stamp α p f A) (hz : ‖z‖ ≲ₛ B) (hB : Tame B) :
    Stamp α p (z • f) (B * A) :=
  h.clm_comp (Pay.map (ContinuousLinearMap.lsmul ℝ ℂ) hz) hB

theorem smul₁ (h : Stamp α p f A) (hz : ‖z‖ ≲ₛ 1) : Stamp α p (z • f) A := by
  simpa only [one_mul] using h.smul hz .one

end Stamp

namespace CStamp

variable {f g : Hy (V 4 → E)}

theorem smul (h : CStamp α p f A) (hz : ‖z‖ ≲ₛ B) (hB : Tame B) :
    CStamp α p (z • f) (B * A) :=
  h.clm_comp (Pay.map (ContinuousLinearMap.lsmul ℝ ℂ) hz) hB

theorem smul₁ (h : CStamp α p f A) (hz : ‖z‖ ≲ₛ 1) : CStamp α p (z • f) A := by
  simpa only [one_mul] using h.smul hz .one

end CStamp

namespace Slip

variable {f g : Hy (V (n+1) → E)}

theorem smul (h : Slip α p f A) (hz : ‖z‖ ≲ₛ B) (hB : Tame B) :
    Slip α p (z • f) (B * A) :=
  h.clm_comp (Pay.map (ContinuousLinearMap.lsmul ℝ ℂ) hz) hB

theorem smul₁ (h : Slip α p f A) (hz : ‖z‖ ≲ₛ 1) : Slip α p (z • f) A := by
  simpa only [one_mul] using h.smul hz .one

end Slip

namespace CSlip

variable {f g : Hy (V 4 → E)}

theorem smul (h : CSlip α p f A) (hz : ‖z‖ ≲ₛ B) (hB : Tame B) :
    CSlip α p (z • f) (B * A) :=
  h.clm_comp (Pay.map (ContinuousLinearMap.lsmul ℝ ℂ) hz) hB

theorem smul₁ (h : CSlip α p f A) (hz : ‖z‖ ≲ₛ 1) : CSlip α p (z • f) A := by
  simpa only [one_mul] using h.smul hz .one

end CSlip

namespace Tariff.Bill

variable {I : Hy Type} {ι : Type} [Fintype ι] {t : Tariff subpow I}

variable {f g : Family (I → V (n+1) → ι → ℂ)}

theorem smul (h : t.Bill α p f A) (hz : ‖z‖ ≲ₛ B) (hB : Tame B) :
    t.Bill α p (z • f) (B * A) :=
  ⟨h.scale, hB.mul h.tame,
    fun i => (h.bundle i).csmul (Pay.polyBound hz hB), h.cost.smul hz hB.nz⟩

theorem smul₁ (h : t.Bill α p f A) (hz : ‖z‖ ≲ₛ 1) : t.Bill α p (z • f) A := by
  simpa only [one_mul] using h.smul hz .one

end Tariff.Bill

namespace Tariff.CBill

variable {I : Hy Type} {ι : Type} [Fintype ι] {t : Tariff subpow I}

variable {f g : Family (I → V 4 → ι → ℂ)}

theorem smul (h : t.CBill α p f A) (hz : ‖z‖ ≲ₛ B) (hB : Tame B) :
    t.CBill α p (z • f) (B * A) :=
  ⟨h.scale, hB.mul h.tame,
    fun i => (h.bundle i).csmul (Pay.polyBound hz hB), h.cost.smul hz hB.nz⟩

theorem smul₁ (h : t.CBill α p f A) (hz : ‖z‖ ≲ₛ 1) : t.CBill α p (z • f) A := by
  simpa only [one_mul] using h.smul hz .one

end Tariff.CBill

end

/-! ## Tuples -/

section

variable {ι : Type} [Fintype ι] {W : ι → Type}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]

omit [Freq] in
private theorem join_prod (f : Hy (V n → E)) (g : Hy (V n → F)) :
    Ev ((fun x => ContinuousLinearMap.inl ℝ E F (f x)) +
        (fun x => ContinuousLinearMap.inr ℝ E F (g x)) =
      fun x => (f x, g x)) :=
  .of_forall (funext fun _ => Prod.ext (add_zero _) (zero_add _))

omit [Freq] in
private theorem join_pi [DecidableEq ι] (f : Hy (V n → ∀ j, W j)) :
    Ev ((∑ j, fun x => ContinuousLinearMap.single ℝ W j (f x j)) = f) := by
  apply Ev.of_forall
  intro
  funext x
  rw [Finset.sum_apply]
  exact Finset.univ_sum_single _

namespace Bundle

variable {f g : Hy (V n → E)}

theorem prodMk {g : Hy (V n → F)} (h : Bundle α p f) (k : Bundle α p g) :
    Bundle α p (fun x => (f x, g x)) :=
  ((h.map (.inl ℝ E F)).add (k.map (.inr ℝ E F))).congr (join_prod f g)

variable {f : Hy (V n → ∀ j, W j)}

theorem apply (h : Bundle α p f) (j : ι) : Bundle α p (fun x => f x j) :=
  h.map (.proj (φ := W) j)

theorem pi
    (h : ∀ j, Bundle α p (fun x => f x j)) : Bundle α p f := by
  classical
  exact (sum fun j _ => (h j).map (.single ℝ W j)).congr (join_pi f)

end Bundle

namespace CBundle

variable {f g : Hy (V 4 → E)}

theorem prodMk {g : Hy (V 4 → F)} (h : CBundle α p f) (k : CBundle α p g) :
    CBundle α p (fun x => (f x, g x)) :=
  ((h.map (.inl ℝ E F)).add (k.map (.inr ℝ E F))).congr (join_prod f g)

variable {f : Hy (V 4 → ∀ j, W j)}

theorem apply (h : CBundle α p f) (j : ι) : CBundle α p (fun x => f x j) :=
  h.map (.proj (φ := W) j)

theorem pi
    (h : ∀ j, CBundle α p (fun x => f x j)) : CBundle α p f := by
  classical
  exact (sum fun j _ => (h j).map (.single ℝ W j)).congr (join_pi f)

end CBundle

namespace Stamp

variable {f g : Hy (V n → E)}

theorem prodMk {g : Hy (V n → F)} (h : Stamp α p f A) (k : Stamp α p g A) :
    Stamp α p (fun x => (f x, g x)) A :=
  ((h.map (.inl ℝ E F)).add (k.map (.inr ℝ E F))).congr (join_prod f g)

variable {f : Hy (V n → ∀ j, W j)}

theorem apply (h : Stamp α p f A) (j : ι) : Stamp α p (fun x => f x j) A :=
  h.map (.proj (φ := W) j)

theorem pi (hp : Scale p) (hA : Tame A)
    (h : ∀ j, Stamp α p (fun x => f x j) A) : Stamp α p f A := by
  classical
  exact (sum hp hA fun j _ => (h j).map (.single ℝ W j)).congr (join_pi f)

end Stamp

namespace CStamp

variable {f g : Hy (V 4 → E)}

theorem prodMk {g : Hy (V 4 → F)} (h : CStamp α p f A) (k : CStamp α p g A) :
    CStamp α p (fun x => (f x, g x)) A :=
  ((h.map (.inl ℝ E F)).add (k.map (.inr ℝ E F))).congr (join_prod f g)

variable {f : Hy (V 4 → ∀ j, W j)}

theorem apply (h : CStamp α p f A) (j : ι) : CStamp α p (fun x => f x j) A :=
  h.map (.proj (φ := W) j)

theorem pi (hp : Scale p) (hA : Tame A)
    (h : ∀ j, CStamp α p (fun x => f x j) A) : CStamp α p f A := by
  classical
  exact (sum hp hA fun j _ => (h j).map (.single ℝ W j)).congr (join_pi f)

end CStamp

namespace Slip

variable {f g : Hy (V (n+1) → E)}

theorem prodMk {g : Hy (V (n+1) → F)} (h : Slip α p f A) (k : Slip α p g A) :
    Slip α p (fun x => (f x, g x)) A :=
  ((h.map (.inl ℝ E F)).add (k.map (.inr ℝ E F))).congr (join_prod f g)

variable {f : Hy (V (n+1) → ∀ j, W j)}

theorem apply (h : Slip α p f A) (j : ι) : Slip α p (fun x => f x j) A :=
  h.map (.proj (φ := W) j)

theorem pi (hp : Scale p) (hA : Tame A)
    (h : ∀ j, Slip α p (fun x => f x j) A) : Slip α p f A := by
  classical
  exact (sum hp hA fun j _ => (h j).map (.single ℝ W j)).congr (join_pi f)

end Slip

namespace CSlip

variable {f g : Hy (V 4 → E)}

theorem prodMk {g : Hy (V 4 → F)} (h : CSlip α p f A) (k : CSlip α p g A) :
    CSlip α p (fun x => (f x, g x)) A :=
  ((h.map (.inl ℝ E F)).add (k.map (.inr ℝ E F))).congr (join_prod f g)

variable {f : Hy (V 4 → ∀ j, W j)}

theorem apply (h : CSlip α p f A) (j : ι) : CSlip α p (fun x => f x j) A :=
  h.map (.proj (φ := W) j)

theorem pi (hp : Scale p) (hA : Tame A)
    (h : ∀ j, CSlip α p (fun x => f x j) A) : CSlip α p f A := by
  classical
  exact (sum hp hA fun j _ => (h j).map (.single ℝ W j)).congr (join_pi f)

end CSlip

end

/-! ## Cylinder costs via spots -/

namespace CSlip

variable {f : Hy (V 4 → E)}

theorem spot (h : CSlip α p f A) (j : Hy ℤ) : Slip α p (Cyl.spot j f) A :=
  ⟨h.scale, h.tame, h.bundle.spot j, h.slice j⟩

theorem of_spot (z : Ev (f 0 = 0)) (h : ∀ j : Hy ℤ, Slip α p (Cyl.spot j f) A) :
    CSlip α p f A :=
  ⟨(h 0).scale, (h 0).tame, .of_spot z fun j => (h j).bundle, fun j => (h j).slice⟩

end CSlip

namespace Tariff.CBill

variable {I : Hy Type} {ι : Type} [Fintype ι] {t : Tariff subpow I}
  {f : Family (I → V 4 → ι → ℂ)}

theorem spot (h : t.CBill α p f A) (j : Hy ℤ) :
    t.Bill α p (fun i => Cyl.spot j (f i)) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).spot j, h.cost j⟩

theorem of_spot (z : ∀ i : Family I, Ev (f i 0 = 0))
    (h : ∀ j : Hy ℤ, t.Bill α p (fun i => Cyl.spot j (f i)) A) :
    t.CBill α p f A :=
  ⟨(h 0).scale, (h 0).tame, fun i => .of_spot (z i) fun j => (h j).bundle i,
    fun j => (h j).cost⟩

end Tariff.CBill

open Cyl

section

omit [Freq]

theorem mask_bound {η : V n → ℝ} (h : Mask η) (x : Hy (V n)) : η x ≲[b] 1 := by
  obtain ⟨C, hC⟩ := h.annular.compact.exists_bound_of_continuous h.smooth.continuous
  have hu : Ev (|η x| ≤ C) := .of_forall (hC x)
  fgrow [hu]

open Filter Topology

theorem Pay.near_of_compact {X : Type*} [TopologicalSpace X] {s : Set X} {x : Hy X}
    (hs : IsCompact s) (hx : Ev (x ∈ s)) : ∃ a ∈ s, Near (𝓝 a) x :=
  isCompact_iff_ultrafilter_le_nhds.mp hs (ultra.map @x) (le_principal_iff.mpr hx)

private theorem exists_spotIn_ne {x : V n} (hx : x ≠ 0) :
    ∃ j : ℤ, spotIn (dy (-j) x) ≠ 0 := by
  simp only [spotIn_ne]
  by_contra! h
  simpa [h] using spot_partition hx

/-- Every point has a useful spot. -/
theorem exists_good_spot {x : Hy (V n)} (hx : Ev (x ≠ 0)) (b : Budget) :
    ∃ (j : Hy ℤ) (y : Hy (V n)), Ev (dy j y = x ∧ y ∈ spotBand) ∧ 1 ≲[b] spotIn y := by
  have hu : Ev (∃ j : ℤ, spotIn (dy (-j) x) ≠ 0) := hx.mono exists_spotIn_ne
  obtain ⟨j, hj⟩ := ev_exists.mp hu
  have hz : Ev (dy (-j) x ∈ spotBand) := hj.mono fun h => support_spotIn h
  obtain ⟨a, ha, hn⟩ := Pay.near_of_compact isCompact_spotBand hz
  obtain ⟨k, hk⟩ := exists_spotIn_ne ha.1
  let y : Hy (V n) := dy (-k) (dy (-j) x)
  let c := |spotIn (dy (-k) a)| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hk)
  have n' : Near (𝓝 |spotIn (dy (-k) a)|) |spotIn y| :=
    hn.map ((mask_spotIn.smooth.continuous.comp (tile_continuous_dy _)).abs.tendsto a)
  have e : Ev (c < |spotIn y|) := n' (lt_mem_nhds (half_lt_self (abs_pos.mpr hk)))
  refine ⟨j+k, y, e.mono fun he => ⟨?_, support_spotIn (abs_pos.mp (hc.trans he))⟩, ?_⟩
  · dsimp [y]
    rw [dy_add, dy_dy_neg, dy_dy_neg]
  · fgrow [e, hc]

theorem look_bound {η : V n → ℝ} (hη : Mask η)
    {f : Hy (V n → E)} (h : ∀ x : Hy (V n), ‖f x‖ ≲[b] A) (j : Hy ℤ) (y : Hy (V n)) :
    ‖look j η f y‖ ≲[b] A := by
  simpa only [look_apply, one_mul] using
    Pay.rsmul (mask_bound hη (wrap y)) (h (dy j (wrap y)))

theorem bound_of_spot {f : Hy (V n → E)} (z : Ev (f 0 = 0))
    (h : ∀ (j : Hy ℤ) (y : Hy (V n)), ‖spot j f y‖ ≲[b] A) (x : Hy (V n)) :
    ‖f x‖ ≲[b] A := by
  by_cases hx : Ev (x = 0)
  · have e : Ev (‖f x‖ = 0) := (hx.and z).mono fun he => by rw [he.1, he.2, norm_zero]
    fgrow [e]
  obtain ⟨j, y, hy, hm⟩ := exists_good_spot (ev_not.mpr hx) b
  have e : Ev (‖spot j f y‖ = |spotIn y| * ‖f x‖) := hy.mono fun he => by
    have hs : ‖y‖ < 1/2 := (spotBand_region he.2).2.trans (by norm_num)
    rw [spot, look_eq _ _ _ hs, he.1, norm_smul, Real.norm_eq_abs]
  fgrow [e, hm, h j y]

end

namespace CStamp

variable {f : Hy (V 4 → E)}

theorem spot (h : CStamp α p f A) (j : Hy ℤ) : Stamp α p (Cyl.spot j f) A :=
  ⟨h.scale, h.tame, h.bundle.spot j, look_bound mask_spotIn h.sup j⟩

theorem of_spot (z : Ev (f 0 = 0)) (h : ∀ j : Hy ℤ, Stamp α p (Cyl.spot j f) A) :
    CStamp α p f A :=
  ⟨(h 0).scale, (h 0).tame, .of_spot z (fun j => (h j).bundle),
    bound_of_spot z fun j => (h j).sup⟩

end CStamp

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
