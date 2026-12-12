module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy

/-!
# Crossing for tensor prices

Generalize the complex crossing decomposition in `Tensor.WireGeometry` to an arbitrary field.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open Filter Topology

variable (K : Type) [Field K]

abbrev W (X : Type) := wire X K
abbrev wl {S : Type} := @Layout.wire S
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

structure Cut (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K

variable {K}
def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def Works [Fintype R] [Fintype R'] (f : Cut K X Y R) (g : Cut K X Y R') :=
  tmul (W K X) (W K Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

variable (K)
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut K X Y R) (g : Cut K X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

theorem shifted (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2) :
    ∃ x y r r' : ℕ → ℝ,
      Tendsto x atTop (𝓝 t) ∧ Tendsto y atTop (𝓝 u) ∧
      Tendsto r atTop (𝓝 (Real.sqrt (t^2 + u^2 + δ))) ∧
      Tendsto r' atTop (𝓝 (Real.sqrt (t^2 + u^2 - δ))) ∧
      ∀ᶠ n in atTop, CutSizes K (x n) (y n) (r n) (r' n) n := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨⟨i,j⟩,a,b⟩
    by_cases he : a = b <;> by_cases he' : i = j <;>
      simpa [W, wire, Cut.eval, rev, Factors.entry, he, he'] using congrArg (Int.cast : ℤ → K) (hF i j a b).symm

theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he

/-! ## A charge calculus (compare TP) -/

variable {K} {S : Type} (P : Price K S)

def Charge [Finite X] (L : Layout S X) (T : X → K) (p : ℝ) : Prop :=
  P (Raw.of L T).obj ≤ p

section Calculus

variable [Finite X]
variable {L : Layout S X} {T : X → K} {M : Layout S Y} {U : Y → K} {p q : ℝ}

variable {P}

theorem Charge.res [Finite Y] (h : Charge P L T p) (hr : L.Res T M U) : Charge P M U p := by
  exact (P.res (Obj.res_obj.mpr hr)).trans h

theorem Charge.pull [Finite Y] (h : Charge P L T p) {f : Y → X} (hf : M.Local L f) :
    Charge P M (fun y => T (f y)) p :=
  h.res (Layout.res_pull _ hf)

theorem Charge.contract [Fintype Y] {V : X × Y → K} (h : Charge P (L.prod M) V p) :
    Charge P L (fun x => ∑ y, V (x,y)) p :=
  h.res (Layout.res_contract ..)

theorem Charge.mul {T' : X → K} (h : Charge P L T p) (k : Charge P L T' q) :
    Charge P L (fun x => T x * T' x) (p+q) := by
  apply Charge.pull (T := tmul T T') _ (L.local_id.prod L.local_id)
  exact (P.mul_le (Raw.of L T).obj (Raw.of L T').obj).trans (add_le_add h k)

theorem Charge.add [Finite S] {T' : X → K} (h : Charge P L T p) (k : Charge P L T' q) :
    Charge P L (T+T') (max p q + P.width id) := by
  -- Cf. proof of TensorPrice.Price.logPrice
  obtain ⟨j,b⟩ := P.summation L (fun b : Bool => if b then T else T') id (by simp)
  simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
  apply b.trans
  split
  · exact add_le_add_left (le_trans h (le_max_left ..)) _
  · exact add_le_add_left (le_trans k (le_max_right ..)) _

variable (P)

theorem wire_charge (a b : S) (X : Type) [Finite X] [Nonempty X] :
    Charge P (wl a b X) (W K X) (P.d a b * bits X) :=
  (P.edge ..).le

theorem at_charge {a : S} (h : L.At a T) : Charge P L T 0 := by
  exact (P.pure_cost _ h.pure).le

variable {P}

/-- Send an argument. -/
theorem Charge.send [Fintype Y] [Nonempty Y] {a b : S} {T : X × Y → K}
    (h : Charge P (L.prod (.atom b Y)) T p) {f : X → Y} (hf : L.At a f) :
    Charge P L (fun x => T (x,f x)) (p + P.d a b * bits Y) := by
  have hk : (L.prod (.atom b Y)).Local (wl a b Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  classical
  simpa [W, Tensor.wire] using (h.mul ((wire_charge P _ _ _).pull hk)).contract

end Calculus

section Cut

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem centered {I : Type} [Finite I] {L : Layout S I} (f : X → Y → R → K)
    {i : I → X} {j : I → Y} {r : I → R} {x y p : S}
    (hi : L.At x i) (hj : L.At y j) (hr : L.At p r) :
    Charge P L (fun a => f (i a) (j a) (r a)) (P.d x p * bits X + P.d y p * bits Y) := by
  have h : ((L.prod (.atom p Y)).prod (.atom p X)).At p
      (fun a => f a.2 a.1.2 (r a.1.1)) :=
    fun _ _ he => by dsimp only; rw [he.2 rfl, he.1.2 rfl, hr _ _ he.1.1]
  simpa only [zero_add] using
    ((at_charge P h).send (hi.pull (L.local_fst _))).send hj

@[expose] public def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'

theorem cut [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    Charge P ((wl x y X).prod (wl z w Y)) f.eval
      (cost P x y z w p p' (bits X) (bits Y) (bits R)) := by
  let L := ((wl x y X).prod (wl z w Y)).prod (.atom p R)
  have hr : L.At p Prod.snd := fun _ _ h => h.2 rfl
  have hl := centered P f.left (i := fun a : Quad X Y × R => a.1.1.1)
    (j := fun a => a.1.2.1) (x := x) (y := z) (L := L)
    (fun _ _ h => h.1.1.1 rfl) (fun _ _ h => h.1.2.1 rfl) hr
  have hh := centered P f.right (L := L.prod (.atom p' R))
    (i := fun a => a.1.1.1.2) (j := fun a => a.1.1.2.2) (r := Prod.snd)
    (x := y) (y := w) (p := p')
    (fun _ _ h => h.1.1.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl) (fun _ _ h => h.2 rfl)
  convert (hl.mul (hh.send hr)).contract using 1
  · rfl
  · unfold cost; ring

theorem cut_rev [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    Charge P ((wl x y X).prod (wl z w Y)) (f.eval ∘ rev)
      (cost P x y w z p p' (bits X) (bits Y) (bits R)) :=
  (cut P f x y w z _ _).pull (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)

end Cut

public theorem crossing [Finite S] (x y z w : S) (t u δ : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hl : -(t^2+u^2) < δ) (hr : δ < t^2+u^2)
    (p p' m m' : S) :
    t * P.d x y + u * P.d z w ≤
      max (cost P x y z w p p' t u (Real.sqrt (t^2+u^2+δ)))
          (cost P x y w z m m' t u (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨t',u',r,s,ht',hu',hr',hs,h⟩ := shifted K t u δ ht hu hl hr
  have cp (z w p p' : S) {v : ℝ} {v' : ℕ → ℝ} (hv : Tendsto v' atTop (𝓝 v)) :
      Tendsto (fun n => cost P x y z w p p' (t' n) (u' n) (v' n)) atTop
        (𝓝 (cost P x y z w p p' t u v)) :=
    ((ht'.mul_const _).add (hu'.mul_const _)).add (hv.mul_const _)
  rw [← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _))
    (((cp z w p p' hr').max (cp w z m m' hs)).add
      (tendsto_const_nhds.div_atTop (a := P.width id) tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
    hr'.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hl])),
    hs.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hr])), h]
    with n hn ha hb hc hd he
  obtain ⟨X,Y,R,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
  have := nonempty_of_bits_eq hn ha hX
  have := nonempty_of_bits_eq hn hb hY
  have := nonempty_of_bits_eq hn hc hR
  have := nonempty_of_bits_eq hn hd hR'
  have hq := (cut P f x y z w p p').add (cut_rev P g x y z w m m')
  rw [← hw] at hq
  change P ((Raw.edge K x y X).obj * (Raw.edge K z w Y).obj) ≤ _ at hq
  rw [P.mul (Raw.edge_ne K x y X) (Raw.edge_ne K z w Y), P.edge, P.edge, hX,hY,hR,hR'] at hq
  have hnp : 0 < (n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hnp
  rw [add_mul (max _ _), div_mul_cancel₀ _ hnp.ne', max_mul_of_nonneg _ _ hnp.le]
  convert hq using 1
  · ring
  · unfold cost; ring_nf

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
