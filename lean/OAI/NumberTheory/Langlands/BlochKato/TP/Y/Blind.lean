module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Ternary
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Focus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Resonance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Act
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadPulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Price of blinding

TP Y7. Cost per marker to quiet all integer bins. Pay three-color extinction,
then pay only for tiny spectral gaps on columns for each bin and orientation.
Unlike manuscript, no need to quiet gaps between bins: switched
columns for individual bins can be compared when non-adjacent; use Y.Ternary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Label

variable {R U d α : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable (B : Budget R U)

/-- Budget sensor at zero context. -/
def dark : Subring B.Trunc where
  carrier := B.inside.box 0
  zero_mem' := zero_mem _
  add_mem' := add_mem
  neg_mem' := neg_mem
  one_mem' := B.inside.one_mem
  mul_mem' x y := by simpa only [add_zero] using! B.inside.mul_mem x y

lemma dark_panel [Fintype α] {y : Label B.Trunc α} (hy : Meas (dark B) y) :
    Panel B.inside (cell y) where
  complete := sum_cell _ (fun _ => Finset.mem_univ _)
  idem _ := cell_idem ..
  orth := cell_mul_of_ne _
  paid := hy

structure Vision : Prop where
  orth : B.Orth mid
  quiet {x : B.Trunc} : IsIdempotentElem x → x ∈ dark B →
    B.Below (1/2) x.val → x ∈ B.quiet

@[simps] def slit (δ : ℝ) (h : 0 ≤ δ) : Band where
  lo := 1/2
  hi := 1/2+δ
  lo_nonneg := by norm_num
  lo_le_hi := le_add_of_nonneg_right h
  hi_pos := by positivity

variable [Fintype d]

/-- A witness for separation of a subfamily `a` and a target family. -/
def Glare (B : Budget R U) (d : Type) [Fintype d] (y : Label B.Trunc α)
    (δ : ℝ) (top : U) (a : Finset α) (other : α → Prop) : Prop :=
  ∃ (b g : U) (_ : b ≤ top) (p : Matrix d d B.Trunc), ∃ s f,
    Lenses B.inside (cell y) p s f ∧
    (∀ i j, p i j - B.onTrunc.cut δ (p i j) ∈ B.inside.box g) ∧
    (∀ i ∈ a, f i ≤ b) ∧
    (∀ i, other i → B.inside.box (b - f i) = ⊥) ∧
    (∀ i, other i → B.inside.box (f i + (g ⊓ 0 + b)) = ⊥)

variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

lemma inside_stable (b : U) : E.Stable (B.inside.box b : Set B.Trunc) := by
  intro m x hx
  have h : x.val ∈ B.wire .unit b := ⟨x.val_mem,hx⟩
  exact ((B.wire_compact E .unit b).stable m h).2

lemma force_cut {I : Band} (hi : I.Pos) {b : U} {x : B.Trunc}
    (hx : x ∈ B.inside.box b) :
    E.Force (E.dime (B.wire I b)) (fun m => B.slice I (m • x).val = 0) :=
  (Point.Force.of_h (E := E) (A := (B.wire I b : Set R))
    (c := E.dime (B.wire I b)) (B := ({0} : Set R)) ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal (B.wire_finite E hi b)).ge
    (B.slice_mem_wire I (show x.val ∈ B.box b from hx))).imp fun m h => by
      rw [B.val_smul, B.equiv_slice E]
      exact h

variable [Fintype α] [IsOrderedAddMonoid U] [Stage E B.Trunc]
variable {B} {y : Label B.Trunc α} {δ : ℝ} {top : U}

theorem Glare.force_screen {a other} (g : Glare B d y δ top a other)
    (hy : Meas (dark B) y) (hδ : 0 ≤ δ) :
    E.Force (Fintype.card d * E.dime (B.wire (slit δ hδ) top))
      (fun m => Screens B.inside d (cell (act E m y)) a other) := by
  obtain ⟨b,g,hb,p,s,f,l,high,fee,neg,cl⟩ := g
  have hp := dark_panel B hy
  have h := Point.Force.pi fun j =>
    force_cut B E (show (slit δ hδ).Pos from one_half_pos)
      (B.inside.box_mono hb (l.paid hp fee j))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  refine h.imp fun m hm => ?_
  let φ := subst E B.Trunc m
  have hp' := dark_panel B (hy.act E (inside_stable B E 0) m)
  have eq : cell (act E m y) = φ ∘ cell y := funext (cell_act E m y)
  rw [eq] at hp' ⊢
  refine (l.map (B' := B.inside) φ (fun _ _ h => inside_stable B E _ m h)).screens
    hp' (δ := δ) ?_ fee ?_ neg cl
  · intro i j
    change m • p i j - B.onTrunc.cut δ (m • p i j) ∈ _
    rw [B.onTrunc.equiv_cut E, ← smul_sub]
    exact inside_stable B E _ m (high i j)
  · intro j
    rw [switch_map]
    exact Spectrum.Trunc.ext (sub_eq_zero.mp (hm j))

variable [IsReduced R]

theorem blind (hB : Vision B)
    (hy : Meas (dark B) y) (hδ : 0 ≤ δ)
    (f : α → ℤ) (s : Finset ℤ) (hf : ∀ i, f i ∈ s)
    (g : ∀ k ∈ s, ∀ u, Glare B d y δ top {a | f a = k}
      (fun a => Bins.farther u k (f a))) :
    E.Force (3 * E.dime (B.wire mid 0) +
      s.card * (2 * (Fintype.card d * E.dime (B.wire (slit δ hδ) top))))
      (fun m => B.Quiet (act E m (y.map f))) := by
  have t := Point.Force.pi fun i =>
    force_cut B E (show mid.Pos by change (0 : ℝ) < 1/4; norm_num)
      (b := 0) (((hy.map f).map third) i)
  have l := Point.Force.finset s fun k hk =>
    Point.Force.pi fun u => (g k hk u).force_screen E hy hδ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_ofNat] at t l
  refine (t.and l).imp fun m h => ?_
  have hy' := hy.act E (inside_stable B E 0) m
  rw [act_map]
  intro k
  apply hB.quiet (cell_idem ..) ((hy'.map f) k)
  exact ternary _ f (dark_panel _ hy') hB.orth
    (by rintro _ ⟨a,rfl⟩; exact h.2 _ (hf a))
    (fun i => by rw [← act_map, ← act_map, cell_act]; exact h.1 i) k

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
