module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Heights
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Axes
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI

/-!
# Pay less to raise coordinate digits in the presence of branch tests

The usable jet-overlap saving is clipped at depth log p. The price
estimate retains a spillover error; later this will be removed by
subdividing the path.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory OAI.NumberTheory.RankCircuits Spectrum Momentum Topology
open scoped RealInnerProductSpace

open NumberField OAI.NumberTheory.HeckeWeil Height

variable {S : Scene} (F : Frame S) (p : Nat.Primes)
  {K : Type} [Field K] [NumberField K]
  {α : Type} [Finite α] [Nonempty α]
  (σ : K →+* Cp p) (x : F.M) (f : α → 𝓞 K) (q : ℕ)
  (g h : Height F.M)

/-- Gross cost for any number of digits. -/
public lemma gross [DigitAPI] :
    Deal (axes F p x f q g) (axes F p x f q h)
      (Module.finrank ℚ K * q * h.gap g) := by
  have e : Module.finrank ℚ K * q * h.gap g =
      ∑ _i : Tile.I K, q * h.gap g := by simp [Tile.card_I,mul_assoc]
  rw [e, Deal, map_sum, axes, axes, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have w := (digitLaw F).pay x (entry p i f) q g.lic h.lic
  simp only [Height.pos_eq] at w
  exact (le_add_of_nonneg_left (token_nn _)).trans w

open Witt

def axisRow (i : Tile.I K) : Row p (𝓞 K) where
  k := q
  val z := Tile.coord K z i
  add _ _ := by simp

def axisRows : List (Row p (𝓞 K)) :=
  Finset.univ.toList.map (axisRow p q)

lemma axes_eq [Dusk.DigitAPI] :
    ask F x f (Folio.uniform (axisRows p q) g) = axes F p x f q g := by
  apply le_antisymm
  · rw [ask_le_iff]
    refine ⟨stamp_le_axes F p x f q g.lic, fun r hr => ?_⟩
    obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr'
    exact le_token_total (fun i => digit F x (entry p i f) q g) i
  · unfold axes
    refine sum_le_token fun i _ =>
      digit_le_ask F x f (r := (axisRow p q i, g)) (List.mem_map.mpr ⟨_,?_,rfl⟩)
    exact List.mem_map.mpr ⟨_,by simp,rfl⟩

variable {p} [RowAPI] [JetRowAPI] [IsGalois ℚ K]

lemma savings {a b : ℝ} (ha : 0 ≤ a) (e : a ≤ b) (hb : b ≤ Real.log p.val)
    (j : Rows p (𝓞 K)) (hj : j.ker = jet σ 0 q b) :
    let r : List (Row p (𝓞 K)) := axisRows p q
    let l := j ++ Rows.uniform r a
    Rows.len (l ++ Rows.uniform r b) - l.len ≤
      (Module.finrank ℚ K * q - q : ℝ) * (b-a)⁺ := by
  intro r
  have le : (Rows.uniform r b).ker ≤ (Rows.uniform r a).ker := by
    apply Rows.Covers.ker_le
    intro t ht
    obtain ⟨u, hu,rfl⟩ := List.mem_map.mp ht
    exact .inr ⟨b,List.mem_map.mpr ⟨_,hu,rfl⟩,e⟩
  have hrs (t) (ht : t ∈ r) : t.k ≤ q := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    exact le_rfl
  dsimp only
  rw [Rows.len, Rows.len, Rows.ker_append, Rows.ker_append, hj, inf_assoc,
    inf_eq_right.mpr le, posPart_eq_self.mpr (sub_nonneg.mpr e)]
  simpa only [max_eq_left ha,max_eq_left (ha.trans e)] using
    JetRowAPI.increment σ q r hrs e hb

variable [BranchAPI] [PayAPI] [Dusk.DigitAPI]

lemma save (e : ∀ u, g u ≤ h u) (cap : ∀ u, h u ≤ Real.log p.val) :
    Deal (branch F σ x f q h + axes F p x f q g) (axes F p x f q h)
      ((Module.finrank ℚ K * q - q : ℝ) * h.gap g) := by
  obtain ⟨rs,hr⟩ := exists_jet_rows σ q (Real.log p.val)
  let l := Folio.uniform rs h ++ Folio.uniform (axisRows p q) g
  let k := Folio.uniform (axisRows p (K:=K) q) h
  have il : l.OK := (Folio.OK_append ..).mpr ⟨.uniform _ h.lic,.uniform _ g.lic⟩
  have ik : k.OK := .uniform _ h.lic
  rw [(branchLaw F σ).conversion x f q h.lic rs (.of_forall fun u => hr _ (cap u)),
    ← axes_eq, ← axes_eq, ← ask_append]
  refine le_trans ((le_add_of_nonneg_left (token_nn _)).trans (PayAPI.pay F x f il ik))
    (add_le_add_right (cash_le_cash ?_) _)
  simp only [← Folio.eval_append]
  rw [gap_eq, ← integral_const_mul]
  refine integral_mono
    ((((Folio.OK_append ..).mpr ⟨il,ik⟩).len_integrable).sub il.len_integrable)
    ((int_gap _ _).const_mul _) ?_
  intro u
  simp only [l,Folio.eval_append,Folio.eval_uniform]
  exact savings σ q (g.nn _) (e _) (cap _) _ (hr _ (cap _))

public lemma discount (b : Height F.M) :
    Deal (axes F p x f q g + branch F σ x f q b) (axes F p x f q h)
      (rate (Module.finrank ℚ K * q - q) q (Real.log p.val) h g b) := by
  let a := b.low (h.cut (Real.log p.val))
  have ab (u) : a u ≤ b u := min_le_left ..
  have ah (u) : a u ≤ h u := (min_le_right ..).trans (min_le_left ..)
  have cap (u) : a u ≤ Real.log p.val :=
    (min_le_right ..).trans ((min_le_right ..).trans
      (posPart_eq_self.mpr (W.log_pos p).le).le)
  let src := axes F p x f q g + branch F σ x f q b
  have first : Deal src (axes F p x f q a) ((Module.finrank ℚ K * q - q : ℝ) * a.gap g) := by
    rw [← low_gap]
    refine (save F σ x f q (g.low a) a (fun _ => min_le_right ..) cap).before ?_
    rw [add_comm]
    exact add_le_add
      (axes_mono F p x f q (g.low a).lic g.lic
        (.of_forall fun _ => (min_le_left ..).trans (le_posPart _)))
      ((branchLaw F σ).mono x f q a.lic b.lic
        (.of_forall fun u => (ab u).trans (le_posPart _)))

  have help : axes F p x f q (g.up a) ≤ src + axes F p x f q a :=
    le_trans (axes_join F p x f q g.lic a.lic).symm.le
      (add_le_add_left (le_add_of_nonneg_right (token_nn _)) _)
  refine ((first.keep.after help).trans (gross F p x f q (g.up a) h)).more ?_
  rw [rate,rent, split_gap h g a ah]
  have tail : h.gap (g.up a) ≤ h.gap (g.up b) + h.spill (Real.log p.val) := cut_gap ..
  linarith only [mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg q)]

end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
