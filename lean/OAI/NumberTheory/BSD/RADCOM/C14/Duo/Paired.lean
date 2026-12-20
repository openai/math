module

public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Advance
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Dictionary

/-! # Duo Advances from paired-cut theorem -/

namespace OAI.NumberTheory.BSD.RADCOM.C14.Duo
open Sheet Coh Cones Ob Real

lemma topCorner (B : Box) : (B.hi,B.h) ∈ B.cell.closed :=
  ⟨B.band.hi_mem_cc, B.h_nonneg, le_rfl⟩

lemma slack {B : Box} {s e k y : ℝ} (hk : 0 ≤ k) (hs : 0 < s)
    (h : ∀ t ∈ B.cell.closed, y + exp t.1 * s < e - k * t.2) :
    ∃ s' > s, ∀ t ∈ B.cell.closed, y + exp t.1 * s' ≤ e - k * t.2 := by
  let s' := (e - k * B.h - y) / exp B.hi
  have gt : s < s' := (lt_div_iff₀ (exp_pos _)).mpr (by linarith [h _ (topCorner B)])
  refine ⟨s',gt,fun t ht => ?_⟩
  have l := mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht.1.2) (hs.trans gt).le
  have eq : exp B.hi * s' = e - k * B.h - y := mul_div_cancel₀ _ (exp_pos _).ne'
  linarith! [mul_le_mul_of_nonneg_left ht.2.2 hk]

public theorem paired [BackAPI] [PairedThm.{0,1}] : Advance := by
  constructor
  intro W _ Λ _ _ d V H l y z _ hv hh link B w p sh m law a b ha _ hs hj hy hz g hg e k he hk small
  have coneEq := cone_dictionary hv link hs hj hg hh B w e k
  have val : (Test.const p.s e k).Valid B p.s := Test.valid_const (by exact fun _ h => h) hk
  have yz : ∀ i ∈ p.s, sh.a i = a ∧ sh.c (p.j i) = b := by
    rw [axes_forall hs]
    exact fun i => ⟨hy i, by rw [hj, hz]⟩
  have capEq i (hi : i ∈ p.s) : sh.cap p i = cap a b := by
    rw [Cones.Shape.cap, (yz i hi).1, (yz i hi).2]
  have kk : 0 ≤ k := (exp_pos _).le.trans hk
  have surplus (t : ℝ × ℝ) (ht : t ∈ B.cell.closed) :
      (Test.const p.s e k).price.surplus t ≤ e :=
    sub_le_self _ (mul_nonneg kk ht.2.1)
  constructor
  · intro r u v s hu hv' hs' ux margin U main lower
    obtain ⟨s',gt,margin'⟩ := slack kk hs' margin
    obtain ⟨R,rfl,rfl,rfl,rfl⟩ := grant link.y_inj B r u v
    have rep := law.paired.replacement val (fun i hi t ht => by
      rw [capEq i hi]; linarith only [surplus t ht, small t.1 ht.1, he])
      ((valid hs R.b R).mpr ⟨le_rfl,hu,hv'⟩)
      (by rw [Test.s_const, axes_forall hs]
          intro i; rw [hy]
          exact (ux i).trans (by linarith only [ha]))
      hs' gt (fun t ht => by rw [Test.s_const, axes_sum hs link.y_inj]; exact margin' t ht)
    rw [Test.s_const] at rep
    rw [← hv.raised_self, ← rect_tag hv link hs hj hg w R le_rfl]
    refine (perp_anti _ rep).trans ?_
    rw [perp_inf, coneEq]
    refine sup_le main ?_
    rw [Net.drop]
    refine (perp_infimum _ _ _).le ?_
    rintro v ⟨h0,h1,cost⟩
    rw [Net.vertical, vertical_dictionary hv link _ _ _ hs]
    rw [axes_forall hs] at h0 h1
    rw [axes_sum hs link.y_inj, Finset.sum_sub_distrib] at cost
    exact lower _ h0 h1 (by rw [add_comm]; exact le_sub_iff_add_le.mp cost)
  · intro S δ u hδ _ full tiny margin U lift
    have fee (t) (ht : t ∈ B.cc) :
        exp t * (∑ _i ∈ (Test.const p.s e k).s, δ) ≤ u := by
      rw [Test.s_const, axes_sum hs link.y_inj, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin]
      linarith only [tiny t ht, show 0 ≤ exp t * (d * δ) by positivity]
    have budget : Net.Budget sh B p (.const p.s e k) (fun _ => S) (fun _ => δ) := by
      refine ⟨fun _ _ => hδ.le, fun i hi t ht => ?_, fun i hi t ht => ?_, fun i hi t ht => ?_⟩
      · rw [(yz i hi).1, (yz i hi).2, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (exp_pos t)]
        linarith only [full t ht]
      · rw [capEq i hi]
        linarith only [margin t ht, fee t ht, small t ht, he]
      · rw [capEq i hi]
        linarith only [margin t.1 ht.1, fee t.1 ht.1, small t.1 ht.1, he, surplus t ht]
    rw [← coneEq]
    refine (perp_anti _ (law.paired.subdivision val budget)).trans ((perp_span ..).le ?_)
    rintro R ⟨validR, mem, eq, le⟩
    rw [Test.s_const, valid hs] at validR
    rw [Test.s_const, axes_forall hs] at mem eq
    rw [Test.s_const, rect_tag hv link hs hj hg w R validR.1,
      show R.y ∘ y = fun _ => δ from funext eq]
    refine lift _ _ _ validR.1 mem validR.2.2 ?_
    have bound := (le _ (topCorner R.b)).trans (add_le_add le_rfl (fee _
      (Band.cc_mono validR.1.1 R.b.band.hi_mem_cc)))
    rw [Test.s_const, axes_sum hs link.y_inj] at bound
    exact bound

end OAI.NumberTheory.BSD.RADCOM.C14.Duo
