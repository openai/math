module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Extraction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Plateau
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ManyMeet

/-!
# Corner losslessness, decreasing differences and secant decay
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots
variable {ι : Type} {S : Space} {A : Slots G ι S}

namespace Corners
variable (c : A.Corners)
include c

lemma edge_right (m : Market A.number)
    (f d e) (B : A.Divisor) (he : B.deg < e) :
    A.corner f d e A.whole B = A.number f d e - A.number f d (e-B.deg) := by
  rw [← c.dual, c.edge _ _ _ _ he, m.dual, m.dual]

/-- Corner inequalities in the form for the scalar stair bound. -/
lemma stair (m : Market A.number) {f : Profile G} {b t d e : ℝ}
    (hf : f.Jordan) (hw : Wide A.number f b t)
    (hl : A.Lossless f b t) (hr : A.Lossless f.dual t b)
    (D B : A.Divisor) (hd : b + 2*D.deg < d) (he : t + 2*B.deg < e) :
    Stair A.number f d e D.deg B.deg (fun a u => A.corner f a u D B) := by
  have hd' : b < d := by linarith [D.nonneg]
  have he' : t < e := by linarith [B.nonneg]
  have hD : D.deg < d := by linarith [hw.left]
  have hB : B.deg < e := by linarith [hw.right]
  refine ⟨((m.wide_left hf hw).trans hd').le, ((m.wide_right hf hw).trans he').le,
    D.nonneg,B.nonneg,?_,?_,?_⟩
  · intro a u ha _
    rw [← c.edge _ _ _ _ (hD.trans ha)]
    exact c.le_edge (D.invariant _) (B.invariant _) f
  · intro a u ha hu
    have hh := c.climb hl hw.left hw.right B hd' ha (he.trans hu)
    rw [← c.edge_right m _ _ _ _ (hB.trans hu), ← c.edge_right m _ _ _ _ (hB.trans hu)]
    exact (hh.2 D (by linarith [D.nonneg])).2
  · intro u hu
    have hh := (c.climb hr hw.right hw.left D he' hu hd).2 B
      (by linarith [B.nonneg])
    simpa only [c.dual, c.edge _ _ _ _ hD] using hh.2

end Corners

variable [A.DivisorAlgebra]

lemma cell_eq_divisor (T : MP G ι) :
    A.cell T = ((A.slotDivisor T : A.Divisor) : Chart G ι → Cut S) := by
  funext P; rw [A.slotDivisor_apply]

lemma Corners.edge_cell (c : A.Corners) (f d e)
    (i : ι) (g : Profile G) (hd : g.mass < d) :
    A.corner f d e (A.cell (.single i g)) A.whole =
      A.number f d e - A.number f (d-g.mass) e := by
  rw [cell_eq_divisor, c.edge]
  · rw [A.deg_slotDivisor, MP.mass_single]
  · rwa [A.deg_slotDivisor, MP.mass_single]

namespace GainReady
variable [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]
  [A.DivisorLaws] [A.SecantLaws]
  (h : A.GainReady)
  {f : Profile G}
include h

lemma lossless (hf : f.Jordan) {b t : ℝ} (hw : Wide A.number f b t) :
    A.Lossless f b t := by
  intro B d e hd he
  have ht := hw.right
  have hb := hw.left
  by_contra hn
  -- Thin for a uniform slope.
  have hbad : ∃ᶠ i in cocountable, ∃ α : ℝ, 0 < α ∧ ∃ x : Profile G,
      x.mass < d-b ∧ α*x.mass < A.corner f d e (A.cell (.single i x)) B := by
    refine (not_eventually.mp hn).mono ?_
    intro i hi
    push Not at hi
    obtain ⟨x,hx,hi⟩ := hi
    have hi := (h.toCorners.nonneg (h.inv_cell d (.single i x)) (B.invariant e) f).lt_of_ne
      hi.symm
    exact ⟨_ , div_pos hi (sub_pos.mpr hd), x, hx,
      (mul_lt_mul_of_pos_left hx (div_pos hi (sub_pos.mpr hd))).trans_le
        (div_mul_cancel₀ _ (sub_pos.mpr hd).ne').le⟩
  obtain ⟨α,hα,hbad⟩ := Abundance.margin hbad
  obtain ⟨β,hβ,hβα⟩ := exists_between hα
  -- Target total slope strictly above edge bound.
  let z := A.number f b t / t
  have hz : 0 ≤ z := div_nonneg (h.market.nonneg ..) ht.le
  obtain ⟨w,hwz,hwb⟩ := exists_between (show z < b from (div_lt_iff₀ ht).mpr hw.lt)
  obtain ⟨γ,hγ,hγ'⟩ := exists_between ((div_lt_one (hz.trans_lt hwz)).mpr hwz)
  have hγ₀ := (div_nonneg hz (hz.trans hwz.le)).trans_lt hγ
  -- Micro test supplies slots with substantial high part.
  obtain ⟨p,hp,hp',hm⟩ := h.micro f hb hd (show 0 < e by linarith [B.nonneg])
    (B.invariant _) hα hβα hγ' (sub_pos.mpr hwb) (hbad.mono (by
      rintro i ⟨a,ha,x,hx,h⟩
      exact ⟨x,hx,(mul_le_mul_of_nonneg_right ha.le x.mass_nonneg).trans_lt h⟩))
  -- Extract high subdivisors inside B; after clipping a further common subdivisor J
  -- take the residual width t + J.deg.
  let t' := t + B.deg
  let s := {i | ∃ D : A.Divisor, D ≤ B ∧ β ≤ D.deg ∧
    ∃ g : Profile G, g.mass = p ∧ ∀ J : A.Divisor, J ≤ D →
      γ*p*J.deg ≤ A.corner f b (t+J.deg) (A.cell (.single i g)) J}
  have hs : s.Infinite := by
    apply Abundance.infinite
    refine hm.mono ?_
    rintro i ⟨g,hg,Q,hq,hsize⟩
    obtain ⟨D,hd,hd',hl⟩ := h.under (R := B)
      (show B.deg < t' by dsimp [t']; linarith)
      (show B.deg < e - t' by dsimp [t']; linarith)
      hq f b (.single i g) (γ*p)
    exact ⟨D,hd,hsize.le.trans hd',g,hg,
      fun J hj => hl J hj _ (by linarith) (by dsimp [t']; linarith)⟩
  have : Nonempty A.Divisor := ⟨0⟩
  have : Nonempty (Profile G) := ⟨0⟩
  choose! D hd hd' he using (fun i (hi : i ∈ s) => hi)
  choose! g hg hg' using he

  let n : ℕ := ⌊b/p⌋₊
  obtain ⟨S, hc, hs', J, hJ, hJ'⟩ := ManyMeet.exists_common
    (by exact Divisor.deg_zero) hs D hd hβ hd' n
  change 0 < J.deg at hJ
  have hmass : ∑ i ∈ S, (g i).mass ≤ b := by
    rw [Finset.sum_congr (g := fun _ => p) rfl (fun i hi => hg i (hs' hi)),
      Finset.sum_const, hc, nsmul_eq_mul]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hb.le hp.le))
  have hfloor : w ≤ (n : ℝ)*p := by
    have hn : b < (n+1 : ℝ)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    linarith
  have hlow : z*J.deg < A.corner f b (t+J.deg) A.whole J :=
    calc
      _ < (γ*w)*J.deg := mul_lt_mul_of_pos_right ((div_lt_iff₀ (hz.trans_lt hwz)).mp hγ) hJ
      _ ≤ (γ*(n*p))*J.deg := by gcongr
      _ = ∑ _i ∈ S, γ*p*J.deg := by rw [Finset.sum_const, hc, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ S, A.corner f b (t+J.deg) (A.cell (.single i (g i))) J :=
        Finset.sum_le_sum fun i hi => hg' i (hs' hi) J (hJ' i hi)
      _ ≤ _ := h.budget (J.invariant _) f b S g hmass
  apply hlow.not_ge
  rw [h.toCorners.edge_right h.market _ _ _ _ (by linarith), add_sub_cancel_right]
  have hu := h.market.slope_base hf.dual b ht le_rfl
    (show t ≤ t + J.deg by linarith)
  simpa only [h.market.dual, add_sub_cancel_left] using hu

variable [Uncountable ι]

lemma drops (hf : f.Jordan) : Drops A.number f := by
  apply h.market.drops_of_thin
  intro b t d d' e y hw hd hd' hy he
  obtain ⟨g,-,hg⟩ := exists_jordan_mass (G := G) hy.le
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let B := A.slotDivisor (.single i g)
  have hb : B.deg = y := by rw [A.deg_slotDivisor, MP.mass_single, hg]
  rw [← hb] at he hy ⊢
  have hc := (h.climb (h.lossless hf hw) hw.left hw.right B hd hd' he).1
  have he' : B.deg < e := by linarith [hw.right]
  simpa only [h.toCorners.edge_right h.market _ _ _ _ he'] using hc

open scoped Abundance

lemma no_plateau (hf : f.Jordan) {a d t L U : ℝ} (r : Plateau A.number f a d t L U) :
    False := by
  have hlu : L ≤ U := by
    obtain ⟨hl,hu⟩ := r.bounds le_rfl r.lt le_rfl le_rfl
    exact le_of_mul_le_mul_right (hl.trans hu) (sub_pos.mpr r.lt)
  obtain ⟨b,hab,hbd⟩ := exists_between r.lt
  let v := f.mass + (U-L)
  have hv : 0 ≤ v := add_nonneg f.mass_nonneg (sub_nonneg.mpr hlu)
  obtain ⟨α,hvα,hα⟩ := exists_between (show v < L by dsimp [v]; linarith [r.stubborn])
  obtain ⟨β,hvβ,hβα⟩ := exists_between hvα
  have hβ := hv.trans_lt hvβ
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (max_lt ((div_lt_one hβ).mpr hvβ)
    (show (1/2 : ℝ) < 1 by norm_num))
  rw [max_lt_iff, div_lt_iff₀ hβ] at hγ
  have hγ₀ : 0 < γ := by linarith
  have ha := r.wide.left
  have ht := r.wide.right
  have hu := (f.mass_nonneg.trans r.high.le).trans hlu
  obtain ⟨u,hu'⟩ := exists_gt (t + 4*U)
  obtain ⟨e,he⟩ := exists_gt (2*u)
  -- All epochs have slots with high slope by the plateau.
  have hb := ha.trans hab
  have hte : t ≤ e := by linarith
  have htu : t ≤ u := by linarith
  have hm := h.micro f hb hbd (ht.trans_le hte) (h.inv_whole _)
    (hv.trans_lt hvα) hβα hγ' (half_pos (sub_pos.mpr hab))
  have hfr : ∃ᶠ i in cocountable, ∃ x : Profile G, x.mass < d-b ∧
      α*x.mass < A.corner f d e (A.cell (.single i x)) A.whole := by
    obtain ⟨s,hs,hdb⟩ := exists_between (sub_pos.mpr hbd)
    obtain ⟨x,-,hx⟩ := exists_jordan_mass (G := G) hs.le
    subst s
    apply Eventually.frequently
    apply Eventually.of_forall
    intro i
    refine ⟨x,hdb,?_⟩
    rw [h.toCorners.edge_cell _ _ _ _ _ (by linarith)]
    apply (mul_lt_mul_of_pos_right hα hs).trans_le
    have hl := (r.bounds (show a ≤ d-x.mass by linarith) (by linarith) le_rfl hte).1
    simpa only [sub_sub_cancel] using hl
  obtain ⟨p,hp,hp',hm⟩ := hm hfr
  obtain ⟨i,g,hg,P,hP,hP'⟩ := hm.exists
  let T : MP G ι := Finsupp.single i g
  have hpb : p < b := by linarith
  have hap : a ≤ b-p := by linarith
  have bounds (y : ℝ) (hy : u ≤ y) :
      L*p ≤ A.number f b y - A.number f (b-p) y ∧
      A.number f b y - A.number f (b-p) y ≤ U*p := by
    simpa only [sub_sub_cancel] using
      r.bounds hap (sub_lt_self _ hp) hbd.le (htu.trans hy)
  -- At the smaller width even a larger seed is small by slope upper bound.
  obtain ⟨Q,hQ⟩ := h.chart u
  let K := A.seedlings (A.gain f b T) (p/2) A.whole
  have hK : (A.obj Q).size (K Q) ≤ 2*U := by
    obtain ⟨_,s⟩ := h.toProbeLaws.var (h.probe_gain f b T)
    have hk := s.seed_invariant (h.inv_whole u) (p/2)
    have hh := (s.viable Q).high_seed (p/2) ((h.inv_whole u).has hQ)
    have hl := (h.corner_lower hk hQ hh).trans
      (h.le_edge (h.inv_cell _ _) hk _)
    change (p/2)*(A.obj Q).size (K Q) ≤ _ at hl
    rw [h.toCorners.edge_cell f b u i g (hg.trans_lt hpb), hg] at hl
    exact le_of_mul_le_mul_left (hl.trans ((bounds u le_rfl).2.trans_eq (by ring))) (half_pos hp)
  -- Extract and apply corner bounds.
  have hl : p/2 < γ*p := by linarith [mul_lt_mul_of_pos_right hγ.2 hp]
  obtain ⟨B,hB,hB',hc⟩ := h.free hQ (hP.symm ▸ he : 2*u < P.width) hl
    (hK.trans_lt (show 2*U < u by linarith))
  let D := A.slotDivisor T
  have hD : D.deg = p := by rw [A.deg_slotDivisor, MP.mass_single, hg]
  have hw := r.wide
  have stair := h.toCorners.stair h.market hf hw (h.lossless hf hw)
    (h.lossless hf.dual (h.market.wide_dual hw)) D B
    (show a + 2*D.deg < b by linarith)
    (show t + 2*B.deg < u by linarith only [hu', hB'.trans hK])
  rw [hD] at stair
  have hbound := h.market.stair_bound hf stair (fun y hy => (bounds y hy.le).1)
  rw [cell_eq_divisor] at hc
  have hlt : v*p < γ*p*B.deg := by
    rw [mul_right_comm γ]
    exact mul_lt_mul_of_pos_right
      (hγ.1.trans (mul_lt_mul_of_pos_left (hP'.trans_le hB) hγ₀)) hp
  dsimp [v] at hlt
  linarith only [hlt, hc.trans hbound, (bounds u le_rfl).2]

lemma tail : Tail A.number :=
  h.market.tail_of_no_plateau (fun _ hf => h.drops hf)
    (fun _ hf _ _ _ _ _ => h.no_plateau hf)

end GainReady
end Slots

lemma GainTheory.tailTheory [Zoom] [ZoomGeometry] [DivisorTheory] [SecantTheory]
    [GainTheory] : TailTheory := by
  constructor
  intros
  rename_i h
  let := h.divisorAlgebra
  exact h.gainReady.tail

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
