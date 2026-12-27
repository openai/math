module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Triple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat Topology Filter

namespace RectModel.HasLawBelow
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
variable {w : RectModel L} {D : Pole × Pole} {r : ℝ} {p : Profile}

private lemma separate_one (h : w.HasLawBelow r D) (hp : Continuous p)
    {X Y Z : Pole} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hc : p.Covers X Y) (hd : Y ⊓ Z = 0)
    (hw : D.2.width ≤ Y.width + Z.width) :
    w.vanish D p ⊓ w.ly D Z ≤ w.lx D X := by
  have e : D.2.width ≤ (Y ⊔ Z).width := by
    rwa [show Y ⊔ Z = Y+Z by simpa [hd] using inf_add_sup Y Z,Pole.width_add]

  calc
    _ ≤ w.testOn D X Y ⊓ w.testOn D X Z :=
      inf_le_inf (h.vanish_le_testOn_proof hp hx hy hc) le_sup_right
    _ = _ := by
      rw [← h.testOn_sup_right hx hy hz,testOn_eq,
        h.ly_bot (le_sup_of_le_left hy) e,sup_bot_eq]

private lemma vertical_cost (h : w.HasLawBelow r D) (hp : Continuous p)
    {X Y : Pole} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : p.Covers X Y)
    {ε : ℝ} (he : p.mu - ε ≤ X.width) :
    dirDist (w.vanish D p) (w.ly D Y) ≤ r * Y.width * (D.1.width - p.mu + ε)⁺ := by
  have hle : w.vanish D p ≤ w.swap.testOn D.swap Y X := by
    rw [testOn_swap]; exact h.vanish_le_testOn_proof hp hx hy hc
  refine (dirDist_mono hle le_rfl).trans ((h.swap.testOn_dirDist hy hx).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (posPart_mono (show D.1.width - X.width ≤ _ by linarith only [he]))
    (mul_nonneg h.nonneg (Pole.width_nonneg hy))


private lemma global_eps (h : w.HasLawBelow r D)
    (hp0 : 0 ≤ p) (hp : p.Smooth) {ε : ℝ} (he : 0 < ε) :
    size (w.vanish D p) ≤
      r * ((D.1.width - p.mu + ε)⁺ * (D.2.width - p.nu + ε)⁺) := by
  obtain ⟨F,_,_,hd,_,hf⟩ := hp.thin' hp0 he
  obtain ⟨s,es,_,hs⟩ := TickRun.exists_thin_after F hd 0 (posPart_nonneg D.1.width)
  choose Y hy hcov hw _ using fun i => hf (s.tick i) (hs i).1.ge (hs i).2
  obtain ⟨G,_,_,hd,_,hg⟩ := hp.thin hp0 he
  obtain ⟨t,et,hdisj,ht⟩ := TickRun.thin_outside G hd
    (posPart_nonneg (D.2.width - p.nu + ε)) hy
  have hsep : w.vanish D p ⊓ w.ly D t.pole = ⊥ := by
    refine bot_unique ((h.le_lx_run (inf_le_of_left_le (w.vanish_le ..)) s ?_).trans_eq
      (h.lx_bot s.nonneg ((le_posPart _).trans_eq es.symm)))
    intro i
    apply h.separate_one hp.continuous (s.tick i).nonneg (hy i) t.nonneg (hcov i) (hdisj i)
    rw [hw,et]
    linarith only [le_posPart (p.nu - ε),le_posPart (D.2.width - p.nu + ε)]

  have hd := h.dirDist_ly_run (w.vanish_le D p) t
  rw [dirDist,hsep,size_bot,sub_zero] at hd
  refine hd.trans ?_
  calc
    _ ≤ ∑ j, r * (t.tick j).pole.width * (D.1.width - p.mu + ε)⁺ := by
      refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨X,hx,hc,e,_⟩ := hg (t.tick j) (ht j).1.ge (ht j).2
      exact h.vertical_cost hp.continuous hx (t.tick j).nonneg hc
        ((le_posPart _).trans_eq e.symm)
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,← t.width,et]; ring

public theorem vanish_upper_proof (h : w.HasLawBelow r D)
    (hp0 : 0 ≤ p) (hp : p.Smooth) :
    size (w.vanish D p) ≤ r * ((D.1.width - p.mu)⁺ * (D.2.width - p.nu)⁺) := by
  let f ε := r * ((D.1.width - p.mu + ε)⁺ * (D.2.width - p.nu + ε)⁺)
  have hc : Continuous f := by simp only [f,posPart_def]; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε in 𝓝[>] 0, size (w.vanish D p) ≤ f ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using h.global_eps hp0 hp hε
  simpa only [f,add_zero] using ge_of_tendsto ht he

end RectModel.HasLawBelow


private lemma thin_induction (F : Level) {δ : ℝ} (hd : 0 < δ)
    {P : Pole → Prop} (zero : P 0) (add : ∀ X Y, P X → P Y → P (X+Y))
    (tick : ∀ x : Tick, F ≤ x.cell.F → x.Thin δ → P x.pole)
    {A : Pole} (hn : 0 ≤ A) (ha : A.IsAnchor) : P A := by
  have nsmul (X) (hx : P X) (n : ℕ) : P (n • X) := by
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact add _ _ ih hx
  obtain ⟨s,rfl,h⟩ := ha.fine_run hn F hd
  refine Finset.sum_induction _ P add zero (fun i _ => ?_)
  obtain ⟨n,hn⟩ := exists_nat_gt ((s.tick i).depth/δ)
  have hp := (div_pos (s.tick i).pos hd).trans hn
  have ht : (n : ℝ)⁻¹ * (s.tick i).depth ≤ δ := by
    rw [inv_mul_le_iff₀ hp, ← div_le_iff₀ hd]
    exact hn.le
  have e := tick ((s.tick i).scale _ (inv_pos.mpr hp)) (h i).1 ⟨(h i).2,ht⟩
  simpa only [Tick.scale_pole,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hp.ne'] using nsmul _ e n


private lemma descent {D E : Pole × Pole} (f : Pole × Pole → ℝ) (r : ℝ)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ F δ, 0 < δ ∧
      ∀ x : Tick, F ≤ x.cell.F → x.Thin δ →
      ∀ G, D ≤ G - (x.pole,0) → G ≤ E →
        f G - f (G - (x.pole,0)) ≤ r * x.pole.width * ε)
    {X : Pole} (hx : 0 ≤ X) (ha : X.IsAnchor)
    {G} (hd : D ≤ G - (X,0)) (hg : G ≤ E) :
    f G ≤ f (G - (X,0)) := by
  suffices f G - f (G - (X,0)) ≤ r * X.width * 0 by simpa using this
  apply ge_of_tendsto (tendsto_const_nhds.mul
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨F,δ,hδ,h⟩ := thin ε he
  let P (Y : Pole) := 0 ≤ Y ∧ ∀ G, D ≤ G - (Y,0) → G ≤ E →
    f G - f (G - (Y,0)) ≤ r * Y.width * ε
  suffices P X from this.2 _ hd hg
  refine thin_induction F hδ ?_ ?_ (fun x h₁ h₂ => ⟨x.nonneg,h x h₁ h₂⟩) hx ha
  · exact ⟨le_rfl,fun G _ _ => by rw [show G - (0,0) = G from sub_zero G]; simp⟩

  rintro Y Z ⟨hy,hy'⟩ ⟨hz,hz'⟩
  refine ⟨add_nonneg hy hz,fun G hd hg => ?_⟩
  rw [show (Y+Z,(0 : Pole)) = (Y,0)+(Z,0) from Prod.ext rfl (add_zero _).symm,
    ← sub_sub] at hd ⊢
  rw [Pole.width_add,mul_add,add_mul]
  exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add
    (hy' _ (hd.trans (sub_le_self _ ⟨hz,le_rfl⟩)) hg)
    (hz' _ hd ((RectModel.HasLawBelow.dx hy).trans hg)))


namespace RectModel.HasLawBelow
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
variable {w : RectModel L} {D E G : Pole × Pole} {r : ℝ}
variable {P Q : Rx} {A B C : L} {X Y : Pole}

private lemma pin_test (h : w.HasLawBelow r G)
    (hp0 : 0 ≤ P) {p : Profile} (hp : p.Smooth) (hle : p ≤ P.seam)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : p.Covers X Y)
    (hb : B ≤ w.kernel G P) :
    B ⊔ w.lx G X ≤ w.testOn G X (Y ⊔ P.y) := by
  refine sup_le ?_ le_sup_left
  have hpy : 0 ≤ P.y := hp0.2.2
  rw [h.testOn_sup_right hx hy hpy]
  refine hb.trans (le_inf ?_ ?_)
  · exact (w.kernel_le_vanish _ _).trans ((w.vanish_antitone _ hle).trans
      (h.vanish_le_testOn_proof hp.continuous hx hy hc))
  have hm : w (G - P.pins) ≤ w.ly G P.y :=
    h.mono (sub_le_sub_left (show (0,P.y) ≤ P.pins from ⟨hp0.2.1,le_rfl⟩) _) (dy hpy)
  exact (w.kernel_le_pins _ _).trans (hm.trans le_sup_right)

/-- Thin bound for two prescriptions, independent of rectangle,
for thin ticks at sufficiently high level. -/
private lemma slot_cost
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Density)
    (hq0 : 0 ≤ Q) (hqp : Q.Pinned) (hq : Q.seam.Density)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F δ, 0 < δ ∧
      ∀ (x : Tick), F ≤ x.cell.F → x.Thin δ →
      ∀ {w : RectModel L} {r G} (_ : w.HasLawBelow r G) {B C}, B ≤ w.kernel G P → C ≤ w.kernel G Q →
        size ((B ⊔ w.lx G x.pole) ⊓ (C ⊔ w.lx G x.pole)) - size (w.lx G x.pole) ≤
          r * x.pole.width * (G.2.width - (P ⊔ Q).nu + ε)⁺ := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨p,p0,hp,hple,_,hpν⟩ := hp _ he
  obtain ⟨q,q0,hq,hqle,_,hqν⟩ := hq _ he
  obtain ⟨F,δ,hδ,ht⟩ := hp.thin_pair' hq p0 q0 he
  refine ⟨F,δ,hδ,?_⟩
  intro x hf hx' w r G h B C hb hc
  obtain ⟨Y,Z,hy,hz,hY,hZ,hm⟩ := ht x hf hx'
  have hx := x.nonneg
  let V := Y ⊔ P.y ⊔ (Z ⊔ Q.y)
  have hv : 0 ≤ V := le_sup_of_le_left (le_sup_of_le_left hy)
  have he : V = (P ⊔ Q).y + (Y ⊔ Z) := by
    have hn : 0 ≤ (P ⊔ Q).y := (show 0 ≤ P ⊔ Q from le_sup_of_le_left hp0).2.2
    rw [← (hY.right.sup hZ.right).sup_pin (hpp.sup hqp).y (le_sup_of_le_left hy) hn,Rx.y_sup]
    unfold V
    ac_rfl
  have hw : (P ⊔ Q).nu - ε ≤ V.width := by
    rw [he,Pole.width_add,Rx.nu,Rx.seam_sup]
    have e := congr_arg Profile.nu (inf_add_sup p q)
    have e' := congr_arg Profile.nu (inf_add_sup P.seam Q.seam)
    rw [Profile.nu_add, Profile.nu_add] at e e'
    linarith only [e,e',hpν,hqν,hm, Profile.nu_mono (inf_le_inf hple hqle)]

  have hle : (B ⊔ w.lx G x.pole) ⊓ (C ⊔ w.lx G x.pole) ≤ w.testOn G x.pole V := by
    unfold V
    rw [h.testOn_sup_right hx (le_sup_of_le_left hy) (le_sup_of_le_left hz)]
    exact inf_le_inf (h.pin_test hp0 hp hple hx hy hY hb)
      (h.pin_test hq0 hq hqle hx hz hZ hc)
  refine (sub_le_sub_right (size_mono hle) _).trans ?_
  rw [h.testOn_size hx hv]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left ..) h.nonneg)
    (posPart_mono (by linarith only [hw])) (posPart_nonneg _)
    (mul_nonneg h.nonneg (Pole.width_nonneg hx))


private def rho (w : RectModel L) (r : ℝ) (P : Rx) (A B C : L)
    (G : Pole × Pole) : ℝ :=
  tripleSize (A ⊓ w G) (B ⊓ w G) (C ⊓ w G) - size (A ⊓ w G) - r * P.B G

private lemma rho_x (h : w.HasLawBelow r E)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Density)
    (hq0 : 0 ≤ Q) (hqp : Q.Pinned) (hq : Q.seam.Density)
    (hw : (P ⊔ Q).Wide D)
    (hB : ∀ G, D ≤ G → G ≤ E → B ⊓ w G ≤ w.kernel G P)
    (hC : ∀ G, D ≤ G → G ≤ E → C ⊓ w G ≤ w.kernel G Q)
    (hx : 0 ≤ X) (ha : X.IsAnchor)
    (hd : D ≤ G - (X,0)) (hg : G ≤ E) :
    rho w r (P ⊔ Q) A B C G ≤ rho w r (P ⊔ Q) A B C (G - (X,0)) := by
  refine descent _ r ?_ hx ha hd hg
  intro ε he
  obtain ⟨F,δ,hδ,ht⟩ := slot_cost (L := L) hp0 hpp hp hq0 hqp hq he
  refine ⟨F,δ,hδ,fun x hf hx G hd hg => ?_⟩
  have hDG := hd.trans (dx x.nonneg)
  have cost := ht x hf hx (h.smaller hg) (hB G hDG hg) (hC G hDG hg)

  rw [posPart_eq_self.mpr (add_nonneg (sub_nonneg.mpr (hw.mono hDG).2.le) he.le)] at cost
  have slot := (tripleSize_loss_slot (A ⊓ w G) _ _ _).trans (add_le_add le_rfl cost)
  simp only [dirDist, inf_assoc, inf_eq_right.mpr ((h.smaller hg).lx_le x.nonneg)] at slot
  unfold lx at slot
  unfold rho
  rw [Rx.B_sub_x]
  linarith only [slot]

private lemma rho_swap (G : Pole × Pole) :
    rho w.swap r (P.transpose ⊔ Q.transpose) A B C G = rho w r (P ⊔ Q) A B C G.swap := by
  simp only [rho, ← Rx.transpose_sup,Rx.B_transpose,swap_apply]


public theorem loss_proof (h : w.HasLawBelow r E) (rise : AnchorRise D E)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Density)
    (hq0 : 0 ≤ Q) (hqp : Q.Pinned) (hq : Q.seam.Density)
    (hw : (P ⊔ Q).Wide D)
    {A B C : L} (ha : A ≤ w E) (hb : B ≤ w E) (hc : C ≤ w E)
    (hB : ∀ F, D ≤ F → F ≤ E → B ⊓ w F ≤ w.kernel F P)
    (hC : ∀ F, D ≤ F → F ≤ E → C ⊓ w F ≤ w.kernel F Q) :
    tripleSize A B C - size A - r * (P ⊔ Q).B E ≤
    tripleSize (A ⊓ w D) (B ⊓ w D) (C ⊓ w D) - size (A ⊓ w D) - r * (P ⊔ Q).B D := by
  suffices rho w r (P ⊔ Q) A B C E ≤ rho w r (P ⊔ Q) A B C D by
    simpa only [rho,inf_eq_left.mpr ha,inf_eq_left.mpr hb,inf_eq_left.mpr hc] using this
  let G := (D.1,E.2)
  have e : E - (E.1-D.1,0) = G := Prod.ext (sub_sub_cancel ..) (sub_zero _)
  have e' : G.swap - (E.2-D.2,0) = D.swap := Prod.ext (sub_sub_cancel ..) (sub_zero _)
  have hx : rho w r (P ⊔ Q) A B C E ≤ rho w r (P ⊔ Q) A B C G := by
    rw [← e]
    exact h.rho_x hp0 hpp hp hq0 hqp hq hw hB hC (sub_nonneg.mpr rise.le.1) rise.x
      (by rw [e]; exact ⟨le_rfl,rise.le.2⟩) le_rfl
  refine hx.trans ?_
  suffices rho w.swap r (P.transpose ⊔ Q.transpose) A B C G.swap ≤
      rho w.swap r (P.transpose ⊔ Q.transpose) A B C D.swap by
    simpa only [rho_swap,Prod.swap_swap] using this
  rw [← e']
  refine h.swap.rho_x (by simpa) hpp.transpose hp.transpose
    (by simpa) hqp.transpose hq.transpose (by simpa using hw.transpose)
    ?_ ?_ (sub_nonneg.mpr rise.le.2) rise.y e'.ge ⟨le_rfl,rise.le.1⟩
  · intro F hd he
    rw [kernel_swap,Rx.transpose_transpose]
    exact hB F.swap ⟨hd.2,hd.1⟩ ⟨he.2,he.1⟩
  intro F hd he
  rw [kernel_swap,Rx.transpose_transpose]
  exact hC F.swap ⟨hd.2,hd.1⟩ ⟨he.2,he.1⟩

variable {p : Profile}

public theorem single_gain_proof (h : w.HasLawBelow r E) (rise : AnchorRise D E)
    {A : L} (ha : A ≤ w E) (hp0 : 0 ≤ p) (hp : p.Density)
    (hpass : ∀ F, D ≤ F → F ≤ E → A ⊓ w F ≤ w.vanish F p)
    (hw : (Rx.ofSeam p).Wide D) :
    size A - r * (Rx.ofSeam p).B E ≤
    size (A ⊓ w D) - r * (Rx.ofSeam p).B D := by
  have hn : 0 ≤ Rx.ofSeam p := by simpa
  have hA : ∀ F, D ≤ F → F ≤ E → A ⊓ w F ≤ w.kernel F (Rx.ofSeam p) := by simpa using hpass
  simpa using h.loss_proof rise hn (by simp) hp hn (by simp) hp
    (by simpa) bot_le ha ha hA hA

end RectModel.HasLawBelow


public lemma AnchorRise.sub_pin_inf {D E A : Pole × Pole}
    (h : AnchorRise D E) (hn : 0 ≤ A) (hx : A.1.IsPin) (hy : A.2.IsPin) :
    (E - A) ⊓ D = D - A := by
  have hd := sub_nonneg.mpr h.le
  have e : (E-D) ⊔ A = A + (E-D) :=
    Prod.ext (h.x.sup_pin hx hd.1 hn.1) (h.y.sup_pin hy hd.2 hn.2)
  calc
    _ = E - ((E-D) ⊔ A) := by rw [sub_sup,sub_sub_cancel,inf_comm]
    _ = _ := by rw [e]; abel

namespace Rx

lemma sup_split_add {P Q : Rx} {l : Profile}
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hl : 0 ≤ l)
    (hd : P ⊓ Q = 0) (hql : Q.seam ⊓ l = 0) :
    (P + ofSeam l) ⊔ Q = P + ofSeam l + Q := by
  have h : Q ⊓ ofSeam l = 0 :=
    Rx.ext hql (inf_eq_right.mpr hq.2.1) (inf_eq_right.mpr hq.2.2)
  have he : (P + ofSeam l) ⊓ Q ≤ P := by
    have e : (P + Q) ⊓ (P + ofSeam l) = P := by rw [← add_inf,h,add_zero]
    exact (le_inf (inf_le_of_right_le (le_add_of_nonneg_left hp)) inf_le_left).trans_eq e

  have e : (P + ofSeam l) ⊓ Q = 0 :=
    le_antisymm ((le_inf he inf_le_right).trans_eq hd) (le_inf (add_nonneg hp (by simpa)) hq)
  simpa only [e,zero_add] using inf_add_sup (P + ofSeam l) Q

lemma tripleB_alt (P Q : Rx) (V : Pole) (L : Rx) (D) :
    P.tripleB Q V L D =
      (ofY V).B D + (P + L + Q).B D + (P.contact Q - (P+L).contact Q) := by
  rw [tripleB,B_add P Q,B_add (P+L) Q]; ring

end Rx

namespace RectModel.HasLawBelow
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
variable {w : RectModel L} {D E : Pole × Pole} {r : ℝ}
variable {P Q : Rx}

public lemma size_guard (h : w.HasLawBelow r D)
    {V : Pole} (hv : 0 ≤ V) (hw : (Rx.ofY V).Wide D) :
    size (w (D - (0,V))) = r * (Rx.ofY V).B D := by
  rw [Rx.Wide,Rx.mu_ofY,Rx.nu_ofY] at hw
  rw [h.size_xy le_rfl hv,Pole.width_zero,sub_zero,posPart_eq_self.mpr hw.1.le,
    posPart_eq_self.mpr (sub_nonneg.mpr hw.2.le),Rx.B_ofY]


public theorem triple_gain_proof (h : w.HasLawBelow r E) (rise : AnchorRise D E)
    {V : Pole} {l : Profile}
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Density)
    (hq0 : 0 ≤ Q) (hqp : Q.Pinned) (hq : Q.seam.Density)
    (hv : 0 ≤ V) (hvp : V.IsPin) (hd : P ⊓ Q = 0)
    (hl0 : 0 ≤ l) (hl : l.Density) (hql : Q.seam ⊓ l = 0)
    (hw : (P + Q + Rx.ofY V + Rx.ofSeam l).Wide D)
    {B C : L} (hb : B ≤ w E) (hc : C ≤ w E)
    (hB : ∀ F, D ≤ F → F ≤ E → B ⊓ w F ≤ w.kernel F (P + Rx.ofSeam l))
    (hC : ∀ F, D ≤ F → F ≤ E → C ⊓ w F ≤ w.kernel F Q) :
    tripleSize (w (E - (0,V))) B C - r * P.tripleB Q V (Rx.ofSeam l) E ≤
    tripleSize (w (D - (0,V))) (B ⊓ w D) (C ⊓ w D) - r * P.tripleB Q V (Rx.ofSeam l) D := by
  have hl' : 0 ≤ Rx.ofSeam l := by simpa
  have hwv : (Rx.ofY V).Wide D :=
    hw.of_le ((le_add_of_nonneg_left (add_nonneg hp0 hq0)).trans (le_add_of_nonneg_right hl'))
  have e := Rx.sup_split_add hp0 hq0 hl0 hd hql
  have hw' : ((P + Rx.ofSeam l) ⊔ Q).Wide D := by
    rw [e,add_right_comm]
    exact hw.of_le (add_le_add (le_add_of_nonneg_right (by simpa)) le_rfl)
  have ha := h.mono (dy hv) le_rfl
  have hh := h.loss_proof rise (add_nonneg hp0 hl')
    (hpp.add (by simp)) (hp.add hl)
    hq0 hqp hq hw' ha hb hc hB hC
  rw [e,h.meet (dy hv) rise.le,
    rise.sub_pin_inf (A := (0,V)) ⟨le_rfl,hv⟩ .zero hvp,
    h.size_guard hv (hwv.mono rise.le),(h.smaller rise.le).size_guard hv hwv] at hh
  rw [Rx.tripleB_alt,Rx.tripleB_alt]
  linarith only [hh]

end RectModel.HasLawBelow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
