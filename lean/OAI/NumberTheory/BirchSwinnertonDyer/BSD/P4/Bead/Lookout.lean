module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Evaluations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Port.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Evaluation

/-!
# Evaluation ports

A `Lookout` is an evaluation at a heightened pole.
The port sees sections and is split. We pass the movement rule
from fixed widths to the port by density on prefixes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P2 P5.Lie Proj.Hom P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

section

variable {R : Realization} (p : Nat.Primes)

/-- Real matrix of arithmetic arrow. -/
abbrev rm {X Y : Raw R.AQ} (f : X ⟶ Y) :
    Matrix Y.shape X.shape (End R.W.arch) := f.toReal.matrix

lemma rm_comp {X Y Z : Raw R.AQ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    rm (f ≫ g) = rm g * rm f := by
  unfold rm toReal
  rw [Functor.map_comp]
  rfl

lemma fit_rm {X Y : Raw R.AQ} (f : X ⟶ Y) : (R.lie p).Fit (rm f) := by
  have g : R.W.plotAQ.Good (Budget.basic (fun _ : Unit => 0))
      (m := fun _ => Y.shape) (n := fun _ => X.shape)
      (fun _ => f.matrix) := by
    refine .test (.const ..) (.const ..) fun r u v => ?_
    refine .cover (κ := Y.shape × X.shape) (fun k => {i | (u i,v i)=k})
      (fun i => ⟨_,rfl⟩) fun k => ?_
    exact (R.W.plotAQ_tame_const (fun _ => 0) _).congr fun i =>
      congrArg (fun x => f.matrix x.1 x.2) i.property.symm
  exact ((R.lie_goodAQ_iff p).mp g).1.2.2

variable {X Y Z : Raw R.A}

/-- Real matrix of integral arrow. -/
abbrev am (f : X ⟶ Y) : Matrix Y.shape X.shape (End R.W.arch) :=
  rm f.rational

lemma am_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    am (f ≫ g) = am g * am f := by
  unfold am rational
  rw [Functor.map_comp, rm_comp]

lemma am_id : am (𝟙 X) = X.real.proj := by
  unfold am rm rational toReal
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma am_add (f g : X ⟶ Y) : am (f+g) = am f + am g := by
  unfold am rm rational toReal
  rw [Functor.map_add, Functor.map_add]
  rfl

lemma am_zero : am (0 : X ⟶ Y) = 0 := by
  unfold am rm rational toReal
  rw [Functor.map_zero, Functor.map_zero]
  rfl

lemma fit_am (f : X ⟶ Y) : (R.lie p).Fit (am f) := fit_rm p f.rational

theorem Nice.am {I : Type} {u : I → ℝ} {X Y : I → Raw R.A} {f : ∀ i, X i ⟶ Y i}
    (h : Nice (.basic u) f) : (R.lie p).Tame u (fun i => am (f i)) :=
  ((R.lie_goodAQ_iff p).mp (R.W.plotAQ_good_aAQ_iff.mpr h)).1.2.2

end

variable {C : Context} (B : Bead C)

lemma runs_pc : Runs (.basic pc) id := by
  apply Moderate.scaled
  exact Poly.refl _

lemma runs_paced {I : Type} (u : I → ℝ) :
    Runs (.basic (paced u)) Prod.snd := by
  apply Moderate.scaled
  change Poly (paced u) (fun z => pc z.2)
  unfold paced; growth_bound

lemma runs_pc_succ : Runs (.basic pc) (fun j => j+1) := by
  apply Moderate.scaled
  change Poly pc (fun j => ell ((j+1:ℕ):ℝ))
  simp only [Nat.cast_add, Nat.cast_one]
  unfold pc; growth_bound

lemma msize_pane {j} (hj : Runs (.basic pc) j) (g : ℝ) :
    MSize pc (fun k => (B.paneObj g (j k)).shape) :=
  (B.nice_hike (h := g) hj hj).row

lemma EDecays.fades {R : Realization} {X Y : ℕ → Raw (End R.W.arch)}
    {f : ∀ j, X j ⟶ Y j} (h : EDecays f)
    (hx : MSize pc (fun j => (X j).shape))
    (hy : MSize pc (fun j => (Y j).shape)) (p : Nat.Primes) :
    (R.lie p).Fades (fun j => (f j).matrix) := by
  obtain ⟨δ,pos,hd⟩ := h
  exact ⟨_,pos,(R.lie_weight_entries p hy hx).mpr hd⟩

lemma width_at (P : Width) (h : ℝ) (ge : P infinity ≤ h) :
    ∃ Q ≥ P, Q infinity = h :=
  ⟨P + Finsupp.single infinity (h-P infinity),
    le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (sub_nonneg.mpr ge)), by simp⟩

structure Lookout (τ : ℕ) (h : ℝ) where
  small : Small τ
  high : B.roofS infinity ≤ h
  v : B.Evaluation τ h
  good : v.Good

namespace Lookout

variable {B} {τ : ℕ} {g h : ℝ}
variable (s : B.Lookout τ g) (t : B.Lookout τ h) (p : Nat.Primes)

local notation "Ω" => C.R.lie p

@[instance_reducible] def port : Port (C.R.lie p) (B.S τ).shape where
  slot j := (B.paneObj g j).shape
  pi j := am (B.paneCrop g (j+1) j)
  E j := (s.v.E j).matrix

lemma regular : (s.port p).Regular where
  tame := (C.R.lie_weight_entries p (.const _) (B.msize_pane runs_pc g)).mpr s.good.tame
  diff := s.good.diff.fades (B.msize_pane runs_pc_succ g) (.const _) p

lemma shows_expand {P} (hp : B.roofS ≤ P) (hg : P infinity = g) :
    (s.port p).Shows (fun j => am (B.expandS P g j)) (rm (B.restrictS P τ)) where
  tame := (B.nice_expandS hg runs_pc).am p
  pi j := (am_comp ..).symm.trans (congrArg am (B.expandS_crop hg (Nat.le_succ j)))
  tail := (s.good.scalar _ hp hg).fades (.const _) (.const _) p

lemma shows_pre {P} (hp : B.roofS ≤ P) (hg : P infinity = g)
    {X : Raw C.R.A} (f : X ⟶ B.wireSec P) :
    (s.port p).Shows (fun j => am (f ≫ B.expandS P g j))
      (rm (f.rational ≫ B.restrictS P τ)) := by
  rw [rm_comp, show (fun j => am (f ≫ B.expandS P g j)) =
    (fun j => am (B.expandS P g j) * am f) from funext fun _ => am_comp ..]
  exact (s.shows_expand p hp hg).pre (fit_am p f)

include s in
lemma width : ∃ P ≥ B.roofS, P infinity = g := width_at _ _ s.high

lemma split : ∃ x, (s.port p).Shows x ((B.S τ).real.proj) := by
  obtain ⟨P,hp,hg⟩ := s.width
  have H := s.shows_pre p hp hg (B.splitS P τ)
  have e : rm (𝟙 (B.S τ).rational) = (B.S τ).real.proj := by
    unfold rm toReal; rw [CategoryTheory.Functor.map_id]; rfl
  rw [B.split_restrict hp s.small,e] at H
  exact ⟨_,H⟩

lemma e_right (j) : (s.port p).E j * (B.paneObj g j).real.proj = (s.port p).E j :=
  (s.v.E j).right_matrix

lemma e_left (j) : (B.S τ).real.proj * (s.port p).E j = (s.port p).E j :=
  (s.v.E j).left_matrix

lemma fit_proj : (Ω).Fit (B.S τ).real.proj := by
  rw [← am_id]; exact fit_am p _

lemma left {d : Type} [Finite d] {x : ∀ j, Matrix ((s.port p).slot j) d (Ω).R}
    {X} (hx : (s.port p).Shows x X) : (B.S τ).real.proj * X = X := by
  refine sub_eq_zero.mp (Ops.Decay.const_eq_zero (O := Ω) ?_)
  refine ((hx.tail.tame_mul ((fit_proj p).tame pc)).sub hx.tail).congr ?_
  intro j
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, e_left, sub_sub_sub_cancel_right]

section

variable (m : B.steadyRing) {d : Width}
variable (ad : m.val.Admits (totalPole d)) (gap : d infinity ≤ h-g)

include ad gap t in
lemma paid {P} (hp : P infinity = g) :
    ∃ Q ≥ B.roofS, Q infinity = h ∧ B.Pays m.val P Q := by
  have le : (B.roofS ⊔ (P+d)) infinity ≤ h :=
    sup_le t.high (by rw [Finsupp.add_apply,hp]; linarith)
  obtain ⟨Q,ge,hq⟩ := width_at _ _ le
  refine ⟨Q, le_sup_left.trans ge, hq, ad.mono ?_⟩
  refine le_sub_comm.mp ?_
  rw [le_sub_iff_add_le, totalPole, ← Pole.uniform_add]
  exact Pole.uniform_le.mpr (le_sup_right.trans ge)

include ad gap in
lemma sees_hike (i) :
    ∃ X, (s.port p).Shows (fun j => am (B.hike g i j)) X ∧
      (t.port p).Shows
        (fun j => am (B.skim g h j (current m.val)) * am (B.hike g i j))
        (rm (B.enact m.val τ) * X) := by
  obtain ⟨P',hp',hg'⟩ := s.width
  obtain ⟨P,hp,hg,f,hf⟩ := B.hike_lift hg' i
  replace hp := hp'.trans hp
  obtain ⟨Q,hq,hh,pay⟩ := t.paid m ad gap hg
  simp only [hf]
  refine ⟨_, s.shows_pre p hp hg f, ?_⟩
  have e (j) : am (B.skim g h j (current m.val)) * am (f ≫ B.expandS P g j) =
      am ((f ≫ B.ride m.val P Q) ≫ B.expandS Q h j) := by
    rw [← am_comp, Category.assoc, B.expand_skim hg hh pay, Category.assoc]
  rw [funext e, ← rm_comp, Category.assoc,
    B.restrict_act hp hq s.small pay, ← Category.assoc]
  have H := t.shows_pre p hq hh (f ≫ B.ride m.val P Q)
  unfold rational at H; rw [Functor.map_comp] at H
  exact H

end

/-- Uniform tail bound on hiking families, specialized on the diagonal. -/
lemma diagonal {b : ℕ → Log.Shape}
    {x : ∀ i j, Matrix ((s.port p).slot j) (b i) (Ω).R}
    {X : ∀ i, Matrix (B.S τ).shape (b i) (Ω).R}
    (ht : (Ω).Tame (paced pc) (fun z => x z.1 z.2))
    (hx : ∀ i, (s.port p).Shows (x i) (X i)) :
    (Ω).Fades (fun j => X j - (s.port p).E j * x j j) := by
  have H := ((s.regular p).bounds ht hx).1
  have hu : Poly pc (fun i => paced pc (i,i)) := .add (.abs (.refl _)) (.refl _)
  exact (H.reindex (fun i => (i,i))).mono hu

lemma runs_first : Runs (.basic (paced pc)) Prod.fst := by
  apply Moderate.scaled
  change Poly (paced pc) (fun z => pc z.1)
  unfold paced; growth_bound

lemma poly_second : Poly (paced pc) (fun z => pc z.2) := by unfold paced; growth_bound

lemma rel_motion (m : B.steadyRing) {d : Width}
    (ad : m.val.Admits (totalPole d)) (gap : d infinity ≤ h-g) :
    (s.port p).Rel (t.port p)
      (fun j => am (B.skim g h j (current m.val))) (rm (B.enact m.val τ)) := by
  obtain ⟨P,_,hg⟩ := s.width
  obtain ⟨Q,_,hh,pay⟩ := t.paid m ad gap hg
  have ht := (B.nice_skim runs_pc (B.tidy_steady m pc) hg hh (fun _ => pay)).am p
  have hf := fit_rm p (B.enact m.val τ)
  refine Port.Rel.of_decay ht (fun j => ?_) hf ?_
  · exact (am_comp ..).symm.trans ((congrArg am
      (B.skim_crop (B.pays_skims hg hh pay) (Nat.le_succ j))).trans (am_comp ..))
  obtain ⟨X,hX⟩ := Classical.skolem.mp (s.sees_hike t p m ad gap)
  have he := (B.nice_hike (h := g) runs_first (runs_paced pc)).am p
  have d₁ := s.diagonal p (b := (s.port p).slot)
    (x := fun i j => am (B.hike g i j)) he (X := X) (fun i => (hX i).1)
  have d₂ := t.diagonal p (b := (s.port p).slot)
    (x := fun i j => am (B.skim g h j (current m.val)) * am (B.hike g i j))
    (((ht.reindex Prod.snd).mono poly_second).tmul he)
    (X := fun i => rm (B.enact m.val τ) * X i) (fun i => (hX i).2)
  refine (d₂.sub (d₁.tame_mul (hf.tame pc))).congr ?_
  intro j
  have e : am (B.skim g h j (current m.val)) * (B.paneObj g j).real.proj =
      am (B.skim g h j (current m.val)) :=
    (B.skim g h j (current m.val)).real.right_matrix
  rw [hike_self, am_id, e, e_right, Matrix.mul_sub, sub_sub_sub_cancel_left]

lemma rel_one (le : g ≤ h) :
    (s.port p).Rel (t.port p) (fun j => am (B.skim g h j 1))
      ((B.S τ).real.proj) := by
  have r := s.rel_motion t p 1 (d := 0) (by rw [totalPole, Pole.uniform_zero]; exact .one)
    (sub_nonneg.mpr le)
  have e : rm (B.enact (1:B.steadyRing).val τ) = (B.S τ).real.proj := by
    change rm (B.enact 1 τ) = _
    rw [B.act_one s.small]
    unfold rm toReal; rw [CategoryTheory.Functor.map_id]; rfl
  rw [e] at r
  exact r

lemma desc {k} (u : B.Lookout τ k) (le : h ≤ k)
    {f} (hf : B.Skims (h-g) f)
    (ht : (Ω).Tame pc (fun j => am (B.skim g h j f)))
    {d : Type} [Finite d] {x : ∀ j, Matrix ((s.port p).slot j) d (Ω).R}
    {X} (hx : (s.port p).Column x)
    (hX : (u.port p).Shows (fun j => am (B.skim g k j f) * x j) X) :
    (t.port p).Shows (fun j => am (B.skim g h j f) * x j) X := by
  have hcol : (t.port p).Column (fun j => am (B.skim g h j f) * x j) := by
    refine ⟨ht.tmul hx.tame, fun j => ?_⟩
    rw [show (t.port p).pi j = am (B.paneCrop h (j+1) j) from rfl]
    rw [← Matrix.mul_assoc, ← am_comp, B.skim_crop hf (Nat.le_succ _),
      am_comp, Matrix.mul_assoc]
    exact congrArg _ (hx.pi j)
  obtain ⟨Y,hY⟩ := (t.regular p).exists_shows hcol
  have e (j) : am (B.skim h k j 1) * (am (B.skim g h j f) * x j) =
      am (B.skim g k j f) * x j := by
    rw [← Matrix.mul_assoc, ← am_comp,
      ← B.skim_mul (.one (sub_nonneg.mpr le)) hf, one_mul]
  have hh := t.rel_one u p le hY
  rw [funext e, t.left p hY] at hh
  rw [hX.unique hh]
  exact hY

open Filter TopologicalSpace

theorem eventually (ht : Small τ) : ∀ᶠ k in atTop, Nonempty (B.Lookout τ k) := by
  filter_upwards [B.exists_evaluation τ ht, eventually_ge_atTop (B.roofS infinity)]
  rintro k ⟨v,hv⟩ ge
  exact ⟨ht,ge,v,hv⟩

lemma eventually_motion (m : B.steadyRing) : ∀ᶠ k in atTop, ∀ u : B.Lookout τ k,
    B.Skims (k-g) (current m.val) ∧
      (s.port p).Rel (u.port p)
        (fun j => am (B.skim g k j (current m.val))) (rm (B.enact m.val τ)) := by
  obtain ⟨d,ad⟩ := m.property.1
  filter_upwards [eventually_ge_atTop (d infinity + g)] with k ge u
  have gap : d infinity ≤ k-g := le_sub_iff_add_le.mpr ge
  obtain ⟨P,_,hg⟩ := s.width
  obtain ⟨Q,_,hh,pay⟩ := u.paid m ad gap hg
  exact ⟨B.pays_skims hg hh pay, s.rel_motion u p m ad gap⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Lookout
