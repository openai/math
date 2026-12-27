module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Spectator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Rig


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type} [Finite I]

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable [Length C] [Length.Complete C]
variable {V : Net (I → Pole) C} {o : I → ℝ} {c : ℝ}
variable {B D E : I → Pole} {i j : I} {P Q : Pole} {q : Seam}
variable {τ : ℝ} {r : Rig τ}

/-- Measured with the single-seam kernel condition. -/
structure Loaded (o : I → ℝ) (c : ℝ) (V : Net (I → Pole) C) : Prop
    extends Measured o c V where
  law : KLaw o c V

def wd (o : I → ℝ) (B : I → Pole) (i : I) := mass (B i) + o i

def coeff (o : I → ℝ) (c : ℝ) (B : I → Pole) (i j : I) :=
  c * rest o B {i,j}

theorem coeff_congr {o' : I → ℝ} (e : ∀ k, k ≠ i → k ≠ j → wd o B k = wd o' D k) :
    coeff o c B i j = coeff o' c D i j := by
  unfold coeff
  congr 1
  apply rest_congr
  intro k h; simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
  exact e k h.1 h.2

section
variable (o c B i j P)

theorem coeff_symm {I : Type} [Finite I] (o : I → ℝ) (c : ℝ) (B : I → Pole) (i j : I) :
    coeff o c B i j = coeff o c B j i :=
  by rw [coeff, coeff, Set.pair_comm]

theorem wd_lower {I : Type} [Finite I] (o : I → ℝ) (B : I → Pole) (i : I) (P : Pole) :
    wd o (lower B i P) i = wd o B i - mass P :=
  by rw [wd,wd,lower_self,width_sub]

theorem wd_lower_ne {I : Type} [Finite I] (o : I → ℝ) (B : I → Pole) (P : Pole)
    {i j} (h : i ≠ j) : wd o (lower B j P) i = wd o B i :=
  by rw [wd,wd,lower_ne _ _ _ h]

theorem coeff_lower : coeff o c (lower B i P) i j = coeff o c B i j :=
  coeff_congr (fun _ h _ => wd_lower_ne _ _ _ h)

theorem coeff_lower' : coeff o c (lower B j P) i j = coeff o c B i j :=
  coeff_congr (fun _ _ h => wd_lower_ne _ _ _ h)
end

theorem vol_coeff (h : i ≠ j) (wi : 0 ≤ wd o B i) (wj : 0 ≤ wd o B j) :
    c * vol o B = coeff o c B i j * (wd o B i * wd o B j) := by
  rw [vol_pair o B h,← mul_assoc]
  unfold wd at *
  rw [posPart_eq_self.mpr wi,posPart_eq_self.mpr wj]
  rfl

namespace Loaded

variable (l : Loaded o c V)
include l

theorem cnn (B i j) : 0 ≤ coeff o c B i j :=
  mul_nonneg l.toMeasured.nonneg (rest_nonneg ..)

theorem cost_le (h : i ≠ j) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    codim (query V B i j hp hq) ≤ coeff o c B i j * (mass P * mass Q) := by
  rw [codim,l.toMeasured.codim_query h]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (min_le_right ..) (min_le_right ..)
    (le_min (posPart_nonneg _) (map_nonneg mass hq)) (map_nonneg mass hp)) (l.cnn ..)

theorem cost_eq (h : i ≠ j) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (wi : mass P ≤ wd o B i) (wj : mass Q ≤ wd o B j) :
    codim (query V B i j hp hq) = coeff o c B i j * (mass P * mass Q) := by
  unfold wd at wi wj
  rw [codim,l.toMeasured.codim_query h,min_eq_right (wi.trans (le_posPart _)),
    min_eq_right (wj.trans (le_posPart _))]
  rfl

theorem full (h : i ≠ j) (hp : 0 ≤ q) (hn : q ∈ nulls Seam) :
    Full o c V (SeamTuple.pair i j q) :=
  KLaw.full l.law l.toMeasured h hp hn

theorem pullback (h : i ≠ j) (hp : 0 ≤ q) (hn : q ∈ nulls Seam) (g : B ≤ D) :
    pull (V.go g) (pairKernel V D i j q) = pairKernel V B i j q := by
  simpa only [seamKernel_pair _ _ h] using
    (l.full h hp hn).pullback l.toMeasured (SeamTuple.pair_nonneg _ _ hp) g

theorem cost (h : i ≠ j) (hp : 0 ≤ q) (hn : q ∈ nulls Seam)
    (wi : q.mu ≤ wd o B i) (wj : q.transpose.mu ≤ wd o B j) :
    codim (pairKernel V B i j q) =
      coeff o c B i j * (q.mu * wd o B j + (wd o B i - q.mu)*q.transpose.mu) := by
  classical
  let u := o - (SeamTuple.pair i j q).offset
  have ui : wd u B i = wd o B i - q.mu := by
    unfold wd u
    rw [Pi.sub_apply,SeamTuple.offset_pair h,_root_.ite_eq_left rfl,← add_sub_assoc]; rfl
  have uj : wd u B j = wd o B j - q.transpose.mu := by
    unfold wd u
    rw [Pi.sub_apply,SeamTuple.offset_pair h,_root_.ite_eq_right h.symm,_root_.ite_eq_left rfl,← add_sub_assoc]; rfl
  have e : coeff u c B i j = coeff o c B i j := by
    apply coeff_congr
    intro k a b
    rw [wd,wd,show u k = _ from Pi.sub_apply ..,SeamTuple.offset_pair h,_root_.ite_eq_right a,_root_.ite_eq_right b,sub_zero]
  have i0 : 0 ≤ q.mu := Profile.mu_nonneg hp
  have j0 : 0 ≤ q.transpose.mu :=
    Profile.mu_nonneg ((Profile.transpose_nonneg _).mpr hp)
  have wi' : 0 ≤ wd u B i := by rw [ui]; exact sub_nonneg.mpr wi
  have wj' : 0 ≤ wd u B j := by rw [uj]; exact sub_nonneg.mpr wj
  rw [codim,l.toMeasured.len_obj,← seamKernel_pair V B h q,l.full h hp hn B,
    vol_coeff h (i0.trans wi) (j0.trans wj), vol_coeff h wi' wj',ui,uj,e]
  ring

end Loaded

variable {a e : TimeCell} {s u v : ℝ}

lemma cell_nn (a : TimeCell) (hs : 0 ≤ s) : 0 ≤ s • a.pole :=
  smul_nonneg hs a.pole_nonneg

lemma cell_mass (a : TimeCell) (s : ℝ) : mass (s • a.pole) = s * a.mass := by simp

lemma cell_le (h : e.set ⊆ a.set) (hu : 0 ≤ u) (hv : u ≤ v) :
    u • e.pole ≤ v • a.pole := by
  refine (smul_le_smul_of_nonneg_left ?_ hu).trans
    (smul_le_smul_of_nonneg_right hv a.pole_nonneg)
  rintro (x|x)
  · simp
  rw [TimeCell.pole_inr,TimeCell.pole_inr]
  split
  · next hx => rw [_root_.ite_eq_left (h hx)]
  · split <;> norm_num

lemma cell_trim (h : e.set ⊆ a.set) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    Trims (s • a.pole) ((v+s) • e.pole) (v • e.pole) := by
  change _ ⊔ 0 = _
  ext (x|x)
  · simp
  simp only [Pole.sup_apply,Pole.zero_apply,Pole.sub_apply,Pole.smul_apply,
    TimeCell.pole_inr]
  split
  · next hx => simp [h hx,hv]
  · split <;> simp [hs]

lemma cell_off (h : Disjoint e.set a.set) (hs : 0 ≤ s) :
    Off (s • e.pole) (s • a.pole) := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [Off]
  · exact (Tick.pole_inf ⟨_,_,hs⟩ ⟨_,_,hs⟩).mpr h

namespace Rig.Band
variable (g : r.Band a) {d : ℝ}

def row (g : r.Band a) (V : Net (I → Pole) C) (B) (i j : I)
    (k : Fin g.n) (hu : 0 ≤ u) (hv : 0 ≤ v) : Subobject (V.obj B) :=
  query V B i j (cell_nn (g.src k) hu) (cell_nn (g.dst k) hv)

/-- Curved triangular condition on this band at depth d. -/
def triangles (g : r.Band a) (V : Net (I → Pole) C) (i j : I) (d : ℝ) (B) :
    Subobject (V.obj B) :=
  ⨅ k, ⨅ u, ⨅ v, ⨅ hu : 0 ≤ u, ⨅ hv : 0 ≤ v, ⨅ _ : u+v ≤ d, g.row V B i j k hu hv

lemma le_tri {C : Type*} [Category* C] {I : Type} [Finite I]
    [Abelian C] [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {B : I → Pole} {i j : I} {τ : ℝ} {r : Rig τ}
    {a : TimeCell} (g : r.Band a) {d : ℝ} {X} :
    X ≤ g.triangles V i j d B ↔
    ∀ k {u v} (hu : 0 ≤ u) (hv : 0 ≤ v), u+v ≤ d → X ≤ g.row V B i j k hu hv := by
  simp only [triangles,le_iInf_iff]

lemma tri_le (k) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ d) :
    g.triangles V i j d B ≤ g.row V B i j k hu hv :=
  g.le_tri.mp le_rfl k hu hv h

lemma contains (m : BoxLaw o V) (h : i ≠ j) (hd : d ≤ r.h) :
    pairKernel V B i j r.q ≤ g.triangles V i j d B :=
  g.le_tri.mpr fun k _ _ hu hv h1 =>
    m.le_query h r.q.continuous (g.covers k hu hv (h1.trans hd)) _ _

lemma cheap (l : Loaded o c V) (h : i ≠ j) :
    codim (g.triangles V i j r.b B) ≤ coeff o c B i j * (r.h * a.mass)^2 := by
  rw [sq, ← cell_mass]
  have nn := cell_nn a r.hpos.le
  refine (codim_anti ?_).trans (l.cost_le h nn nn)
  apply g.le_tri.mpr
  intro k u v hu hv huv
  exact query_anti V (cell_le (g.left k) hu (by linarith [r.bh]))
    (cell_le (g.right k) hv (by linarith [r.bh]))

lemma incoming (V : Net (I → Pole) C) (B i j) (hs : 0 ≤ s) :
    push (V.go (lower_le B i (cell_nn a hs))) (g.triangles V i j r.b _) ≤
      g.triangles V i j (r.b+s) B := by
  apply g.le_tri.mpr
  intro k u v hu hv huv
  rcases le_total u s with h|h
  · exact (push_le_image ..).trans
      ((cut_anti V (hq := cell_nn a hs) (cell_le (g.left k) hu h)).trans le_sup_left)
  · obtain ⟨u',hu',rfl⟩ : ∃ u', 0 ≤ u' ∧ u = s + u' :=
      ⟨u-s,sub_nonneg.mpr h,by ring⟩
    refine (push_mono _ (g.tri_le k hu' hv (by linarith))).trans ?_
    rw [row,row,query,query,push_sup,push_lower V B i (cell_nn a hs)]
    apply sup_le_sup
    · apply cut_anti
      rw [add_smul]
      exact add_le_add (cell_le (g.left k) hs le_rfl) le_rfl
    · exact (cut_go ..).push_le

lemma outgoing (m : BoxLaw o V) (h : i ≠ j) (hs : 0 ≤ s) :
    pull (V.go (lower_le B j (cell_nn a hs))) (g.triangles V i j (r.b+s) B) ≤
      g.triangles V i j r.b _ := by
  apply g.le_tri.mpr
  intro k u v hu hv huv
  refine (pull_mono _ (g.tri_le k hu (add_nonneg hv hs) (by linarith))).trans ?_
  apply le_of_eq
  apply m.pull_query_eq h <;> apply Trims.eq
  · rw [lower_ne _ _ _ h,sub_self]
    exact .zero (cell_nn _ hu)
  · rw [lower_self,sub_sub_cancel]
    exact cell_trim (g.right k) hs hv

/-- First stripe: the saving. -/
lemma stripe (l : Loaded o c V) (h : i ≠ j) (hs : 0 ≤ s)
    (wi : r.m ≤ wd o B i) (wj : s*a.mass ≤ wd o B j) :
    coeff o c B i j * ((1-τ)*r.m * (s*a.mass)) ≤
      codim (g.triangles V i j (r.b+s) B ⊔ cut V B j (cell_nn a hs)) := by
  let row' k := g.row V B i j k r.bpos.le hs
  have eq k : codim (row' k) =
      coeff o c B i j * (r.m * (s * (g.dst k).mass)) := by
    have w1 : mass (r.b • (g.src k).pole) ≤ wd o B i := by rw [cell_mass,g.fits]; exact wi
    have w2 : mass (s • (g.dst k).pole) ≤ wd o B j :=
      (mass.monotone' (cell_le (g.right k) hs le_rfl)).trans ((cell_mass ..).le.trans wj)
    unfold row' row
    rw [l.cost_eq h _ _ w1 w2,cell_mass,g.fits,cell_mass]
  have sum : ∑ k, codim (row' k) =
      coeff o c B i j * ((1-τ)*r.m * (s*a.mass)) := by
    simp_rw [eq, ← Finset.mul_sum,g.hits]
    ring
  rw [← sum]
  refine l.box.independent (i := j) (f := fun k => s • (g.dst k).pole)
    (fun k => cell_nn _ hs) (fun _ _ e => cell_off (g.apart e) hs) ?_
    (Z := row') (fun _ => le_sup_right) ?_
  · simp only [map_sum,cell_mass, ← Finset.mul_sum,g.hits]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left a.mass_pos.le (by linarith [r.pos])) hs).trans wj
  · exact fun k => sup_le (g.tri_le k r.bpos.le hs le_rfl)
      ((cut_anti V (cell_le (g.right k) hs le_rfl)).trans le_sup_right)

lemma charge (l : Loaded o c V) (h : i ≠ j) (hs : 0 ≤ s) (hd : r.b+s ≤ r.h)
    (wi : r.M ≤ wd o B i) (wj : r.M + s*a.mass ≤ wd o B j) :
    dirDist
      (push (V.go (lower_le B i (cell_nn a hs))) (g.triangles V i j r.b _))
      (pairKernel V B i j r.q ⊔
        push (V.go (lower_le B j (cell_nn a hs))) (g.triangles V i j r.b _)) ≤
      coeff o c B i j * (6*τ*r.m*(s*a.mass)) := by
  refine (dirDist_mono (g.incoming V B i j hs)
    (sup_le_sup le_rfl (push_mono _ (g.outgoing l.box h hs)))).trans ?_
  rw [dir_remainder _ (g.contains l.box h hd),
    l.pullback h r.nn r.nul]
  have nn := mul_nonneg hs a.mass_pos.le
  have charge := g.stripe l h hs (r.mM.trans wi)
    ((le_add_of_nonneg_left r.Mpos.le).trans wj)
  refine (sub_le_sub_left charge _).trans ?_
  rw [l.cost h r.nn r.nul (r.fst.trans wi)
      (r.snd.trans ((le_add_of_nonneg_right nn).trans wj)),
    l.cost h r.nn r.nul (r.fst.trans ?_) (r.snd.trans ?_)]
  · rw [wd_lower_ne _ _ _ h,wd_lower,coeff_lower',cell_mass,
      ← mul_sub,← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (l.cnn ..)
    linarith only [mul_le_mul_of_nonneg_right r.near nn]
  · rw [wd_lower_ne _ _ _ h]; exact wi
  · rw [wd_lower,cell_mass]; exact le_sub_iff_add_le.mpr wj

end Rig.Band
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
