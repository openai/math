module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Dip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.ReadTable
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spark
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Reading a fetch

Record a fetch on a positive source and target: pay ordinary Swatch cost.
Move it through readTable by testing membership after mark subtraction.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Studio Studio.Fabric Scale Filter

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


variable {A : Aura K} {I : ℕ → Type} {x : ℕ}
  {s t : HD I K} {p : HP I K}
  {s' t' : RowSeq I (Paint K)} {p' : RowSeq I (Pole K)}

lemma tableau_s (d : (A.hbed I).Drape x p s t) (hs : Draw s s') :
    A.Tableau s s' :=
  ⟨d.rect, ⟨fun _ => by simp [d.rect], d.high⟩,hs⟩

lemma rowDrape (d : (A.hbed I).Drape x p s t) (hs : Draw s s') (ht : Draw t t')
    (hp : Draw p p') :
    ∀ᶠ n in uf.f, ∀ i, A.bed.Drape x (p' n i) (s' n i) (t' n i) := by
  obtain ⟨q,e,dis⟩ := d.inc
  filter_upwards [(hs.snd.eq draw_zero).mp d.rect,
    (hs.high A.P A.b).mp (tableau_s d hs).high,
    ((hs.w A.P A.b x).eq hp.width).mp d.crit,
    (ht.eq (hs.add ((draw q).mark x))).mp e,
    ((hp.inf (draw q)).eq draw_zero).mp dis] with n rect hi crit e dis i
  exact ⟨rect i,(hi i).2,crit i,_,e i,dis i⟩

lemma drape_quarto {s t : Paint K} {p} (d : A.bed.Drape x p s t) :
    Quarto A.P A.b s :=
  ⟨d.rect, fun _ => by simp [d.rect], d.high⟩

private lemma fee {E : Point} {m : ℕ} {C} {F : Fabric E.R (Paint K)} {low}
    (w : PrintOK A.b E F.W m C low)
    (al : F.Aligned A.bed)
    {s t u : Paint K} {p} (d : A.bed.Drape x p s t)
    (qu : Quarto A.P A.b u) (ut : u ≤ t)
    {H : ℝ} (hH : 2 ≤ H) :
    Expense E (fun r => {y | y.val ∈ low u r}) (fun r => {y | y.val ∈ low s r})
      (dip F s t (mark x p) u) (H^C) (C * Raw.vol A.P A.b s / H) := by
  have qs := drape_quarto d
  have hC := zero_le_one.trans w.one_le
  have g : F.Readway s t (mark x p) :=
    al.readway rfl d
  refine ⟨Real.one_le_rpow (by linarith) hC, div_nonneg (mul_nonneg hC
      (w.radius qs).nonneg) (by linarith),
      fun r hr => Point.Force.h_le (fun v hv => ?_)⟩
  let f := dip F s t (mark x p) u
  have crit : Pole.width (Grid.whole {p}) = (A.P.bed A.b).w s x := by
    rw [Grid.whole,Finset.sum_singleton]; exact d.crit.symm
  refine (w.patch qs x (Grid.Apart.singleton d.nn) crit hr (f v).val
    (f v).property ?_ hH).imp ?_
  · intro p' mem
    rw [Finset.mem_singleton] at mem
    subst p'
    obtain ⟨q,e,dis⟩ := d.inc
    refine ⟨q,v.val,(inf_comm _ _).trans dis,?_⟩
    rw [← e]
    refine ⟨w.larger qu d.rect' ut hr hv,?_⟩
    rw [show f v = _ from dip_apply ut v]
    exact g.fetch_sub (F.Wup ut v)
  · intro r hr
    change (F.W s).subtype (f (r • v)) ∈ low s _
    rw [E.equivar_linearMap,E.equivar_linearMap]
    exact hr

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
variable {x : ℕ}

include h in
lemma dip_fee (pr : A.S.Primed) {C} (sane : A.dye.Sane C)
    (m : ℕ) [NeZero m] {s t u p} (d : A.bed.Drape x p s t)
    (qu : Quarto A.P A.b u) (ut : u ≤ t)
    {H : ℝ} (hH : 2 ≤ H) :
    Expense A.E (A.flareW m u) (A.flareW m s) (dip (A.canvas m) s t (mark x p) u)
      (H^C) (C * Raw.vol A.P A.b s / H) := by
  exact fee (h.flare sane m) (pr.loom _).toAligned d qu ut hH

variable {I : ℕ → Type} (q : QBatch I)
variable {s t u : HD I K} {s' t' u' : RowSeq I (Paint K)}

private lemma read_difference (hs : Draw s s') (hu : Draw u u')
    {d d'} (hd : Draw d d') (v : (A.ink.F I).W u) (w : (A.ink.F I).W s)
    (sub : v.val - w.val ∈ ((A.ink.F I).w d).space) :
    ∀ᶠ ω in A.T.env, ∀ i,
      (h.page q hu v ω i).val - (h.page q hs w ω i).val ∈
        ((A.canvas (mg _)).w (d' _ i)).space := by
  have g := (h.ink_ok.migrate_w d _).mpr sub
  let f := (A.ink.migrate I).f
  rw [map_sub, A.T.fleet_w _ hd, A.T.mem_lane] at g
  unfold Aura.StageLights.page
  filter_upwards [h.readTable_ambient q hu v, h.readTable_ambient q hs w, g,
    A.T.rep_sub (f v.val) (f w.val)] with ω e e' g sub i
  rw [e,e']
  rw [sub] at g
  exact g i


variable {p : HP I K} {p' : RowSeq I (Pole K)}

lemma read_dip (pr : A.S.Primed)
    (d : (A.hbed I).Drape x p s t)
    (r : (A.ink.F I).Readway s t (mark x p)) (ut : u ≤ t)
    (hs : Draw s s') (ht : Draw t t') (hu : Draw u u') (hp : Draw p p')
    (v : (A.ink.F I).W u) :
    A.T.flock (fun n i =>
        dip (A.canvas (mg n)) (s' n i) (t' n i) (mark x (p' n i)) (u' n i))
      (h.readTable q hu v) =
    h.readTable q hs (dip (A.ink.F I) s t (mark x p) u v) := by
  apply A.T.flock_eq
  have sub := read_difference h q hs hu (ht.sub (hp.mark x)) v _
    ((dip_iff r ut v _).mp rfl)
  filter_upwards [sub, A.T.eventually (rowDrape d hs ht hp),
    A.T.eventually ((hu.le ht).mp ut)] with ω sub d ut i
  exact (dip_iff ((pr.loom _).toAligned.readway rfl (d i)) (ut i) _ _).mpr (sub i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
