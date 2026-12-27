module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Substitution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Charts

/-!
# Recovery of arcs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open Ports.Disk Exact P3 P3.Vol ArcCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} {q : B.Privacy}

section Entry

variable {X Y : ArcCat ⊤ S}
    {a : Entry (B := gBoard q ℂ) X.base Y.base}

/-- Arc recovering the entry. -/
structure Hit (f : X ⟶ Y)
    (a : Entry (B := gBoard q ℂ) X.base Y.base) : Prop where
  expands : Expands f a.coeff
  eval (z : ℂ) : (P3.PV.atPt z).map f = a.val z

private abbrev cl (d : Germ.Disk) : Closed := ⟨d.c, d.r, d.nonneg⟩

lemma Hit.plus {a : Entry (B := gBoard q ℂ) X.base X.base}
    {f : X ⟶ X} (h : Hit f a) : Hit (f + 𝟙 X) a.plusId := by
  constructor
  · intro d pos
    funext k
    erw [top_expands, Functor.map_add, CategoryTheory.Functor.map_id]
    change _ = a.coeff d k + _
    rw [← h.expands d pos]
    rfl
  · intro z
    rw [Functor.map_add, CategoryTheory.Functor.map_id, h.eval]
    rfl

variable {Z : ArcCat ⊤ S}
    {b : Entry (B := gBoard q ℂ) Y.base Z.base}
    {f : X ⟶ Y} {g : Y ⟶ Z}

private lemma Hit.comp (hf : Hit f a) (hg : Hit g b)
    (d : Germ.Disk) (pos : 0 < d.r) :
    (ArcCat.expands d (P3.PV.on_top _)).map (f ≫ g) =
      compose a b (cl d) := by
  funext n
  erw [CategoryTheory.Functor.map_comp, Formal.comp_apply, compose,
    ← hf.expands _ pos, ← hg.expands _ pos]

private lemma squared {W : ArcCat ⊤ S}
    {c : Entry (B := gBoard q ℂ) X.base W.base}
    {d : Entry (B := gBoard q ℂ) W.base Z.base}
    {h : X ⟶ W} {i : W ⟶ Z}
    (hf : Hit f a) (hg : Hit g b) (hh : Hit h c) (hi : Hit i d)
    (he : ∀ p : Closed, 0 < p.r → ∀ n, compose a b p n + compose c d p n = 0) :
    f ≫ g + h ≫ i = 0 := by
  refine expands_ext fun p _ hp => ?_
  erw [Functor.map_add, Functor.map_zero, hf.comp hg p hp, hh.comp hi p hp]
  exact funext (he _ hp)

end Entry

private def Recurrent {X Y : ℤ → ArcCat ⊤ S} (f : ∀ j, X j ⟶ Y j) : Prop :=
  (∀ j, Column (f j)) ∧
  ∀ d : Germ.Disk, 0 < d.r →
    ∃ p : Growth, ∀ t : ℝ, 0 ≤ t →
      ∑' j, ∑' k : ℕ, (k+1 : ℝ≥0∞) *
        ocost ((expands d (P3.PV.on_top d)).map (f j) k) (-t - 2 * Real.log (k+1)) ≤
          ENNReal.ofReal (p t)

private lemma batch (X Y : ℤ → ArcCat ⊤ S)
    {a : ∀ j, Entry (B := gBoard q ℂ) (X j).base (Y j).base} (h : Good a) :
    ∃ f : ∀ j, X j ⟶ Y j, Recurrent f ∧ ∀ j, Hit (f j) (a j) := by
  have single (j) (d : Germ.Disk) (pos : 0 < d.r) :
      Recurrence ((a j).coeff (cl d)) := by
    obtain ⟨m, hm⟩ := h.bound (cl d) pos
    refine ⟨(2 + Growth.id)^m, fun t ht =>
      le_trans ?_ ((hm t ht).trans (by simp [ht]))⟩
    apply le_trans _ (ENNReal.le_tsum j)
    exact ENNReal.tsum_le_tsum fun k => le_mul_of_one_le_left' (by simp)
  have ex (j) : ∃ f : X j ⟶ Y j, Hit f (a j) ∧ Column f := by
    obtain ⟨t, ht, he, hv⟩ :=
      ArcCat.exists_compatible (U := ⊤) (a j).val _ (fun d _ => single j d)
        (fun d _ => h.expands j (cl d))
    exact ⟨ht.fits.hom,
      ⟨fun d => he (disc d) (P3.PV.on_top _), fun z => hv ⟨z,trivial⟩⟩, ht.fits⟩
  choose f hf cf using ex
  refine ⟨f, ⟨cf, fun d pos => ?_⟩, hf⟩
  obtain ⟨m, hm⟩ := h.bound (cl d) pos
  refine ⟨(2 + Growth.id)^m, fun t ht => ?_⟩
  have e j : (expands d (P3.PV.on_top d)).map (f j) = (a j).coeff (cl d) :=
    (hf j).expands (cl d) pos
  simp_rw [e]
  exact (hm _ ht).trans (by simp [ht])

variable (F : Family (canvas q))

abbrev lane (j : ℤ) : ArcCat ⊤ S := .of ((canvas q).base (F.R j))

structure Lift where
  blocks : Paired.Blocks (lane F)
  isDiff : Paired.IsDiff blocks
  a (j) : Hit (blocks.a j) (F.a j)
  b (j) : Hit (blocks.b j) (F.b j)
  c (j) : Hit (blocks.c j) (F.c j)
  p (j) : Hit (blocks.p j) (F.p j)

namespace Lift

variable {F} (L : Lift F)

@[instance_reducible] def pair : P3.PV.plane S :=
  ⟨lane F, L.blocks, L.isDiff⟩

lemma cost_eq (z : ℂ) (t : ℝ) :
    P3.PV.totalCost L.pair z t = F.rows.jointCost z t := by
  refine tsum_congr fun j => ?_
  change ocost ((P3.PV.atPt _).map (L.blocks.p j - 𝟙 _)) _ = _
  erw [Functor.map_sub, CategoryTheory.Functor.map_id, (L.p j).eval]
  rfl

private lemma hyp (h : Hyp F) (hr : P3.PV.Recurrent L.pair) :
    P3.PV.Hyp L.pair := by
  obtain ⟨n,hn⟩ := h.growth
  refine ⟨hr, ⟨(2 + Growth.id)^n, fun z t ht => ?_⟩, ?_⟩
  · rw [cost_eq]
    exact (hn z t ht).trans (by simp [add_nonneg (norm_nonneg z) ht])
  obtain ⟨c,hc,m,hm⟩ := h.sector
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  refine ⟨b,hb,(2 + Growth.id)^max n m, fun z hz t ht => ?_⟩
  rw [cost_eq]
  have hb0 : 0 < b := zero_lt_one.trans hb
  have h0 : 0 ≤ z.re :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hz) hb0
  rcases h0.eq_or_lt with e|e
  · have : z = 0 := by
      rw [← e, mul_zero, abs_nonpos_iff] at hz
      exact Complex.ext e.symm hz
    subst z
    apply (hn 0 t ht).trans
    simp [ht]
    gcongr
    · linarith
    · simp
  · apply (hm z (hz.trans_lt (by gcongr)) t ht).trans
    simp [ht]
    gcongr
    · linarith
    · simp

end Lift

theorem lift_entries (fm : ∀ d : Closed, 0 < d.r → Formal F d)
    (ga : Good F.a) (gb : Good F.b) (gc : Good F.c) (gk : Good F.k) :
    ∃ L : Lift F, P3.PV.Recurrent L.pair := by
  obtain ⟨a,ra,ha⟩ := batch (lane F) (fun j => lane F (j+1)) ga
  obtain ⟨b,rb,hb⟩ := batch (lane F) (fun j => lane F (j+1+1)) gb
  obtain ⟨c,rc,hc⟩ := batch (lane F) (fun j => lane F (j+1)) gc
  obtain ⟨k,rk,hk⟩ := batch (lane F) (lane F) gk
  let A : Paired.Blocks (lane F) := ⟨a,b,c,fun j => k j + 𝟙 _⟩
  have hp (j) : Hit (A.p j) (F.p j) := (hk j).plus
  have d : Paired.IsDiff A :=
    { aa j := squared (ha j) (ha _) (hb _) (hp _) fun d pos => (fm d pos).aa j
      ab j := squared (ha j) (hb _) (hb _) (hc _) fun d pos => (fm d pos).ab j
      pa j := squared (hp j) (ha _) (hc _) (hp _) fun d pos => (fm d pos).pa j
      pb j := squared (hp j) (hb _) (hc _) (hc _) fun d pos => (fm d pos).pb j }
  let L : Lift F := ⟨A,d,ha,hb,hc,hp⟩
  refine ⟨L, ?_⟩
  have hr (t : Paired.Tag) : Recurrent (P3.PV.diff L.pair t) := by
    have e : L.pair.blocks - Paired.Blocks.basic L.pair.R = ⟨a,b,c,k⟩ := by
      ext <;> simp [L, Lift.pair, A]
    unfold P3.PV.diff
    rw [e]
    cases t <;> assumption
  exact ⟨fun t => (hr t).1, fun t => (hr t).2⟩

theorem lift (h : Hyp F) : ∃ L : Lift F, P3.PV.Hyp L.pair := by
  obtain ⟨L,hr⟩ := lift_entries F h.formal h.a h.b h.c h.k
  exact ⟨L,L.hyp h hr⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof
