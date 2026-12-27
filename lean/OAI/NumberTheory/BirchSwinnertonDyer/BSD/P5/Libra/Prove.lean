module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Lights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.See
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RankProof

/-! # Soundness of the arithmetic projections -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.CategoryTheory CategoryTheory P4

/-! ## Unary scalar rank (cf. Sep `JointProof` for multi-axis, thickness one) -/

section

open Log Bead
variable {C : Context} (B : Bead C)
local notation "H" => hub C
local notation "s" => B.toSpec

private lemma pruning (τ : ℕ) (t : (H).Probe) :
    Sense.Pruning (t.cuts (H).dial (box C s 1 τ).ps) ∅ (τ * B.leg.charge) := by
  change Sense.Pruning
    [(t.tw (H).dial).cut (LegTwist.legCut () ((H).beadFibre (hub_light C) s τ))] _ _
  rw [(H).tw_legCut]
  have e : Finset.univ.erase () = ∅ := by simp
  have g : 1 * (τ • B.leg).charge = τ * B.leg.charge := by simp
  rw [← e, ← g]
  exact .leg .nil (Finset.mem_univ _) _

private lemma unary_rank (τ : ℕ) :
    C.R.rankA.raw (𝟙 (B.S τ)) = τ * (B.leg.charge / C.R.b) := by
  let t : (H).Probe := Sonde.mk B.x ⟨2, Nat.prime_two⟩ 1
  refine (WX.Box.rank_full (tray_solid C s 1 τ) t one_ne_zero (pruning B τ t)
    ((boxRep C s 1 τ).change (VP.eval B.x))).trans ?_
  change (Fintype.card Unit : ℝ) * _ / _ ^ Fintype.card Unit = _
  simp [mul_div_assoc]

end

open Log P4.Spec P3.Vol BSDSpec.Libra
variable {C : Context}

private lemma sand_rank (B : Bead C) (τ : ℕ) :
    ((board C ℝ).rank (sand C (B.S τ)).arch).toReal =
      τ * ((Real.exp B.hi - Real.exp B.lo) / C.R.b) := by
  rw [← B.charge]
  exact (C.R.evalLat.obj (B.S τ)).arch.toReal_rank.trans
    ((C.R.rankA_proj _).symm.trans (unary_rank B τ))

/-! ## Page presentation from step coordinates -/

private abbrev ae (C : Context) :=
  Log.Raw.baseChange C.R.W.archAQ ⋙ Ban.evalRaw (RingHom.id _)

section

variable {X Y Z : Log.Raw C.R.A}

private def eval :
    (X.rational ⟶ Y.rational) →+ ((sand C X).arch ⟶ (sand C Y).arch) :=
  AddMonoidHom.mk' (fun f => (qDust C f).arch) fun f g => (ae C).map_add (f := f) (g := g)

private lemma eval_comp (f : X.rational ⟶ Y.rational) (g : Y.rational ⟶ Z.rational) :
    eval (f ≫ g) = eval f ≫ eval g :=
  (ae C).map_comp f g

private lemma eval_id (X : Log.Raw C.R.A) : eval (𝟙 X.rational) = 𝟙 _ :=
  (ae C).map_id X.rational

private lemma dust_arch (f : X ⟶ Y) : (dust C f).arch = eval f.rational := rfl

end

open Rect

section Presentation

variable (B : Bead C) (V : Primary)
local notation "t" => sill B
local notation "S" => Sill.span t V
local notation "D" => Backdrop.nominal C
local notation "K" => Backdrop.step D V B.scene B.slab

private abbrev asc {n} (h : (S).N ≤ n) :=
  (((t).rise V).onE ((t).high_lo V h) ((t).high_hi V h) ((t).allows V _)).rational
private abbrev push {m n} (h : (S).N ≤ m) (g : m ≤ n) :=
  (((t).wide V B.hi).inc ((t).high_hi V h) (width_mono g)).rational
private abbrev see {n} (h : (S).N ≤ n) :=
  (D).see V B.scene B.slab B.hi ((t).high_hi V h)

private lemma splits {n} (h : (S).N ≤ n) : Wide.Splits (asc B V h) (see B V h) :=
  (D).see_splits V B.here B.lt.le ((t).high_lo V h) ((t).high_hi V h)

private lemma push_see {m n} (h : (S).N ≤ m) (g : m ≤ n) :
    push B V h g ≫ see B V (h.trans g) = see B V h :=
  (D).inc_see V _ _ _ ((t).high_hi V h) (width_mono g)

variable (U : Log.Raw C.R.A) (ι : Type) [Fintype ι]
open scoped Classical

private lemma asc_arch {n} (h : (S).N ≤ n) :
    ((S).asc h).arch = eval (asc B V h) := dust_arch _
private lemma push_arch {m n} (h : (S).N ≤ m) (g : m ≤ n) :
    ((S).inc h g).arch = eval (push B V h g) := dust_arch _

private lemma showPresentation
    (v : ∀ {n}, (S).N ≤ n → ι →
      ((((t).wide V B.hi).E (width n)).rational ⟶ U.rational))
    (p : ι → (K ⟶ U.rational)) (s : ι → (U.rational ⟶ K))
    (sp : ∀ i j, s i ≫ p j = if i = j then 𝟙 _ else 0)
    (ps : ∑ i, p i ≫ s i = 𝟙 _)
    (fac : ∀ {n} (h : (S).N ≤ n) i, v h i = see B V h ≫ p i) :
    Presents S (sand C U) ι (fun h i => qDust C (v h i)) where
  kills h i := by
    rw [asc_arch]
    change eval (asc B V h) ≫ eval (v h i) = 0
    rw [← eval_comp, fac, (splits B V h).ses.zero_assoc, Limits.zero_comp, map_zero]
  compat h g i := by
    rw [push_arch]
    change eval (push B V h g) ≫ eval (v (h.trans g) i) = eval (v h i)
    rw [← eval_comp, fac, ← Category.assoc, push_see, ← fac]
  split h := by
    rw [asc_arch]
    obtain ⟨a⟩ := splits B V h
    refine ⟨qDust C a.r, fun i => qDust C (s i ≫ a.s), ?_, fun i j => ?_, ?_⟩
    · change eval (asc B V h) ≫ eval a.r = 𝟙 _
      rw [← eval_comp, a.i_r, eval_id]
    · change eval (s i ≫ a.s) ≫ eval (v h j) = if i = j then 𝟙 _ else 0
      rw [← eval_comp, fac, Category.assoc, a.s_p_assoc, sp]
      split
      · exact eval_id _
      · exact map_zero _
    · change eval a.r ≫ eval (asc B V h)
        + ∑ i, eval (v h i) ≫ eval (s i ≫ a.s) = 𝟙 _
      have k : ∑ i, v h i ≫ s i ≫ a.s = see B V h ≫ a.s :=
        calc
          _ = see B V h ≫ (∑ i, p i ≫ s i) ≫ a.s := by
            simp only [fac, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          _ = _ := by rw [ps, Category.id_comp]
      rw [← eval_comp, show (∑ i, eval (v h i) ≫ eval (s i ≫ a.s)) =
          ∑ i, eval (v h i ≫ s i ≫ a.s) from
          Finset.sum_congr rfl (fun _ _ => (eval_comp ..).symm),
        ← map_sum, k, ← map_add, a.total, eval_id]

end Presentation

variable (B : Bead C)

/-! ## Lamp -/

private lemma action {τ} (h : τ = 1 ∨ τ = 2) :
    ScalarAction (fun z => qDust C (B.alpha z τ)) where
  add x y := by
    change eval (B.alpha (x+y) τ) = eval (B.alpha x τ) + eval (B.alpha y τ)
    rw [B.alpha_add, map_add]
  one := by
    change eval (B.alpha 1 τ) = 𝟙 _
    rw [B.alpha_one h, eval_id]
  mul x y := by
    change eval (B.alpha (x*y) τ) = eval (B.alpha x τ) ≫ eval (B.alpha y τ)
    rw [B.alpha_mul, eval_comp]

private lemma presentation_lamp :
    Presents ((sill B).span double) (lamp B).B Unit (fun h _ => (lamp B).q h) := by
  have := B.stage_iso double height_double weight_double
  let e := (asIso (B.stageAt double 2 height_double)).symm ≪≫ coil B
  refine showPresentation B double (B.S 2) Unit (fun {n} _ _ => B.flame (width n))
    (fun _ => e.hom) (fun _ => e.inv) ?_ ?_ ?_
  · simp
  · simp
  · intro n h _
    have t := B.bill_stageAt double 2 height_double (width_nonneg n)
      ((sill B).high_hi double h)
    change _ = see B double h at t
    rw [← t, Category.assoc]
    unfold Bead.flame
    congr 1
    change _ = _ ≫ inv (B.stageAt ..) ≫ _
    rw [IsIso.hom_inv_id_assoc]

public theorem lamp_sound :
    (lamp B).Sound (sandstone C) ((Real.exp B.hi - Real.exp B.lo) / C.R.b) where
  splitB := sand_split C (B.S 2)
  splitL := sand_split C (B.S 1)
  rankB := (sand_rank B 2).trans (by norm_num)
  rankL := (sand_rank B 1).trans (by simp)
  actB := action B (.inr rfl)
  actL := action B (.inl rfl)
  equivariant z := by
    change eval (B.alpha z 2) ≫ eval B.shortS.rational =
      eval B.shortS.rational ≫ eval (B.alpha z)
    rw [← eval_comp, ← eval_comp, B.alpha_short]
  onto := by
    have h : B.liftS.rational ≫ B.shortS.rational = 𝟙 _ :=
      (B.layers.map C.Q).jp
    refine ⟨qDust C B.liftS.rational, ?_⟩
    change eval B.liftS.rational ≫ eval B.shortS.rational = 𝟙 _
    rw [← eval_comp, h, eval_id]
  presentation := presentation_lamp B

/-! ## Lyra -/

open Common

public theorem lyra_sound (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ Y.Lie) : (lyra B Y b).Sound := by
  classical
  obtain ⟨e, he⟩ := B.stage_proj Y.primary Y.height_primary
  let w := (rim B Y b).post e.symm
  refine showPresentation B Y.primary (B.S 1) ι (fun {n} _ => B.spark Y b (width n))
    w.row w.col w.col_row w.total ?_
  intro n h i
  have t := B.bill_stageAt Y.primary 1 Y.height_primary (width_nonneg n)
    ((sill B).high_hi Y.primary h)
  change _ = see B Y.primary h at t
  rw [← t]
  change _ = _ ≫ e.hom ≫ (rim B Y b).row i
  rw [Category.assoc, ← Category.assoc (B.stageAt ..), he]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
