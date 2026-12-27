module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Desk.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Corner

/-!
# Finite residual models at precision

We apply the precision feasible-body theorem to the finite matrix from
`Desk`, then apply the corner compression theorem.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Desk

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive SharedCat FM
open Motion P3 P3.Vol Precision Germ


section
variable {C : Type*} [Category C] [Abelian C] {D A B : C}

private theorem split (p : D ⟶ A) (q : D ⟶ B) (u : A ⟶ D) (v : B ⟶ D)
    (hp : u ≫ p = 𝟙 _) (hvp : v ≫ p = 0)
    (huq : u ≫ q = 0) (hv : v ≫ q = 𝟙 _)
    (total : (p ≫ u) + (q ≫ v) = 𝟙 _)
    (a : A ⟶ A) (T : B ⟶ B) (h : A ⟶ B) :
    (kernelSubobject
      (𝟙 _ - ((p ≫ a ≫ u) + ((((q ≫ T) + (p ≫ h))) ≫ v)))).push p =
      kernelSubobject (𝟙 _ - a) ⊓ solutions (𝟙 _ - T) h := by
  refine Solutions.system _ _ _ hp hvp huq hv total ?_ ?_ <;>
    simp [sub_comp, add_comp, hp, hvp, huq, hv, comp_sub, sub_add_eq_sub_sub]

end

variable {P : Probe.{0}} [P.Saturated] (i : Index) (W : Ban ℝ P)

section
variable {X Z : ℕ → Ban ℝ P}

private theorem bounded (f : ∀ n, X n ⟶ Z n) (c : ℝ)
    (h : ∀ n, ocost (f n) c = 0) : ∃ a, Writes i f a :=
  ⟨_, HasRate.of_bound c (by simp [Negl,h]), rfl⟩

private theorem split_model
    (p : ∀ n, Z n ⟶ W) (q : ∀ n, Z n ⟶ X n)
    (u : ∀ n, W ⟶ Z n) (v : ∀ n, X n ⟶ Z n)
    (hp : ∀ n, u n ≫ p n = 𝟙 _) (hvp : ∀ n, v n ≫ p n = 0)
    (huq : ∀ n, u n ≫ q n = 0) (hv : ∀ n, v n ≫ q n = 𝟙 _)
    (total : ∀ n, (p n ≫ u n) + (q n ≫ v n) = 𝟙 _)
    (bp : ∃ a, Writes i p a) (bq : ∃ a, Writes i q a)
    (bu : ∃ a, Writes i u a) (bv : ∃ a, Writes i v a)
    (a : W ⟶ W) (T : ∀ n, X n ⟶ X n) (h : ∀ n, W ⟶ X n)
    {t b} (ht : Writes i T t) (hh : Writes i h b)
    (F : ∀ n, Z n ⟶ Z n)
    (e : ∀ n, 𝟙 _ - ((p n ≫ a ≫ u n) + (((q n ≫ T n) + (p n ≫ h n)) ≫ v n))
      = F n)
    (hw : W.Finite) :
    Models (fun n => feasible (p n) (F n) (Real.exp (-n)) + W.ball (Real.exp (-n)))
      (kernelSubobject (𝟙 _ - (asFunctor i).map a) ⊓ solutions (𝟙 _ - t) b) := by
  obtain ⟨p', bp⟩ := bp
  obtain ⟨q', bq⟩ := bq
  obtain ⟨u', bu⟩ := bu
  obtain ⟨v', bv⟩ := bv
  have w := ((Writes.id i).sub
    ((bp.comp ((Writes.const i a).comp bu)).add
      (((bq.comp ht).add (bp.comp hh)).comp bv))).congr e
  have s := split _ _ _ _
    ((bu.comp bp).same (Writes.id _) hp)
    ((bv.comp bp).same (Writes.zero _) hvp)
    ((bu.comp bq).same (Writes.zero _) huq)
    ((bv.comp bq).same (Writes.id _) hv)
    (((bp.comp bu).add (bq.comp bv)).same (Writes.id _) total)
    ((asFunctor i).map a) t b
  rw [w.eqn] at s
  have s' := (congrArg (fun p0 => (kernelSubobject (asMap i w.good)).push p0)
    bp.eqn.symm).trans s
  exact Eq.mp (congrArg (Models _) s') (models_feasible i hw w.good bp.good)
end

variable (Q : Idx)

private theorem feed_writes :
    Writes i (fun n => feed W (Q.n n)) (jetIn i Q W) := by
  have w : Writes i (fun n => Ban.ι (fun _ : Fin (Q.n n) => W.complex) 0)
      (constJet i Q (Base W)) := ⟨good_ι Q W.complex, rfl⟩
  exact ((Writes.const i W.ofRe).comp w.real).congr (fun n => by
    rw [Ban.ι_real]; rfl)

private theorem desk_model {m : ℕ → Type} [∀ n, Finite (m n)] [∀ n, DecidableEq (m n)]
    (a : W ⟶ W)
    (Mt : ∀ n, Matrix (m n) (m n) (End (Formal.of W)))
    (Mh : ∀ n, Matrix (m n) Unit (End (Formal.of W)))
    (T : ∀ n, Spool W (m n) ⟶ Spool W (m n))
    (h : ∀ n, Base W ⟶ Spool W (m n))
    (matchT : ∀ n, SquareMatch W (m n) (T n) (Mt n))
    (matchH : ∀ n, ColumnMatch W (m n) (h n) (Mh n))
    {t} {b : (asJet i Q).obj (Base W) ⟶ paper i Q (fun n => Spool W (m n))}
    (ht : Ink i Q T t) (hh : Ink i Q h b)
    (hw : W.Finite) :
    Models (fun n => jumpBody a (Mt n) (Mh n) Q.disk.c Q.disk.r Q.k n)
      (kernelSubobject (𝟙 _ - (asFunctor i).map a) ⊓
        solutions (𝟙 _ - t) (jetIn i Q W ≫ b)) := by
  exact split_model i W
    (fun n => p W (m n) (Q.n n)) (fun n => q W (m n) (Q.n n))
    (fun n => u W (m n) (Q.n n)) (fun n => v W (m n) (Q.n n))
    (fun _ => up ..) (fun _ => vp ..) (fun _ => uq ..) (fun _ => vq ..)
    (fun _ => total ..)
    (bounded i _ _ (fun _ => Ban.ocost_π ..))
    (bounded i _ _ (fun _ => q_cost ..))
    (bounded i _ _ (fun _ => Ban.ocost_ι ..))
    (bounded i _ _ (fun _ => v_cost ..))
    a (fun n => realMap _ Q (T n)) (fun n => feed W _ ≫ realMap _ Q (h n))
    (t := t) (b := jetIn i Q W ≫ b)
    (Writes.real ht)
    ((feed_writes i W Q).comp (Writes.real hh))
    (fun n => Ban.matrixPi (Motion.residual a (Mt n) (Mh n) Q.disk.c Q.disk.r (Q.n n)))
    (fun n => (residual_eq W _ _ a Q (matchT n) (matchH n)).symm)
    hw

/-- Complexify a single series. -/
@[expose] def extend (f : End (Formal.of W)) : Series W.complex W.complex :=
  fun n => (f n).complex

variable {X : RList} {full : Bool} (s : Survey full X)

private theorem chunk_square (n : ℕ)
    {m : Matrix (tiles s n) (tiles s n) (End (Formal.of W))}
    {a : inkCorner W.complex s n ⟶ inkCorner W.complex s n}
    (ha : showsSquare s n a (fun i j => extend W (m i j))) :
    SquareMatch W _ a m := by
  intro y x k
  exact (congrFun (ha y x) k).symm

private theorem chunk_column (n : ℕ)
    {m : Matrix (tiles s n) Unit (End (Formal.of W))}
    {a : Entire.of W.complex ⟶ inkCorner W.complex s n}
    (ha : showsColumn s n a (fun i j => extend W (m i j))) :
    ColumnMatch W _ a m := by
  intro y k
  exact (congrFun (ha y) k).symm

variable {W}

private theorem decode (a : W ⟶ W)
    {A : Entire (Ban ℂ P)} (f : A ⟶ A) (h : Entire.of W.complex ⟶ A)
    {Z : (i.site P).RAb} (g : Z ⟶ Z) (b : (asJet i Q).obj (Base W) ⟶ Z)
    (e : solutions ((asJet i Q).map f) ((asJet i Q).map h) = solutions g b)
    (x : El ((asFunctor i).obj W)) :
    x ∈ (kernelSubobject (𝟙 _ - (asFunctor i).map a) ⊓
        solutions g (jetIn i Q W ≫ b)) ↔
      Pass i a f h Q x := by
  rw [mem_inf, mem_kernelSubobject, ap_sub, ap_id, sub_eq_zero, eq_comm (a := x),
    mem_solutions, ap_comp, ← mem_solutions]
  rw [← e, mem_solutions]
  rfl


variable (a : W ⟶ W) {G : Grid X}
    {T : RM W.complex X X} {h : RM W.complex 1 X}
    (ht : G.Step T) (hh : G.Col h) (hr : h.Rapid)
    (Mt : ∀ n, Matrix (tiles s n) (tiles s n) (End (Formal.of W)))
    (Mh : ∀ n, Matrix (tiles s n) Unit (End (Formal.of W)))
    (hm : Fits s s T (fun n y x => extend W (Mt n y x)))
    (hb : Fits Survey.unit s h (fun n y x => extend W (Mh n y x)))
    (hw : W.Finite)

include ht hh hr hm hb hw in
/-- At any fixed chart, jump bodies model the precision test. -/
theorem jump_model [∀ n, DecidableEq (tiles s n)] :
    ∃ U : Subobject ((asFunctor i).obj W), Models (fun n => jumpBody a (Mt n) (Mh n) Q.disk.c Q.disk.r Q.k n) U ∧
      ∀ x, x ∈ U ↔ Pass i a (𝟙 _ - T.operator) (RList.column h) Q x := by
  obtain ⟨c,d,mc,md,t,b,wc,wd,e⟩ := spot_solution s ht hh hr hm hb i Q
  exact ⟨_, desk_model i W Q a Mt Mh c d
    (fun n => chunk_square W s n (mc n))
    (fun n => chunk_column W s n (md n)) wc wd hw,
    decode i Q a _ _ _ _ e⟩

open Filter
open scoped Topology

/-- Enlargement radius for successive jet comparisons. -/
@[expose] def bump (D : Disk) (k : ℕ) : ℝ :=
  D.r * Real.exp (2 / ((max k 1 : ℕ) : ℝ))

private theorem bump_anti (D : Disk) : Antitone (bump D) := by
  intro k l h
  have hr := D.nonneg
  unfold bump
  gcongr

private theorem bump_limit (D : Disk) : Tendsto (bump D) atTop (𝓝 D.r) := by
  have h : Tendsto (fun k : ℕ => (2 : ℝ) / (max k 1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id))
  simpa only [Real.exp_zero, mul_one] using! ((Real.continuous_exp.tendsto 0).comp h).const_mul D.r

variable (D : Disk) (hd : 0 < D.r)
include hd

private def chart (hd : 0 < D.r) (k : ℕ) : Idx :=
  let hp : 0 < bump D k := mul_pos hd (Real.exp_pos _)
  ⟨⟨D.c, bump D k, hp.le⟩, hp, max k 1, by omega⟩

private theorem over (k : ℕ) : (chart D hd k).Over D := by
  simp only [Idx.Over, chart, bump, dist_self, zero_add, mul_assoc, ← Real.exp_add]
  apply lt_mul_of_one_lt_right hd
  rw [Real.one_lt_exp_iff, ← sub_eq_add_neg, ← sub_div]
  exact div_pos (by norm_num) (by positivity)

private theorem anti : Antitone (fun k => (chart D hd k).disk) := by
  intro j k h
  rw [Disk.le_iff]
  simpa [chart] using bump_anti D h

private theorem shrink : (⋂ k, (chart D hd k).disk.set) = D.set := by
  refine Set.Subset.antisymm ?_ (Set.subset_iInter (fun k =>
    Disk.le_iff_subset.mp (over D hd k).inside.le))
  intro z hz
  rw [Disk.mem]
  exact ge_of_tendsto (bump_limit D)
    (Eventually.of_forall fun k => Disk.mem.mp (Set.mem_iInter.mp hz k))

include ht hh hr hm hb hw in
theorem jump_press [∀ n, DecidableEq (tiles s n)] (hs : Sound (𝟙 _ - T.operator)) :
    Press (foot D a (𝟙 _ - T.operator) (RList.column h))
      (fun k n => jumpBody a (Mt n) (Mh n) D.c (bump D k) k n) := by
  apply press_foot D a hs _ hw (chart D hd) (anti D hd) (shrink D hd)
  intro k hk
  refine ⟨over D hd k, ?_⟩
  intro i
  obtain ⟨U, hu, e⟩ := jump_model i (chart D hd k) s a ht hh hr Mt Mh hm hb hw
  change Models (fun _ => jumpBody _ _ _ _ _ (max k 1) _) _ at hu
  rw [max_eq_left hk] at hu
  exact ⟨U, hu, e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Desk
