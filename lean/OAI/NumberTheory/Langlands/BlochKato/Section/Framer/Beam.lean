module

public import OAI.NumberTheory.Langlands.Framed

/-!
# Ray reading in a frame

A free beam, running at different orders by cell, represents
exactly the solar point. Compare on strips (two-level coordinates);
general coordinates are both a join and a meet of strips.

The shifted beam in a larger line is then a convenient output for
reading trail coefficients: use scalar comparison on its free part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Framer

open Probability.Langlands

open Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M N : F.Model} {x : F.Generic} {d : B.D} {s : ℝ}


variable {I : Type} [Fintype I]

section Spikes

private lemma via_joins {X Y : Type} [SemilatticeSup X] [SemilatticeSup Y]
    {M N : (I → X) → Y}
    (hs : ∀ x y, M (x ⊔ y) = M x ⊔ M y)
    (hn : Monotone N)
    (h : ∀ a b f, (∀ i, f i = a ∨ f i = b) → M f = N f)
    {f} (hf : BddBelow (Set.range f)) :
    M f ≤ N f := by
  classical
  obtain ⟨a,ha⟩ := hf
  have low (i) : a ≤ f i := ha (Set.mem_range_self i)
  let g (s : Finset I) (i) := if i ∈ s then f i else a
  have small (s b) (hb : ∀ i, g s i = a ∨ g s i = b) : M (g s) ≤ N f := by
    rw [h a b _ hb]
    exact hn (fun i => by by_cases e : i ∈ s <;> simp [g,e,low])
  suffices ∀ s, M (g s) ≤ N f by simpa [g] using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact small _ a (by simp [g])
  | @insert j s hj ih =>
    have e : g (insert j s) = g {j} ⊔ g s := by
      funext i
      by_cases e : i = j <;> by_cases q : i ∈ s <;>
        simp [g,e,q,hj,low]
    rw [e,hs]
    exact sup_le (small _ (f j) (fun i => by by_cases e : i = j <;> simp [g,e])) ih

private lemma via_both {Y : Type} [Lattice Y] {M N : (I → ℝ) → Y}
    (hs : ∀ x y, M (x ⊔ y) = M x ⊔ M y)
    (hi : ∀ x y, M (x ⊓ y) = M x ⊓ M y)
    (hn : Monotone N)
    (h : ∀ {a b}, a ≤ b → ∀ f, (∀ i, f i = a ∨ f i = b) → M f = N f)
    (f) : M f = N f := by
  have h' (a b f) (hf : ∀ i, f i = a ∨ f i = b) : M f = N f := by
    rcases le_total a b with le|le
    · exact h le f hf
    · exact h le f fun i => (hf i).symm
  have hf := Set.finite_range f
  exact le_antisymm (via_joins hs hn h' hf.bddBelow)
    (via_joins (X := ℝᵒᵈ) (Y := Yᵒᵈ) (M := M) (N := N) hi
      (fun _ _ e => hn e) h' hf.bddAbove)

open scoped Classical in
private lemma indicator (A : CellFrame F.Generic I) (w : Set I) :
    A.point (fun i => if i ∈ w then 1 else 0) = Score2.ind (A w) := by
  ext t
  rw [CellFrame.ge_point,Score2.toScore_ind,Score.ge_ind]
  rw [← A.univ, ← A.empty, ← apply_ite A, ← apply_ite A]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp_all
  linarith

end Spikes

variable (A : Framer F I)

def beam (p : Nat.Primes) (s : ℝ) (M : F.Model) (x : I → ℝ) (t) :=
  A.blend fun i => cone p s M (t - x i)

omit [Fintype I] in
lemma rolls_beam (p s M x) : F.Rolls p s (A.beam p s M x) :=
  A.rolls_blend fun i => (F.rolls_triangle p s _).roll (x i)

lemma inside_beam (h : A.Splits M) (p s x) :
    Inside p s M (A.beam p s M x) := by
  obtain ⟨a,ha⟩ := (Set.finite_range x).bddBelow
  obtain ⟨b,hb⟩ := (Set.finite_range x).bddAbove
  have f (t) : A.blend (fun _ => cone p s M t) = cone p s M t :=
    A.framed_triangle h p s t
  refine ⟨-a,-b,fun t => ⟨(f _).symm.trans_le (A.blend_mono fun i => ?_),
    (A.blend_mono fun i => ?_).trans_eq (f _)⟩⟩
  · exact F.triangle_anti p s (sub_le_sub_left (ha (Set.mem_range_self i)) t) _
  · exact F.triangle_anti p s (sub_le_sub_left (hb (Set.mem_range_self i)) t) _

lemma beam_track (p s x) : F.Track p s (A.beam p s F.free x) where
  toRolls := A.rolls_beam ..
  bounds := by
    obtain ⟨a,b,h⟩ := A.inside_beam A.splits_free p s x
    refine ⟨-a,-b,fun t => ?_,fun t => ?_⟩
    · rw [rail,sub_neg_eq_add]; exact (h t).1
    · rw [rail,sub_neg_eq_add]; exact (h t).2

omit [Fintype I] in
lemma beam_free (p s x t) :
    A.beam p s F.free x t = A.blend (fun i => F.rail p s (x i) t) := rfl

lemma framed_rail (p s a t) : A.Framed (F.rail p s a t) :=
  A.framed_triangle A.splits_free ..

lemma beam_sup (p s x y) :
    A.beam p s F.free (x ⊔ y) = A.beam p s F.free x ⊔ A.beam p s F.free y := by
  funext t
  rw [Pi.sup_apply,beam_free,beam_free,beam_free,
    ← CellFrame.blend_sup (fun _ => A.framed_rail ..) (fun _ => A.framed_rail ..)]
  exact congrArg A.blend (funext fun i => congrFun ((F.rail_mono p s).map_sup (x i) (y i)) t)

lemma beam_inf (p s x y) :
    A.beam p s F.free (x ⊓ y) = A.beam p s F.free x ⊓ A.beam p s F.free y := by
  funext t
  rw [Pi.inf_apply,beam_free,beam_free,beam_free,← CellFrame.blend_inf]
  exact congrArg A.blend (funext fun i => congrFun ((F.rail_mono p s).map_inf (x i) (y i)) t)

open scoped Classical in
lemma beam_rider [BasicAPI] [F.Sound] (p s) {a b : ℝ} (h : a ≤ b) (w : Set I) :
    A.beam p s F.free (fun i => if i ∈ w then b else a) =
      F.rider (F.rail p s a) (F.rail p s b) (A.generic w) := by
  funext t
  rw [beam_free,rider,A.rep_generic]
  have ha := A.framed_rail p s a t
  have hb := (A.framed_rail p s b t).inf (A.framed_part w)
  refine (A.framed_blend _).ext (ha.sup hb) (fun i => ?_)
  rw [CellFrame.proj_blend,CellFrame.proj_sup,ha.proj,hb.proj,inf_assoc]
  split_ifs with hi
  · rw [inf_of_le_right (A.cell_le hi),
      sup_of_le_right (inf_le_inf_right _ (F.rail_mono p s h t))]
  · unfold CellFrame.cell
    rw [← CellFrame.inter,Set.inter_singleton_of_notMem hi,
      CellFrame.empty,inf_bot_eq,sup_bot_eq]

variable [F.Sound] [BasicAPI] [Scope.RoomAPI] [Scope.SunAPI] {A}

lemma Good.solar (h : A.Good) (day : Day R p s L) (z x) :
    (R.ray p s z).pt (A.beam p s F.free x) =
      (R.ray p s z).sun (A.generic.point x) := by
  classical
  have v := day.valid z
  have sees (x) : (R.ray p s z).Sees (A.beam p s F.free x) := A.beam_track ..
  refine via_both (M := fun x => (R.ray p s z).pt (A.beam p s F.free x)) ?_ ?_
    (v.sf.sun_mono.comp A.generic.point_mono) ?_ x
  · intros; rw [beam_sup,v.fm.pt_sup (sees _) (sees _)]
  · intros; rw [beam_inf,v.fm.pt_inf (sees _) (sees _)]
  intro a b le f hf
  obtain ⟨w,ef⟩ : ∃ w : Set I, f = fun i => if i ∈ w then b else a := by
    refine ⟨{i | f i = b},funext fun i => ?_⟩
    split_ifs with e
    · exact e
    · exact (hf i).resolve_right e
  have ef' : A.generic.point (fun i => if i ∈ w then b else a) =
      ((Score2.ind (A.generic w)).scale (b-a)).addConst a := by
    rw [← indicator,← CellFrame.point_scale _ _ (sub_nonneg.mpr le),
      ← CellFrame.point_addConst]
    refine congrArg _ (funext fun i => ?_)
    simp only [Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [Function.comp_apply,ef,A.beam_rider p s le w,ef']
  exact (v.sf.sun_strip (show (R.ray p s z).Good _ from h w) le).symm

/-- Output aimed at cell heights `v` using an ambient line `d`. -/
def sight (A : Framer F I) (p) (s) (d) (v : I → ℝ) (z : PhasePair G p) :=
  A.beam p s (F.line d) (fun i => v i - B.foot z s d)

variable [AxisAPI] [RRAPI] [OrdinaryAPI] [SecondCountableTopology G]

lemma sight_haze (A : Framer F I) (k : Current R p L) (hs : 0 < s) (hd : Cap d) (v) :
    ∀ᵐ z ∂legMeasure G p,
      Haze s (R.j p z) (A.beam p s F.free v) (coast (A.sight p s d v z)) := by
  filter_upwards [k.coast_scalar hs hd] with z hz
  have ed : twist d F.free = F.line d := by rw [free,F.basic.twist_line,add_zero]
  rw [ed] at hz
  let c i := v i - B.foot z s d
  let X i (t : ℝ) := coast (cone p s (F.line d)) (t-c i)
  have h (i) : Haze s (R.j p z) (F.rail p s (v i)) (X i) := by
    have eq : F.rail p s (v i) = fun t => F.rail p s (B.foot z s d) (t-c i) := by
      funext t
      rw [rail,rail,show t - c i - B.foot z s d = t - v i by unfold c;ring]
    rw [eq]
    simpa only [X,sub_eq_add_neg] using hz.shift (-(c i))
  have e : coast (A.sight p s d v z) = (fun t => A.blend fun i => X i t) := by
    funext t
    let u i := cone p s (F.line d) (t-c i)
    change A.blend u ⊓ F.free.val = A.blend (u ⊓ (fun _ => F.free.val))
    rw [CellFrame.blend_inf, show A.blend (fun _ => F.free.val) = F.free.val from A.splits_free]
  rw [e]
  exact Haze.iSup hs (fun i => (h i).inf hs (Haze.refl (A := fun _ => A.cell i)))

lemma Good.sight_reads (h : A.Good) (k : Current R p L) (hs : 0 < s) (hd : Cap d)
    (hm : Move M (F.line d)) (v) (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p, Damage (R.j p z) s M x (A.sight p s d v z)
      (-(R.shade p s z x ((R.ray p s z).sun (A.generic.point v)) - R.pull p s z x M)) := by
  have move : Move F.free (F.line d) := by
    simpa only [free,F.basic.twist_line,add_zero] using k.scalar hd
  filter_upwards [k.reading hs move hm hx (A.beam_track p s v), A.sight_haze k hs hd v]
    with z read haze
  rw [← h.solar (k.day hs)]
  exact read (A.inside_beam (A.splits_line d) ..) haze

end OAI.NumberTheory.Langlands.BlochKato.Section.Framer
