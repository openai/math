module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Splice

/-!
# Playing back an entire matrix

Given the recording data for every slot in a matrix, pack it.
Want sharp estimates on all coefficients from sharp estimates
on the recorded values and coarse estimates on original slots.
Here we pass coarse estimates to the packed model, and sharp value
estimates to its depth-zero block.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Real Windows
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I : Type}

open Cassette

variable {J : I → Type}

abbrev trays (u : Profile I) (X : ∀ i, J i → EntCat C)
    (h : Format (fun p : Sigma J => u p.1) (fun p => (X p.1 p.2).seq.toShape)) :
    Panel C (u.reindex (Sigma.fst (β := J))) :=
  .of _ (fun p => (X p.1 p.2).seq.base) h

/-- Splittings and size estimates. -/
structure Stereo (r : C → ℝ≥0∞) (u : Profile I)
    (X : ∀ i, J i → EntCat C) (j : I → ℤ) where
  large : ∀ i, 20 ≤ u.t i
  count : ExpLin u (fun i => Nat.card (J i))
  format : Format (fun p : Sigma J => u p.1) (fun p => (X p.1 p.2).seq.toShape)
  tape : Tape r (trays u X format) (fun p => j p.1)

variable [∀ i, Fintype (J i)]

abbrev Stage (X : ∀ i, J i → EntCat C) (i) :=
  (DCat.sum (X i)).obj
abbrev Program (X : ∀ i, J i → EntCat C) :=
  ∀ i, Stage X i ⟶ Stage X i

variable {X : ∀ i, J i → EntCat C}

abbrev PairIx (J : I → Type) := Σ i, J i × J i

/-- Entire wavelet price on all the blocks. -/
abbrev Pulses [Linear ℝ C] [Linear ℂ C] (u : Profile I) (W : Program X) :=
  Wavelet (fun p : PairIx J => u p.1) (fun p => u.t p.1)
    (fun p => 0.08 * u.t p.1) (fun p => 2 * u.t p.1) 1
    (fun p => (cell (W p.1) p.2.1 p.2.2).mat)

namespace Stereo

variable {r : C → ℝ≥0∞} {u : Profile I} {j : I → ℤ}
  (s : Stereo r u X j) (W : Program X)

abbrev casesAt (i) : ∀ x : J i, Cassette ((EntCat.head C).obj (X i x)) :=
  fun x => s.tape.caseAt ⟨i,x⟩

abbrev deck (i) : J i × Bool → EntCat C :=
  cards (s.casesAt i)

abbrev pack (i) := grow (s.casesAt i)

abbrev enlarged : Program s.deck :=
  fun i => (s.pack i).enlarge (W i)

lemma caliber :
    Caliber r u (fun i => (Stage s.deck i).seq.base) :=
  Caliber.sigma
    ((s.count.mul (ExpLin.const u (Nat.card Bool))).congr fun _ => by
      rw [Nat.card_prod, Nat.cast_mul])
    (s.tape.card_caliber.reindex
      (fun p : Σ i, J i × Bool => (⟨p.1,p.2.1⟩,p.2.2)))

lemma nonneg (i) : (Stage s.deck i).seq.Nonneg :=
  fun x => s.tape.card_nonneg _ x.1.2 x.2

lemma gap (i) (x : (Stage s.deck i).seq.ι)
    (h : 0 < (Stage s.deck i).seq.d x) :
    j i ≤ (Stage s.deck i).seq.d x :=
  s.tape.gap _ x.1.2 x.2 h

/-- One block of the enlargement, as a sandwich about a squashed block. -/
lemma cell_mat (i) (p q : J i × Bool) :
    ((s.tape.play p.2).mat ⟨i,p.1⟩).formal.comp
      ((Squash.mat (j i) (cell (W i) p.1 q.1).mat).comp
        ((s.tape.record q.2).mat ⟨i,q.1⟩).formal)
      = (cell (s.enlarged W i) p q).mat := by
  rw [range]
  let tr := trays u X s.format
  let F := cell (W i) p.1 q.1
  let a := (tr.liftOut s.tape.depth.moderate).atI ⟨i,p.1⟩
  let b := (tr.bury s.tape.depth.moderate).atI ⟨i,q.1⟩
  let x := (s.tape.play p.2).atI ⟨i,p.1⟩
  let y := (s.tape.record q.2).atI ⟨i,q.1⟩
  let E := EntCat.static C
  change _ = (E.map (x ≫ a) ≫ F ≫ E.map (b ≫ y)).mat
  have e : (E.map a ≫ F ≫ E.map b).mat = Squash.mat (j i) (cell (W i) p.1 q.1).mat := by
    refine Mat.ext fun y' x' => ?_
    change ((Mat.id (X i p.1).seq.base).formal.comp
      (F.mat.comp (Mat.id (X i q.1).seq.base).formal)) y' x' = _
    rw [Mat.formal_id, Mat.formal_id, Mat.id_comp, Mat.comp_id]
  rw [← e]
  change (E.map x ≫ (E.map a ≫ F ≫ E.map b) ≫ E.map y).mat = _
  simp -proj only [Functor.map_comp, Category.assoc]

variable [Linear ℂ C] [CostLinear ℂ C]

lemma enlarged_pulses [Linear ℝ C] [CostLinear ℝ C] (h : Pulses u W) :
    Pulses u (s.enlarged W) := by
  let A := PairIx (fun i => J i × Bool)
  let left (p : A) : Sigma J := ⟨p.1,p.2.1.1⟩
  let right (p : A) : Sigma J := ⟨p.1,p.2.2.1⟩
  let ll (p : A) := (left p,p.2.1.2)
  let rr (p : A) := (right p,p.2.2.2)
  let edge (p : A) : PairIx J := ⟨p.1,(left p).2,(right p).2⟩
  have m := Squash.wavelet (s.tape.depth.moderate.comp left) (h.reindex edge)
    (fun p => by
      change log 2 ≤ 0.08 * u.t p.1
      linarith [s.large p.1, log_le_sub_one_of_pos (x := 2) zero_lt_two])
    (fun p => s.tape.nonneg (left p)) (fun p => s.tape.nonneg (right p))
  have g : ExpLin u.t (fun i => exp (-(0.08 * u.t i))) :=
    ((Lin.refl _).const_mul (0.08 : ℝ)).neg.exp
  have q := Wavelet.post m (DRuns.pmformal ⟨_,Cruise.basic _,s.tape.record_weight.reindex rr⟩)
    (g.comp (fun p : A => p.1))
  have := Wavelet.pre (DRuns.pmformal ⟨_,Cruise.basic _,s.tape.play_weight.reindex ll⟩) q
  exact this.congr fun p => s.cell_mat W p.1 p.2.1 p.2.2

/-- Matrix entry between disk slots, in original coordinates. -/
abbrev track (p : PairIx J) (z : ℂ) :=
  ((s.tape.t.atI ⟨p.1,p.2.1⟩) ≫ (EntCat.eval z).map (cell (W p.1) p.2.1 p.2.2) ≫
    s.tape.s.atI ⟨p.1,p.2.2⟩).mat () ()

/-- Sharp price between disk slots. -/
def Clear : Prop :=
  ∀ {K : Type} (e : K → I) (x y : ∀ k, J (e k)) (z : K → ℂ),
    (u.reindex e).Trim → ExpLin (u.t ∘ e) (fun k => slopeHeight (z k)) →
    SubQ (u.t ∘ e) (fun k =>
      Complex.ofReal (exp (-headwind (u.t (e k)) (z k))) •
        s.track W ⟨e k,x k,y k⟩ (z k))

abbrev Position (i) := (Stage s.deck i).seq.ι
abbrev center {i} (x : s.Position i) : J i := x.1.1
abbrev reel (i) (x : J i) : s.Position i := ⟨(x, true),()⟩

omit [Linear ℂ C] [CostLinear ℂ C] in
lemma zero_iff (i) (x : s.Position i) :
    (Stage s.deck i).seq.d x = 0 ↔ x = s.reel i (s.center x) := by
  constructor
  · rcases x with ⟨⟨j,b⟩,x⟩
    intro h
    obtain rfl := s.tape.disk_of_zero ⟨i,j⟩ b x h
    rfl
  · intro h; rw [h]

lemma track_entry (i) (x y : J i) (z) :
    ((EntCat.eval z).map (s.enlarged W i)).mat (s.reel i y) (s.reel i x)
      = s.track W ⟨i,x,y⟩ z := by
  rw [sound]
  rw [Tape.cut_disk, Tape.paste_disk]

lemma values (h : s.Clear W) {K : Type} (e : K → I) (z : K → ℂ)
    (hu : (u.reindex e).Trim) (hz : ExpLin (u.t ∘ e) (fun k => slopeHeight (z k)))
    (x y : ∀ k, s.Position (e k))
    (hx : ∀ k, (Stage s.deck (e k)).seq.d (x k) = 0)
    (hy : ∀ k, (Stage s.deck (e k)).seq.d (y k) = 0) :
    SubQ (u.t ∘ e) (fun k =>
      Complex.ofReal (exp (-headwind (u.t (e k)) (z k))) •
        ((EntCat.eval (z k)).map (s.enlarged W (e k))).mat (y k) (x k)) := by
  rw [show x = fun k => s.reel _ (s.center (x k)) from funext fun k => (s.zero_iff _ _).mp (hx k),
      show y = fun k => s.reel _ (s.center (y k)) from funext fun k => (s.zero_iff _ _).mp (hy k)]
  simp only [track_entry]
  exact h e _ _ z hu hz

end Stereo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
