module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DiskTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.TransportBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps

/-!
# Families of clearing matrices

For small events in the sense of `Tiles`, define `Table`:
a single clearing matrix that will compute the transport on that
event. Exponent, matrix and validity independent of coefficient
precision and all spectator axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf
open Disk P2 P3 Common.Hodge

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (j : Job p ι) {E : Seam}

/-- One local presentation used to calculate the transport. -/
structure Table (hc : E.Compact) (t : Set (PhasePair p)) (F : ℝ) where
  ix : ℤ
  iy : ℤ
  x : ∀ z ∈ t, freq p j.cx z.1 = ix
  y : ∀ z ∈ t, freq p j.cy z.2 = iy
  r : ℚ≥0
  cost : ∀ z ∈ t, r * (Phase.period p * Real.exp (-z.1.time)) ≤ F
  mat : Matrix ι ι (E.roof hc t).R
  clear : j.X.IsClear (E.roof hc t) j.o (j.X.frame ix) (j.X.frame iy)
    ((E.roof hc t).x (AInf.zPow p r)) mat

variable {j} {F : ℝ}

lemma Job.Valid.dr (h : j.Valid E) : j.X.IsDR :=
  let ⟨_,w⟩ := h.effective
  w.isDR

lemma Job.Valid.frame (h : j.Valid E) (i : ℤ) : j.X.IsFrame i (j.X.frame i) :=
  h.dr.isFrame i

lemma Table.covers {hc : E.Compact} {t} (g : Table j hc t F) (v : j.Valid E) :
    j.o.Covers (E.roof hc t) g.ix g.iy :=
  v.margin.covers_roof hc g.x g.y

private lemma table_free (hc : E.Compact) (v : j.Valid E)
    (cris : j.X.IsCris) (single : SingleWinding E p) (n : 0 ≤ F)
    (s : Set (PhasePair p)) :
    ∀ᶠ t in tiles s, Nonempty (Table j hc t F) := by
  obtain ⟨m,w⟩ := v.effective
  filter_upwards [tiles_fixed s j.cx j.cy, tiles_single hc single s]
  rintro t ⟨ix,iy,x,y⟩ ⟨d,deg⟩
  have cover : j.o.Covers (E.roof hc t) ix iy :=
    v.margin.covers_roof hc x y
  obtain ⟨a,c⟩ := w.exists_isClear_cris (v.frame _) (v.frame _) cover deg cris
  exact ⟨⟨ix,iy,x,y,0,by simp [n],a,by simpa using c⟩⟩

private lemma table_trivial (hc : E.Compact) (e : ∀ z, E z ≤ 0)
    (n : 0 ≤ F) (s : Set (PhasePair p)) :
    ∀ᶠ t in tiles s, Nonempty (Table j hc t F) := by
  filter_upwards [tiles_fixed s j.cx j.cy]
  rintro t ⟨ix,iy,x,y⟩
  have u : E.roof hc t = 0 := by
    apply le_antisymm _ (EdgeProfile.zero_le _)
    intro w
    refine E.roof_le hc le_rfl fun z _ => le_of_not_gt fun h => ?_
    exact (e _).not_gt ((E.density_pos z w).mp h)
  have : Subsingleton (E.roof hc t).R := by rw [u]; infer_instance
  have : Subsingleton (E.roof hc t).Laurent :=
    (E.roof hc t).toLaurent.toRingHom.codomain_trivial
  exact ⟨⟨ix,iy,x,y,0,by simp [n],0, Subsingleton.elim ..⟩⟩

theorem tiles_table (hc : E.Compact) (v : j.Valid E)
    (h : j.Paid E F) (s : Set (PhasePair p)) :
    ∀ᶠ t in tiles s, Nonempty (Table j hc t F) := by
  rcases h.charge with ⟨c,w⟩|T|⟨n,b,winding,b0,thick,charge⟩
  · exact table_free hc v c w h.nonneg s
  · exact table_trivial hc T h.nonneg s
  obtain ⟨m,w⟩ := v.effective
  filter_upwards [tiles_fixed s j.cx j.cy,
    tiles_cost hc b0 j.X.fee_nonneg winding thick charge s]
  rintro t ⟨ix,iy,x,y⟩ ⟨r,H,hH,rlo,cost⟩
  have cover : j.o.Covers (E.roof hc t) ix iy :=
    v.margin.covers_roof hc x y
  obtain ⟨a,clear⟩ : ∃ a, j.X.IsClear (E.roof hc t) j.o (j.X.frame ix) (j.X.frame iy)
      ((E.roof hc t).x (AInf.zPow p r)) a := by
    rcases rlo with l|⟨d,hd,l⟩
    · exact w.exists_isClear (v.frame _) (v.frame _) cover hH l
    · exact w.exists_isClear_degree (v.frame _) (v.frame _) cover hd l
  exact ⟨⟨ix,iy,x,y,r,cost,a,clear⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf
