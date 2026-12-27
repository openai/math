module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Walk

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Batches
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.UL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Initialize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AssemblyRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good

/-!
# Averaging over the windows

The final stitching of fixed-width stations into simultaneous
tapes with their section laws (and period rules).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.P2.Assembly
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat
open BSD.H.Bundles.ALimit

variable {ι : Type} {P : ι → Pencil} {z : Factorial} {a : ι → ℚ} {t : Tariff}

namespace Stitch

local instance : CountablyIncomplete (@route ι) := ⟨_,tendsto_stage⟩

variable (b : ∀ i, Batch z P a t i)

abbrev cats (i) := (b i).s.A

-- Give instances directly on the batch expression.
local instance (i) (x : Batch z P a t i) : FrameCompat x.s.A := x.s.provider.frame

lemma hit {u v : ℝ} {Q : Pole} (hp : Q.IsPin) (hv : v = u + Q.width) :
    ∀ᶠ i in net ι, (b i).HitCore u v Q :=
  eventually_step (fun i => (b i).Ω) hp hv

lemma back {u v : ℝ} {Q : Pole} (hp : Q.IsPin) (hv : v = u + Q.width) :
    ∀ᶠ i in net ι, (b i).HitCore v u (-Q) :=
  hit b (by intro z; simp [hp z]) (by rw [hv,Pole.width_neg,add_neg_cancel_right])

lemma mass_rep (w : ℝ) :
    ∀ᶠ i in net ι, mass ((b i).obj w) = w⁺ := by
  filter_upwards [eventually_small w] with i hi
  rw [Batch.mass_obj,hi]

abbrev row (w : ℝ) : Fam (cats b) route :=
  Fam.ofNeutral (fun i => (b i).obj w)
    ⟨_,(mass_rep b w).mono fun _ => Eq.le⟩

def step (u v : ℝ) (Q : Pole) : row b u ⟶ row b v :=
  ⟨fun i => (b i).incl u v Q⟩

variable {b} (r : Receipt (cats b) route)

abbrev roll (w : ℝ) := r.cut (row b w)

abbrev table (w : ℝ) : Table P (Cut (r.F.obj (row b w))) :=
  Table.merge (roll r w) (fun i => (b i).extend w)

lemma mass_row (w : ℝ) : mass (r.F.obj (row b w)) = w⁺ :=
  tendsto_nhds_unique (r.tendsto_mass _) (tendsto_const_nhds.congr'
    ((mass_rep b w).mono fun _ => Eq.symm))

lemma neutral_row (w : ℝ) : Neutral (r.F.obj (row b w)) :=
  r.neutral _ (.of_forall (fun i => inferInstanceAs (Neutral ((b i).obj w))))

lemma full (w : ℝ) : r.cut (row b w) (fun i => (b i).center w) = ⊤ := by
  refine eq_of_le_of_size_eq le_top ?_
  rw [size_top]
  refine Eq.trans ?_ (mass_row r w).symm
  apply tendsto_nhds_unique (r.tendsto_size _ _)
  have h := (tendsto_core (fun i => (b i).Ω)).const_mul w⁺
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_small w] with i hi
  change _ = size ((b i).center w)
  rw [Batch.size_center,hi]

lemma unwrap {w} {x y : ∀ i, Cut ((b i).obj w)}
    (h : ∀ᶠ i in net ι, (b i).Wrap w (x i) (y i)) :
    roll r w x = roll r w y := by
  apply le_antisymm (r.cut_le _ (h.mono fun _ hi => hi.le))
  have h' := r.cut_le (row b w)
    (P := fun i => y i ⊓ (b i).center w) (Q := x)
    (h.mono fun _ hi => hi.core)
  rw [r.cut_inf,full,inf_top_eq] at h'
  exact h'

lemma killed {u v} (f : row b u ⟶ row b v)
    (h : ∀ᶠ i in net ι, pushCut (f.rep i) ((b i).center u) ≤ ⊥) :
    r.F.map f = 0 := by
  have h' := r.cut_le _ h
  rw [r.cut_pushCut,full,r.cut_bot] at h'
  apply generic_map_injective
  rw [Functor.map_zero, ← Subobject.image_eq_bot_iff, ← Subobject.push_top]
  exact le_bot_iff.mp h'

abbrev tape : Tape r.arith where
  obj w := r.F.obj (row b w)
  incl u v Q := r.F.map (step b u v Q)
  cut w := (table r w).cut

def jets : (tape r).Jets P where
  jet w := (table r w).jet

variable {u v w : ℝ} {Q D : Pole}

lemma zero (u) : (tape r).incl u u 0 = 𝟙 _ :=
  (r.map_congr (g := 𝟙 _) (.of_forall fun i => (b i).incl_zero u)).trans (r.F.map_id _)

lemma add
    (hq : 0 ≤ Q) (pq : Q.IsPin) (hd : 0 ≤ D) (pd : D.IsPin)
    (hv : v = u + Q.width) (hw : w = v + D.width) :
    (tape r).incl u v Q ≫ (tape r).incl v w D =
      (tape r).incl u w (Q + D) := by
  dsimp [tape]
  rw [← sub_eq_zero,← Functor.map_comp,← Functor.map_sub]
  apply killed
  have pin : (Q+D).IsPin := fun z => by simp [pq z,pd z]
  have wid : w = u + (Q+D).width := by rw [hw,hv,Pole.width_add,add_assoc]
  filter_upwards [hit b pq hv, hit b pin wid] with i h k
  exact (b i).incl_add hq hd h k

lemma cut
    (hq : 0 ≤ Q) (pq : Q.IsPin) (hd : 0 ≤ D)
    (hv : v = u + Q.width) :
    pushCut ((tape r).incl u v Q) ((tape r).cut u D) =
      (tape r).cut v (Q + D) := by
  dsimp [tape,table,Table.merge,roll]
  rw [← r.cut_pushCut]
  apply unwrap r
  exact (back b pq hv).mono fun i hi => (b i).incl_cut hq hd hi

lemma jet
    (hq : 0 ≤ Q) (pq : Q.IsPin)
    (hv : v = u + Q.width) (j z a) :
    pushCut ((tape r).incl u v Q) ((jets r).jet u j z a) =
      (jets r).jet v j z a ⊓ (tape r).cut v Q := by
  dsimp [jets,tape,table,Table.merge,roll]
  rw [← r.cut_pushCut, ← r.cut_inf]
  apply unwrap r
  filter_upwards [back b pq hv, eventually_axis j] with i hi hj
  rw [(b i).jet ((b i).includes hj), (b i).jet ((b i).includes hj)]
  exact (b i).incl_jet hq hi ..


lemma finish [∀ i, (P i).IsArith] (ha : ∀ i, 0 < a i) [Shifts r.arith]
    (hr : ∀ v d, r.arith.sector v d = r.depth (fun i => (cats b i).sector v d)) :
    (tape r).Good ∧ (jets r).Valid z a := by
  have deal (w) {κ : Type} [Finite κ] (f : κ ↪ ι) :
      Deal (reference z _ (a ∘ f)) t w (cutTests _) ((table r w).restrict f) := by
    refine limit_deal r hr (row b w) (S := fun i => ((b i).extend w).restrict f) ?_
    have ax : ∀ᶠ i in net ι, ∀ j, f j ∈ (b i).axes :=
      eventually_all.mpr fun j => (eventually_axis (f j)).mono fun i h => (b i).includes h
    filter_upwards [eventually_small w,ax] with i hi h
    have p := (b i).extended ha w f h
    rw [hi] at p
    exact p
  constructor
  · have h (w) := deal w (Function.Embedding.ofIsEmpty (α := Empty))
    exact {
      neutral := neutral_row r
      mass := mass_row r
      size := fun w => (h w).models.size_eq
      rational := fun w => (h w).rat
      sup := fun w => (h w).models.sup
      zero := zero r
      add := fun _ => add r
      map_cut := fun _ => cut r
      periods := ⟨_,fun w _ => (h w).period⟩
    }
  · intro κ _ f
    refine ⟨fun w => (deal w f).models, ?_, fun _ h p v i => jet r h p v (f i)⟩
    intro w j x d
    have := neutral_row r w
    obtain ⟨p,h⟩ := (deal w f).jet j x d
    exact clear_of_nonneg p (neg_nonpos.mp h)

open Clone Gauss in
lemma clones : (jets r).Clones := by
  choose d h using fun i => (b i).clones
  refine ⟨Desk.ul d route, fun w => ?_⟩
  apply (Desk.ul_covers d route (row b w).gen (.of_forall fun i => h i w)).sub
  intro _ m
  cases m with
  | cut hp => exact ⟨_,.of_forall (fun _ => .cut hp),rfl⟩
  | jet j x a =>
    refine ⟨fun i => ((b i).extend w).jet j x a, ?_, rfl⟩
    refine (eventually_axis j).mono fun i hj => ?_
    dsimp only
    rw [(b i).jet ((b i).includes hj)]
    apply Table.Marked.jet

public theorem available (pkg : Primary.specialist.Package)
    (z : Factorial) (P : ι → Pencil) [∀ i, (P i).IsArith] (fit : ∀ i, (P i).Fit)
    (a : ι → ℚ) (ha : ∀ i, 0 < a i)
    (j : ι) (hj : P j = Pencil.line) :
    ∃ (A : Arith.{0}) (_ : Shifts A) (_ : Provider A) (_ : ChainComplete A)
      (T : Tape A) (_ : T.Good) (J : T.Jets P), J.Valid z a ∧ J.Clones := by
  obtain ⟨t,ht⟩ := stations_reference pkg z
  have batch (i) : Nonempty (Batch z P a t i) := by
    classical
    obtain ⟨Ω⟩ := exists_window i
    let axes := insert j i.2.2
    let P' := P ∘ (Subtype.val : axes → _)
    have : ∀ i, (P' i).IsArith := fun i => inferInstanceAs (P i.val).IsArith
    obtain ⟨s⟩ := ht P' (fun _ => fit _) (a ∘ Subtype.val) (fun _ => ha _)
      ⟨j,Finset.mem_insert_self ..⟩ hj Ω.W Ω.pos
    obtain ⟨c,hn,e⟩ := s.provider.neutral (m := (Fintype.card Ω.E : ℝ)⁻¹) (by positivity)
    exact ⟨⟨Ω, axes, Finset.subset_insert .., s, c, e⟩⟩
  let b i := (batch i).some
  obtain ⟨r⟩ := exists_receipt (cats b) route
  obtain ⟨sh,p,e⟩ := r.provider_sector (fun i => (b i).s.provider)
  obtain ⟨g,h⟩ := finish r ha e
  exact ⟨r.arith,sh,p,r.chainComplete,tape r,g,jets r,h,clones r⟩

end Stitch
end BSD.P2.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
