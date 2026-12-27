module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Finishing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.VenueSlots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchored.UL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fog

/-!
# Assembly of simultaneous approximation

Ultralimit restores all places at once. Gaussian displacement of
selected states gives tightness, so the rays obtained after width
adjustment remain available. Finally saturate once more, realize
the palette and optical (slot kernel) conclusions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open CAT H2 P2 Count _root_.Filter Filter

variable {σ : Scale} {F : Level} {t : Tariff}

/-- Rolls eventually covering each place even after losing their last prime,
with an encore (finished palette) for each. -/
structure Reel (t : Tariff) (σ : Scale) (F : Level) where
  l : Ultrafilter ℕ
  roll : ℕ → Roll F
  cover (v : FPlace F) : ∀ᶠ n in l, v ∈ (roll n).core
  stage (n) : Encore t σ F (roll n).core

namespace Reel

open Anchored
variable (s : Reel t σ F)

abbrev seq := fun n => (s.stage n).A

lemma fits {D} (x : Row s.seq none D) (hb : UL.Bd s.l 0 x)
    (hx : ∀ n, x n ∈ (s.stage n).Q.set none D) :
    Fits s.l s.seq x := by
  apply Raw.Misty.near
  exact Raw.Misty.of_fog hb (.of_forall fun n => ((s.stage n).dyadic _).fog (hx n))

lemma tuned : Tuned s.l s.seq :=
  fun _ _ => s.fits _ (bounded_c ..) fun _ => Bouquet.anchor ..

abbrev arena := ul s.l s.seq s.tuned

variable (v : FPlace F)

open Classical in
def rows {D : CountCat σ} (y : Trace v.p D) : Row s.seq (some v) (tag D) :=
  fun n => if hv : v ∈ (s.roll n).core then ((s.stage n).P.sketch v hv).mark y else 0

lemma rows_eq {D : CountCat σ} (y : Trace v.p D) (n) (hv : v ∈ (s.roll n).core) :
    s.rows v y n = ((s.stage n).P.sketch v hv).mark y := by
  unfold rows
  exact _root_.dite_eq_left hv

lemma slot {D : CountCat σ} (y : Trace v.p D) :
    Anchored.Slot s.l s.seq (load s.l s.seq (s.rows v y)) (s.rows v y) := by
  apply slot_some
  refine ⟨√((Trace.full y.dies 0).energy y),?_⟩
  filter_upwards [s.cover v] with n hv
  rw [dist_comm,s.rows_eq v y n hv]
  exact Real.le_sqrt_of_sq_le (Sketch.norm ..).le

def sketch : Sketch s.arena.toBurner v where
  mark y := load s.l s.seq (s.rows v y)
  centered y := by
    apply (s.slot v y).centered
    filter_upwards [s.cover v] with n hv
    rw [s.rows_eq v y n hv]
    exact Sketch.centered ..
  full h _ ht := by
    refine (s.slot v _).eq (slot_c s.tuned ..) ?_
    filter_upwards [s.cover v] with n hv
    rw [s.rows_eq v _ n hv]
    exact Sketch.full _ h ht
  dist_mark y z := by
    refine tendsto_nhds_unique_of_eventuallyEq (((s.slot v y).dist_lim (s.slot v z)).pow 2)
      tendsto_const_nhds ?_
    filter_upwards [s.cover v] with n hv
    rw [s.rows_eq v y n hv,s.rows_eq v z n hv]
    exact Sketch.dist_mark ..
  emits y z d h := by
    refine (s.slot v y).emits (s.slot v z) ?_
    filter_upwards [s.cover v] with n hv
    rw [s.rows_eq v y n hv,s.rows_eq v z n hv]
    exact Sketch.emits _ _ _ d h

def palette : Palette s.arena.toBurner Set.univ := ⟨fun v _ => s.sketch v⟩

lemma run {r : Request σ F} {M : Radix σ}
    (x : Row s.seq none (tag (r.reel M)))
    (hx : ∀ n, x n ∈ (s.stage n).Q.set none _) (hr : ∀ n, (s.stage n).P.Runner t r M (x n)) :
    s.palette.Runner t r M (load s.l s.seq x) := by
  have hb : UL.Bd s.l 0 x :=
    ⟨√r.rank, .of_forall fun n => (dist_comm ..).trans_le (Real.le_sqrt_of_sq_le (hr n).norm)⟩
  have k := slot_none _ _ hb (s.fits _ hb hx)
  refine ⟨k.centered (.of_forall fun n => (hr n).centered),
    le_of_tendsto' (k.norm_lim.pow 2) (fun n => (hr n).norm),
    k.h_le (.of_forall fun n => (hr n).height),?_⟩
  intro u _ h hh
  have z := (k.scale h).R u
  refine ⟨z.emits (slot_c s.tuned ..) ((s.cover u).mono fun n hu => ((hr n).writes _ hu _ hh).1),
    z.emits (s.slot _ _) ?_⟩
  filter_upwards [s.cover u] with n hu
  rw [s.rows_eq u _ n hu]
  exact ((hr n).writes _ hu _ hh).2

lemma complete : s.palette.Complete t := by
  intro r M hM
  choose x hx hr using fun n => (s.stage n).finished.2 r M hM
  exact ⟨_,s.run x hx hr⟩

variable {o : Set (FPlace F) → Ornament (places F)}

lemma encore (hc : Closes o) (ho : ∀ n, (o (s.roll n).all).On (s.seq n).toHSystem) :
    ∃ E : Encore t σ F Set.univ, (o Set.univ).On E.A.toHSystem := by
  apply s.complete.finishUp
  exact hc s.l _ (fun u => (s.cover u).mono fun n hu => (s.roll n).core_subset hu) _ ho

end Reel

lemma encore {o : Set (FPlace F) → Ornament (places F)} (hc : Closes o)
    (hf : ∀ s : Finset (FPlace F), s.Nonempty → FD t σ F s (o s)) :
    ∃ E : Encore t σ F Set.univ, (o Set.univ).On E.A.toHSystem := by
  obtain ⟨f,h⟩ := Roll.reaches F
  choose E hE using fun n => (hf _ (f n).nonempty).finish
  let s : Reel t σ F := ⟨Ultrafilter.of atTop,f,
    fun v => (h v).filter_mono (Ultrafilter.of_le atTop), E⟩
  exact s.encore hc hE

open Slot

theorem assemble (hin : Input) :
    ∃ t : Tariff, ∀ F : Level,
    ∃ o : Ornament (places F),
      Approx.Warm o.theory ∧
      (∀ {G : Rig} (S : HSystem (places F) G),
        o.On S → Sync.Markable Set.univ S.toSystem S.h) ∧
      ∀ σ : Scale, ∃ (G : Rig) (U : Anchored (places F) G σ),
        o.On U.toHSystem ∧
        ∃ Q : Bouquet U, (∀ A, HasDyadic (Q.set none A)) ∧
          ∃ (R : Realm Q (CC σ)) (L : Lens R.atlas), Ready L t (prism σ) := by
  obtain ⟨t,h⟩ := hin
  refine ⟨t,fun F => ?_⟩
  obtain ⟨o,hw,hm,hc,hf⟩ := h F
  refine ⟨_,hw,hm,fun σ => ?_⟩
  obtain ⟨E,hE⟩ := encore hc (hf σ)
  obtain ⟨R⟩ := exists_realm E.Q (CC σ)
  exact ⟨_,E.A,hE,E.Q,E.dyadic,R,_,(E.finished.1.venue R).ready (E.finished.supply R)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
