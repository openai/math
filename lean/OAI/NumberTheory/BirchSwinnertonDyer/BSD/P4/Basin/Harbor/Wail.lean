module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Spinnaker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Wharf

/-! # Restriction to a net; estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Harbor

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open Landing Soundings Rec Local Filling SharedCat Adic
open P2 P3.Paired Sound Shore Depth Log Keel _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

set_option maxHeartbeats 60000

variable {B : Basin} {Y : Primary} {p : Nat.Primes} {d : ℤ → ℝ}
  {s : Soundings} {S Ω : Finset Nat.Primes} {r : Radius p}
  (h : B.Harbor Y s S Ω r d) (g : B.Gravel)

local notation "X" => B.pair Y
local notation "b" => basin (B.pair Y) p p
local notation "τ" => g.raft Y p d
local notation "K" => keel B.R p
local notation "R" => B.reservoir Y p
local notation "U" => PairedSlot.term (Raft.slot (g.raft Y p d))

include h g in
lemma maestro : B.Maestro Y d :=
  ⟨(h.chart g).poly, s, B.stream_aim h.brisk h.fast.1 h.fast.2⟩

def deck : Buoy (b).complex U where
  net := (b).totals (s.shallows S X p p)
  net_sub := (h.brisk.stable_shallows p p (h.chart g).seas).isSub
  le_all t i := by rw [(h.chart g).shallows_total]; exact le_iSup (fun t => ((U) i).U t 0) t
  net_le T l := by rw [(h.chart g).shallows_total]; exact iSup_le l


lemma deck_le : (h.deck g).net ≤ (b).totals (trench X p p) :=
  fun _ => (h.deck g).net_le _ (fun _ => g.deep_patch ..)

def wail : Bugle (b).complex U (B.spillway Y p) where
  toBuoy := h.deck g
  readout := (h.deck g).net_sub.ofLE (stable_trench X p p).isSub (h.deck_le g) ≫ g.deluge Y p

lemma rain (t : ℝ) (i : ℤ) :
    (h.wail g).set t i ≫ (h.wail g).readout.f i = g.setTrench Y p d t i ≫ (g.deluge Y p).f i := by
  unfold wail Buoy.set
  erw [HomologicalComplex.comp_f, HomologicalComplex.IsSub.ofLE_f, ← assoc, ofLE_comp_ofLE]

lemma wail_read (t u : ℝ) (hu : r₀.a ≤ u) (i : ℤ) :
    (h.wail g).read t u i = ((g.chant Y p d u hu).tune i).app t := by
  rw [Bugle.read, ← assoc, rain, assoc]
  exact g.set_deluge_survey ..

lemma wail_stage {t : ℝ} (ht : r₀.a ≤ t) (i : ℤ) :
    (h.wail g).read t t i ≫ (R).enter t i =
      (h.wail g).set t i ≫ (h.wail g).readout.f i := by
  rw [wail_read _ _ _ _ ht, Gravel.chant_enter _ _ _ _ _ le_rfl, rain]

include h in
private lemma plank (t u : ℝ) (hu : r₀.a ≤ u) (q : ℕ)
    (lo : r₀.ell ≤ grid p q) (hi : u ≤ grid p (q+1)) :
    Big bill fun (i : ℤ) (k : ℕ) => ∀ j : ℕ,
      ((g.chant Y p d u hu).tune i).surf t j ≤
        Adic.scale p ((j / p.val^(q+1) : ℕ) - (k : ℤ)) ((K).bunk (B.spire Y) u i) := by
  refine ((g.chant_melodic Y p d hu lo hi).decay (h.maestro g) t).mono fun i k h j => ?_
  by_cases e : i = 0
  · subst i
    have z := (blank_slot («X» := X) (p := p) (B.song Y).motif).of_mono ((U 0).U t 0).arrow
    unfold Ripple.surf
    exact (image_eq_bot_iff.mpr (z.eq_of_src _ _)).le.trans bot_le
  · rw [Keel.bunk, Keel.wtVec, Function.update_of_ne e]
    exact h j


lemma wail_cost {t : ℝ} (ht : r₀.a ≤ t) :
    Lighter p bill (fun i => imageSubobject ((h.wail g).read t t i))
      ((K).bunk (B.spire Y) t) := by
  obtain ⟨q,u⟩ := grid_cofinal p (max r₀.ell t)
  refine (h.plank g t t ht q ((le_max_left ..).trans u)
    ((le_max_right ..).trans (u.trans ((grid_strictMono p).monotone (Nat.le_succ q))))).mono
    fun i k m => (scale_nat_gc _ _ _ _).mpr ?_
  dsimp only
  rw [h.wail_read g _ _ ht]
  simpa using m 0

lemma wail_decay (t : ℝ) :
    Big bill fun (i : ℤ) (k : ℕ) => ∀ j,
      imageSubobject (((U i).maps_x j t 0).restrict ≫ (h.wail g).read t r.cut i)
        ≤ Adic.scale p ((j / p.val^r.q : ℕ) - (k : ℤ)) ((K).bunk (B.spire Y) r.cut i) := by
  have hi : r₀.a ≤ r.cut := (le_trans (by radii₀) h.broad.reach)
  have s := Nat.sub_add_cancel h.broad.succ
  refine (h.plank g t r.cut hi _ h.broad.margin (by rw [s];exact le_rfl)).mono
    fun i k m j => ?_
  rw [s] at m
  rw [h.wail_read g _ _ hi]
  exact m j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Harbor
