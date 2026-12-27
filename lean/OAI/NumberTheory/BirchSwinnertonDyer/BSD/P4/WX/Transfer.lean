module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Reindex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsReindex

/-!
Transfer across pure reindexing of window families:
* pullback (to a subtype or more generally an injection with
  equivalent size controls) of `Has` on regular slots, given a light
  source budget; of `Works` likewise;
* gluing for a finite cover by subtypes (no light hypothesis).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open SharedCat P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} (W : WX C)
variable {ps : List (Cut W.T)} {d : W.T} {x y : W.α → Wrd W.I}
  {f : ∀ i, WOp (x i) (y i)} {k : Gate W.b W.I}

section

variable {β : Type}
variable (hb : W.b.Light) (r : β → W.α) {c : Budget β}
  (le : (W.b.comp r).LinLe c) (hi : Function.Injective r)
  (hl : Lin (W.b.comp r).u c.u)
local notation "V" => W.pull r c
local notation "t" => LegTwist.reindexMap r le

private lemma fits_pull :
    W.station.Reindex r le (V).station t where
  eval _ _ := rfl
  rays := LegTwist.reindexMap_rays r le
  valid h := ModelPlan.Valid.reindex h r le
  fits := W.pullStep_fits r le

include hb hi hl

private lemma pull_left [Nonempty β] :
    ∃ s, Function.LeftInverse s r ∧ (c.comp s).LinLe W.b := by
  classical
  inhabit β
  let s i := if h : i ∈ Set.range r then h.choose else default
  refine ⟨s, fun j => ?_, hb.linLe_iff.mpr ?_⟩
  · have h := Set.mem_range_self (f := r) j
    exact (dite_eq_left h).trans (hi h.choose_spec)
  · refine Lin.trans ?_ (hl.comp s)
    refine (Lin.ite (fun i => i ∈ Set.range r) (.refl W.b.u)
      (.const _ (W.b.u (r default)))).congr (fun i => ?_)
    change _ = W.b.u (r (s i))
    by_cases h : i ∈ Set.range r
    · simp only [s, dite_eq_left h, ite_eq_left h, h.choose_spec]
    · simp only [s, dite_eq_right h, ite_eq_right h]

lemma surjective_reindexMap :
    Function.Surjective (t : TMap W.T (V).T) := by
  intro e
  cases isEmpty_or_nonempty β
  · exact ⟨0, LegTwist.ext_eval (fun i => isEmptyElim (α := β) i)⟩
  · obtain ⟨s,l,le'⟩ := W.pull_left hb r hi hl
    exact ⟨e.reindex s le', LegTwist.ext_eval fun i =>
      show e.eval (s (r i)) = e.eval i from congrArg _ (l i)⟩

lemma extends_valid (v) (h : (V).Valid v) :
    ∃ u, W.Valid u ∧ u ∘ r = v := by
  cases isEmpty_or_nonempty β
  · exact ⟨_, ModelPlan.Valid.one W.b W.allows, funext (fun i => isEmptyElim (α := β) i)⟩
  · obtain ⟨s,l,le'⟩ := W.pull_left hb r hi hl
    exact ⟨v ∘ s, (h.reindex s le').replace_block W.allows,
      funext (fun i => congrArg v (l i))⟩

lemma has_pull
    (hx : (V).station.Slot (ps.map (t).cut) (x ∘ r))
    (hy : (V).station.Slot (ps.map (t).cut) (y ∘ r))
    (hf : W.station.Has ps d f) :
    (V).station.Has (ps.map (t).cut) (d.reindex r le) (fun i => f (r i)) :=
  (W.fits_pull r le).has (W.surjective_reindexMap hb r le hi hl) hx hy hf

lemma has_pull_gate (hk : k.WF)
    (hf : W.station.Has (k.cuts W.dial) d f) :
    (V).station.Has ((k.reindex r le.lin).cuts (V).dial) (d.reindex r le)
      (fun i => f (r i)) :=
  have := (V).standard
  (W.fits_pull r le).has_gate (W.surjective_reindexMap hb r le hi hl) hk hf

lemma works_pull (hf : W.station.Works k d f) :
    (V).station.Works (k.reindex r le.lin) (d.reindex r le) (fun i => f (r i)) :=
  have := (V).standard
  (W.fits_pull r le).works (W.surjective_reindexMap hb r le hi hl)
    (W.extends_valid hb r hi hl) hf

end

section
variable (i : W.α)
local notation "r" => fun (_ : Unit) => i
local notation "le₀" => Budget.linLe_finite (W.b.comp r) (WX.b (W.spot i))
local notation "le₁" => Budget.linLe_finite (ι := Unit) (WX.b (W.spot i)) (W.b.comp r)
local notation "V" => W.spot i

abbrev spotT : TMap W.T (V).T := LegTwist.reindexMap r le₀
abbrev spotGate (k : Gate W.b W.I) : Gate (V).b (V).I := k.reindex r (le₀).lin

lemma spotStep_tm : (W.spotStep i).tm = W.spotT i := W.pullStep_tm r le₀

lemma spotGate_cuts (k : Gate W.b W.I) :
    (W.spotGate i k).cuts (V).dial = (k.cuts W.dial).map (W.spotT i).cut :=
  (W.fits_pull r le₀).gate k

lemma has_spot (hb : W.b.Light)
    (hx : (V).station.Slot (ps.map (W.spotT i).cut) (fun _ => x i))
    (hy : (V).station.Slot (ps.map (W.spotT i).cut) (fun _ => y i))
    (hf : W.station.Has ps d f) :
    (V).station.Has (ps.map (W.spotT i).cut) (W.spotT i d) (fun _ => f i) :=
  W.has_pull hb r le₀ (Function.injective_of_subsingleton _) (le₁).lin hx hy hf

lemma has_spot_gate (hb : W.b.Light) (hk : k.WF)
    (hf : W.station.Has (k.cuts W.dial) d f) :
    (V).station.Has ((W.spotGate i k).cuts (V).dial) (W.spotT i d) (fun _ => f i) :=
  W.has_pull_gate hb r le₀ (Function.injective_of_subsingleton _) (le₁).lin hk hf

lemma works_spot (hb : W.b.Light) (hf : W.station.Works k d f) :
    (V).station.Works (W.spotGate i k) (W.spotT i d) (fun _ => f i) :=
  W.works_pull hb r le₀ (Function.injective_of_subsingleton _) (le₁).lin hf

end

section
variable (a : Set W.α)
local notation "r" => (Subtype.val : a → W.α)
local notation "le₀" => Budget.LinLe.refl (W.b.comp r)

abbrev rc : WX C := W.pull r (W.b.comp r)
local notation "V" => W.rc a

abbrev rcT : TMap W.T (V).T := LegTwist.reindexMap r le₀
abbrev rcGate (k : Gate W.b W.I) : Gate (V).b (V).I := k.reindex r (le₀).lin
abbrev rcStep : W.Step V := W.pullStep r _ le₀

lemma rcStep_tm : (W.rcStep a).tm = W.rcT a := W.pullStep_tm r le₀

lemma rcGate_cuts (k : Gate W.b W.I) :
    (W.rcGate a k).cuts (V).dial = (k.cuts W.dial).map (W.rcT a).cut :=
  (W.fits_pull r le₀).gate k

lemma valid_rc (hx : W.Valid x) : (V).Valid (fun i : a => x i) := hx.comp _

lemma has_rc (hb : W.b.Light)
    (hx : (V).station.Slot (ps.map (W.rcT a).cut) (fun i : a => x i))
    (hy : (V).station.Slot (ps.map (W.rcT a).cut) (fun i : a => y i))
    (hf : W.station.Has ps d f) :
    (V).station.Has (ps.map (W.rcT a).cut) (W.rcT a d) (fun i : a => f i) :=
  W.has_pull hb r le₀ Subtype.val_injective (le₀).lin hx hy hf

lemma has_rc_gate (hb : W.b.Light) (hk : k.WF)
    (hf : W.station.Has (k.cuts W.dial) d f) :
    (V).station.Has ((W.rcGate a k).cuts (V).dial) (W.rcT a d) (fun i : a => f i) :=
  W.has_pull_gate hb r le₀ Subtype.val_injective (le₀).lin hk hf

lemma works_rc (hb : W.b.Light) (hf : W.station.Works k d f) :
    (V).station.Works (W.rcGate a k) (W.rcT a d) (fun i : a => f i) :=
  W.works_pull hb r le₀ Subtype.val_injective (le₀).lin hf

end

section
variable {κ : Type*} [Finite κ] (A : κ → Set W.α) (hc : ∀ i, ∃ j, i ∈ A j)
include hc

lemma has_cover
    (hx : W.station.Slot ps x) (hy : W.station.Slot ps y)
    (hf : ∀ j, (W.rc (A j)).station.Has (ps.map (W.rcT (A j)).cut)
      (W.rcT (A j) d) (fun i : A j => f i)) :
    W.station.Has ps d f :=
  Station.has_cover A hc hx hy fun j =>
    (W.fits_pull (Subtype.val : A j → W.α) .rfl).pullHas (hf j)

lemma has_cover_gate
    (hk : k.WF) (hx : W.Valid x) (hy : W.Valid y)
    (hf : ∀ j, (W.rc (A j)).station.Has
      ((W.rcGate (A j) k).cuts (W.rc (A j)).dial)
      (W.rcT (A j) d) (fun i : A j => f i)) :
    W.station.Has (k.cuts W.dial) d f :=
  Station.has_cover A hc (W.station.gate hk hx) (W.station.gate hk hy) fun j =>
    (W.fits_pull (Subtype.val : A j → W.α) .rfl).pullHas_gate (hf j)

lemma works_cover
    (hk : k.WF) (hx : W.Valid x) (hy : W.Valid y)
    (hf : ∀ j, (W.rc (A j)).station.Works
      (W.rcGate (A j) k) (W.rcT (A j) d) (fun i : A j => f i)) :
    W.station.Works k d f :=
  Station.works_cover A hc hk hx hy fun j =>
    (W.fits_pull (Subtype.val : A j → W.α) .rfl).pullWorks (hf j)

end

lemma valid_empty [IsEmpty W.α] (x) : W.Valid x :=
  (show x = (fun _ => 1) from funext (fun i => isEmptyElim i)).symm ▸
    ModelPlan.Valid.one W.b W.allows

lemma works_empty [IsEmpty W.α] (hk : k.WF) :
    W.station.Works k d f :=
  W.works_cover (κ := Empty) Empty.elim (fun i => isEmptyElim i)
    hk (W.valid_empty _) (W.valid_empty _) (fun j => j.elim)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
