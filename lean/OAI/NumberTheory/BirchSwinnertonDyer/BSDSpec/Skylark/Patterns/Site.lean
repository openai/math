module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Solution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Kit.RealDim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Channel


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

open BSD

namespace BSDSpec.Skylark.Patterns.Site
open Probe Stone Pattern

variable {S : Type} {m : Stage} [SemilatticeInf S] [OrderBot S] (D : (kit S m).RealDim)

def Disc (A : Type) := A

instance (A) : TopologicalSpace (Disc A) := ⊥
instance (A) : DiscreteTopology (Disc A) := ⟨rfl⟩
instance (A) [Nonempty A] : Nonempty (Disc A) := ‹Nonempty A›
instance (A) [Finite A] : Finite (Disc A) := ‹Finite A›

@[instance_reducible]
def stone : D.probe.Stone where
  X U := Disc (Letter U)
  fwd a := ⟨Arrow.toFun a, continuous_of_discreteTopology⟩
  fwd_id _ := rfl
  fwd_comp _ _ := rfl

def reader (s : S) : (stone D).Channel where
  rel {U} := agree U s
  fwd a _ _ h := respects a s h
  eq_quiet h _ _ huv := h (huv.anti bot_le)

@[instance_reducible]
def fields : Fields S (stone D) where
  alg s := (reader D s).privacy
  mono := fun _ _ h =>
    (Channel.privacy_le ..).mpr fun _ _ hx =>
      Channel.respects.read (fun _ _ huv => hx _ _ (huv.anti h))

variable {U V W : Pattern S m} {A : Type}

instance discrete : DiscreteTopology ((stone D).X U) := ⟨rfl⟩

def label (x : U.Letter → A) : (stone D).L U A :=
  ⟨x, fun _ => isOpen_discrete _⟩

def letter (U : Pattern S m) : (stone D).L U U.Letter :=
  label D id

theorem pull_letter (a : V ⟶ U) : (stone D).pull a (letter D U) = label D a := rfl

theorem solution_letter (U : Pattern S m) : (fields D).solution U (letter D U) :=
  fun _ ht => Channel.respects.read fun _ _ h => h.test ht

theorem solution_label (a : V ⟶ U) : (fields D).solution U (label D a) :=
  (solution_letter D U).pull a

theorem price_label (a : V ⟶ U) :
    (fields D).quiet.price (label D a) =
      ENNReal.ofReal (D.δ V - D.δ (fiber a)) :=
  ((reader D ⊥).price_eq _).trans (D.cost_silent_comp a)

theorem price_letter (U : Pattern S m) :
    (fields D).quiet.price (letter D U) = ENNReal.ofReal (D.δ U) :=
  ((reader D ⊥).price_eq _).trans (D.cost_silent U)

theorem loc_list {P : Probe} {V : P.C} {A : Type}
    (p : A → ∀ {W}, (W ⟶ V) → Prop) (ts : List A)
    (h : ∀ t ∈ ts, Loc (fun a => p t a)) :
    Loc (fun a => ∀ t ∈ ts, p t a) := by
  induction ts with
  | nil => exact Loc.pure fun _ _ ht => False.elim (List.not_mem_nil ht)
  | cons t ts ih => simp only [List.forall_mem_cons] at h ⊢; exact h.1.and (ih h.2)

/-- Solution labels are locally arrows. -/
theorem loc_arrow {x : (stone D).L V U.Letter} (h : (fields D).solution U x) :
    Loc (fun {W} a => ∃ b : W ⟶ U, label D (U := W) (Arrow.toFun b) = (stone D).pull a x) := by
  refine (loc_list (P := D.probe)
    (fun t _ a => (reader D t.reader).respects ((stone D).pull a (x.map t.f)))
    U.tests (fun t ht => (Channel.read_iff ..).mp (h t ht))).mono ?_
  intro W a ha
  let b : W ⟶ U := arrow ((stone D).pull a x) fun t ht => entails_iff.mpr (ha t ht)
  exact ⟨b,rfl⟩

theorem gain_eq (U : Pattern S m) : (fields D).gain U = ENNReal.ofReal (D.δ U) := by
  refine le_antisymm ((fields D).gain_le ?_)
    ((price_letter D U).ge.trans ((fields D).price_le_gain (solution_letter D U)))
  intro V x hx
  apply Privacy.price_le_local
  apply (loc_arrow D hx).mono
  rintro W a ⟨b,he⟩
  rw [← he]
  exact (price_label D b).le.trans
    (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr (D.fiber b)))

theorem bool_inf_eq (s t : S) :
    ((fields D).alg s ⊓ (fields D).alg t).info (fields D).quiet Bool =
      ENNReal.ofReal (D.δ (twice s t)) :=
  ((fields D).gain_twice ..).symm.trans (gain_eq ..)

theorem calibrated {v : S → ℝ}
    (h : ∀ s t, D.δ (twice s t) = v (s ⊓ t) * Real.log 2) :
    (fields D).Calibrated v := by
  intro s t
  have hn := D.nonneg (twice s t)
  rw [h] at hn
  exact ⟨nonneg_of_mul_nonneg_left hn (Real.log_pos (by norm_num)),
    (bool_inf_eq ..).trans (congrArg _ (h s t))⟩

end Site

theorem Law.calibrated {S : Type} [SemilatticeInf S] [OrderBot S]
    {v : S → ℝ} {d} (h : Law v d) :
    (Site.fields h.realDim).Calibrated v :=
  Site.calibrated _ h.twice

end BSDSpec.Skylark.Patterns

end OAI.NumberTheory.BirchSwinnertonDyer
