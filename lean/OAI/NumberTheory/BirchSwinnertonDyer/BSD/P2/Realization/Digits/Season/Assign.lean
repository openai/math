module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Provisional

/-!
# From expressions to assignment
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

namespace Season

variable {R} (b : Season R) {S T : Set ℝ}

/-- Countable axis set used by expressions, countable fixing set within S. -/
structure Axes (S : Set ℝ) where
  useSet : Set ℝ
  used : useSet.Countable
  fixSet : Set ℝ
  small : fixSet.Countable
  sub : fixSet ⊆ S

def piece (a : Axes S) : Pack R :=
  b.prov a.useSet ⊓ stuck R a.fixSet

lemma collects (S) : Collects (b.piece (S := S)) := by
  intro c hc
  have := hc.to_subtype
  let sup : Axes S :=
    { useSet := ⋃ a : c, a.val.useSet
      used := Set.countable_iUnion (fun a => a.val.used)
      fixSet := ⋃ a : c, a.val.fixSet
      small := Set.countable_iUnion (fun a => a.val.small)
      sub := Set.iUnion_subset (fun a => a.val.sub) }
  refine ⟨sup, fun a ha => inf_le_inf (b.prov_mono ?_) (stuck_mono R ?_)⟩
  · exact Set.subset_iUnion (fun x : c => x.val.useSet) ⟨a,ha⟩
  · exact Set.subset_iUnion (fun x : c => x.val.fixSet) ⟨a,ha⟩

/-- Assigned package, at arbitrary S. -/
def assign (S : Set ℝ) : Pack R := ⨆ a : Axes S, b.piece a

lemma firm (S) : Firm b.w (b.assign S) :=
  Firm.iSup (b.collects S) fun _ => (b.firm_prov _).inf (firm_stuck ..)

lemma piece_le (a : Axes S) : b.piece a ≤ b.assign S := le_iSup b.piece a

lemma prov_le (cs : S.Countable) : b.prov S ≤ b.assign S :=
  (le_inf le_rfl (b.prov_stuck S)).trans (b.piece_le ⟨S,cs,S,cs,.rfl⟩)

lemma license (cs : S.Countable) : b.seed S ≤ (b.assign S).1 :=
  (b.seed_le S).trans (b.prov_le cs).1

lemma mono : Monotone b.assign :=
  fun _ _ h => iSup_le fun a => b.piece_le { a with sub := a.sub.trans h }

lemma le_full (S) : b.assign S ≤ b.full.assign S :=
  iSup_mono fun _ => inf_le_inf (b.prov_le_full _) le_rfl

lemma paint (S) : b.assign S ≤ painted R :=
  iSup_le fun _ => inf_le_left.trans (b.prov_paint _)

lemma fixed (S) : b.assign S ≤ stuck R S :=
  iSup_le fun a => inf_le_right.trans (stuck_mono R a.sub)

lemma piece_small (a : Axes S) : b.piece a ≤ b.assign a.fixSet :=
  b.piece_le { a with sub := .rfl }

section

variable {p : Nat.Primes} {j : ℕ} {I : Type} [Finite I]
    {A : Subobject (Power (R.Wmod (p.val^j)) I)} {f : Word R}

lemma good_small (h : ((b.assign S).1 p j).Good A) :
    OnCountable S (fun T => ((b.assign T).1 p j).Good A) :=
  let ⟨a,ha⟩ := (b.collects S).good.mp h
  ⟨a.fixSet,a.small,a.sub,(b.piece_small a).1 p j ha⟩

lemma rat_small (h : f ∈ (b.assign S).2) :
    OnCountable S (fun T => f ∈ (b.assign T).2) :=
  let ⟨a,ha⟩ := pack_snd.mp h
  ⟨a.fixSet,a.small,a.sub,(b.piece_small a).2 ha⟩

lemma good_of_fixed (ct : T.Countable) (h : ((b.assign S).1 p j).Good A)
    (ht : (pinned R T _).Good A) : ((b.assign T).1 p j).Good A :=
  let ⟨a,ha⟩ := (b.collects S).good.mp h
  (b.piece_le ⟨a.useSet,a.used,T,ct,.rfl⟩).1 p j
    (pack_inf_good.mpr ⟨(pack_inf_good.mp ha).1,ht⟩)

lemma rat_of_fixed (ct : T.Countable) (h : f ∈ (b.assign S).2)
    (ht : Still R T f) : f ∈ (b.assign T).2 :=
  let ⟨a,ha⟩ := pack_snd.mp h
  (b.piece_le ⟨a.useSet,a.used,T,ct,.rfl⟩).2 ⟨ha.1,ht⟩

lemma hut_small {x : End R.W.arch} (h : x ∈ hut (b.assign S).2) :
    OnCountable S (fun T => x ∈ hut (b.assign T).2) := by
  obtain ⟨a,ha⟩ := (b.collects S).home h
  exact ⟨a.fixSet,a.small,a.sub,hut_mono (b.piece_small a).2 ha⟩

end

lemma move (S) (γ : R.Γ) :
    b.assign S ≤ look γ (b.assign (R.axis γ '' S)) := by
  refine iSup_le fun a => ?_
  have h := b.piece_le
    (show Axes (R.axis γ '' S) from
      ⟨_,a.used.image (R.axis γ),_,a.small.image _,Set.image_mono a.sub⟩)
  constructor
  · intro p j I _ A ha
    obtain ⟨g,f⟩ := pack_inf_good.mp ha
    exact h.1 p j (pack_inf_good.mpr
      ⟨(b.prov_move _ γ).1 p j g,(stuck_move R _ γ).1 p j f⟩)
  · intro x hx
    exact h.2 ⟨(b.prov_move _ γ).2 hx.1,(stuck_move R _ γ).2 hx.2⟩

/-! ## Compatibility after moving expressions -/

/-- Move the use-set off T; the whole piece embeds in the moved package. -/
lemma spare (a : Axes S) (ct : T.Countable) (d : Disjoint a.fixSet T) :
    ∃ U : Set ℝ, U.Countable ∧ Disjoint U T ∧ b.piece a ≤ b.prov U := by
  obtain ⟨γ,h,k⟩ := Fixed.move R.axis_surjective a.used a.small ct d
  refine ⟨_,a.used.image _,k,?_,?_⟩
  · intro p j I _ A ha
    obtain ⟨g,f⟩ := pack_inf_good.mp ha
    have e : moveSub γ A = A := f γ h
    rw [← e]
    exact (b.prov_move _ γ).1 p j g
  · intro x hx
    have e : moveWord γ x = x := hx.2 γ h
    rw [← e]
    exact (b.prov_move _ γ).2 hx.1

lemma cross_piece (a : Axes S) (c : Axes T) (d : Disjoint S T) :
    Cross (b.piece a) (b.piece c) := by
  obtain ⟨U,cu,du,lu⟩ := b.spare a c.small (d.mono a.sub c.sub)
  obtain ⟨V,cv,dv,lv⟩ := b.spare c cu du.symm
  exact (b.prov_cross cu cv dv.symm).mono lu lv

theorem cross (d : Disjoint S T) : Cross (b.assign S) (b.assign T) where
  stable hy _ _ _ h :=
    let ⟨c,hc⟩ := (b.collects T).mem.mp hy
    let ⟨a,ha⟩ := (b.collects S).good.mp h
    (b.cross_piece a c d).stable hc ha
  comm hf hg :=
    let ⟨a,ha⟩ := pack_snd.mp hf
    let ⟨c,hc⟩ := pack_snd.mp hg
    (b.cross_piece a c d).comm ha hc

theorem watch (hg : b.guard = true) (ct : T.Countable) (d : Disjoint S T)
    {g : Word R} {i : Integral g} (spec : Spectator T i) :
    Watch (b.assign S) i := by
  have hw (a : Axes S) : Watch (b.piece a) i :=
    let ⟨_,_,du,lu⟩ := b.spare a ct (d.mono_left a.sub)
    (b.prov_watch hg ct du spec).mono lu
  constructor
  · intro p j I _ A h
    obtain ⟨a,ha⟩ := (b.collects S).good.mp h
    exact (hw a).stable p j ha
  · intro f h
    obtain ⟨a,ha⟩ := pack_snd.mp h
    exact (hw a).comm ha

end Season

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
