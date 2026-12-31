module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Section
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Loss
public import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Basic.ENNReal.Operations

/-!
# Entropy of Thread sets

Test forcing a member of S into T at a probe, paying minimal loss to restrict.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe

open Ar
open scoped ENNReal

variable {T K A : Type} [CommRing A] {P : Palette T K A} {U V W : Obj P}
  {p : Obj P → ℝ}
  {X Y : Type} [MulAction (Thread P) X] [MulAction (Thread P) Y]

@[expose]
def Stable (P : Palette T K A) [MulAction (Thread P) X] (S : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ m : Thread P, m • x ∈ S

private def bill (p : Obj P → ℝ) (U : Obj P) (x : X) (D : Set X) : ℝ≥0∞ :=
  ⨅ (V : Obj P) (f : Ar V U) (_ : f.Large) (_ : focus f • x ∈ D), fee p f

def h (p : Obj P → ℝ) (S D : Set X) : ℝ≥0∞ :=
  ⨆ (U : Obj P) (x : S), bill p U x.val D

variable {S D : Set X} {x : X}

private theorem bill_le (f : Ar V U) (hf : f.Large) (hx : focus f • x ∈ D) :
    bill p U x D ≤ fee p f :=
  iInf_le_of_le V (iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le hx le_rfl)))

private theorem le_bill {a : ℝ≥0∞}
    (ha : ∀ (V : Obj P) (f : Ar V U), f.Large → focus f • x ∈ D → a ≤ fee p f) :
    a ≤ bill p U x D := by
  simpa only [bill, le_iInf_iff] using ha

private theorem le_h (hx : x ∈ S) : bill p U x D ≤ h p S D :=
  le_iSup_of_le U (le_iSup_of_le (⟨x,hx⟩ : S) le_rfl)

private theorem h_le {a : ℝ≥0∞} (ha : ∀ U x, x ∈ S → bill p U x D ≤ a) : h p S D ≤ a :=
  iSup_le (fun _ => iSup_le (fun x => ha _ x.val x.property))

theorem h_mono {S' D' : Set X} (hs : S ⊆ S') (hd : D' ⊆ D) : h p S D ≤ h p S' D' :=
  h_le fun _ _ hx =>
    (le_bill fun _ f hf he => bill_le f hf (hd he)).trans (le_h (hs hx))

theorem h_zero (hp : Valid p) (hs : Stable P S) (hd : S ⊆ D) : h p S D = 0 :=
  le_antisymm (h_le fun _ _ hx =>
    (bill_le (Ar.id _) Large.id (hd (hs hx _))).trans hp.fee_id.le) zero_le

theorem h_empty (hne : S.Nonempty) : h p S ∅ = ⊤ := by
  obtain ⟨x,hx⟩ := hne
  exact top_unique ((le_bill (U := Obj.empty P) fun _ _ _ he => he.elim).trans (le_h hx))

theorem h_union {S' : Set X} : h p (S ∪ S') D ≤ max (h p S D) (h p S' D) :=
  h_le fun _ _ hx => hx.elim
    (fun hs => le_max_of_le_left (le_h hs))
    (fun hs => le_max_of_le_right (le_h hs))

theorem h_preimage (g : X → Y) (hg : ∀ (m : Thread P) x, g (m • x) = m • g x) (W : Set Y) :
    h p S (g ⁻¹' W) = h p (g '' S) W := by
  have e (U x) : bill p U x (g ⁻¹' W) = bill p U (g x) W := by simp [bill,hg]
  apply le_antisymm
  · exact h_le fun U x hx => (e U x).le.trans (le_h ⟨_,hx,rfl⟩)
  · apply h_le; rintro U _ ⟨x,hx,rfl⟩
    exact (e U x).ge.trans (le_h hx)

theorem h_triangle (hp : Valid p) (hs : Stable P S) (hd : Stable P D) (C : Set X) :
    h p S (D ∩ C) ≤ h p S D + h p (S ∩ D) C := by
  apply h_le
  intro U x hx
  rw [← tsub_le_iff_right]
  refine le_trans (le_bill (U := U) ?_) (le_h hx)
  intro V f hf he
  rw [tsub_le_iff_right, add_comm, ← tsub_le_iff_right]
  refine le_trans (le_bill (U := V) ?_) (le_h ⟨hs hx (focus f),he⟩)
  intro W g hg hq
  rw [tsub_le_iff_right, add_comm]
  refine (bill_le _ (hf.comp hg) ?_).trans (hp.fee_comp f g)
  rw [focus_comp, mul_smul]
  exact ⟨hd he _,hq⟩

private theorem of_quiet (hd : Stable P D) (hfin : h p S D < ⊤) (hx : x ∈ S)
    (g : Ar V U) (hg : g.Quiet) : focus g • x ∈ D := by
  have hb := (le_h (U := U) hx).trans_lt hfin
  simp only [bill,iInf_lt_iff] at hb
  obtain ⟨W,f,hf,he,_⟩ := hb
  obtain ⟨a,_,rfl⟩ := hf g hg
  rw [focus_comp, mul_smul]
  exact hd he _

theorem h_product (hp : Valid p) (hs : Stable P S) (hs' : S.Nonempty)
    (hd : Stable P D) (hfin : h p S D < ⊤)
    {N : Set Y} (hn : Stable P N) (hn' : N.Nonempty)
    {R : Set (X × Y)} (hr : Stable P R) :
    h p S (Prod.fst '' R) + h p N (Prod.snd '' (R ∩ Prod.fst ⁻¹' D)) ≤ h p (S ×ˢ N) R := by
  have := hs'.to_subtype
  have := hn'.to_subtype
  have : Nonempty (Obj P) := ⟨Obj.empty P⟩
  conv_lhs =>
    unfold h
    simp only [ENNReal.iSup_add]
    simp only [ENNReal.add_iSup]
  refine iSup_le fun U => iSup_le fun x => iSup_le fun V => iSup_le fun y => ?_
  let l := fst U V
  let r := snd U V
  let z := (focus l • x.val, focus r • y.val)
  have hz : z ∈ S ×ˢ N := ⟨hs x.property _, hn y.property _⟩
  refine le_trans (le_bill (U := U.prod V) ?_) (le_h hz)
  intro W f hf he
  simp only [z, Prod.smul_mk, ← mul_smul, ← focus_comp] at he
  let a := l.comp f
  refine le_trans (add_le_add
    (bill_le a (Large.fst.comp hf) ⟨_,he,rfl⟩)
    (bill_le f.second hf.second ?_)) (hp.fee_split f)
  have h₁ := hr he (focus a.includeFiber)
  simp only [Prod.smul_mk, ← mul_smul, ← focus_comp] at h₁
  have h₂ := of_quiet hd hfin x.property (a.comp a.includeFiber) a.include_quiet
  exact ⟨_, ⟨h₁,h₂⟩, rfl⟩

@[expose]
def Data.pull (P : Palette T K A) (S : Set A) : Set (Data P) :=
  {z | ∀ c, z.val c ∈ S}

theorem Data.stable_pull (S : Set A) : Stable P (Data.pull P S) := fun _ hx _ _ => hx _

/-- A kind is a packet of prescribed entropy relative to quiet. -/
theorem h_price (hp : Valid p) (k : K) :
    h p (Data.pull P (P.domain k)) (Data.pull P {x | P.quiet x}) =
      ENNReal.ofReal (P.price k) := by
  let V := Obj.one P k
  have e : p V = P.price k := by
    rw [hp.free (U := V) (fun _ hx => hx)]
    change ∑ _ : Unit, P.price k = _
    simp
  rw [← e]
  apply le_antisymm
  · refine h_le fun U x hx => ?_
    let f : Ar U V :=
      { fn := fun y => ⟨fun _ => x.val ⟨U,y⟩, fun _ => hx _⟩
        obs := fun _ => x.property _ }
    refine le_trans (bill_le _ (Large.includeFiber f) ?_) (hp.fee_include f)
    exact fun ⟨W,y⟩ => f.include_quiet ((Ar.trivial W f.fiber).fn y) ()
  · let x := testVar V ()
    have hx : x ∈ Data.pull P (P.domain k) := fun ⟨W,y⟩ =>
      ((Ar.trivial W V).fn y).property ()
    refine le_trans (le_bill (U := V) ?_) (le_h hx)
    intro U f _ he
    rw [hp.fee_quiet f]
    rintro y ⟨⟩
    specialize he ⟨U,y⟩
    change P.quiet (((Ar.trivial V V).fn (f.fn ((Ar.trivial U U).fn y))).val ()) at he
    rw [Ar.trivial_eq, Ar.trivial_eq] at he
    exact he

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe
