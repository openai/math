module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Packets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Digits.Zoo.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Hut

/-!
# Recovery closure rules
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

variable {R} {p : Nat.Primes} {i j : ℕ} {w : Well}

abbrev first (P : Systems R) : PrimeSets R := fun p => (P p 1).maps

lemma first_mono : Monotone (first (R := R)) :=
  fun _ _ h p => PPSystem.maps_mono (h p 1)

lemma screen_mono (w : Well) {s s' : PrimeSets R} {t t' : Set (Word R)}
    (hs : s ≤ s') (ht : t ⊆ t') : screen w s t ≤ screen w s' t' :=
  screen_le w hs (ht.trans (subset_screen w))

/-- Closure requirements. The arch clause is an extra rule. -/
structure Firm (w : Well) (P : Pack R) : Prop where
  red {p : Nat.Primes} {i j : ℕ} (h : i ≤ j) {x : At R (p.val^j)} :
    x ∈ (P.1 p j).maps → R.red (pow_dvd_pow _ h) x ∈ (P.1 p i).maps
  acts {p : Nat.Primes} {κ : Coil R p} {f} :
    f ∈ P.2 → κ.Acts f → ∀ j, κ.entry j ∈ (P.1 p j).maps
  tracks {p : Nat.Primes} {κ : Coil R p} :
    Tracks (fun j A => (P.1 p j).Good A) κ → ∀ j, κ.entry j ∈ (P.1 p j).maps
  shadows {f : Word R} :
    Integral f → Shadows (fun p j A => (P.1 p j).Good A) f → f ∈ P.2
  hearth {f : Word R} :
    Integral f → arch R f ∈ hut P.2 → f ∈ P.2
  test {f : Word R} :
    f ∈ screen w (first P.1) P.2 → f ∈ P.2

lemma pack_inf_good {P Q : Pack R} {I : Type} [Finite I]
    {A : Subobject (Power (R.Wmod (p.val^j)) I)} :
    ((P ⊓ Q).1 p j).Good A ↔ (P.1 p j).Good A ∧ (Q.1 p j).Good A :=
  PPSystem.inf_good

lemma pack_inf_mem {P Q : Pack R} {x : At R (p.val^j)} :
    x ∈ ((P ⊓ Q).1 p j).maps ↔ x ∈ (P.1 p j).maps ∧ x ∈ (Q.1 p j).maps :=
  pack_inf_good

namespace Firm

theorem inf {P Q : Pack R} (hp : Firm w P) (hq : Firm w Q) :
    Firm w (P ⊓ Q) where
  red i _ h := pack_inf_mem.mpr
    ⟨hp.red i (pack_inf_mem.mp h).1,hq.red i (pack_inf_mem.mp h).2⟩
  acts h c j := pack_inf_mem.mpr ⟨hp.acts h.1 c j,hq.acts h.2 c j⟩
  tracks h j := pack_inf_mem.mpr
    ⟨hp.tracks (h.mono fun _ _ ha => (pack_inf_good.mp ha).1) j,
     hq.tracks (h.mono fun _ _ ha => (pack_inf_good.mp ha).2) j⟩
  shadows i h :=
    ⟨hp.shadows i (h.mono fun _ _ _ ha => (pack_inf_good.mp ha).1),
     hq.shadows i (h.mono fun _ _ _ ha => (pack_inf_good.mp ha).2)⟩
  hearth i h := ⟨hp.hearth i (hut_mono inf_le_left h),hq.hearth i (hut_mono inf_le_right h)⟩
  test h :=
    ⟨hp.test (screen_mono w (first_mono inf_le_left) Set.inter_subset_left h),
     hq.test (screen_mono w (first_mono inf_le_right) Set.inter_subset_right h)⟩

end Firm

/-- Countably directed family. -/
def Collects {ι : Type} (P : ι → Pack R) : Prop :=
  ∀ c : Set ι, c.Countable → ∃ b, ∀ a ∈ c, P a ≤ P b

variable {ι : Type} {P : ι → Pack R}

namespace Collects
variable (d : Collects P)
include d

lemma good {I : Type} [Finite I] {A : Subobject (Power (R.Wmod (p.val^j)) I)} :
    ((⨆ a, P a).1 p j).Good A ↔ ∃ a, ((P a).1 p j).Good A := by
  rw [Prod.fst_iSup,iSup_apply,iSup_apply]
  apply PPSystem.iSup_good (elen_finite _ _)
  intro c hc
  obtain ⟨b,h⟩ := d c hc
  exact ⟨b,fun a ha => (h a ha).1 p j⟩

lemma mem {x : At R (p.val^j)} :
    x ∈ ((⨆ a, P a).1 p j).maps ↔ ∃ a, x ∈ ((P a).1 p j).maps :=
  d.good

lemma first_eq : first (⨆ a, P a).1 = ⨆ a, first (P a).1 := by
  funext p
  rw [iSup_apply]
  ext x
  exact d.mem.trans Set.mem_iUnion.symm

lemma seq (p : ℕ → Nat.Primes) (j : ℕ → ℕ)
    (A : ∀ n, Bin R ((p n).val ^ j n))
    (h : ∀ n, ((⨆ a, P a).1 _ _).Good (A n)) :
    ∃ a, ∀ n, ((P a).1 _ _).Good (A n) := by
  choose u hu using fun n => d.good.mp (h n)
  obtain ⟨b,h⟩ := d _ (Set.countable_range u)
  exact ⟨b,fun n => (h _ (Set.mem_range_self n)).1 _ _ (hu n)⟩

lemma tracks {κ : Coil R p}
    (h : Tracks (fun j A => ((⨆ a, P a).1 p j).Good A) κ) :
    ∃ a, Tracks (fun j A => ((P a).1 p j).Good A) κ :=
  let ⟨k,A,ha,t,c⟩ := h
  let ⟨a,ha⟩ := d.seq _ _ A ha
  ⟨a,k,A,ha,t,c⟩

lemma shadows {f : Word R}
    (h : Shadows (fun p j A => ((⨆ a, P a).1 p j).Good A) f) :
    ∃ a, Shadows (fun p j A => ((P a).1 p j).Good A) f :=
  let ⟨p,k,A,ha,t,c⟩ := h
  let ⟨a,ha⟩ := d.seq p k A ha
  ⟨a,p,k,A,ha,t,c⟩

lemma home {x : End R.W.arch} (h : x ∈ hut (⨆ a, P a).2) :
    ∃ a, x ∈ hut (P a).2 := by
  rw [Prod.snd_iSup] at h
  exact hut_of_iUnion _ (fun c hc =>
    let ⟨b,h⟩ := d c hc; ⟨b,fun a ha => (h a ha).2⟩) h

end Collects

lemma pack_snd {f : Word R} : f ∈ (⨆ a, P a).2 ↔ ∃ a, f ∈ (P a).2 := by
  rw [Prod.snd_iSup]
  exact Set.mem_iUnion

theorem Firm.iSup (d : Collects P) (h : ∀ a, Firm w (P a)) :
    Firm w (⨆ a, P a) where
  red i _ hx :=
    let ⟨a,ha⟩ := d.mem.mp hx
    d.mem.mpr ⟨a,(h a).red i ha⟩
  acts hx c j :=
    let ⟨a,ha⟩ := pack_snd.mp hx
    d.mem.mpr ⟨a,(h a).acts ha c j⟩
  tracks hx j :=
    let ⟨a,ha⟩ := d.tracks hx
    d.mem.mpr ⟨a,(h a).tracks ha j⟩
  shadows i hx :=
    let ⟨a,ha⟩ := d.shadows hx
    pack_snd.mpr ⟨a,(h a).shadows i ha⟩
  hearth i hx :=
    let ⟨a,ha⟩ := d.home hx
    pack_snd.mpr ⟨a,(h a).hearth i ha⟩
  test hx := by
    rw [d.first_eq,Prod.snd_iSup] at hx
    obtain ⟨a,ha⟩ := screen_of_iSup w _ _ (fun c hc =>
      let ⟨b,h⟩ := d c hc; ⟨b,fun a ha => ⟨first_mono (h a ha).1,(h a ha).2⟩⟩) hx
    exact pack_snd.mpr ⟨a,(h a).test ha⟩

/-! ## Equivariance of the rules -/

def lookPP (γ : R.Γ) {m : ℕ} (X : PPSystem (R.Wmod m)) : PPSystem (R.Wmod m) :=
  PPSystem.ofWiring (fun A => X.Good (moveSub γ A))
    (by
      intro I _ s h
      rw [sSup_eq_iSup',_root_.map_iSup]
      exact PPSystem.good_iSup fun i => h i.1 i.2)
    (by
      intro I _ s h
      rw [sInf_eq_iInf',_root_.map_iInf]
      exact PPSystem.good_iInf fun i => h i.1 i.2)
    (by
      intro I J _ _ f hf A hA
      obtain ⟨v,rfl⟩ := hf.exists_wiring
      rw [moveSub, Relabel.Iso.sub_push (((R.modAction m).act γ).power I),
        Relabel.Iso.power_wiring]
      exact hA.push _ (X.wired_entries hf))

/-- Preimage under transport. -/
def look (γ : R.Γ) (Q : Pack R) : Pack R :=
  (fun p j => lookPP γ (Q.1 p j),moveWord γ ⁻¹' Q.2)

lemma look_mem (γ : R.Γ) {Q : Pack R} {x : At R (p.val^j)} :
    x ∈ ((look γ Q).1 p j).maps ↔ moveAt γ x ∈ (Q.1 p j).maps := by
  change (Q.1 p j).Good (moveSub γ (picture x)) ↔ _
  rw [move_picture]; rfl

lemma Firm.look (γ : R.Γ) {Q : Pack R} (h : Firm w Q) :
    Firm w (look γ Q) where
  red i _ hx := by
    rw [look_mem] at hx ⊢
    rw [moveAt, ← red_modAction]
    exact h.red i hx
  acts hx c j := (look_mem _).mpr (h.acts hx (c.move γ) j)
  tracks hx j := (look_mem _).mpr (h.tracks (hx.move γ fun _ _ ha => ha) j)
  shadows i hx := h.shadows (i.move γ) (hx.move γ fun _ _ _ ha => ha)
  hearth i hx := h.hearth (i.move γ) (hut_move γ hx fun _ ha => ha)
  test hx := h.test (screen_move w γ (fun _ _ ha => (look_mem _).mp ha) (fun _ ha => ha) hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
