module

public import OAI.NumberTheory.BSD.C04.RF.Defs
public import OAI.NumberTheory.BSD.C14.Dual.Basic

/-!
# Dual slot cuts transported in width

Families of dual cuts preserved (exactly) under radix projections.
Such families are specified already by their restriction to a tail of widths.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OrderDual OAI.NumberTheory.HeckeWeil.AR Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.BDiag

variable {A : AC} {pr : Set Nat.Primes}
variable (X : RDiag A pr) (B : Box)

/-- Slot cuts at all widths. -/
abbrev SlotCuts := ∀ w : ℝ, (X.slot B w).DCut

/-- Exact compatibility under radix projections. -/
def DFollows (U : X.SlotCuts B) : Prop :=
  ∀ (p : pr) {a b : ℝ} (h : a ≤ b), (X.srad B p h).fiber.dmap (U b) = U a

variable {X} {B}

open AC.Bundle.Hom (comp_fiber)

variable {Y : RDiag A pr} {C : Box} {U W : X.SlotCuts B}

lemma DFollows.res (hU : X.DFollows B U) (hx : X.RLaw) (h : B ≤ C) :
    X.DFollows C (fun w => (X.res h w).fiber.dmap (U w)) := by
  intro p a b hab
  rw [← Obj.Hom.comp_dmap, ← comp_fiber, hx.res_rad, comp_fiber,
      Obj.Hom.comp_dmap, hU]

lemma DFollows.hom (hU : X.DFollows B U) (f : Y ⟶ᴰ X) :
    Y.DFollows B (fun w => (f.slot B w).fiber.dmap (U w)) := by
  intro p a b hab
  rw [← Obj.Hom.comp_dmap, ← comp_fiber, f.natural_srad,
      comp_fiber, Obj.Hom.comp_dmap, hU]

/-- Transport from a tail of widths by the slot radices. -/
def pullTail (X : RDiag A pr) (B : Box) (U : X.SlotCuts B) : X.SlotCuts B :=
  Classical.epsilon fun V => X.DFollows B V ∧ ∀ᶠ w in atTop, V w = U w

private lemma RLaw.srad_comp (hx : X.RLaw) (p : pr) {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    X.srad B p k ∘ᵦ X.srad B p h = X.srad B p (h.trans k) :=
  (hx.slot_law B).rad_comp p h k

private lemma RLaw.srad_comm (hx : X.RLaw) (p q : pr) {a b c d : ℝ}
    (h : a ≤ b) (k : b ≤ d) (l : a ≤ c) (m : c ≤ d) (e : b-a = d-c) :
    X.srad B q k ∘ᵦ X.srad B p h = X.srad B p m ∘ᵦ X.srad B q l :=
  (hx.slot_law B).rad_comm p q h k l m e

/-- Tail transport principle, also at specified sufficiently-large widths.
No uniformity is lost: this allows, for example, using all
profiles with thresholds in a fixed bounded set. -/
lemma RLaw.pullTail (hx : X.RLaw) (q : pr)
    {P : ℝ → Prop} (hp : ∀ᶠ w in atTop, P w)
    (hU : ∀ (p : pr) {a b : ℝ}, P a → P b → ∀ h : a ≤ b,
      (X.srad B p h).fiber.dmap (U b) = U a) :
    X.DFollows B (X.pullTail B U) ∧ ∀ w, P w → X.pullTail B U w = U w := by
  suffices h : X.DFollows B (X.pullTail B U) ∧ ∀ᶠ w in atTop, X.pullTail B U w = U w by
    refine ⟨h.1, fun w hw => ?_⟩
    obtain ⟨b, hwb, hb, hUb⟩ := ((eventually_ge_atTop w).and (hp.and h.2)).exists
    rw [← h.1 q hwb, hUb, hU q hw hb]
  apply Classical.epsilon_spec (p := fun V => X.DFollows B V ∧ ∀ᶠ w in atTop, V w = U w)
  obtain ⟨r, hr⟩ := eventually_atTop.mp hp
  let V : X.SlotCuts B := fun w => (X.srad B q (le_max_left w r)).fiber.dmap (U (max w r))
  have hv {w t : ℝ} (h : w ≤ t) (ht : r ≤ t) :
      V w = (X.srad B q h).fiber.dmap (U t) := by
    unfold V
    rw [← hU q (hr _ (le_max_right w r)) (hr _ ht) (max_le h ht),
        ← Obj.Hom.comp_dmap, ← comp_fiber, hx.srad_comp]
  refine ⟨V, ?_, hp.mono fun w hw => hU q hw (hr _ (le_max_right ..)) _⟩
  intro p a b hab
  let c := max a r
  let d := c + (b-a)
  have hac : a ≤ c := le_max_left ..
  have hcd : c ≤ d := le_add_of_nonneg_right (sub_nonneg.mpr hab)
  have hbd : b ≤ d := by dsimp [d]; linarith
  have hrc : r ≤ c := le_max_right ..
  have hrd := hrc.trans hcd
  have e : b-a = d-c := by dsimp [d]; ring
  rw [hv hbd hrd, hv hac hrc, ← Obj.Hom.comp_dmap, ← comp_fiber,
      hx.srad_comm p q hab hbd hac hcd e, comp_fiber, Obj.Hom.comp_dmap,
      hU p (hr _ hrc) (hr _ hrd)]

variable [A.Tensor] {V : PlaceEnv A pr}

/-- Slot radix order isomorphism (dual). -/
def Pre.slotPullIso (hx : X.Pre V) (B : Box) (p : pr) {a b : ℝ}
    (h : a ≤ b) : (X.slot B b).DCut ≃o (X.slot B a).DCut :=
  Obj.Iso.dmapIso ⟨_, (hx.sharp B p h).bijective⟩

lemma Pre.slotPullIso_apply (hx : X.Pre V) (p : pr) {a b : ℝ} (h : a ≤ b) (x) :
    hx.slotPullIso B p h x = (X.srad B p h).fiber.dmap x := rfl

@[simp] lemma Pre.len_slotPullIso (hx : X.Pre V) (p : pr) {a b : ℝ} (h : a ≤ b) (x) :
    len (hx.slotPullIso B p h x) = len x :=
  Obj.Iso.len_dmap ⟨_, (hx.sharp B p h).bijective⟩ _

namespace DFollows

lemma pull (hU : X.DFollows B U) (hx : X.Pre V) (p : pr) {a b : ℝ} (h : a ≤ b) :
    hx.slotPullIso B p h (U b) = U a := hU p h

lemma inf (hU : X.DFollows B U) (hW : X.DFollows B W) (hx : X.Pre V) :
    X.DFollows B (fun w => U w ⊓ W w) := by
  intro p a b h
  dsimp only
  rw [← hx.slotPullIso_apply, OrderIso.map_inf, hU.pull, hW.pull]

lemma iInf {ι : Sort*} (u : ι → X.SlotCuts B) (hu : ∀ i, X.DFollows B (u i)) (hx : X.Pre V) :
    X.DFollows B (fun w => ⨅ i, u i w) := by
  intro p a b h
  dsimp only
  rw [← hx.slotPullIso_apply, OrderIso.map_iInf]
  exact iInf_congr fun i => (hu i).pull hx p h

lemma iSup {ι : Sort*} (u : ι → X.SlotCuts B) (hu : ∀ i, X.DFollows B (u i)) (hx : X.Pre V) :
    X.DFollows B (fun w => ⨆ i, u i w) := by
  intro p a b h
  dsimp only
  rw [← hx.slotPullIso_apply, OrderIso.map_iSup]
  exact iSup_congr fun i => (hu i).pull hx p h

lemma top (hx : X.Pre V) (B) : X.DFollows B (fun _ => ⊤) :=
  fun p _ _ h => (hx.slotPullIso B p h).map_top

lemma le (hU : X.DFollows B U) (hW : X.DFollows B W) (hx : X.Pre V)
    (hle : ∀ᶠ w in atTop, U w ≤ W w) (a : ℝ) : U a ≤ W a := by
  obtain ⟨b, hab, h⟩ := ((eventually_ge_atTop a).and hle).exists
  obtain ⟨p⟩ := V.exists_prime
  rw [← hU.pull hx p hab, ← hW.pull hx p hab]
  exact (hx.slotPullIso B p hab).monotone h

lemma len_eq (hU : X.DFollows B U) (hx : X.Pre V)
    (a b : ℝ) : len (U a) = len (U b) := by
  obtain ⟨p⟩ := V.exists_prime
  calc
    _ = len (U (max a b)) := by rw [← hU.pull hx p (le_max_left a b), hx.len_slotPullIso]
    _ = _ := by rw [← hU.pull hx p (le_max_right a b), hx.len_slotPullIso]

end DFollows

omit [A.Tensor] in
lemma dmap_dcomap_le_of_sq
    {S T S' T' : A.Bundle} {f : T ⟶ᵦ S} {f' : T' ⟶ᵦ S'}
    {g : T ⟶ᵦ T'} {k : S ⟶ᵦ S'}
    (h : f' ∘ᵦ g = k ∘ᵦ f)
    {x : T.DCut} {x' : T'.DCut} (hx : g.fiber.dmap x' ≤ x) :
    k.fiber.dmap (f'.fiber.dcomap x') ≤ f.fiber.dcomap x := by
  rw [← Obj.Hom.dmap_le_iff_le_dcomap, ← Obj.Hom.comp_dmap,
      ← comp_fiber, ← h, comp_fiber, Obj.Hom.comp_dmap,
      Obj.Hom.dmap_dcomap]
  exact (g.fiber.dmap_mono inf_le_right).trans hx

/-- Transported preimage under dual evaluation. -/
def projected (X : RDiag A pr) (B : Box)
    (Q : ∀ w, (X.tape w).DCut) : X.SlotCuts B :=
  X.pullTail B (fun w => (X.eval B w).fiber.dcomap (Q w))

/-- Transport a family of tape cuts to slot cuts. -/
lemma Pre.projects (hx : X.Pre V) (B : Box)
    (Q : ∀ w, (X.tape w).DCut)
    {P : ℝ → Prop} (hp : ∀ᶠ w in atTop, P w)
    (he : ∀ w, P w → Surjective (X.eval B w).fiber)
    (hr : ∀ p {a b}, P a → P b → ∀ h : a ≤ b,
      (X.trad p h).fiber.dmap (Q b) ≤ Q a)
    (r : ℝ) (hl : ∀ w, P w → len ((X.eval B w).fiber.drange ⊓ Q w) = r) :
    X.DFollows B (X.projected B Q) ∧
    ∀ w, P w → X.projected B Q w = (X.eval B w).fiber.dcomap (Q w) := by
  have hl' {w} (hw : P w) : len ((X.eval B w).fiber.dcomap (Q w)) = r := by
    have hs := Obj.Hom.injective_dapply.mpr (he w hw)
    rw [← Obj.Hom.len_dmap_of_injective hs, Obj.Hom.dmap_dcomap, hl _ hw]
  obtain ⟨q⟩ := V.exists_prime
  apply hx.toRLaw.pullTail q hp
  intro p a b ha hb h
  apply eq_of_len_eq
  · exact dmap_dcomap_le_of_sq (hx.eval_rad B p h) (hr p ha hb h)
  · rw [← hx.slotPullIso_apply, hx.len_slotPullIso, hl' ha, hl' hb]

omit [A.Tensor] in
lemma DFollows.sup (hU : X.DFollows B U) (hW : X.DFollows B W) :
    X.DFollows B (fun w => U w ⊔ W w) := by
  intro p a b h
  dsimp only
  rw [Obj.Hom.dmap_sup, hU, hW]

omit [A.Tensor] in
lemma DFollows.bot (X : RDiag A pr) (B) : X.DFollows B (fun _ => ⊥) :=
  fun _ _ _ _ => Obj.Hom.dmap_bot _

lemma DFollows.eq (hU : X.DFollows B U) (hW : X.DFollows B W) (hx : X.Pre V)
    (he : ∀ᶠ w in atTop, U w = W w) (a : ℝ) : U a = W a :=
  le_antisymm (hU.le hW hx (he.mono fun _ => Eq.le) a)
    (hW.le hU hx (he.mono fun _ => Eq.ge) a)

lemma DFollows.dker (hx : X.Pre V) (hy : Y.Pre V) (f : Y ⟶ᴰ X) (B) :
    X.DFollows B (fun w => (f.slot B w).fiber.dker) := by
  intro p a b h
  let i := hx.slotPullIso B p h
  let j := hy.slotPullIso B p h
  have comm (u) : (f.slot B a).fiber.dmap (i u) = j ((f.slot B b).fiber.dmap u) := by
    unfold i j
    rw [Pre.slotPullIso_apply, ← Obj.Hom.comp_dmap, ← comp_fiber,
        ← f.natural_srad, comp_fiber, Obj.Hom.comp_dmap]
    rfl
  change i (f.slot B b).fiber.dker = (f.slot B a).fiber.dker
  apply eq_of_forall_le_iff
  intro x
  obtain ⟨u,rfl⟩ := i.surjective x
  rw [i.le_iff_le, ← Obj.Hom.dmap_eq_bot, ← Obj.Hom.dmap_eq_bot,
      comm, ← j.map_bot, j.injective.eq_iff]

end OAI.NumberTheory.BSD.BDiag
