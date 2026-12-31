module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Left Kan extension by probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {B C D : Ac} (i : AF B C) (F : AF B D) {H : AF C D}
  {X Y : C} {A A' : B} {Z : D}

/-- A cocone for a left Kan extension. -/
structure Probe (i : AF B C) (F : AF B D) (X : C) (Z : D) where
  leg {A : B} : Mor (i A) X → Mor (F A) Z
  natural {A A' : B} (f : Mor A A') (p : Mor (i A') X) :
    leg (i.map f ≫ₐ p) = F.map f ≫ₐ leg p

namespace Probe

variable {i F} (c : i.Probe F X Z)

/-- The cocone is universal. -/
structure Universal (c : i.Probe F X Z) : Prop where
  jointly {W : D} (a b : Mor Z W) :
    (∀ {A} (p : Mor (i A) X), c.leg p ≫ₐ a = c.leg p ≫ₐ b) → a = b
  factor {W : D} (d : i.Probe F X W) :
    ∃ f : Mor Z W, ∀ {A} (p : Mor (i A) X), c.leg p ≫ₐ f = d.leg p

theorem zero : c.leg (0 : Mor (i A) X) = 0 := by
  simpa using c.natural (0 : Mor A A) 0

theorem add (p q : Mor (i A) X) : c.leg (p + q) = c.leg p + c.leg q := by
  let z := (i.bipIso A A).hom ≫ₐ bip.desc p q
  have h₁ : i.map bip.inl ≫ₐ z = p := by simp [z]
  have h₂ : i.map bip.inr ≫ₐ z = q := by simp [z]
  rw [← h₁, ← h₂, ← Mor.add_seq, ← map_add, c.natural, c.natural, c.natural, map_add,
    Mor.add_seq]

def post {W : D} (f : Mor Z W) : i.Probe F X W where
  leg p := c.leg p ≫ₐ f
  natural := by intros; rw [c.natural, Mor.seq_assoc]

def pre (f : Mor Y X) : i.Probe F Y Z where
  leg p := c.leg (p ≫ₐ f)
  natural := by intros; rw [Mor.seq_assoc, c.natural]

theorem at_id_iso (hi : i.Full) (hi' : i.Faithful) (d : i.Probe F (i A) Z)
    (hd : d.Universal) : (d.leg (aid _)).IsIso := by
  choose t ht using @hi
  let e : i.Probe F (i A) (F A) := {
    leg p := F.map (t p)
    natural f p := by
      rw [← map_seq]
      congr 1
      exact hi' (by rw [ht, map_seq, ht])
  }
  obtain ⟨w, hw⟩ := hd.factor e
  have hp {A'} (p : Mor (i A') (i A)) : e.leg p ≫ₐ d.leg (aid _) = d.leg p := by
    change F.map _ ≫ₐ _ = _
    rw [← d.natural, Mor.seq_aid, ht]
  refine ⟨w, ?_, hd.jointly _ _ (fun p => ?_)⟩
  · rw [hw]
    change F.map (t (aid (i A))) = aid _
    have : t (aid (i A)) = aid _ := hi' (by rw [ht, map_aid])
    rw [this, map_aid]
  · rw [← Mor.seq_assoc, hw, hp, Mor.seq_aid]

end Probe

/-- Kan extension data, with pointwise universal property. -/
structure ProbeLan (i : AF B C) (F : AF B D) where
  ext : AF C D
  c (X : C) : i.Probe F X (ext X)
  univ (X : C) : (c X).Universal
  nat {A : B} {X Y : C} (p : Mor (i A) X) (f : Mor X Y) :
    (c X).leg p ≫ₐ ext.map f = (c Y).leg (p ≫ₐ f)

theorem probeLan (h : ∀ X : C, ∃ (Z : D) (c : i.Probe F X Z), c.Universal) :
    Nonempty (ProbeLan i F) := by
  choose z c u using h
  have k {X Y} (f : Mor X Y) : ∃ g : Mor (z X) (z Y), ∀ {A} (p : Mor (i A) X),
      (c X).leg p ≫ₐ g = (c Y).leg (p ≫ₐ f) := (u X).factor ((c Y).pre f)
  choose g kg using @k
  let H : AF C D := {
    obj := z
    map := g
    map_aid X := (u _).jointly _ _ fun _ => by rw [kg, Mor.seq_aid, Mor.seq_aid]
    map_seq _ _ := (u _).jointly _ _ fun _ => by
      rw [kg, ← Mor.seq_assoc, ← Mor.seq_assoc, kg, kg]
    map_add _ _ := (u _).jointly _ _ fun _ => by rw [kg, Mor.seq_add, Mor.seq_add, Probe.add, kg, kg]
  }
  exact ⟨⟨H,c,u,fun _ _ => kg _ _⟩⟩

variable {i F}

def ProbeLan.iso (L : ProbeLan i F) (hi : i.Full) (hi' : i.Faithful) :
    AI F (i.seq L.ext) where
  app X := ((L.c (i X)).at_id_iso hi hi' (L.univ _)).iso
  natural {A A'} f := by
    change F.map f ≫ₐ (L.c _).leg _ = (L.c _).leg _ ≫ₐ L.ext.map _
    rw [← Probe.natural, L.nat, Mor.seq_aid, Mor.aid_seq]

/-! A criterion by a single presentation. -/

/-- To detect a probe cocone, it suffices to test at g. Also
g's leg kills the relation f. -/
structure ProbeDetects (F : AF B D) (f : Mor A A') (g : Mor (i A') X) : Prop where
  kills {Z : D} (c : i.Probe F X Z) : F.map f ≫ₐ c.leg g = 0
  detects {Z : D} (c d : i.Probe F X Z) : c.leg g = d.leg g →
    ∀ {A} (p : Mor (i A) X), c.leg p = d.leg p

/-- Also, every choice of leg killing the relation extends. -/
structure ProbePresentation (F : AF B D) (f : Mor A A') (g : Mor (i A') X)
    : Prop extends ProbeDetects F f g where
  extend {Z : D} (m : Mor (F A') Z) : F.map f ≫ₐ m = 0 →
    ∃ c : i.Probe F X Z, c.leg g = m

variable [Abel D] {f : Mor A A'} {g : Mor (i A') X}

theorem ProbeDetects.universal (h : ProbeDetects F f g) (c : i.Probe F X Z)
    (he : ExactA (F.map f) (c.leg g)) (hp : (c.leg g).Epic) :
    c.Universal where
  jointly _ _ k := hp.cancel.mp (k g)
  factor d := by
    let t := he.desc hp _ (h.kills d)
    exact ⟨t, h.detects (c.post t) d (he.seq_desc ..)⟩

namespace ProbePresentation

theorem exists_universal (h : ProbePresentation F f g) :
    ∃ (Z : D) (c : i.Probe F X Z), c.Universal := by
  have he := (F.map f).exact_range
  obtain ⟨c,hc⟩ := h.extend _ he.seq_eq_zero
  refine ⟨_,c,h.universal c (by rwa [hc]) ?_⟩
  rw [hc]
  exact Sb.proj_epic _

theorem epic (h : ProbePresentation F f g) {c : i.Probe F X Z} (hc : c.Universal) :
    (c.leg g).Epic :=
  Mor.epic_of_cancel fun _ _ he => hc.jointly _ _ (h.detects (c.post _) (c.post _) he)

theorem exact (h : ProbePresentation F f g) {c : i.Probe F X Z} (hc : c.Universal) :
    ExactA (F.map f) (c.leg g) := by
  obtain ⟨d,hd⟩ := h.extend _ (F.map f).exact_range.seq_eq_zero
  obtain ⟨a,ha⟩ := hc.factor d
  rw [ExactA.iff_range]
  apply le_antisymm (Mor.range_le_ker_iff.mpr (h.kills c))
  intro z hz
  have hz' : (F.map f).range.proj z = 0 := by
    rw [← hd, ← ha, Mor.seq_apply, show c.leg g z = 0 from hz, Mor.map_zero]
  exact (F.map f).exact_range z |>.mp hz'

end ProbePresentation

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {B C D : Ac} {i : AF B C} {H : AF C D} {F : AF B D}
  {X : C}

def probes (i : AF B C) (H : AF C D) (X : C) : i.Probe (i.seq H) X (H X) where
  leg := H.map
  natural _ _ := H.map_seq ..

/-- H is left Kan extended from its own restriction. -/
def Probed (i : AF B C) (H : AF C D) : Prop := ∀ X, (i.probes H X).Universal

theorem Probed.jointly (h : i.Probed H) {Z : D} {a b : Mor (H X) Z}
    (k : ∀ {A} (p : Mor (i A) X), H.map p ≫ₐ a = H.map p ≫ₐ b) : a = b :=
  (h X).jointly _ _ k

theorem Probed.lift (h : i.Probed H) {G : AF C D} (η : AT (i.seq H) (i.seq G)) :
    ∃ η' : AT H G, ∀ A, η'.app (i A) = η.app A := by
  have k (X) : ∃ a : Mor (H X) (G X),
      ∀ {A} (p : Mor (i A) X), H.map p ≫ₐ a = η.app A ≫ₐ G.map p := by
    let c : i.Probe (i.seq H) X (G X) := {
      leg p := η.app _ ≫ₐ G.map p
      natural f p := by
        rw [G.map_seq, ← Mor.seq_assoc, ← Mor.seq_assoc, η.natural]; rfl
    }
    exact (h X).factor c
  choose a ha using k
  refine ⟨⟨a, ?_⟩, fun A => ?_⟩
  · intro X Y f
    exact h.jointly fun p => by
      rw [← Mor.seq_assoc, ← Mor.seq_assoc, ha, ← H.map_seq, ha, G.map_seq, Mor.seq_assoc]
  · change a _ = _
    simpa using ha _ (aid (i A))

end OAI.NumberTheory.Langlands.AF

