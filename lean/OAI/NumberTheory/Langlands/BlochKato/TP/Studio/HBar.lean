module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.HyperBase

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]

namespace Packets

variable (P : Packets K)

/-- Null seams. -/
def hnull (I) : Submodule (HB I) (HS I K) where
  carrier := {x | ∀ᶠ n in uf.f, ∀ i, reps x n i ∈ P.null}
  zero_mem' := by
    filter_upwards [(draw_zero (X := HS I K)).eventually] with n hn i
    rw [hn]; exact P.null.zero_mem
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy, ((draw x).add (draw y)).eventually] with n hx hy hn i
    rw [hn]; exact P.null.add_mem (hx i) (hy i)
  smul_mem' := by
    intro a x hx
    filter_upwards [hx, ((draw a).smul (draw x)).eventually] with n hx hn i
    rw [hn]; exact P.null.smul_mem _ (hx i)

/-- Hyper switch witness condition. -/
def HSwitch (p : HS I K) (q : Bool → Bool → HS I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, P.Switch (reps p n i) (fun j s => reps (q j s) n i)

def harm (q : Bool → Bool → HS I K) (j : Bool) : HS I K :=
  q j true + q j false

def hboth (q : Bool → Bool → HS I K) : HS I K :=
  harm q false + harm q true

end Packets

open Packets

variable (P : Packets K)

section

variable {x : HS I K} {q : Bool → Bool → HS I K} {f : RowSeq I (Seam K)}
  {g : Bool → Bool → RowSeq I (Seam K)}

lemma Draw.hnull (h : Draw x f) :
    x ∈ P.hnull I ↔ ∀ᶠ n in uf.f, ∀ i, f n i ∈ P.null :=
  eventually_congr (h.eventually.mono fun n hn => by simp only [hn])

lemma Draw.hSwitch (h : Draw x f) (k : ∀ j s, Draw (q j s) (g j s)) :
    P.HSwitch x q ↔ ∀ᶠ n in uf.f, ∀ i, P.Switch (f n i) (fun j s => g j s n i) := by
  have hq : ∀ᶠ n in uf.f, ∀ j s i, reps (q j s) n i = g j s n i := by
    simp only [eventually_all]
    exact fun j s => (k j s).eventually
  exact eventually_congr (by filter_upwards [h.eventually,hq] with n hn kn; simp only [hn, kn])

lemma Draw.harm (k : ∀ j s, Draw (q j s) (g j s)) (j) :
    Draw (harm q j) (fun n i => arm (fun j s => g j s n i) j) :=
  (k _ _).add (k _ _)

lemma Draw.hboth (k : ∀ j s, Draw (q j s) (g j s)) :
    Draw (hboth q) (fun n i => both (fun j s => g j s n i)) :=
  (harm k _).add (harm k _)

namespace Slices

@[scoped ultra_rule] lemma reel_hnull (h : Draw x f) :
    reel h ∈ P.hnull I ↔ ∀ᶠ n in uf.f, ∀ i, f n i ∈ P.null := h.hnull P

@[scoped ultra_rule] lemma reel_switch (h : Draw x f) (k : ∀ j s, Draw (q j s) (g j s)) :
    P.HSwitch (reel h) (fun j s => reel (k j s)) ↔
    ∀ᶠ n in uf.f, ∀ i, P.Switch (f n i) (fun j s => g j s n i) :=
  h.hSwitch P k

@[scoped ultra_rule] lemma reel_arm (k : ∀ j s, Draw (q j s) (g j s)) (l) :
    harm (fun j s => reel (k j s)) l = reel (Draw.harm k l) := rfl

@[scoped ultra_rule] lemma reel_both (k : ∀ j s, Draw (q j s) (g j s)) :
    hboth (fun j s => reel (k j s)) = reel (Draw.hboth k) := rfl

end Slices

end

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Packets

def HAllows (x : HS I K) (a b : HB I) : Prop :=
  ∃ q, P.HSwitch x q ∧ (hboth q).mass ≤ a ∧ (turn (hboth q)).mass ≤ b

variable (I) in
def hbed (b : ℕ → ℝ) : Bed (HP I K) (HS I K) (HB I) where
  pole := HP.width.toAddMonoidHom
  mass := HS.mass.toAddMonoidHom
  b i := HB.const I (b i)
  rug := 0
  ask x a := P.HAllows x a.1 a.2

variable (I) in
def hbar (b : ℕ → ℝ) : Bar (HP I K) (HS I K) (HB I) where
  bed := P.hbed I b
  null := (P.hnull I).toAddSubgroup
  sep := HS.Apart

variable (b : ℕ → ℝ)

@[simp] lemma hbar_bed : (P.hbar I b).bed = P.hbed I b := rfl

@[simp] lemma hbar_mem_null (x : HS I K) :
    x ∈ (P.hbar I b).null ↔ x ∈ P.hnull I := Iff.rfl

@[simp] lemma hbed_pole (p : HP I K) : (P.hbed I b).pole p = p.width := rfl
@[simp] lemma hbed_mass (s : HS I K) : (P.hbed I b).mass s = s.mass := rfl
@[simp] lemma hbed_b (i : ℕ) : (P.hbed I b).b i = HB.const I (b i) := rfl
@[simp] lemma hbed_rug : (P.hbed I b).rug = 0 := rfl
@[simp] lemma hbed_ask (x : HS I K) (a) : (P.hbed I b).ask x a ↔ P.HAllows x a.1 a.2 := Iff.rfl

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
