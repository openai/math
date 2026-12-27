module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Open

/-!
# Keeping track of charts for incidence

The three flags of a `Tabs` correspond to v−x, −x, v (used for the
line of [0] in a biextension formula). Each flag specifies a chart,
away from 0 or near 0. Thus it specifies a local equation for [0]:
one or t respectively. At a field point in the chart, the value of
this equation after omitting the exact-zero factor (whose leading
coefficient is one) is called the loss. Thus we can compare the
equation there with the one given by the canonical flag `spot`,
away from 0 if possible.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K]
variable {W : WeierstrassCurve R} {a : R →+* S} {b : R →+* T} {k : R →+* K}

inductive Flag
  | off
  | here

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

namespace Flag

def Contains : Flag → (sm W).pt a → Prop
  | off => Aff
  | here => Near

def factorAt : Flag → (sm W).pt a → S
  | off => fun _ => 1
  | here => t

variable {f : Flag} {x : (sm W).pt a}

lemma Contains.map (h : f.Contains x) (i : S →+* T) (e : i.comp a = b) :
    f.Contains ((sm W).map i e x) := by
  cases f
  · exact Aff.map h _ _
  · exact Near.map h _ _

end Flag

open Classical in
def spot (p : (sm W).pt k) : Flag := if p = 0 then here else off

@[simp] lemma spot_zero : spot (0 : (sm W).pt k) = here := _root_.ite_eq_left rfl
lemma spot_off {p : (sm W).pt k} (h : p ≠ 0) : spot p = off := _root_.ite_eq_right h

lemma contains_spot (p : (sm W).pt k) : (spot p).Contains p := by
  by_cases hp : p = 0
  · rw [hp,spot_zero]; exact near_zero
  · rw [spot_off hp]; exact aff_iff.mpr hp

lemma contains_spot_residue [IsLocalRing S] {a : R →+* S} {p : (sm W).pt a}
    (j : S →+* K) [IsLocalHom j] (e : j.comp a = k) {w} (h : (sm W).map j e p = w) :
    (spot w).Contains p := by
  have u := contains_spot w
  generalize spot w = d at *
  subst w
  cases d
  · exact aff_of_residue j e u
  · exact near_of_residue j e u


@[simp] lemma spot_map {L : Type} [Field L] {l : R →+* L} (p : (sm W).pt k)
    (i : K →+* L) (e : i.comp k = l) :
    spot ((sm W).map i e p) = spot p := by
  by_cases h : p = 0
  · simp [h]
  · rw [spot_off h, spot_off ((aff_iff.mpr h).map _ _).ne]

namespace Flag

open Classical in
def loss (f : Flag) (x : (sm W).pt k) : Kˣ :=
  if h : IsUnit (f.factorAt x) then h.unit else 1

@[simp] lemma loss_off (x : (sm W).pt k) : off.loss x = 1 := by
  rw [loss, _root_.dite_eq_left (show IsUnit (off.factorAt x) from isUnit_one)]
  exact Units.ext rfl

@[simp] lemma loss_zero (f : Flag) : f.loss (0 : (sm W).pt k) = 1 := by
  cases f
  · exact loss_off _
  · simp [loss, factorAt]

@[simp] lemma loss_spot (x : (sm W).pt k) : (spot x).loss x = 1 := by
  by_cases h : x = 0
  · simp [h]
  · simp [spot_off h]

lemma Contains.loss_val {x : (sm W).pt k} {f : Flag} (h : f.Contains x) (g : Aff x) :
    (f.loss x : K) = f.factorAt x := by
  have u : IsUnit (f.factorAt x) := by
    cases f
    · exact isUnit_one
    · exact Near.unit h g
  rw [loss, _root_.dite_eq_left u]
  rfl

end Flag

structure Tabs where
  diff : Flag
  neg : Flag
  point : Flag

def tab (d : Flag) : Tabs := ⟨d, off, off⟩

def spineTabs (d : Flag) : Tabs := ⟨d, d, here⟩

def sight (x v : (sm W).pt k) : Tabs := ⟨spot (v - x), spot (-x), spot v⟩

def Tabs.loss (c : Tabs) (x v : (sm W).pt k) :=
  c.diff.loss (v - x) / c.neg.loss (-x) / c.point.loss v

@[simp] lemma sight_map {L : Type} [Field L] {l : R →+* L} (x v : (sm W).pt k)
    (i : K →+* L) (e : i.comp k = l) :
    sight ((sm W).map i e x) ((sm W).map i e v) = sight x v := by
  rw [sight, ← map_sub, ← map_neg, spot_map, spot_map, spot_map]; rfl

lemma sight_of_aff {x v : (sm W).pt k} (h : Aff x) (g : Aff v) :
    sight x v = tab (spot (v - x)) := by
  rw [sight, spot_off h.neg.ne, spot_off g.ne]
  rfl

lemma sight_zero (x : (sm W).pt k) : sight x 0 = spineTabs (spot (-x)) := by
  rw [sight, zero_sub, spot_zero]; rfl

lemma loss_spine (d : Flag) (x : (sm W).pt k) : (spineTabs d).loss x 0 = 1 := by
  simp [Tabs.loss, spineTabs]

lemma loss_tab (d : Flag) (x v : (sm W).pt k) : (tab d).loss x v = d.loss (v - x) := by
  simp [Tabs.loss, tab]

structure On (x v : (sm W).pt a) (c : Tabs) : Prop where
  diff : c.diff.Contains (v - x)
  neg : c.neg.Contains (-x)
  point : c.point.Contains v

namespace On

variable {x v : (sm W).pt a} {c : Tabs} {d : Flag}

lemma map (h : On x v c) (i : S →+* T) (e : i.comp a = b) :
    On ((sm W).map i e x) ((sm W).map i e v) c where
  diff := by rw [← map_sub]; exact h.diff.map i e
  neg := by rw [← map_neg]; exact h.neg.map i e
  point := h.point.map i e

lemma base {j : S →+* T} {x v : (sm (W.map a)).pt j} (h : On x v c) :
    On (W := W) (a := j.comp a) x v c :=
  ⟨h.diff,h.neg,h.point⟩

lemma axis (h : d.Contains (-x)) : On x 0 (spineTabs d) :=
  ⟨by rw [zero_sub]; exact h, h, near_zero⟩

lemma of_aff (h : Aff x) (g : Aff v) (u : d.Contains (v - x)) :
    On x v (tab d) := ⟨u,h.neg,g⟩

lemma diag (h : Aff x) : On x x (tab here) := of_aff h h (by rw [sub_self]; exact near_zero)

end On

lemma on_sight (x v : (sm W).pt k) : On x v (sight x v) :=
  ⟨contains_spot _,contains_spot _,contains_spot _⟩

lemma on_residue [IsLocalRing S] {x v : (sm W).pt a}
    (j : S →+* K) [IsLocalHom j] {e : j.comp a = k} {y w}
    (h : (sm W).map j e x = y) (g : (sm W).map j e v = w) :
    On x v (sight y w) :=
  ⟨contains_spot_residue j e (by rw [map_sub, h, g]),
   contains_spot_residue j e (by rw [map_neg, h]),
   contains_spot_residue j e g⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
