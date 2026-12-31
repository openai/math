module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plans
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.Recut

/-!
# Single-visit and wall plans

Absolute worlds have one `Vista` in common throughout recuts.
We only use other visits to define readings. At any good donor
different from clearing we can request a single chamber or wall.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {u : UFrame I}
  {d : Donor K} {l r : Fold g.d.Leg} {t : g.clock.Color}

namespace Vista

variable (a : Vista g K)

/-- Another good donor than the one clearing. -/
structure Fresh (d : Donor K) : Prop where
  vista : a.OK
  good : d.p ∉ g.S₀
  distinct : a.clear.p ≠ d.p

/-- Two chambers (usually either equal or across a wall). -/
def wall (d : Donor K) (l r : Fold g.d.Leg) : AbsPlan g K :=
  ⟨a, [⟨d, l, r⟩]⟩

/-- One chamber. -/
abbrev cut (d : Donor K) (f : Fold g.d.Leg) := a.wall d f f

/-- A fold usable for recuts. -/
structure Safe (d : Donor K) (f : Fold g.d.Leg) : Prop where
  alcove : g.d.Alcove f
  bound : ∀ i, f.lag d.p i < a.B

lemma half_le : 1/2 ≤ a.B := Lists.half_le_log a.clear.p.property.one_lt

variable {a}

lemma Safe.zero : a.Safe d (g.d.highFold 0) where
  alcove := Lists.alcove_highFold (fun _ => le_rfl) monotone_const
  bound := fun i => by
    rw [Lists.lag_highFold, Lists.highLag_zero, Pi.zero_apply]
    exact a.clear.P_pos

lemma OK.plain (h : a.OK) : a.plain.OK :=
  ⟨h, by simp [Vista.plain], by simp [Vista.plain, AbsPlan.visits],
   Nat.zero_le _, by simp [Vista.plain]⟩

lemma Fits.plain (h : a.Fits t) : a.plain.Fits t :=
  ⟨h, by simp [Vista.plain]⟩

lemma Fresh.wall (hd : a.Fresh d) (hl : g.d.Alcove l) (hr : g.d.Alcove r)
    (hw : l = r ∨ l.Wall r) : (a.wall d l r).OK := by
  refine ⟨hd.vista, ?_, ?_, by simp [Vista.wall], ?_⟩
  · intro v hv
    rcases List.mem_singleton.mp hv with rfl
    exact ⟨hd.good, hl, hr, hw⟩
  · simpa [Vista.wall, AbsPlan.visits, List.pairwise_cons] using! hd.distinct
  · intro v hv _
    rcases List.mem_singleton.mp hv with rfl
    rfl

lemma Fresh.cut (hd : a.Fresh d) (hl : g.d.Alcove l) : (a.cut d l).OK :=
  hd.wall hl hl (Or.inl rfl)

lemma wall_fits : (a.wall d l r).Fits t ↔
    a.Fits t ∧ (g.clock.Chamber d.p l t ∨ g.clock.Chamber d.p r t) := by
  constructor
  · exact fun h => ⟨h.vista, h.extra _ List.mem_cons_self⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, by simpa [wall] using! h'⟩

lemma cut_fits : (a.cut d l).Fits t ↔ a.Fits t ∧ g.clock.Chamber d.p l t := by
  simp [cut, wall_fits]

lemma wall_left (h : (a.cut d l).Fits t) : (a.wall d l r).Fits t := by
  rw [cut_fits] at h; exact wall_fits.mpr ⟨h.1, Or.inl h.2⟩

lemma wall_right (h : (a.cut d r).Fits t) : (a.wall d l r).Fits t := by
  rw [cut_fits] at h; exact wall_fits.mpr ⟨h.1, Or.inr h.2⟩

lemma rotate_fits (hr : l.Rotate r) : (a.cut d l).Fits t ↔ (a.cut d r).Fits t := by
  rw [cut_fits, cut_fits, ClockData.chamber_rotate hr]

lemma fits_short (ht : g.d.Short g.clock t) (hr : g.clock.RatLen t) : a.Fits t :=
  ⟨ht.range.mono a.half_le, hr⟩

lemma cut_short (ht : g.d.Short g.clock t) (hr : g.clock.RatLen t) :
    (a.cut d (g.d.highFold 0)).Fits t :=
  cut_fits.mpr ⟨fits_short ht hr, ht.range.chamber (Lists.half_le_log d.p.property.one_lt)⟩

end Vista

lemma Vista.OK.visit {a : Vista g K} (h : a.OK) : a.visit.OK :=
  ⟨h.good, (Vista.Safe.zero (a := a) (d := a.clear)).alcove,
    (Vista.Safe.zero (a := a) (d := a.clear)).alcove, Or.inl rfl⟩

namespace AbsPlan

variable {p q : AbsPlan g K} {v : Visit g K}

lemma visit_mem : p.vista.visit ∈ p.visits := List.mem_cons_self

lemma visits_mem (hv : v ∈ p.extra) : v ∈ p.visits :=
  List.mem_cons_of_mem _ hv

lemma OK.visit (h : p.OK) (hv : v ∈ p.visits) : v.OK := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h.vista.visit
  · exact h.extra v hv

lemma Fits.visit (h : p.Fits t) (hv : v ∈ p.visits) : v.Fits t := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact Or.inl (h.vista.range.chamber le_rfl)
  · exact h.extra v hv

lemma OK.fresh (h : p.OK) (hv : v ∈ p.extra) : p.vista.Fresh v.d :=
  ⟨h.vista, (h.extra v hv).good, (List.pairwise_cons.mp h.distinct).1 v hv⟩

lemma Fits.wall (h : p.Fits t) (hv : v ∈ p.extra) : (p.vista.wall v.d v.l v.r).Fits t :=
  Vista.wall_fits.mpr ⟨h.vista, h.extra _ hv⟩

lemma Fits.eventually (h : p.Fits t) :
    ∀ᶠ t' in 𝓝 t, g.clock.RatLen t' → p.Fits t' := by
  have h' : ∀ᶠ t' in 𝓝 t, ∀ v ∈ p.extra, v.Fits t' := by
    apply (eventually_all_finite p.extra.finite_toSet).mpr
    intro v hv
    rcases h.extra v hv with l|r
    · exact l.eventually.mono (fun _ ht => Or.inl ht)
    · exact r.eventually.mono (fun _ ht => Or.inr ht)
  filter_upwards [h', h.vista.range.eventually] with t' he hr
  exact fun rat => ⟨⟨hr, rat⟩, he⟩

lemma Color.const (h : p.Fits t) : p.Color u (fun _ => t) :=
  ⟨t, h, .of_forall (fun _ => rfl)⟩

variable {x y : I → g.clock.Color}

lemma Color.congr (h : p.Color u x) (e : x =ᶠ[u.f] y) : p.Color u y := by
  obtain ⟨_, ht, ht'⟩ := h
  exact ⟨_, ht, e.symm.trans ht'⟩

lemma Color.relax (h : p.Color u x) (hw : ∀ t', p.Fits t' → q.Fits t') :
    q.Color u x := by
  obtain ⟨_, ht, ht'⟩ := h
  exact ⟨_, hw _ ht, ht'⟩

end AbsPlan
end OAI.NumberTheory.Langlands.ArithmeticShtukas
