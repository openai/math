module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam

/-!
# Input: integral family lattice

One may produce a `Fam` via integral families only (`IntFam`), where principal cuts
are embeddings rather than automorphisms. `Hull` says a given fractional lattice
realizes those integral data. Result: hull exists. This API doesn't require choosing
denominators or constructing a specific fraction lattice in downstream proofs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open scoped ENNReal

/-- Integral family lattice, with `⊤` the free family. The scalar cuts and principal
cuts are used only at nonnegative divisors (values elsewhere arbitrary). -/
structure IntFam (D : DivSys) where
  carrier : Type
  [lattice : CompleteLattice carrier]
  [modular : IsModularLattice carrier]
  [meetCont : MeetCont carrier]
  ell : Width → Gap carrier
  lower (w) : (ell w).Lower
  upper (w) : (ell w).Upper
  reflect {x y} (h : ∀ w, ell w x y = 0) : x ≤ y
  free_rank (w) : ell w ⊤ ⊥ = ENNReal.ofReal (vol w)
  cut : D.pr → carrier → carrier
  cut_zero (x) : cut 0 x = x
  cut_add {p q} (hp : 0 ≤ p) (hq : 0 ≤ q) (x) : cut (p + q) x = cut p (cut q x)
  cut_le {p} (hp : 0 ≤ p) (x) : cut p x ≤ x
  cut_range {p} (hp : 0 ≤ p) {x} (hx : x ≤ cut p ⊤) : ∃ y, cut p y = x
  ell_cut (w) {p} (hp : 0 ≤ p) (x y) :
    ell w (cut p x) (cut p y) = ell (w - D.deg p) x y
  scalar : D → carrier
  scalar_zero : scalar 0 = ⊤
  scalar_sup {d e} (hd : 0 ≤ d) (he : 0 ≤ e) :
    scalar (d ⊔ e) = scalar d ⊓ scalar e
  cut_scalar {p d} (hp : 0 ≤ p) (hd : 0 ≤ d) :
    cut p (scalar d) = scalar (p + d)

attribute [instance] IntFam.lattice IntFam.modular IntFam.meetCont
attribute [simp] IntFam.cut_zero IntFam.scalar_zero

variable {D : DivSys}

instance : CoeSort (IntFam D) Type := ⟨IntFam.carrier⟩

/-- Extra conditions for S4–7, inherited in a hull. -/
abbrev IntFam.Valid (A : IntFam D) : Prop := Admissible A.scalar A.ell A.cut

/-- Realize `A` as the integral part of `F`. -/
structure Hull (A : IntFam D) (F : Fam D) where
  inc : A ↪o F
  scalar {d} (hd : 0 ≤ d) : inc (A.scalar d) = F.scalar d
  range {x} (hx : x ≤ F.scalar 0) : ∃ y, inc y = x
  cut {p} (hp : 0 ≤ p) (x) : inc (A.cut p x) = F.cut p (inc x)
  ell (w x y) : F.ell w (inc x) (inc y) = A.ell w x y

/-- Result statement: existence of hulls. -/
def HasHulls : Prop :=
  ∀ {D} (A : IntFam D), ∃ F : Fam D, Nonempty (Hull A F)

namespace Hull

variable {A : IntFam D} {F : Fam D} (H : Hull A F)

attribute [simp] Hull.ell

@[simp] theorem inc_top : H.inc ⊤ = F.scalar 0 := by
  simpa using H.scalar le_rfl

theorem inc_le (x) : H.inc x ≤ F.scalar 0 := by
  rw [← H.inc_top]
  exact H.inc.monotone le_top

/-- Take the integral part. -/
def clip (x : F) : A := (H.range (x := x ⊓ F.scalar 0) inf_le_right).choose

@[simp] theorem inc_clip (x : F) : H.inc (H.clip x) = x ⊓ F.scalar 0 :=
  (H.range (x := x ⊓ F.scalar 0) inf_le_right).choose_spec

theorem gc : GaloisConnection H.inc H.clip := by
  intro x y
  rw [← H.inc.le_iff_le, inc_clip, le_inf_iff, and_iff_left (H.inc_le x)]

@[simp] theorem clip_inc (x : A) : H.clip (H.inc x) = x :=
  H.inc.injective (by rw [inc_clip, inf_of_le_left (H.inc_le x)])

@[simp] theorem inc_bot : H.inc ⊥ = ⊥ := H.gc.l_bot

@[simp] theorem inc_sup (x y) : H.inc (x ⊔ y) = H.inc x ⊔ H.inc y := H.gc.l_sup

theorem inc_iSup {ι : Sort*} (x : ι → A) : H.inc (⨆ i, x i) = ⨆ i, H.inc (x i) :=
  H.gc.l_iSup

@[simp] theorem inc_inf (x y) : H.inc (x ⊓ y) = H.inc x ⊓ H.inc y := by
  have e : H.clip (H.inc x ⊓ H.inc y) = x ⊓ y := by rw [H.gc.u_inf, clip_inc, clip_inc]
  rw [← e, inc_clip, inf_of_le_left (inf_le_left.trans (H.inc_le x))]

include H in
/-- Extra integral conditions carry over to a hull. -/
theorem valid (h : A.Valid) : F.Valid where
  cost {d} hd := by
    obtain ⟨C, hC⟩ := h.cost hd
    refine ⟨C, fun w => ?_⟩
    rw [← H.scalar hd, ← H.inc_bot, H.ell]
    exact hC w
  detect {x d} hx hd hx' := by
    obtain ⟨x, rfl⟩ := H.range hx
    rw [← H.scalar hd, H.inc.le_iff_le] at hx'
    simpa only [← H.scalar hd, H.ell] using h.detect (by simp) hd hx'
  generate {x} hx u := by
    obtain ⟨x, rfl⟩ := H.range hx
    obtain ⟨n, hn, e, s⟩ := h.generate (x := x) (by simp) u
    refine ⟨H.inc n, H.inc.monotone hn, by simpa using e, ?_⟩
    intro i w a ha hw
    obtain ⟨p, q, hp, hq, ep, eq, e⟩ := s i w ha hw
    exact ⟨p, q, hp, hq, ep, eq, by
      simpa only [← H.cut hp, ← H.cut hq, ← H.inc_sup, H.ell] using e⟩

end Hull

end OAI.NumberTheory.Langlands.BlochKato.Section
