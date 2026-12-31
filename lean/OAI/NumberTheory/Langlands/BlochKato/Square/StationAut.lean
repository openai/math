module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Station
public import OAI.NumberTheory.Langlands.BlochKato.Section.Aut

/-!
# Symmetries at a station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

variable {C : Canopy} {D : DivSys} {O : Orchard C D}

variable (G : Grove O) (Γ : Type*) [Group Γ] [MulAction Γ C.Crown]

structure Acts : Prop where
  gap_smul (g : Γ) (x y : C.Crown) (w) :
    gap ((g • x) w) ((g • y) w) = gap (x w) (y w)
  shift (g : Γ) (p x) : g • C.shift p x = C.shift p (g • x)
  scalar (g : Γ) (d) : g • O.scalar d = O.scalar d
  mem (g : Γ) {x} (h : x ∈ G.sub) : g • x ∈ G.sub

variable {G Γ} {F : Fam D} (S : Station G F)

/-- A lifted symmetry of the family lattice. -/
def Station.Lifts (f : Γ →* F.Aut) : Prop :=
  ∀ g x, S.view (f g x) = g • S.view x

theorem Station.lifts (sym : HasSymLifts) (h : Acts G Γ) :
    ∃ f : Γ →* F.Aut, S.Lifts f := by
  -- First the integral lattice.
  let t (g : Γ) (x : S.I) :=
    S.harvest.get (g • S.harvest.emb x) (h.mem g (S.harvest.mem x))
  have ht g x : S.harvest.emb (t g x) = g • S.harvest.emb x :=
    S.harvest.emb_get ..
  have one x : t 1 x = x := by apply S.harvest.inj; rw [ht, one_smul]
  have mul g k x : t (g*k) x = t g (t k x) := by
    apply S.harvest.inj; rw [ht, ht, ht, mul_smul]
  let iso (g : Γ) : S.I ≃o S.I := {
    toFun := t g
    invFun := t (g⁻¹)
    left_inv := fun x => by rw [← mul, inv_mul_cancel, one]
    right_inv := fun x => by rw [← mul, mul_inv_cancel, one]
    map_rel_iff' := by
      intro x y
      change t g x ≤ t g y ↔ x ≤ y
      rw [← S.harvest.le_iff, ← S.harvest.le_iff x y, ht, ht]
      exact forall_congr' fun w => by
        rw [← gap_nonpos, h.gap_smul, gap_nonpos]
  }
  let a (g : Γ) : S.I.Aut := {
    iso := iso g
    ell := fun w x y => by
      change S.I.ell w (t g x) (t g y) = _
      rw [S.harvest.ell, S.harvest.ell, ht, ht, h.gap_smul]
    cut_pos := fun {p} _ x => by
      change t g (S.I.cut p x) = S.I.cut p (t g x)
      apply S.harvest.inj
      rw [ht, S.harvest.cut, S.harvest.cut, ht, h.shift]
    scalar_pos := fun {d} _ => by
      change t g (S.I.scalar d) = _
      apply S.harvest.inj; rw [ht, S.harvest.scalar, h.scalar]
  }
  let am : Γ →* S.I.Aut := {
    toFun := a
    map_one' := FamSym.ext one
    map_mul' := fun g k => FamSym.ext (mul g k)
  }
  -- Now lift across the hull, checking the integral part.
  obtain ⟨b,hb⟩ := sym S.hull
  refine ⟨b.comp am, fun g x => ?_⟩
  have he : S.hull.clip (b (a g) x) = a g (S.hull.clip x) := by
    apply S.hull.inc.injective
    rw [← hb, S.hull.inc_clip, S.hull.inc_clip,
      (b (a g)).iso.map_inf, (b (a g)).scalar]
  change S.harvest.emb (S.hull.clip (b (a g) x)) = _
  rw [he]
  exact ht _ _

/-- To compare lifted actions on a fractional family it suffices to compare on
views after all shifts. -/
theorem Station.ext_family {x y : F}
    (h : ∀ p, S.view (F.cut p x) = S.view (F.cut p y)) : x = y := by
  rw [← F.exhaust_inf x, ← F.exhaust_inf y]
  apply iSup_congr
  intro p
  have hc := S.harvest.inj (h (-p))
  apply (F.cut (-p)).injective
  rw [OrderIso.map_inf, OrderIso.map_inf, F.cut_scalar]
  have neg : ((-p : D.pr) : D) + p = 0 := neg_add_cancel _
  rw [neg, ← S.hull.inc_clip, ← S.hull.inc_clip, hc]

end OAI.NumberTheory.Langlands.BlochKato.Square
