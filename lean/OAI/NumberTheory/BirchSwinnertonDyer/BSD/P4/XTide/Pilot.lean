module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TidePush

/-!
# Anchoring at integral gauges

A pilot chooses an atlas after applying an additive functor, with gauge fixed
by pushforward of the original archimedean berth. For use together with
rectangular calculi allowing reversed endpoints we totalize the defining
objects (with zero on empty intervals).
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]


variable (X : XTide v C) (P : Pack C) {q r : ℝ}

abbrev shallow (q r : ℝ) := X.berth P (min_le_right q r)

/-- Integral layer object (zero on empty intervals). -/
abbrev layer (q r : ℝ) := (X.shallow P q r).K

private theorem zero_aux :
    Limits.IsZero (X.berth P (le_refl q)).K := by
  let b := X.berth P (le_refl q)
  have hz := b.splits.ses.zero
  rw [Tide.alpha_refl, Category.id_comp] at hz
  rw [Limits.IsZero.iff_id_eq_zero, ← b.splits.some.s_p]
  exact (b.splits.some.s ≫= hz).trans (Limits.comp_zero)

private theorem zero_of_eq (h : q ≤ r) (e : q = r) : Limits.IsZero (X.berth P h).K := by
  subst q; exact zero_aux X P

theorem isZero_layer (h : r ≤ q) : Limits.IsZero (X.layer P q r) :=
  zero_of_eq X P _ (min_eq_right h)

/-- Repose the same berth at an equal left endpoint. -/
@[instance_reducible]
def releft {s} (hs : s ≤ r) (h : q ≤ r) (e : s = q) : X.toTide.Berth h where
  pole := (X.berth P hs).pole
  hq := by subst q; exact (X.berth P hs).hq
  hr := (X.berth P hs).hr
  K := (X.berth P hs).K
  π := (X.berth P hs).π
  splits := by subst q; exact (X.berth P hs).splits

@[instance_reducible]
def berth' (h : q ≤ r) : X.toTide.Berth h :=
  X.releft P (min_le_right q r) h (min_eq_left h)

theorem releft_eq {s} (hs : s ≤ r) (h : q ≤ r) (e : s = q) :
    X.releft P hs h e = X.berth P h := by subst s; rfl

theorem berth'_eq (h : q ≤ r) : X.berth' P h = X.berth P h := X.releft_eq ..

theorem berth'_K (h : q ≤ r) : (X.berth' P h).K = X.layer P q r := rfl

universe w u₁
variable {D : Type u₁} [Category.{w} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

/-- A layer atlas anchored in the integral gauges. -/
structure Pilot where
  regular : (X.push F).Regular
  read {q r : ℝ} (h : q ≤ r) :
    (X.push F).toTide.Form (F.obj (X.layer P q r))
  lo {q r : ℝ} (h : q ≤ r) {a} (ha : (X.X q).High a) :
    (read h).atE q ha = 0
  eq {q r : ℝ} (h : q ≤ r) :
    (read h).atE r (X.berth' P h).hr = F.map (X.berth' P h).π
  nested {q r s t : ℝ} (h : q ≤ r) (k : s ≤ t) (hqs : q ≤ s) (htr : t ≤ r) :
    ∃ p, (read h).post p = read k

namespace Pilot
open Tide

variable {X P F} (p : X.Pilot P F)

@[instance_reducible]
def mark (h : q ≤ r) : ((X.berth' P h).push F).Mark where
  read := p.read h
  lo := p.lo h
  eq := p.eq h

@[instance_reducible]
def atlas : (X.push F).toTide.Atlas where
  step {q r} h := {
    K := F.obj (X.layer P q r)
    read := p.read h
    splits := ((p.mark h).step p.regular).splits }
  nested h k hqs htr := by
    obtain ⟨f,hf⟩ := p.nested h k hqs htr
    exact ⟨f, fun t _ ha => congrArg (fun R => R.atE t ha) hf⟩

theorem atlas_K (h : q ≤ r) : p.atlas.K h = F.obj (X.layer P q r) := rfl

theorem atlas_read (h : q ≤ r) : p.atlas.read h = p.read h := rfl


variable (P) (reg : (X.push F).Regular) (A : (X.push F).toTide.Atlas)

@[instance_reducible]
def aux : Atlas.Retract A (X.push F).toTide :=
  A.rebase reg (fun h => (X.berth' P h).push F)

/-- Rebase an atlas to express its readings in integral gauges. -/
@[instance_reducible]
def rebase : X.Pilot P F where
  regular := reg
  read h := (aux P reg A).atlas.read h
  lo h := ((aux P reg A).atlas.step h).read_lo
  eq := (aux P reg A).read_at
  nested h k hqs htr := ⟨_, (aux P reg A).atlas.post_proj h k hqs htr⟩

theorem respects_rebase :
    A.Respects (rebase P reg A).atlas (𝟙 _) :=
  (aux P reg A).respects_f

theorem rebase_respects :
    (rebase P reg A).atlas.Respects A (𝟙 _) :=
  (aux P reg A).respects_g

/-!
### Uniqueness

An intertwiner for the identity, of readings in the integral gauges,
is automatically identity on layers.
-/
variable {P} {p p' : X.Pilot P F}

theorem map_id (hp : p.atlas.Respects p'.atlas (𝟙 _)) (h : q ≤ r) :
    (hp h).map = 𝟙 _ := by
  have he := (hp h).read_map.trans (Form.pre_id _)
  let b := (X.berth' P h).push F
  have := b.splits.ses.epi
  apply (cancel_epi b.π).mp
  apply Eq.trans _ (Category.comp_id b.π).symm
  have he := congrArg (fun R => R.atE r b.hr) he
  change (p.read h).atE r b.hr ≫ _ = (p'.read h).atE r b.hr at he
  rw [p.eq, p'.eq] at he
  exact he

theorem eq_of_respects (hp : p.atlas.Respects p'.atlas (𝟙 _)) : p = p' := by
  have he : @read _ _ _ _ _ _ _ _ _ _ _ _ _ p = @read _ _ _ _ _ _ _ _ _ _ _ _ _ p' := by
    funext q r h
    rw [← p.atlas_read, ← p'.atlas_read, ← Form.post_id (p.atlas.read h),
      ← map_id hp h]
    exact (hp h).read_map.trans (Form.pre_id _)
  cases p; cases p'; cases he; rfl

end Pilot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
