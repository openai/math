module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange

/-!
# Looking through a coefficient ring change

A glass is a strict coefficient push from the integral realization into a chosen
ring in the same universe, respecting the plot and support system (physical
axis names). Examples include rationalization and reduction modulo prime powers.
A window `W` carries a category `W.vpG g` of virtually presented projectives over
these coefficients and in the given budget and support. It is functorial in
further ring changes and steps of windows.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log _root_.CategoryTheory CategoryTheory

/-- Ring, support system on physical names, and plot. -/
structure Glaze where
  K : Type
  [ring : Ring K]
  palette : Support ℝ K
  plot : Plot K

attribute [instance] Glaze.ring

/-- Support system on test names. -/
abbrev Glaze.live (g : Glaze) := g.palette.live

/-- Push out of a given coefficient system. -/
structure Glaze.Chg (g : Glaze) extends Glaze where
  map : PlotHom g.plot plot
  mem_live : ∀ s x, x ∈ g.live s → map.f x ∈ palette.live s

namespace Glaze.Chg
variable {g : Glaze} (h : g.Chg)

/-- Further coefficient changes. -/
abbrev Over := h.toGlaze.Chg

abbrev f := h.map.f

abbrev push := Raw.baseChange h.f

abbrev id (g : Glaze) : g.Chg :=
  ⟨g,.id _,fun _ _ hx => hx⟩

abbrev trans (k : h.Over) : g.Chg :=
  ⟨k.toGlaze,h.map.trans k.map,fun s x hx => k.mem_live _ _ (h.mem_live s x hx)⟩


@[simp] theorem id_f (x : g.K) : (id g).f x = x := rfl

@[simp] theorem id_push (g : Glaze) : (id g).push = 𝟭 _ := rfl

@[simp] theorem id_trans : (id g).trans h = h := rfl

@[simp] theorem trans_id : h.trans (id _) = h := rfl

variable (k : h.Over)

@[simp] theorem trans_toGlaze : (h.trans k).toGlaze = k.toGlaze := rfl

@[simp] theorem trans_f (x : g.K) : (h.trans k).f x = k.f (h.f x) := rfl

theorem trans_push : (h.trans k).push = h.push ⋙ k.push := rfl

theorem trans_assoc (l : k.Over) :
    (h.trans k).trans l = h.trans (k.trans l) := rfl

end Glaze.Chg

/-- Integral realization ring and plot. -/
abbrev Glaze.integral (R : Realization) : Glaze where
  K := R.A
  palette := R.palette
  plot := R.plot

/-- Strict coefficient change out of the integral realization. -/
abbrev Glass (R : Realization) := (Glaze.integral R).Chg

/-- Keep integral coefficients. -/
abbrev Glass.clear (R : Realization) : Glass R := .id _

variable {C : Context}

/-- Window category over any specified coefficients. -/
abbrev Glaze.vp (g : Glaze) (W : WX C) :=
  VP g.plot W.b (fun i => g.live (W.support i))

/-- Window category after coefficient push. -/
abbrev WX.vpG (W : WX C) (g : Glass C.R) := g.vp W

/-- Integral window category. -/
abbrev WX.vp (W : WX C) := W.vpG (.clear _)


namespace Glaze.Chg

variable {g : Glaze} (h : g.Chg) (W : WX C)

/-- Change of coefficients for window projectives. -/
abbrev pushVP : g.vp W ⥤ h.vp W :=
  h.map.vp (fun _ => h.mem_live _)

@[simp] theorem id_pushVP : (id g).pushVP W = 𝟭 _ := rfl

theorem trans_pushVP (k : h.Over) :
    (h.trans k).pushVP W = h.pushVP W ⋙ k.pushVP W := rfl

theorem pushVP_eval (i) :
    h.pushVP W ⋙ VP.eval i = VP.eval i ⋙ h.push := rfl

end Glaze.Chg

namespace WX.Step

variable {W V U : WX C} (s : W.Step V) (t : V.Step U)

/-- Reindexing in any coefficients. -/
abbrev pullIn (g : Glaze) : g.vp W ⥤ g.vp V :=
  VP.pull s.r s.linLe.le (fun i => g.live.mono (s.support i))

/-- Reindexing after coefficient push. -/
abbrev pullG (g : Glass C.R) : W.vpG g ⥤ V.vpG g := s.pullIn g.toGlaze

/-- Reindexing integral projectives. -/
abbrev pull : W.vp ⥤ V.vp := s.pullG (.clear _)

@[simp] theorem refl_pullIn (W : WX C) (g : Glaze) : (refl W).pullIn g = 𝟭 _ := rfl

theorem trans_pullIn (g : Glaze) :
    (s.trans t).pullIn g = s.pullIn g ⋙ t.pullIn g := rfl

theorem pullIn_eval (g : Glaze) (j) :
    s.pullIn g ⋙ VP.eval j = VP.eval (s.r j) := rfl


theorem pullIn_pushVP {g : Glaze} (h : g.Chg) :
    s.pullIn g ⋙ h.pushVP V = h.pushVP W ⋙ s.pullIn h.toGlaze := rfl

end WX.Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
