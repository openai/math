module

public import OAI.NumberTheory.BSD.C10.DSL.Rank
public import OAI.NumberTheory.BSD.C10.Stage.Basic

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.XStage

variable {I : Idx} {Ω : Sample} {e : Engine} {E F : e.P.External}
variable (s : XStage I Ω) (Z : QHerm I)

/-- Stage rank (averaged over samples; normalized by section rank only). -/
def rho (t : Formula e s.cfg E) : ℝ :=
  Ω.mean fun x => s.p.rank (s.varX Z x) t

@[simp] theorem rho_bot : s.rho Z (⊥ : Formula e s.cfg E) = 0 := by
  simp [rho]

theorem rho_mono : Monotone (s.rho Z (e := e) (E := E)) :=
  fun _ _ h => Ω.mean_mono_bound E.lim.vol (fun _ => s.p.rank_mono _ h)
    (fun _ => le_trans (sub_le_self _ (s.p.rank_nonneg ..)) (s.p.rank_le ..))

theorem rho_nonneg (t : Formula e s.cfg E) : 0 ≤ s.rho Z t :=
  (s.rho_bot Z).symm.trans_le (s.rho_mono Z (fun {_} _ => bot_le))

theorem rho_le (t : Formula e s.cfg E) : s.rho Z t ≤ E.lim.vol :=
  (Ω.mean_mono_bound E.lim.vol (g := fun _ => E.lim.vol) (fun _ => s.p.rank_le ..)
    (fun _ => sub_le_self _ (s.p.rank_nonneg ..))).trans_eq (Ω.mean_const _)

theorem rho_val (t u : Formula e s.cfg E) :
    s.rho Z (t ⊓ u) + s.rho Z (t ⊔ u) = s.rho Z t + s.rho Z u := by
  unfold rho
  rw [← Sample.mean_add, ← Sample.mean_add]
  exact Ω.mean_congr fun _ => s.p.rank_val ..

theorem rho_zero (t : Formula e s.cfg E) :
    s.rho 0 t = Ω.mean (fun x => s.p.rank (s.X x) t) := by
  simp [rho]

theorem shift_rho (h : s.Legal Z) (W : QHerm I) (t : Formula e s.cfg E) :
    (s.shift Z h).rho W t = s.rho (Z + W) t :=
  Ω.mean_congr fun x => by
    rw [shift_varX]
    rfl

theorem rho_top_of_pos
    (h : ∀ q : PConfig, 0 < (e.sec q.cfg).lim.vol) :
    s.rho Z (⊤ : Formula e s.cfg E) = E.lim.vol := by
  simp [rho, PConfig.rank_top_of_pos _ _ h]

theorem rho_const_of_pos
    (h : ∀ q : PConfig, 0 < (e.sec q.cfg).lim.vol) (u : E.Cut) :
    s.rho Z (.const e _ u) = len u.lim := by
  simp [rho, PConfig.rank_const_of_pos _ _ h]

theorem rho_cyl (t : Formula e s.cfg E) (F : e.P.External) :
    s.rho Z (t.cyl F) = s.rho Z t * F.lim.vol := by
  simp [rho, PConfig.rank_cyl]

theorem rho_map_of_injective (t : Formula e s.cfg E)
    {f : E ⟶ₓ F} (h : Function.Injective f.lim) :
    s.rho Z (t.map f) = s.rho Z t :=
  Ω.mean_congr fun _ => s.p.rank_map_of_injective _ _ h

theorem rho_iso (t : Formula e s.cfg E) (f : E ≅ₓ F) :
    s.rho Z (t.map f.hom) = s.rho Z t :=
  Ω.mean_congr fun _ => s.p.rank_iso ..

theorem rho_mapLim_of_injective (t : Formula e s.cfg E)
    {f : E.lim ⟶ₒ F.lim} (h : Function.Injective f) :
    s.rho Z (t.mapLim f) = s.rho Z t :=
  Ω.mean_congr fun _ => s.p.rank_mapLim_of_injective _ _ h

theorem rho_map (t : Formula e s.cfg E) (f : E ⟶ₓ F) :
    s.rho Z (t.map f) = s.rho Z t - s.rho Z (t ⊓ Formula.comap f ⊥) := by
  simp [rho, PConfig.rank_map]

theorem rho_mapLim (t : Formula e s.cfg E) (f : E.lim ⟶ₒ F.lim) :
    s.rho Z (t.mapLim f) = s.rho Z t - s.rho Z (t ⊓ Formula.comapLim f ⊥) := by
  simp [rho, PConfig.rank_mapLim]

end OAI.NumberTheory.BSD.C10.XStage
