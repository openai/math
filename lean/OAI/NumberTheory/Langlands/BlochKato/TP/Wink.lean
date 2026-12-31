module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Authentic

/-!
# Peek coordinates on unary ghosts

Once unary shifts are inverted, the peek gives ordinary coordinates.
We use these to read off operator identities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Fabric

namespace Studio.Fabric.Ghost

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {K : Set D} {d : D}

theorem whisper_putR (A : AddSubmonoid D) (g : G.Op H K d) (f : F.Op G K 0) :
    (g.putR f).whisper A = (g.whisper A).comp (f.whisper A) :=
  whisper_adjust _ (g.comp f) (zero_add _)

theorem whisper_putL (A : AddSubmonoid D) (g : G.Op H K 0) (f : F.Op G K d) :
    (g.putL f).whisper A = (g.whisper A).comp (f.whisper A) :=
  whisper_adjust _ (g.comp f) (add_zero _)

theorem vp {e b} {u : F.Probe G e b} (p : u.OK)
    {A : AddSubmonoid D} (a : e b ∈ A) (K) :
    ((u.veilAt K).whisper A).comp ((u.peekAt K).whisper A) = id _ _ _ := by
  have s : Step A 0 (e b + e b) :=
    ⟨add_nonneg p.nn p.nn, _, A.add_mem a a, (zero_add _).ge⟩
  rw [← whisper_comp,p.vp,whisper_pay _ s,whisper_id]

theorem cancel {A : AddSubmonoid D} {g g' : Ghost A F G K} (f : Ghost A G H K)
    {u : Ghost A H G K} (l : u.comp f = id _ _ _) (h : f.comp g = f.comp g') :
    g = g' := by
  simpa only [← assoc,l,id_comp] using congrArg (u.comp ·) h

end Studio.Fabric.Ghost

namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {x y z : ℕ} {E : Seam K}
  {ax cx ay cy l h b : ℝ}
  {m : ℕ} {r d : Paint K} {L L' : Set (Paint K)}

open Ghost Armor

local notation "sp" => Fabric.powSpokes (X.F m) I
local notation "mv" x:max y:max E:max a:max c:max u:max v:max r:max =>
  Warp.CoOp.op (T.move x y E a c u v r) m
local notation "patchF" x:max a:max c:max => Warp.F (T.patch x a c) m

namespace Coat

abbrev wink (O : Coat S T) (x A C m L) := (O.peekAt x A C m L).whisper hush

theorem wink_restrict (O : Coat S T) (x A C m) (i : ((X.pow I).F m).Covers L L') :
    (O.wink x A C m L).restrict i = O.wink x A C m L' := by
  rw [wink, ← whisper_restrict,peekAt,Probe.peekAt,Op.cut,Op.restrict_restrict]

theorem due_snd (O : Coat S T) (x A C m) : (O.due x A C m).2 = 0 := rfl

theorem Authentic.wink_move
    {f : (patchF y ay cy).Op (patchF x ax cx) {seam x y E} r} (a : O.Authentic ρ f)
    (hr : r.2 = 0) {V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} d)} (v : Score ρ V) :
    (O.wink x ax cx m _).comp (f.whisper hush) =
      (((sp).block sp V).whisper hush).comp (O.wink y ay cy m _) :=
  (a v.nn v.tint).hush (by
    change r.2 + 0 = 0 + d.2
    rw [hr,v.snd])

namespace Crew

variable (c : O.Crew ρ D)
include c

theorem wink_cancel (x A C) (m) {F : Fabric R (Paint K)} {f g : Ghost hush F ((T.patch x A C).F m) L}
    (h : (O.wink x A C m L).comp f = (O.wink x A C m L).comp g) : f = g :=
  Ghost.cancel _ (vp ((c.ok x A C).good m) (O.due_snd x A C m) L) h

theorem wink_raise (x) {A C A' C'} (s : S.Step A C A' C') (m L) :
    (O.wink x A' C' m L).comp
      ((((T.raise x A C A' C').op m).cut (Set.empty_subset L)).whisper hush) =
    O.wink x A C m L := by
  have e := ((c.raise x s m).cut (Set.empty_subset L)).hush rfl
  rw [Op.cut_putR, whisper_putR] at e
  exact e

variable (e : O.Price D x y E ax cx ay cy l h b r)
    {V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} d)} (v : Score ρ V)
include e v

theorem wink_move :
    (O.wink x ax cx m _).comp ((mv x y E ax cx ay cy r).whisper hush) =
      (((sp).block sp V).whisper hush).comp (O.wink y ay cy m _) :=
  (c.authentic e m).wink_move e.oars.snd v

theorem wink_res (i : (patchF x ax cx).Covers {seam x y E} L)
    (j : ((X.F m).pow I).Covers {seam x y E} L) :
    (O.wink x ax cx m L).comp (((mv x y E ax cx ay cy r).restrict i).whisper hush) =
      ((((sp).block sp V).restrict j).whisper hush).comp (O.wink y ay cy m L) := by
  rw [← O.wink_restrict x ax cx m j,whisper_restrict,← restrict_comp,c.wink_move e v,
    restrict_comp _ _ j j,O.wink_restrict,whisper_restrict]

end Crew
end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
