module

public import OAI.NumberTheory.Langlands.ULPlan.Batch
public import OAI.NumberTheory.Langlands.TensorPP.Controller
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra

import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Storage through limits

Given a batch with storage, we descend it to storage for the
limiting system over the ultraproduct store provided each arrow between
realized wires is a fraction of representatives (denominator on source).
This assumption is used to verify disjointness with general arrows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace TensorPP.Controller

/-- Renaming cuts preserves length (by innerness). -/
theorem sb_run {A C : Ac.{0}} [Tensor A] [Abel C] [Measured C] {F : AF A C}
    {T : TensorPP F.pp.toRawPP} {S : Store} (D : T.Controller S)
    (m) {X} (p : Sb (F X)) :
    (len C).sb ((D.run m).wireSb p) = (len C).sb p := by
  obtain ⟨r, hr, h⟩ := D.tiny p
  obtain ⟨k, -, -, -, he, hk⟩ := S.extend m hr
  obtain ⟨u, -, hu⟩ := D.inner (hr.sup (hr.act m)) hk
  have z (p : Sb (F X)) :
      (len C).sb p = (len C).sb (T.cylSb (tUnit A) p) := by
    have e := (len C).sb_push_monic (F.iso (tRUnit X)).hom_isIso.monic (T.cylSb (tUnit A) p)
    exact (congrArg (len C).sb (T.cyl_unit p).symm).trans e
  rw [← h he, z p, z ((D.run k).wireSb p), ← hu]
  exact (len C).sb_push_monic (T.active.wlIso X u).hom_isIso.monic _

end TensorPP.Controller

namespace ULPlan.Batch

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
variable {P : ULPlan U C} [Serre.Available.{0}]
variable [P.FiniteMass] [∀ i, Measured (C i)]
variable {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {M : ∀ i, SpoolData (N i)} (B : P.Batch M)
variable {S : I → Store.{0}} (D : ∀ i, (B.ten i).Controller (S i))

def runRaw (m : ∀ i, (S i).Move) (i) :
    (B.raw.cell i).pp.Hom (B.raw.cell i).pp :=
  restrictHom _ ((D i).run (m i))

def runShift (m : ∀ i, (S i).Move) : B.raw.Shift B.raw :=
  .ofLen B.transfers (tendsto_const_nhds (x := 1)) (B.runRaw D m)
    (fun i {X} p => by
      rw [mul_one]
      exact (D i).sb_run (m i) (X := U.spoolEval M i X) p)

def run (m : (U.store S).Move) : B.eval.pp.Hom B.eval.pp :=
  (B.runShift D (U.cls_surjective m).choose).sendLim

variable (m : ∀ i, (S i).Move)

theorem run_cls_sub (X) (p : ∀ i, Sb (B.spot X i)) :
    (B.run D (U.cls m)).wireSb (P.sub (B.eval X) p) =
      P.sub (B.eval X) (fun i => ((D i).run (m i)).wireSb (X := U.spoolEval M i X) (p i)) := by
  refine ((B.runShift D (U.cls_surjective (U.cls m)).choose).act_sub X p).trans ?_
  apply P.sub_congr_ae
  refine (U.cls_eq.mp (U.cls_surjective (U.cls m)).choose_spec).mono fun i h => ?_
  exact congrArg (fun m => ((D i).run m).wireSb (X := U.spoolEval M i X) (p i)) h

theorem run_cls_map (X Y) (f : ∀ i, Mor (B.spot X i) (B.spot Y i)) :
    (B.run D (U.cls m)).mapWire (P.map (B.eval X) (B.eval Y) f) =
      P.map (B.eval X) (B.eval Y) (fun i =>
        (D i).stored.move (m i) (X := U.spoolEval M i X) (Y := U.spoolEval M i Y) (f i)) := by
  refine ((B.runShift D (U.cls_surjective (U.cls m)).choose).mapWire_map X Y f).trans ?_
  apply P.map_congr_ae
  refine (U.cls_eq.mp (U.cls_surjective (U.cls m)).choose_spec).mono fun i h => ?_
  rw [← h]
  exact restrictHom_arrow _ _ X Y _

section

variable (n : ∀ i, (S i).Move)
    (hd : ∀ᶠ i in U.f, Disjoint ((S i).act (m i) ⊤) ((S i).act (n i) ⊤))
    (X : U.spool M) (p : Sb (B.eval X))

include hd

private theorem disjoint_raw (Y Z) (g : ∀ i, Mor (B.spot Y i) (B.spot Z i)) :
    (B.echo.active.wl X
      ((B.run D (U.cls n)).mapWire (P.map (B.eval Y) (B.eval Z) g))).push
      (B.echo.cylSb Y ((B.run D (U.cls m)).wireSb p)) ≤
    B.echo.cylSb Z ((B.run D (U.cls m)).wireSb p) := by
  obtain ⟨p, rfl⟩ := P.sub_surjective _ p
  rw [run_cls_map, wl_map, run_cls_sub, cylSb_sub, cylSb_sub, ← P.sub_push]
  exact P.sub_mono_ae _ (hd.mono fun i hi => (D i).disjoint hi (X := U.spoolEval M i X)
    (Y := U.spoolEval M i Y) (Y' := U.spoolEval M i Z) (p i) (g i))

private theorem disjoint (h : B.Fractions) (Y Z) (g : Mor (B.eval Y) (B.eval Z)) :
    (B.echo.active.wl X ((B.run D (U.cls n)).mapWire g)).push
      (B.echo.cylSb Y ((B.run D (U.cls m)).wireSb p)) ≤
    B.echo.cylSb Z ((B.run D (U.cls m)).wireSb p) := by
  obtain ⟨q, f, iq, e⟩ := h Y Z g
  let n' := B.run D (U.cls n)
  let u : IsoA (B.eval Y) (B.eval Y) := {
    hom := n'.mapWire iq.iso.hom
    inv := n'.mapWire iq.iso.inv
    hom_inv := by rw [← n'.mapWire_seq, IsoA.hom_inv, RawPP.Hom.mapWire_aid]
    inv_hom := by rw [← n'.mapWire_seq, IsoA.inv_hom, RawPP.Hom.mapWire_aid] }
  have k := (len_faithful _).sb_eq (B.disjoint_raw D m n hd X p Y Y q)
    ((len _).sb_push_monic (B.echo.active.wlIso X u).hom_isIso.monic _)
  rw [← k, ← Mor.seq_push, ← Active.wl_seq, ← RawPP.Hom.mapWire_seq, e]
  exact B.disjoint_raw D m n hd X p Y Z f

end

def controller (h : B.Fractions) : B.echo.Controller (U.store S) where
  run := B.run D
  one {X} p := by
    obtain ⟨p, rfl⟩ := P.sub_surjective _ p
    change (B.run D (U.cls (fun _ => 1))).wireSb _ = _
    rw [run_cls_sub]
    exact P.sub_congr _ fun i => (D i).one _
  mul m n {X} p := by
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨n, rfl⟩ := U.cls_surjective n
    obtain ⟨p, rfl⟩ := P.sub_surjective _ p
    change (B.run D (U.cls (fun i => m i * n i))).wireSb _ = _
    rw [run_cls_sub, run_cls_sub, run_cls_sub]
    exact P.sub_congr _ fun i => (D i).mul _ _ _
  compat m Y X p := by
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨p, rfl⟩ := P.sub_surjective (B.eval X) p
    change (B.run D (U.cls m)).wireSb (B.echo.cylSb Y _) =
      B.echo.cylSb Y ((B.run D (U.cls m)).wireSb _)
    rw [cylSb_sub, run_cls_sub, run_cls_sub, cylSb_sub]
    exact P.sub_congr _ fun i => (D i).compat _ _ _
  tiny {X} p := by
    obtain ⟨p, rfl⟩ := P.sub_surjective _ p
    choose r hr he using fun i => (D i).tiny (X := U.spoolEval M i X) (p i)
    refine ⟨U.cls r, show ∀ᶠ i in U.f, _ from Eventually.of_forall hr, ?_⟩
    intro m n hmn
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨n, rfl⟩ := U.cls_surjective n
    rw [run_cls_sub, run_cls_sub]
    exact P.sub_congr_ae _ (((U.store_agree S ..).mp hmn).mono fun i => he i)
  disjoint {m n} hd X Y Z p g := by
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨n, rfl⟩ := U.cls_surjective n
    exact B.disjoint D m n ((U.cls_disjoint ..).mp hd) X p h Y Z g
  inner {r} ht m hm := by
    obtain ⟨r, rfl, hr⟩ := U.store_tiny_lift S ht
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    have he : ∀ᶠ i in U.f, (S i).Agree (r i)ᶜ (m i) 1 := (U.store_agree S ..).mp hm
    obtain ⟨m', hm', he'⟩ : ∃ m', U.cls m = U.cls m' ∧ ∀ i, (S i).Agree (r i)ᶜ (m' i) 1 := by
      classical
      refine ⟨fun i => if (S i).Agree (r i)ᶜ (m i) 1 then m i else 1,
        U.cls_eq.mpr (he.mono fun i hi => (ite_eq_left hi).symm), fun i => ?_⟩
      dsimp
      split
      · assumption
      · exact .refl
    rw [hm']
    choose u hu e using fun i => (D i).inner (hr i) (he' i)
    let Z := tUnit (U.spool M)
    refine ⟨P.iso (B.eval Z) (B.eval Z) u, ?_, ?_⟩
    · intro j k hh
      obtain ⟨j, rfl⟩ := U.cls_surjective j
      obtain ⟨k, rfl⟩ := U.cls_surjective k
      change (B.run D (U.cls j)).mapWire (P.map (B.eval Z) (B.eval Z) _) =
        (B.run D (U.cls k)).mapWire (P.map (B.eval Z) (B.eval Z) _)
      rw [run_cls_map, run_cls_map]
      exact P.map_congr_ae _ _ (((U.store_agree S ..).mp hh).mono fun i => hu i)
    · intro X p
      obtain ⟨p, rfl⟩ := P.sub_surjective _ p
      change (B.echo.active.wl X (P.map (B.eval Z) (B.eval Z) _)).push _ = _
      rw [wl_map, cylSb_sub, run_cls_sub, cylSb_sub, ← P.sub_push]
      exact P.sub_congr _ fun i => e i (X := U.spoolEval M i X) (p i)

variable (h : B.Fractions) (X Y Z : U.spool M)

theorem move_map (f : ∀ i, Mor (B.spot X i) (B.spot Y i)) :
    (B.controller D h).stored.move (U.cls m) (P.map (B.eval X) (B.eval Y) f) =
      P.map (B.eval X) (B.eval Y) (fun i =>
        (D i).stored.move (m i) (X := U.spoolEval M i X) (Y := U.spoolEval M i Y) (f i)) :=
  B.run_cls_map ..

theorem supports_map (f : ∀ i, Mor (B.spot X i) (B.spot Y i))
    (t : ∀ i, (S i).Region)
    (hs : ∀ᶠ i in U.f, (D i).stored.Supports (t i)
      (X := U.spoolEval M i X) (Y := U.spoolEval M i Y) (f i)) :
    (B.controller D h).stored.Supports (U.cls t) (P.map (B.eval X) (B.eval Y) f) := by
  intro j k hjk
  obtain ⟨j, rfl⟩ := U.cls_surjective j
  obtain ⟨k, rfl⟩ := U.cls_surjective k
  rw [move_map, move_map]
  exact P.map_congr_ae _ _ ((hs.and ((U.store_agree S ..).mp hjk)).mono fun i e => e.1 e.2)

theorem handle_map (s : ∀ i, Mor (B.spot Z i) (B.spot Z i))
    (t : ∀ i, (S i).Region)
    (hs : ∀ᶠ i in U.f, (D i).stored.IsHandle (t i) (E := U.spoolEval M i Z) (s i)) :
    (B.controller D h).stored.IsHandle (U.cls t) (P.map (B.eval Z) (B.eval Z) s) := by
  let S₀ := P.map (B.eval Z) (B.eval Z) s
  have hinvol : S₀ ≫ₐ S₀ = aid _ := by
    dsimp only [S₀]
    rw [← P.map_seq, ← P.map_aid]
    exact P.map_congr_ae _ _ (hs.mono fun i hi => hi.invol)
  let a : IsoA (B.eval Z) (B.eval Z) := ⟨S₀, S₀, hinvol, hinvol⟩
  refine ⟨B.supports_map D h Z Z s t (hs.mono fun i e => e.supports), hinvol, ?_⟩
  let A := B.echo.active
  have raw (X Y) (f : ∀ i, Mor (B.spot X i) (B.spot Y i)) :
      (B.controller D h).stored.Supports (U.cls t)ᶜ
        (B.echo.active.wl X (P.map (B.eval Z) (B.eval Z) s) ≫ₐ
          B.echo.active.wr (P.map (B.eval X) (B.eval Y) f) Z ≫ₐ
          B.echo.active.wl Y (P.map (B.eval Z) (B.eval Z) s)) := by
    rw [wl_map, wr_map, wl_map, ← P.map_seq, ← P.map_seq]
    exact B.supports_map D h _ _ _ (fun i => (t i)ᶜ) (hs.mono fun i hi =>
      hi.release (X := U.spoolEval M i X) (Y := U.spoolEval M i Y) (f i))
  intro X Y f
  obtain ⟨q, g, iq, e⟩ := h X Y f
  let w := (A.wlIso X a).trans ((A.wrIso iq.iso Z).trans (A.wlIso X a))
  have hw : (B.controller D h).stored.Supports (U.cls t)ᶜ w.hom := raw X X q
  change (B.controller D h).stored.Supports _ (A.wl X S₀ ≫ₐ A.wr f Z ≫ₐ A.wl Y S₀)
  rw [← Mor.aid_seq (A.wl X S₀ ≫ₐ _), ← w.inv_hom, Mor.seq_assoc]
  refine hw.inv.seq ?_
  change (B.controller D h).stored.Supports _
    ((A.wl X S₀ ≫ₐ A.wr (P.map (B.eval X) (B.eval X) q) Z ≫ₐ A.wl X S₀) ≫ₐ _)
  rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc (A.wl X S₀) (A.wl X S₀),
    ← Active.wl_seq, hinvol, Active.wl_aid, Mor.aid_seq, ← Mor.seq_assoc (A.wr _ _),
    ← Active.wr_seq, e]
  exact raw X Y g

end ULPlan.Batch
end OAI.NumberTheory.Langlands
