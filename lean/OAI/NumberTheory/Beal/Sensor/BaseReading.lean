module

public import OAI.NumberTheory.Beal.Sensor.Phase
public import OAI.NumberTheory.Beal.Sensor.Raise

/-! Realizing the base reading by the taps in the rig. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open Cone ProbeCalculus

variable {X : Type} [Finite X] (M : PriceModel)

def body : TapList X →+ Body M X where
  toFun b := Body.view M b.view
  map_zero' := by simp
  map_add' _ _ := by rw [view_add, Body.view_sup]

theorem body_ask {Y : Type} (f : X → Y) (h : ℝ) :
    body M (ask f h) = Body.tap M (up h) f := by
  rw [body, AddMonoidHom.coe_mk, ZeroHom.coe_mk, view_ask]
  rfl

theorem body_pull {Y : Type} [Finite Y] (b : TapList X) (f : Y → X) :
    body M (b.pull f) = (body M b).comap f := by
  induction b using induct <;> simp_all [body_ask]

variable [Nonempty X] {ι : Type} {u : Ultrafilter ι} (L : Series u) (A : Env X)

theorem realizes (b : TapList X) :
    (b.read L A).Realizes (fun k => body (L.lab k) b) := by
  induction b using induct with
  | zero => simpa only [read_zero, map_zero] using Read.realizes_bot (L := L) (A := fun _ => A)
  | ask => simp only [read_ask, body_ask]; exact Read.realizes_tap ..
  | add _ _ ih kh => simp only [read_add, map_add]; exact ih.sup kh

theorem read_raise (b : TapList X) {t : ℝ} (ht : 0 ≤ t) :
    (b.raise t).read L A = (b.read L A).raise t := by
  rw [raise, read_add, read_ask, ← Read.raise_bot ht]
  induction b using induct with
  | zero => simp
  | ask => rw [shift_ask, read_ask, read_ask, Read.raise_tap _ _ ht, up_add]
  | add _ _ ih kh =>
    rw [map_add, read_add, read_add, Read.raise_sup _ _ ht, ← ih, ← kh, sup_sup_sup_comm,
      sup_idem]

end OAI.NumberTheory.Beal.WindowPrice.TapList

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

section Realize

variable {ι : Type} {u : Ultrafilter ι} {C : Series u}

private theorem realize_pi {α : Type} [Fintype α] {X : α → ι → Type}
    [∀ j k, Finite (X j k)] [∀ j k, Nonempty (X j k)]
    {A : ∀ j k, Env (X j k)}
    {p : ∀ j, Read C (A j)}
    {b : ∀ j k, Body (C.lab k) (X j k)}
    (h : ∀ j, (p j).Realizes (b j)) :
    (Read.pi p).Realizes (fun k => ∑ j, (b j k).comap (fun x => x j)) := by
  exact Read.realizes_finset_sup (A := fun k => Env.pi (fun j => A j k))
    (R := fun j => (p j).comap (fun _ x => x j))
    (b := fun j k => (b j k).comap (fun x => x j))
    (fun j _ => (h j).comap (.of_forall fun _ _ _ _ hr => hr j))

private theorem realize_prod {X Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A : ∀ k, Env (X k)} {B : ∀ k, Env (Y k)}
    {p : Read C A} {q : Read C B}
    {b : ∀ k, Body (C.lab k) (X k)}
    {d : ∀ k, Body (C.lab k) (Y k)}
    (hp : p.Realizes b) (hq : q.Realizes d) :
    (p.prod q).Realizes (fun k => (b k).comap Prod.fst + (d k).comap Prod.snd) :=
  (hp.comap (.of_forall fun _ => Env.local_fst)).sup
    (hq.comap (.of_forall fun _ => Env.local_snd))

end Realize

variable [Fintype J] [Fintype D]

abbrev hardware (k : L.I) := P.rig R.e S.h T R.live (R.b k)

variable [Finite X] [Nonempty X]

theorem realizes_base :
    R.base.Realizes (fun k => Body.view (L.series.lab k) (R.hardware k.1).tap) := by
  have hp s :
      ((R.bare s).raise (S.raiseBy T s)).Realizes
        (fun k => TapList.body (L.series.lab k)
          ((if R.live then P.tap s else 0).raise (S.raiseBy T s))) := by
    rw [bare, ← TapList.read_raise _ _ _ (R.raise_nonneg s)]
    exact TapList.realizes ..
  have hn u :
      (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u)).Realizes
        (fun k => Body.tap (L.series.lab k) (up (P.level S.h T u)) id) := by
    rw [Read.raise_bot (R.level_nonneg u)]
    exact Read.realizes_tap ..
  refine ((realize_prod (realize_pi hp) (realize_pi hn)).add_tap_zero (fun _ => id)).congr ?_
  apply Eventually.of_forall
  intro k
  change _ = TapList.body _ (P.rigTap S.h T R.live (R.b k.1))
  simp only [rigTap, map_add, map_sum, TapList.body_pull, TapList.body_ask, up_zero,
    Body.comap_sum, Body.comap_comap, Body.comap_tap]
  rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
