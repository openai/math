module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Job
public import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index.IndexOps
import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NC
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore

/-!
# NC processing of the header

## Computation in public/private job contexts
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

variable {D : Dim} {α : Type*} {C : Ctx α} {m : NC.Mode}

namespace Job

variable {j : α → Job D}

@[nc] theorem runs_mk {n r : α → ℕ} {h : α → Header D} (hn : Runs m C n)
    (hr : Runs m C r) (hh : Runs m C h) :
    Runs m C (fun a => mk (n a) (r a) (h a)) :=
  hn.pair (hr.pair hh)

@[nc] theorem runs_data (hj : Runs m C j) : Runs m C (fun a => (j a).data) := hj

@[nc] theorem runs_n (hj : Runs m C j) : Runs m C (fun a => (j a).n) :=
  (runs_data hj).fst

@[nc] theorem runs_rom (hj : Runs m C j) : Runs m C (fun a => (j a).rom) :=
  (runs_data hj).snd.fst

@[nc] theorem runs_head (hj : Runs m C j) : Runs m C (fun a => (j a).head) :=
  (runs_data hj).snd.snd

@[nc] theorem runs_self (D : Dim) : Runs m (ctx D) (fun a => a) :=
  Runs.inp (C := ctx D)

theorem ext_ctx (he : ∀ a, (j a).n = C.n a) (hn : Tendsto C.n C.l atTop)
    (hj : Runs .nc C j) (fits : ∀ᶠ a in C.l, (j a).Fits) :
    Ext (ctx D) C j :=
  ⟨he, tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ((tendsto_congr he).mpr hn),
    tendsto_principal.mpr fits⟩, hj⟩

end Job

@[nc] theorem Setting.ctx_self (S : Setup D) (k : Knobs) :
    Runs m (ctx S k) (fun a => a) :=
  (Runs.n (C := ctx S k)).pair (show Runs m (ctx S k) Prod.snd from Runs.inp (C := ctx S k))

namespace Priv

variable {p : α → Priv D}

@[nc] theorem runs_mk {n r : α → ℕ} {s : α → Setting D} (hn : Runs m C n)
    (hr : Runs m C r) (hs : Runs m C s) :
    Runs m C (fun a => mk (n a) (r a) (s a)) :=
  hn.pair (hr.pair hs)

@[nc] theorem runs_data (hp : Runs m C p) : Runs m C (fun a => (p a).data) := hp

@[nc] theorem runs_n (hp : Runs m C p) : Runs m C (fun a => (p a).n) :=
  (runs_data hp).fst

@[nc] theorem runs_rom (hp : Runs m C p) : Runs m C (fun a => (p a).rom) :=
  (runs_data hp).snd.fst

@[nc] theorem runs_s (hp : Runs m C p) : Runs m C (fun a => (p a).s) :=
  (runs_data hp).snd.snd

@[nc] theorem runs_job (hp : Runs m C p) : Runs m C (fun a => (p a).job) :=
  Job.runs_mk (runs_n hp) (runs_rom hp)
    (show Runs m C (fun a => (p a).s.data) from runs_s hp).fst

@[nc] theorem runs_self (S : Setup D) (k : Knobs) :
    Runs m (ctx S k) (fun a => a) :=
  Runs.inp (C := ctx S k)

theorem ext_job (S : Setup D) (k : Knobs) :
    Ext (Job.ctx D) (ctx S k) job :=
  Job.ext_ctx (fun _ => rfl) (tendsto S k) (by nc)
    ((good S k).mono fun _ h => h.job)

theorem ext_setting (S : Setup D) (k : Knobs) :
    Ext (Setting.ctx S k) (ctx S k) (fun p => (p.n, p.s)) :=
  Setting.ext_ctx (tendsto S k) (runs_s (runs_self S k))
    ((good S k).mono fun _ h => h.setting)

variable {S : Setup D} {k : Knobs}

theorem ext_ctx (he : ∀ a, (p a).n = C.n a) (hn : Tendsto C.n C.l atTop)
    (hp : Runs .nc C p) (good : ∀ᶠ a in C.l, (p a).Good S k) :
    Ext (ctx S k) C p :=
  ⟨he, tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ((tendsto_congr he).mpr hn),
    tendsto_principal.mpr good⟩, hp⟩

theorem fromSetting (S : Setup D) (k : Knobs) (rom : ℕ) :
    Ext (ctx S k) (Setting.ctx S k) (fun a => mk a.1 rom a.2) :=
  ext_ctx (fun _ => rfl) (Setting.tendsto_ctx S k) (by nc) <|
    Setting.eventually_ctx.mpr <|
      (Header.tendsto_width.eventually (eventually_ge_atTop rom.size)).mono fun _ h _ hs => ⟨hs, h⟩

theorem ext_of_good (rom : ℕ) {s : α → Setting D} (hn : Tendsto C.n C.l atTop)
    (hs : Runs .nc C s) (good : ∀ᶠ a in C.l, (s a).Good S k (C.n a)) :
    Ext (ctx S k) C (fun a => mk (C.n a) rom (s a)) :=
  (fromSetting S k rom).trans (Setting.ext_ctx hn hs good)

end Priv

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Specialize the header ROM

Finishes the simultaneous ROM argument. We feed the engine a single
context in which both lane queries are available and the program number
is a variable. Everything in the public job context can be recovered
from the boot record. Thus the specialization served by the engine
loads both plans. This is before installing the resulting slot schedule,
so the microcode number in the permanent header is still variable.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC CB

variable {D : Dim} {α : Type*} {C : Ctx α}

@[nc] theorem Job.runs_boot (k : Knobs) {j : α → Job D} {m : NC.Mode} (hj : Runs m C j) :
    Runs m C (fun a => (j a).boot k) := by
  unfold boot
  nc

theorem Job.of_boot {k : Knobs} {j : α → Job D} {m : NC.Mode}
    (h : Runs m C (fun a => (j a).boot k)) : Runs m C j :=
  runs_mk (Boot.runs_n h) (Boot.runs_prog h) (Boot.runs_data h)

theorem Job.fits_boot (D : Dim) (k : Knobs) :
    ∀ᶠ j in (ctx D).l, (j.boot k).Fits := by
  have small {x} (h : Polylog (ctx D).l n x) :
      ∀ᶠ j in (ctx D).l, x j ≤ k.width j.n :=
    (h.rate.eventually_lt_mul (tendsto D) (by positivity : 0 < k.ν)).mono fun _ h =>
      Nat.cast_le.mp (h.le.trans (Nat.le_ceil _))
  filter_upwards [fits D, small IsPoly.self.size_polylog,
    small (Header.poly ((fits D).mono fun _ h => h.head)),
    small Header.polylog_width] with j hf hn hh hr
  exact ⟨hn, hh, hf.rom.trans hr⟩

namespace Macro

theorem specialize {A : Alphabet D.d} {E : Engine A} (H : E.Spec) (k : Knobs)
    {tick term : Job D → List (Op A)}
    (htick : Index .nc (Job.ctx D) tick)
    (hterm : Index .nc (Job.ctx D) term) :
    ∃ rom, Loads E k false tick rom ∧ Loads E k true term rom := by
  let J := Job.ctx D
  let r (j : Job D) (c : Clock) := c.idx < 2 ^ k.width j.n
  let F := J.fiber r
  let b (i : Job D × Clock) := i.1.boot k
  have e := Ext.fiber J r
  have hb : F.Small b :=
    (Job.runs_boot (m := .nc) k ((Job.runs_self D).lift e)).small
  have hl : F.Small (fun i => i.2.lane) :=
    (IsPoly.const 1).mono (Eventually.of_forall fun i => by dsimp only; cases i.2.lane <;> decide)
  have hi : F.Small (fun i => i.2.idx) :=
    (k.rate_width (n := F.n)).poly.mono (J.eventually_fiber.mpr
      (Eventually.of_forall fun _ _ h => Nat.size_le.mpr h))
  let C : Ctx (Job D × Clock) := { F with
    inp := fun i => code (b i, i.2)
    small := hb.weave (hl.weave hi) }
  have h : Runs .nc C (fun i => (b i, i.2)) := Runs.inp (C := C)
  have e : Ext J C Prod.fst := ⟨e.n, e.tendsto, Job.of_boot h.fst⟩
  let plan (l : Bool) (j : Job D) := if l then term j else tick j
  let op (i : Job D × Clock) := (plan i.2.lane i.1)[i.2.idx]?.getD (.inl .skip)
  have idx : Index .nc C (fun i => plan i.2.lane i.1) :=
    Index.ite ((Clock.runs_lane h.snd).eq (Runs.const true)) (hterm.lift e) (htick.lift e)
  have run : Runs .nc C op :=
    (idx.getElem? (Clock.runs_idx h.snd)).getD (Runs.const _)
  obtain ⟨rom, decode⟩ := H.specializes C b Prod.snd op ((Job.tendsto D).comp e.tendsto)
    (Eventually.of_forall fun _ => ⟨rfl, rfl⟩)
    (k.rate_width (n := C.n)).poly
    ⟨k.ν, by positivity, Eventually.of_forall fun _ => Nat.le_ceil _⟩ run

  have aux (lane : Bool) : Loads E k lane (plan lane) rom := by
    filter_upwards [J.eventually_fiber.mp decode, Job.fits_boot D k,
      ((k.tendsto_width.comp (Job.tendsto D)).eventually (eventually_ge_atTop E.min))]
      with j hdec fits large he len
    refine ⟨large, fits, by rw [Nat.zero_add]; exact len, ?_⟩
    intro i hi
    simpa only [op, Nat.zero_add, List.getElem?_eq_getElem hi, Option.getD_some] using
      hdec ⟨lane, i⟩ (hi.trans_le len) he
  exact ⟨rom, aux false, aux true⟩

end Macro
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Public and private contexts for the calibration loop
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Loop

open NC Filter

variable {D : Dim} {a : Loop} {S : Setup D} {k : Knobs} {α : Type} {C : Ctx α}

theorem eventually_pub {P : PubIndex D → Prop} :
    (∀ᶠ x in (a.pub D).l, P x) ↔
      ∀ᶠ j in (Job.ctx D).l, ∀ i, i < a.count j.n → P (j, i) :=
  Ctx.eventually_over _

theorem eventually_priv {P : PrivIndex D → Prop} :
    (∀ᶠ y in (a.priv S k).l, P y) ↔
      ∀ᶠ p in (Priv.ctx S k).l, ∀ i, i < a.count p.n → P (p, i) :=
  Ctx.eventually_over _

theorem of_pub {j : α → Job D} {i}
    (e : Ext (Job.ctx D) C j) (hi : Runs .nc C i)
    (hil : ∀ᶠ z in C.l, i z < a.count (j z).n) :
    Ext (a.pub D) C (fun z => (j z, i z)) :=
  e.of_over hi hil

theorem of_priv {p : α → Priv D} {i}
    (e : Ext (Priv.ctx S k) C p) (hi : Runs .nc C i)
    (hil : ∀ᶠ z in C.l, i z < a.count (p z).n) :
    Ext (a.priv S k) C (fun z => (p z, i z)) :=
  e.of_over hi hil

variable (a)

section
variable (D)

theorem ext_pub : Ext (Job.ctx D) (a.pub D) Prod.fst := Ext.over _

theorem tends_pub : Tendsto (a.pub D).n (a.pub D).l atTop :=
  (Job.tendsto D).comp (a.ext_pub D).tendsto

theorem fits_pub : ∀ᶠ x in (a.pub D).l, x.1.Fits :=
  (a.ext_pub D).tendsto.eventually (Job.fits D)

theorem lt_pub : ∀ᶠ x in (a.pub D).l, x.2 < a.count x.1.n :=
  eventually_pub.mpr (Eventually.of_forall fun _ _ => id)

theorem runs_pub : Runs .nc (a.pub D) id := Runs.inp

end

variable (S k)

theorem ext_priv : Ext (Priv.ctx S k) (a.priv S k) Prod.fst := Ext.over _

theorem tends_priv : Tendsto (a.priv S k).n (a.priv S k).l atTop :=
  (Priv.tendsto S k).comp (a.ext_priv S k).tendsto

theorem good_priv : ∀ᶠ y in (a.priv S k).l, y.1.Good S k :=
  (a.ext_priv S k).tendsto.eventually (Priv.good S k)

theorem lt_priv : ∀ᶠ y in (a.priv S k).l, y.2 < a.count y.1.n :=
  eventually_priv.mpr (Eventually.of_forall fun _ _ => id)

theorem runs_priv : Runs .nc (a.priv S k) id := Runs.inp

theorem ext_drop :
    Ext (a.pub D) (a.priv S k) drop :=
  of_pub ((Priv.ext_job S k).trans (a.ext_priv S k)) (a.runs_priv S k).snd (a.lt_priv S k)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Loop
