module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadPack
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbePack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

@[no_expose] def Probe.read (P : Probe L I Y) (f : ∀ i, X i → Y i) : Read L A :=
  Read.mk A ⟨_,P.rep,f⟩

namespace World

variable {x : W.Val X}

theorem sees_read
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    {P : Probe L I Y} :
    W.Sees (P.read f : Read L A) x ↔
      W.Assigns A x ∧ W.Has P (fun i w => f i (x i w)) := by
  rw [Probe.read, sees_mk, has_iff]
  exact and_congr_right fun hx => (and_iff_right (hx.typed hf)).symm

end World

theorem Probe.read_mk (p : Raw L Y) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (mk I p).read f = Read.mk A ⟨_,p,f⟩ :=
  Read.ext fun _ _ hx => by
    rw [World.sees_read hf, World.has_mk, World.sees_mk, and_iff_right (hx.typed hf)]

end

variable [Costs]

namespace Probe
open World

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem cost_read_id (P : Probe L I Y) :
    (P.read (fun _ => id) : Read L (fun i => Env.atom I (Y i))).cost =
      P.defect (tap 0) := by
  rw [Read.cost, read, Ctx.eval_mk (Ctx.assigns_base ..)]
  have h := defect_mk_tap I P.rep 0
  rw [mk_rep] at h
  exact h.symm

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

/-- Defect bound. -/
theorem read_ub (P Q : Probe L I Y) :
    (P.read f : Read L A).UB (Q.read f) (P.defect Q) := by
  intro D _ _ Γ x hx
  rw [read, read, Ctx.eval_mk hx, Ctx.eval_mk hx]
  apply Ctx.charge_le_add hx
  intro D' _ _ Δ y hy hq
  have k := Ctx.inc_le_defect (P := P.rep) (Q := Q.rep) (hy.typed hf) hq
  rw [mk_rep, mk_rep] at k
  exact k

theorem read_mono {P Q : Probe L I Y} (h : P ≤ Q) :
    (P.read f : Read L A) ≤ Q.read f := by
  rw [Read.le_iff]
  intro W x
  rw [sees_read hf, sees_read hf]
  exact fun k => ⟨k.1,k.2.mono h⟩

theorem read_sup (P Q : Probe L I Y) :
    ((P ⊔ Q).read f : Read L A) = P.read f ⊔ Q.read f :=
  Read.ext fun _ _ hx => by simp [sees_read hf, hx]

theorem read_tapSeq (s : ι → Plane) :
    ((tapSeq s : Probe L I Y).read f : Read L A) = Read.tapSeq s f :=
  Read.ext fun _ _ hx => by simp [sees_read hf, sees_tapSeq, has_tapSeq, hx.typed hf]

theorem read_tap (a : Plane) :
    ((tap a : Probe L I Y).read f : Read L A) = Read.tap a f :=
  read_tapSeq hf _

omit [Costs] in
theorem read_congr {g : ∀ i, X i → Y i} (h : ∀ᶠ i in u, f i = g i)
    (P : Probe L I Y) :
    (P.read f : Read L A) = P.read g := by
  have hg : ∀ᶠ i in u, (A i).Typed I (g i) := by
    filter_upwards [hf,h] with i hi ki using ki ▸ hi
  refine Read.ext fun _ _ hx => ?_
  simp only [sees_read hf, sees_read hg, hx, true_and]
  constructor <;> exact fun k => k.congr (h.mono fun _ hi => by rw [hi])

theorem read_ub_bot (P : Probe L I Y) :
    (P.read f : Read L A).UB ⊥ (P.defect (tap 0)) := by
  simpa [read_tap hf] using read_ub hf P (tap 0)

end Probe

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) := by
  simp only [Probe.shift, Probe.shiftSeq, Probe.read_mk _ hf]
  exact interp_ticket_shift ⟨_,P.rep,f⟩ h

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_read [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {g : ∀ i, X i → Z i} (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Z) :
    ((P.read g : Read L A).comap f : Read L B) =
      P.read (fun i y => g i (f i y)) := by
  have h : ∀ᶠ i in u, (B i).Typed I (fun y => g i (f i y)) := by
    filter_upwards [hg,hf] with i hi ki using hi.comp ki
  exact ext fun _ _ hx => by
    simp [World.sees_comap hf, World.sees_read hg, World.sees_read h, hx, hx.map hf]

end Read

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)}

theorem realizes_read_ofBody [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Valid L b)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Typed I (f i)) :
    ((ofBody L I b).read f : Read L B).Realizes (fun i => (b i).comap (f i)) := by
  rw [← mk_ofBody h, read_mk _ hf]
  exact Read.realizes_mk_ofBody h f

end Probe

namespace Read

variable {κ : Type} {v : Ultrafilter κ}
variable {L : ι → Series v} {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)}
variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]

theorem pack_read [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
    (P : ∀ i, Probe (L i) I (Y i))
    {f : ∀ i j, X i j → Y i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (A i j).Typed I (f i j)) :
    pack u (fun i => ((P i).read (f i) : Read (L i) (A i))) =
      (Probe.pack u P).read (fun z => f z.1 z.2) := by
  have p := Probe.mk_pack u I (fun i => (P i).rep)
  simp only [Probe.mk_rep] at p
  rw [← p, Probe.read_mk _ ((eventually_tensor ..).mpr hf)]
  exact pack_eq_mk (p := fun i => ⟨_,(P i).rep,f i⟩) _ (.of_forall fun _ => rfl)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
