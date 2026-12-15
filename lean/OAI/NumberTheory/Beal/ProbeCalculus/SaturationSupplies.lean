module
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationAssignments
public import OAI.NumberTheory.Beal.ProbeCalculus.RawProducts

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

section
variable {b b' : ∀ i, Body (L.lab i) (X i)}

theorem Free.congr (h : W.Free b x) (he : ∀ᶠ i in u, x i = x' i) : W.Free b x' :=
  ⟨h.1.congr he, h.2.mono fun _ hc => hc.congr (he.mono fun i hi => by
    unfold Chart.eval; rw [hi])⟩

theorem free_comap {f : ∀ i, Y i → X i} :
    W.Free (fun i => (b i).comap (f i)) y ↔
      W.Adm y ∧ W.Free b (fun i w => f i (y i w)) := by
  unfold Free
  simp only [Body.comap_comap, Function.comp_def]
  exact ⟨fun h => ⟨h.1, h.1.map f, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩

theorem free_add [Costs] :
    W.Free (fun i => b i + b' i) x ↔ W.Free b x ∧ W.Free b' x := by
  unfold Free
  simp only [Body.comap_add, Ctx.free_add, eventually_and]
  rw [and_and_and_comm, and_self]

theorem free_sum [Costs] {κ : Type} [Fintype κ]
    {b : κ → ∀ i, Body (L.lab i) (X i)} :
    W.Free (fun i => ∑ j, b j i) x ↔ W.Adm x ∧ ∀ j, W.Free (b j) x := by
  unfold Free
  simp only [Body.comap_sum, Ctx.free_sum, Finset.mem_univ, forall_true_left, eventually_all]
  exact ⟨fun h => ⟨h.1, fun j => ⟨h.1,h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩

end

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}

theorem Supplies.congr (h : W.Supplies P x) (he : ∀ᶠ i in u, x i = x' i) :
    W.Supplies P x' :=
  ⟨h.1.congr he, h.2.mono fun _ hc => hc.congr (he.mono fun i hi => by
    unfold Chart.eval; rw [hi])⟩

variable [Costs]

theorem supplies_const (W : World L) (P : Raw L X) (x : ∀ i, X i) :
    W.Supplies P (fun i _ => x i) :=
  ⟨adm_const .., .of_forall fun _ => Ctx.supplies_const ..⟩

theorem Supplies.neg (h : W.Supplies P x) : W.Supplies P (-x) :=
  ⟨h.1.map (fun _ => (-·)), h.2.mono fun _ hc => hc.neg⟩

theorem Supplies.add (h : W.Supplies P x) (h' : W.Supplies P x') :
    W.Supplies P (x+x') :=
  ⟨(h.1.pair h'.1).map (fun _ z => z.1 + z.2),
    (h.2.and h'.2).mono fun _ hc => hc.1.add hc.2⟩

theorem supplies_shift :
    (W.shiftSeq s).Supplies (P.shift s) x ↔ W.Supplies P x := by
  unfold Supplies
  simp_rw [shiftSeq_ctx, Ctx.supplies_shift]
  rfl

theorem supplies_tap : W.Supplies (Raw.tap s) x ↔ W.AtSeq s x := by
  simp [Supplies, AtSeq, Ctx.supplies_tap]

theorem supplies_ofBody {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) :
    W.Supplies (Raw.ofBody h) x ↔ W.Free b x := by
  simp [Supplies, Free, Ctx.supplies_ofBody]

theorem supplies_prod :
    W.Supplies (P.prod Q) (fun i w => (x i w, y i w)) ↔
      W.Supplies P x ∧ W.Supplies Q y := by
  unfold Supplies
  rw [and_and_and_comm, ← eventually_and]
  exact and_congr
    ⟨fun h => ⟨h.map (fun _ => Prod.fst), h.map (fun _ => Prod.snd)⟩, fun h => h.1.pair h.2⟩
    (eventually_congr (.of_forall fun _ => Ctx.supplies_prod))

theorem Supplies.eval (h : W.Supplies P x) {c : Chart L} (hc : W.root ≤ c)
    (r : c.Recovers x) : (W.ctx c).Supplies P (c.eval x) :=
  (lift_supplies hc).mp (h.congr (r.mono fun _ hi => (funext hi).symm))

/-- Saturation: supply is equivalent to occurrence, with an actual seed value as witness. -/
theorem supplies_iff :
    W.Supplies P x ↔ ∃ y : W.Val P.Y, W.Local P.B y ∧
      W.Free P.b (fun i w => (x i w, y i w)) := by
  constructor
  · intro h
    obtain ⟨c,hc,r⟩ := (W.eventually_root_le.and h.1).exists
    -- Attach in the original coordinate frame.
    let P' := P.shift (-W.offset)
    obtain ⟨p,hp,hmap⟩ := exists_att (c := c) P' _ (ctx_supplies.mp (h.eval hc r))
    let d : Chart L := ⟨_, c.ctx.att P' (c.eval x), p⟩
    have hd : W.root ≤ d := hc.trans hp
    let x' : ∀ i, d.C i → X i := fun i t => c.eval x i t.1
    have e : ∀ᶠ i in u, d.lift x' i = x i :=
      r.mono fun _ hi => funext fun ω => (congrArg _ (hmap _ ω)).trans (hi ω)
    have hocc : (W.ctx d).Occurs P x' := by
      rw [← Ctx.occurs_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel,
        Ctx.shift_zero]
      exact c.ctx.occurs_att ..
    obtain ⟨y,hy,hf⟩ := hocc
    exact ⟨d.lift y, lift_local hd hy,
      (lift_free hd hf).congr (e.mono fun _ hi =>
        funext fun ω => Prod.ext (congrFun hi ω) rfl)⟩
  · rintro ⟨y,hy,hf⟩
    exact ⟨hf.1.map (fun _ => Prod.fst), (hy.2.and hf.2).mono fun _ hc =>
      Ctx.Occurs.supplies ⟨_,hc.1,hc.2⟩⟩

theorem supplies_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Raw L (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Supplies (Raw.pi P) x ↔ ∀ j, W.Supplies (P j) (fun i w => x i w j) := by
  simp_rw [supplies_iff]
  constructor
  · rintro ⟨y, hy, hf⟩ j
    exact ⟨_, local_pi.mp hy j, (free_comap.mp ((free_sum.mp hf).2 j)).2⟩
  · intro h
    choose y hy hf using h
    have had := (adm_pi (x := x)).mpr fun j => (hf j).1.map fun _ => Prod.fst
    have hloc : W.Local (Raw.pi P).B (fun i w j => y j i w) := local_pi.mpr hy
    exact ⟨_, hloc, free_sum.mpr ⟨had.pair hloc.1, fun j =>
      free_comap.mpr ⟨had.pair hloc.1, hf j⟩⟩⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
