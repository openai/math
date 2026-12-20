module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ray
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
open Filter

class WallFreezeTheory : Prop extends WallRayTheory where
  /-- Factorization through a freeze. -/
  lift {J : Type} {C : Sheet} {W W' : WallRep C J} {D : WallDom}
      [Nontrivial J] {p : Wall J} {f : HMat ℕ → C.Arr}
      {V : WallRep C J} {g : HMat ℕ → C.Arr}
      (fz : W.Freeze D p W' f)
      (dc : D.Closed) (hp : D.Step p) (l : W.Laws D) (l' : W'.Laws D)
      (lv : V.Laws D) (kv : V.Kills D p) (hg : W.Hom D V g) :
      ∃ i, W'.Hom D V i ∧ ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A
  /-- Uniqueness (on valid widths). -/
  uniq {J : Type} {C : Sheet} {W W' : WallRep C J} {D : WallDom}
      [Nontrivial J] {p : Wall J} {f : HMat ℕ → C.Arr}
      {V : WallRep C J} {i j : HMat ℕ → C.Arr}
      (fz : W.Freeze D p W' f)
      (dc : D.Closed) (hp : D.Step p) (l : W.Laws D) (l' : W'.Laws D)
      (lv : V.Laws D) (kv : V.Kills D p)
      (hi : W'.Hom D V i) (hj : W'.Hom D V j)
      (e : ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = j A ⊚ f A) :
      ∀ ⦃A⦄, D.Valid A → i A = j A
  freeze_cover {J : Type} {C : Sheet} {W W' : WallRep C J} {D : WallDom}
      [Nontrivial J] {p : Wall J} {f : HMat ℕ → C.Arr}
      (fz : W.Freeze D p W' f)
      (dc : D.Closed) (hp : D.Step p) (l : W.Laws D) (l' : W'.Laws D)
      (cv : W.Cover D) : W'.Cover D
  keeps {J : Type} {C : Sheet} {W W' : WallRep C J} {D : WallDom}
      [Nontrivial J] {p : Wall J} {f : HMat ℕ → C.Arr}
      {q : Wall J}
      (fz : W.Freeze D p W' f)
      (dc : D.Closed) (hp : D.Step p) (l : W.Laws D) (l' : W'.Laws D)
      (hq : D.Step q) (k : W.Kills D q) :
      W'.Kills D q
  /-- Descent of marker through any freeze. -/
  mark {J : Type} {C : Sheet} {W W' : WallRep C J} {D : WallDom}
      [Nontrivial J] {p : Wall J} {f : HMat ℕ → C.Arr}
      {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} [T.BasicLaws]
      (fz : W.Freeze D p W' f)
      (dc : D.Closed) (hp : D.Step p) (l : W.Laws D) (l' : W'.Laws D)
      (pc : D.MarkClosed P) (ml : W.MarkLaws D P m) :
      ∃ m', W'.MarkLaws D P m' ∧ m.Intertwine D P m' f ∧
        (W.MarkCover D P m → W'.MarkCover D P m') ∧
        (∀ [C.Linear KB], W.MarkLinear D m → W'.MarkLinear D m')
  exists_freeze {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
      [Nontrivial J] [C.Coker] {p : Wall J}
      (g : W.Grows D ℓ p.v)
      (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
      (hp : D.Step p) :
      ∃ W' f, W.Freeze D p W' f ∧ W'.Laws D

namespace WallRep

alias Freeze.lift := WallFreezeTheory.lift
alias Freeze.uniq := WallFreezeTheory.uniq
alias Freeze.cover := WallFreezeTheory.freeze_cover
alias Freeze.keeps := WallFreezeTheory.keeps
alias Freeze.mark := WallFreezeTheory.mark
alias Grows.exists_freeze := WallFreezeTheory.exists_freeze

end WallRep

namespace WallDom

theorem Closed.pad {D : WallDom} (dc : D.Closed) {A : HMat ℕ} {v : QRow ℕ}
    (hA : D.Valid A) (hv : D.Ray v) (n : ℕ) : D.Valid (A + n • v.sq) := by
  simpa only [Nat.cast_smul_eq_nsmul] using dc.step' hA hv (dc.rat (.natCast n))

theorem Step.exists_alt {D : WallDom} {J : Type} [Nontrivial J] {p : Wall J}
    (hp : D.Step p) {t : ℝ} (s : D.Scalar t) (pos : 0 ≤ t) :
    ∃ q, D.Step q ∧ p.Alt q ∧ q.t = t :=
  let ⟨j,hj⟩ := exists_ne p.j
  ⟨_, (hp.setT s pos).retag j, ⟨rfl,hj.symm⟩, rfl⟩

end WallDom

namespace WallRep

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}

theorem Kills.im_bot (k : W.Kills D p) (dc : D.Closed)
    (hp : D.Step p) (hA : D.Valid A) :
    W.im p A = ⊥ := by simp [im, into, k.zero (dc.back hA hp)]

theorem Kills.mono (k : W.Kills D p) (dc : D.Closed) (l : W.Laws D)
    (hp : D.Step p) (hq : D.Step q) (ha : p.Same q) (le : p.t ≤ q.t) :
    W.Kills D q where
  zero hA := (eq_zero_iff_im (l.on hA hq)).mpr (by
    rw [← im_at]
    exact bot_unique ((l.im_anti dc (dc.step hA hq) hp hq ha le).trans_eq
      (k.im_bot dc hp (dc.step hA hq))))
  alt hr alt := k.alt hr ⟨ha.1.trans alt.1, ne_of_eq_of_ne ha.2 alt.2⟩

theorem Kills.pad [Nontrivial J] (k : W.Kills D p) (dc : D.Closed)
    (hp : D.Step p) (t : W.Typed D) (hA : D.Valid A) (n : ℕ) :
    ∃ a, (a :ₒ W.X A ⟶ W.X (A + n • p.v.sq)) ∧ a.Iso := by
  obtain ⟨q,hq,alt,e⟩ := hp.exists_alt (dc.rat (.natCast n)) (Nat.cast_nonneg n)
  exact ⟨_, by simpa [Wall.wt, alt.1, e, Nat.cast_smul_eq_nsmul] using t.on hA hq, k.alt hq alt hA⟩

theorem Iso.inverts (i : W.Iso D W' f) (dc : D.Closed) (hp : D.Step p)
    (t : W.Typed D) (t' : W'.Typed D) (v : W.Inverts D p) :
    W'.Inverts D p := by
  intro A hA
  have a := i.on hA
  have b := i.on (dc.step hA hp)
  have c := t.on hA hp
  have d := t'.on hA hp
  have e := ((i.iso (dc.step hA hp)).comp (v hA) (by wt)).comp (i.iso hA).inv (by wt)
  rwₒ [i.comm hA hp, comp_assoc, (i.iso hA).comp_inv, comp_id] at e
  exact e

theorem Iso.kills (i : W.Iso D W' f) (dc : D.Closed) (hp : D.Step p)
    (t : W.Typed D) (t' : W'.Typed D) (k : W.Kills D p) :
    W'.Kills D p where
  zero hA := (eq_zero_iff_im (t'.on hA hp)).mpr (by
    rw [← im_at, ← i.map_im dc t' (dc.step hA hp) hp, k.im_bot dc hp (dc.step hA hp), Arr.map_bot])
  alt h a := i.inverts dc h t t' (k.alt h a)

namespace Freeze

variable (fz : W.Freeze D p W' f) (dc : D.Closed) (hp : D.Step p)
include fz dc hp

theorem congr (e : ∀ ⦃A⦄, D.Valid A → f A = g A) :
    W.Freeze D p W' g where
  toHom := fz.toHom.congr dc e
  kills := fz.kills
  ker hA := e hA ▸ fz.ker hA
  epi hA := (fz.epi hA).mono fun n h => e (dc.pad hA hp.ray n) ▸ h

theorem post (t' : W'.Typed D) (t'' : W''.Typed D) (i : W'.Iso D W'' g) :
    W.Freeze D p W'' (fun A => g A ⊚ f A) where
  toHom := fz.toHom.trans i.toHom
  kills := i.kills dc hp t' t'' fz.kills
  ker hA := ((i.iso hA).mono.ker_comp ((fz.on hA).tgt.trans (i.on hA).src.symm)).trans (fz.ker hA)
  epi hA := (fz.epi hA).mono fun n h =>
    let a := dc.pad hA hp.ray n
    (i.iso a).epi.comp h ((fz.on a).tgt.trans (i.on a).src.symm)

theorem exact (t : W.Typed D) (hA : D.Valid A) :
    Exact (W.into p A) (f A) :=
  ⟨(t.into dc hA hp).tgt.trans (fz.on hA).src.symm, (fz.ker hA).symm⟩

theorem mono_of_bot (t : W.Typed D) (hA : D.Valid A)
    (z : (W.X (A - p.wt)).full = ⊥) : (f A).Mono := by
  rw [Mono, fz.ker hA, im, ← map_full (t.into dc hA hp).src, z, Arr.map_bot]

variable [Nontrivial J]

theorem isLocal {ℓ : C.LocLen} (t' : W'.Typed D) (loc : W.IsLocal D ℓ) :
    W'.IsLocal D ℓ := by
  intro A hA
  obtain ⟨n, epi⟩ := (fz.epi hA).exists
  obtain ⟨i,ti,iso⟩ := fz.kills.pad dc hp t' hA n
  have hn := dc.pad hA hp.ray n
  rw [← ti.src]
  apply ℓ.local_of_mono iso.mono
  rw [ti.tgt, ← (fz.on hn).tgt]
  exact ℓ.local_of_epi epi (by rw [(fz.on hn).src]; exact loc hn)

section

variable {ℓ : C.LocLen} [ℓ.Strict] [WallRayTheory]
variable (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
include loc l cv

theorem arr (hA : D.Valid A) (growth : W.GrowsAt D ℓ A p.v) :
    ℓ.arr (f A) = ℓ.obj (W.X A) - ℓ.obj (W.X (A - p.wt)) := by
  have m : (W.into p A).Mono :=
    (growth.sub dc hp.scalar).mono dc loc l cv (dc.back hA hp) hp
  have h := ℓ.exact (fz.exact dc hp l.typed hA)
    (by rw [(fz.on hA).src]; exact loc hA)
  rw [ℓ.arr_of_mono m (by rw [(l.into dc hA hp).src]; exact loc (dc.back hA hp)),
    (l.into dc hA hp).src, (fz.on hA).src] at h
  exact eq_sub_of_add_eq' h

variable (t' : W'.Typed D)
include t'

theorem epi_iff (hA : D.Valid A) (growth : W.GrowsAt D ℓ A p.v) :
    (f A).Epi ↔ ℓ.obj (W.X A) - ℓ.obj (W.X (A - p.wt)) = ℓ.obj (W'.X A) := by
  rw [← fz.arr dc hp loc l cv hA growth, ← (fz.on hA).tgt]
  exact ℓ.epi_iff_arr (by rw [(fz.on hA).tgt]; exact fz.isLocal dc hp t' loc hA)

theorem eventually_len (hA : D.Valid A) (growth : W.GrowsAt D ℓ A p.v) :
    ∀ᶠ n : ℕ in atTop,
      ℓ.obj (W'.X A) = ℓ.obj (W.X (A + n • p.v.sq)) - ℓ.obj (W.X (A + n • p.v.sq - p.wt)) := by
  filter_upwards [fz.epi hA] with n epi
  obtain ⟨i,ti,iso⟩ := fz.kills.pad dc hp t' hA n
  have hn := dc.pad hA hp.ray n
  have gn := growth.add dc (dc.rat (.natCast n))
  rw [Nat.cast_smul_eq_nsmul] at gn
  rw [← ti.src, ℓ.obj_of_iso iso (by rw [ti.src]; exact fz.isLocal dc hp t' loc hA), ti.tgt]
  exact ((fz.epi_iff dc hp loc l cv t' hn gn).mp epi).symm

theorem len {a c : ℝ} (hA : D.Valid A) (prof : W.Profile D ℓ A p.v a c) :
    ℓ.obj (W'.X A) = c * p.t := by
  obtain ⟨n,e,hn⟩ := ((fz.eventually_len dc hp loc l cv t' hA (prof.growsAt dc loc hA hp.ray)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (p.t-a)))).exists
  change p.t-a ≤ n at hn
  have p1 := prof.add dc (dc.rat (.natCast n))
  rw [Nat.cast_smul_eq_nsmul] at p1
  rw [e, p1.len dc, Wall.wt, (p1.sub dc hp.scalar).len dc,
    max_eq_left (by linarith [hp.nonneg]), max_eq_left (by linarith)]
  ring

theorem epi_of_le {a c : ℝ} (hA : D.Valid A) (prof : W.Profile D ℓ A p.v a c)
    (le : p.t ≤ a) : (f A).Epi := by
  rw [fz.epi_iff dc hp loc l cv t' hA (prof.growsAt dc loc hA hp.ray),
    fz.len dc hp loc l cv t' hA prof, prof.len dc, Wall.wt, (prof.sub dc hp.scalar).len dc,
    max_eq_left (hp.nonneg.trans le), max_eq_left (sub_nonneg.mpr le)]
  ring

end

variable [WallFreezeTheory] (l : W.Laws D) (l' : W'.Laws D) (l'' : W''.Laws D)
include l l' l''

omit l'' in
private theorem left_inv
    {i j : HMat ℕ → C.Arr}
    (hi : W'.Hom D W'' i) (hj : W''.Hom D W' j)
    (e : ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A)
    (e' : ∀ ⦃A⦄, D.Valid A → j A ⊚ g A = f A) :
    ∀ ⦃A⦄, D.Valid A → j A ⊚ i A = (W'.X A).id := by
  apply fz.uniq dc hp l l' l' fz.kills (hi.trans hj) (.id l'.typed)
  intro A hA
  rw [comp_assoc, e hA, e' hA, id_comp (fz.on hA).tgt]

theorem iso (fg : W.Freeze D p W'' g) :
    ∃ i, W'.Iso D W'' i ∧ ∀ ⦃A⦄, D.Valid A → i A ⊚ f A = g A := by
  obtain ⟨i,hi,ei⟩ := fz.lift dc hp l l' l'' fg.kills fg.toHom
  obtain ⟨j,hj,ej⟩ := fg.lift dc hp l l'' l' fz.kills fz.toHom
  refine ⟨i, ⟨hi, ?_⟩, ei⟩
  intro A hA
  exact ⟨mono_of_left_inv (by rw [(hi.on hA).src]; exact fz.left_inv dc hp l l' hi hj ei ej hA),
         epi_of_right_inv (by rw [(hi.on hA).tgt]; exact fg.left_inv dc hp l l'' hj hi ej ei hA)⟩

end Freeze
end WallRep
end OAI.NumberTheory.BSD.RADCOM
