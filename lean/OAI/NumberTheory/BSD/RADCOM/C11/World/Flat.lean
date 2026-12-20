module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Flat

/-!
# Flat link on realization data

* `Realize.Flat`: compatibility with a flattening, restricting V-wave
  translations from flat to inner indices.
* `Realize.exists_flat`: if each mode is admissible along outer index,
  flat data exist (over the given carrier link).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Coh Diag Filter

namespace WaveCfg
variable {G : QGroup} {Ω ι : Type*} {P : Type}

def comp (m : WaveMode G Ω P) (f : ι → Ω) : WaveMode G ι P :=
  m.map (·.comp f) id

variable (m : WaveMode G Ω P) (f : ι → Ω)

@[simp] theorem comp_blank :
    (blank : WaveMode G Ω P).comp f = blank := rfl

@[simp] theorem comp_H (p : P) : (H p : WaveMode G Ω P).comp f = H p := rfl

@[simp] theorem comp_V (p : P) (t : ZSeq G Ω) :
    (V p t).comp f = V p (t.comp f) := rfl

@[simp] theorem isV_comp : (m.comp f).IsV ↔ m.IsV := isV_map ..

@[simp] theorem isH_comp : (m.comp f).IsH ↔ m.IsH := isH_map ..

end WaveCfg

variable [UPTheory]
variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {S : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
  {W T : Coh} [W.Here] [T.Here] {X : ι → Coh} {D : Coh}
  {F : W.Strong T}
  {K : ∀ i, Joint (S i) T (X i)}
  {L : Limit U X D}
  {N : Joint (fubiniOn U S z) T D}
  {ν : Limit.Flatten z (fun _ => T) K L N}
  {G : QGroup} {P : Type}

theorem Coh.Ultra.Pass.ten_univ {L : Ultra U X D} {I : Type*} [Fintype I]
    {a : ∀ i, I → (X i).C.Ob} {l : I → L.g.UPLink} {A : I → D.C.Ob}
    (h : ∀ j, L.Pass (fun i => a i j) (l j) (A j)) :
    L.Pass (fun i => Finset.univ.ten (a i)) (Finset.univ.ten l) (Finset.univ.ten A) := by
  unfold Finset.ten
  induction (Finset.univ (α := I)).toList with
  | nil => exact L.passLaw.pass_one
  | cons j _ ih => exact L.passLaw.pass_mul (h j) ih

theorem Diag.Pack.Flat.ten_univ [Pack.Flat.Laws F ν] {I : Type*} [Fintype I]
    {a : ∀ i, I → Pack F (K i)} {l : I → L.g.UPLink} {A : I → Pack F N}
    (h : ∀ j, Pack.Flat ν (fun i => a i j) (l j) (A j)) :
    Pack.Flat ν (fun i => Finset.univ.ten (a i)) (Finset.univ.ten l) (Finset.univ.ten A) := by
  unfold Finset.ten
  induction (Finset.univ (α := I)).toList with
  | nil => exact .one
  | cons j _ ih => exact (h j).mul ih

namespace Realize

variable (ν)

structure Flat (r : ∀ i, Realize G F (K i) P) (l : L.g.UPLink)
    (R : Realize G F N P) : Prop where
  obj (m) : L.Pass (fun i => (r i).obj (m.comp (z i))) l (R.obj m)
  pack (m) : Pack.Flat ν (fun i => (r i).pack (m.comp (z i))) l (R.pack m)

theorem exists_flat [Pack.Flat.Intro F K L N]
    (r : ∀ i, Realize G F (K i) P) (l : L.g.UPLink)
    (hv : ∀ᶠ i in U, (r i).Valid (l.src i))
    (ha : ∀ m : WaveMode G Ω P, Adm U X (fun i => (r i).obj (m.comp (z i)))) :
    ∃ R : Realize G F N P, R.Valid l.tgt ∧ Flat ν r l R := by
  have he (m : WaveMode G Ω P) :
      ∀ᶠ i in U, (X i).η.ob ((r i).obj (m.comp (z i))) = l.src i :=
    hv.mono fun _ hi => (hi.form _).eta
  choose b hb using fun p t => L.passLaw.exists_pass (ha (.V p t)) l (he _)
  let R : Realize G F N P := {
    blank := Pack.flatten ν (fun i => (r i).blank) l
    H p := Pack.flatten ν (fun i => (r i).H p) l
    V := b }
  have hblank := Pack.flatten_nl ν (P := fun i => (r i).blank)
    (hv.mono fun _ hi => hi.blank) (he .blank)
  have hH (p) : Pack.Flat ν (fun i => (r i).H p) l (R.H p) :=
    Pack.flat_flatten ν (he (.H p)) (ha (.H p))
  have hf : Flat ν r l R := {
    obj
      | .blank => hblank.1.pass
      | .H p => (hH p).pass
      | .V p t => hb p t
    pack
      | .H p => hH p
      | .blank | .V .. => hblank.1 }
  refine ⟨R, ⟨hblank.2, fun m => ?_⟩, hf⟩
  have ht := (L.passLaw.typed (hf.obj m)).2.2
  exact ⟨ht.1, ht.2⟩

namespace Flat
variable {ν}
variable {r : ∀ i, Realize G F (K i) P}
  {l : L.g.UPLink} {R : Realize G F N P}
  (h : Flat ν r l R)
include h

theorem blank : Pack.Flat ν (fun i => (r i).blank) l R.blank :=
  h.pack .blank

theorem H (p) : Pack.Flat ν (fun i => (r i).H p) l (R.H p) :=
  h.pack (.H p)

theorem V (p) (t : ZSeq G Ω) :
    L.Pass (fun i => (r i).V p (t.comp (z i))) l (R.V p t) :=
  h.obj (.V p t)

theorem ready {Φ : CoreAction W G} {M : ∀ i, Rig F (K i) Φ} {M' : Rig F N Φ}
    (hm : Rig.Flat ν M M') (hn : R.blank.NL)
    (hr : ∀ᶠ i in U, (r i).Ready (M i)) :
    R.Ready M' := by
  refine ⟨fun p => ?_⟩
  let c (i) := Classical.epsilon fun d => (M i).Ready d (r i).blank ((r i).V p)
  obtain ⟨d, hd⟩ := ν.inj.extend (X := fun _ => ℝ) c
  exact ⟨d, hm.ready (c := c) h.blank hn
    (hr.mono fun _ hi => Classical.epsilon_spec (hi.ready p))
    (.of_forall fun i => .of_forall (hd i)) (h.V p)⟩

variable {I : Type} [Fintype I]

theorem wordObj (m : I → WaveMode G Ω P) :
    L.Pass (fun i => (r i).wordObj (fun j => (m j).comp (z i)))
      (Finset.univ.ten (fun _ : I => l)) (R.wordObj m) :=
  .ten_univ (a := fun i j => (r i).obj ((m j).comp (z i))) (fun j => h.obj (m j))

theorem wordPack [Pack.Flat.Laws F ν] (m : I → WaveMode G Ω P) :
    Pack.Flat ν (fun i => (r i).wordPack (fun j => (m j).comp (z i)))
      (Finset.univ.ten (fun _ : I => l)) (R.wordPack m) :=
  .ten_univ (a := fun i j => (r i).pack ((m j).comp (z i))) (fun j => h.pack (m j))

end Flat
end Realize
end OAI.NumberTheory.BSD.RADCOM
