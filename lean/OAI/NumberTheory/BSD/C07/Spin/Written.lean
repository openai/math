module

public import OAI.NumberTheory.BSD.C07.Spin.Valid
public import OAI.NumberTheory.BSD.C07.Spin.Limits
public import OAI.NumberTheory.BSD.C07.Spin.Switch
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Defs
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Lifting arrows

Predicates used for integrality of motions: a map is *written*
if it lifts (e.g., to neutral bundles).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07


section
variable {C D : Stage} {N : AddFun C D} {X Y Z : C.Obj}

def Written (N : AddFun C D) (X Y : C.Obj) (f : N.obj X ⟶ₒ N.obj Y) : Prop :=
  ∃ g, N.map g = f

namespace Written
variable {f f' : N.obj X ⟶ₒ N.obj Y} {g : N.obj Y ⟶ₒ N.obj Z}

theorem id : Written N X X (N.obj X).id :=
  ⟨_, N.map_id _⟩

theorem zero : Written N X Y 0 :=
  ⟨_, N.map_zero⟩

theorem comp (hg : Written N Y Z g) (hf : Written N X Y f) :
    Written N X Z (g ∘ₒ f) := by
  obtain ⟨_,rfl⟩ := hf
  obtain ⟨_,rfl⟩ := hg
  exact ⟨_, N.map_comp ..⟩

theorem switch {p} (hp : Written N X X p) (hf : Written N X Y f) (hf' : Written N X Y f') :
    Written N X Y (switch p f f') := by
  obtain ⟨_,rfl⟩ := hp
  obtain ⟨_,rfl⟩ := hf
  obtain ⟨_,rfl⟩ := hf'
  exact ⟨_, switch_map ..⟩

theorem inv [N.Faithful] {e : N.obj X ≅ₒ N.obj Y} (h : Written N X Y e.hom) :
    Written N Y X e.symm.hom := by
  obtain ⟨g,hg⟩ := h
  have hg' : Bijective (N.map g) := by rw [hg]; exact e.bijective
  let i : X ≅ₒ Y := ⟨g, N.reflect_injective hg'.1, N.reflect_surjective hg'.2⟩
  have hi : N.mapIso i = e := by ext a : 1; exact DFunLike.congr_fun hg a
  rw [← hi, ← N.mapIso_symm]
  exact ⟨_, N.mapIso_hom _ |>.symm⟩

end Written

/-- Lifts of a gated voice. -/
structure IntegralVoice (E : Geo) (p : Set ℚ) (N : AddFun C D) (V : ℚ → C.Obj)
    (v : GVoice (fun d => N.obj (V d))) : Prop where
  op {d d' s} (hd : d ∈ p) (hd' : d' ∈ p) (hs : s ∈ marks E (x.w (d'-d))) :
    Written N (V d) (V d') (v.op d d' s)
  gate (A) {d} (hd : d ∈ p) : Written N (V d) (V d) (v.gate A d)

variable {E : Geo} {p : Set ℚ} {V : ℚ → C.Obj} {v : GVoice (fun d => N.obj (V d))}

theorem IntegralVoice.exists_voice [MarkAPI] [N.Faithful]
    (h : IntegralVoice E p N V v)
    {K : C.Scalars Kalg} {L : D.Scalars Kalg} (lin : N.Linear K L)
    (hv : v.Valid E L x p) :
    ∃ w : Voice V, w.Valid E K x p ∧ ∀ {d d' s}, d ∈ p → d' ∈ p →
      s ∈ marks E (x.w (d'-d)) → N.map (w.op d d' s) = v.op d d' s := by
  let w : Voice V :=
    ⟨fun d d' s => guarded (d ∈ p ∧ d' ∈ p ∧ s ∈ marks E (x.w (d'-d))) fun u =>
      (h.op u.1 u.2.1 u.2.2).choose⟩
  have hw {d d' s} (hd : d ∈ p) (hd' : d' ∈ p) (hs : s ∈ marks E (x.w (d'-d))) :
      N.map (w.op d d' s) = v.op d d' s := by
    dsimp [w]
    rw [guarded_eq ⟨hd,hd',hs⟩]
    exact (h.op hd hd' hs).choose_spec
  have hi : v.toVoice.Intertwines (w.push N) E x p (fun d => (N.obj (V d)).id) :=
    fun _ hd _ hd' _ hs => (hw hd hd' hs).symm
  exact ⟨w, (hv.voice.of_intertwines hi (fun _ _ => Function.bijective_id)).of_push lin, hw⟩

end

open Transport

variable {ι : Type} {C D : ι → Stage} {C' D' : Stage}
variable {P : Transport C C'} {Q : Transport D D'}
variable {N : ∀ i, AddFun (C i) (D i)} {M : AddFun C' D'}

/-- Existence of a compatible link upstairs. -/
def Covered (σ : Square id N M P Q)
    (X : ∀ i, (C i).Obj) (A : C'.Obj)
    (l : Q.Link (fun i => (N i).obj (X i)) (M.obj A)) : Prop :=
  ∃ t, σ.Compat (fun i => (N i).root (X i)) (M.root A) t l

namespace Covered

variable {σ : Square id N M P Q}
variable {X Y : ∀ i, (C i).Obj} {A B : C'.Obj}
variable {l : Q.Link (fun i => (N i).obj (X i)) (M.obj A)}
variable {m : Q.Link (fun i => (N i).obj (Y i)) (M.obj B)}

theorem written (hl : Covered σ X A l) (hm : Covered σ Y B m)
    {f g} (h : l.relHom m f g)
    (hf : ∀ i, Written (N i) (X i) (Y i) (f i)) :
    Written M A B g := by
  obtain ⟨t,ht⟩ := hl
  obtain ⟨s,hs⟩ := hm
  choose k hk using hf
  have hr := (ht.relHom hs (t.rel_map s k)
    (fun i => (hk i) ▸ (N i).root_rel_map (k i))).mpr h
  exact ⟨_, (M.root_rel_map _).unique hr⟩

/-- Move a covered link along an integral comparison that transfers
to identity. The comparison need not be an isomorphism levelwise! -/
theorem along [M.Faithful] (hl : Covered σ X A l) (adm : P.adm Y)
    {m : Q.Link (fun i => (N i).obj (Y i)) (M.obj A)}
    {f} (h : l.relHom m f (M.obj A).id)
    (hf : ∀ i, Written (N i) (X i) (Y i) (f i)) :
    Covered σ Y A m := by
  obtain ⟨t,ht⟩ := hl
  choose k hk using hf
  have hki (i) : ((N i).root (X i)).relHom ((N i).root (Y i)) (k i) (f i) :=
    (hk i) ▸ (N i).root_rel_map (k i)
  let s := P.root adm
  have hr := (ht.relHom (σ.compat_right (fun i => (N i).root (Y i)) s m)
    (t.rel_map s k) hki).mpr h
  -- Thus the upstairs comparison is also an iso.
  let e : A ≅ₒ P.obj adm :=
    ⟨_, hr.reflect_injective injective_id, hr.reflect_surjective surjective_id⟩
  have htop : t.relHom (s.relink e.symm) k A.id := by
    rw [← e.symm_hom_comp]
    exact (s.rel_relink e.symm).hom.comp (t.rel_map s k)
  exact ⟨_, ht.of_surjective htop h hki (M.root A).rel_id surjective_id⟩

end Covered
end OAI.NumberTheory.BSD.Spin
