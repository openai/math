module
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Livery
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Present
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.PreaddPlus
import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Construction of a model

Via regular adapter.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Envelope.Livery

open Builder Sheet

/-- Weak pullbacks in a preadditive category with weak kernels. -/
theorem weak_pullback {O : Type 1} {Hom : O → O → Type 1}
    [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)
    (kernel : ∀ ⦃A B⦄ (f : Hom A B), ∃ (K : O) (i : Hom K A),
      P.comp f i = 0 ∧
      ∀ ⦃D⦄ (u : Hom D A), P.comp f u = 0 → ∃ w, P.comp i w = u)
    {A B X} (f : Hom A X) (g : Hom B X) :
    ∃ (C : O) (p : Hom C A) (q : Hom C B), P.comp f p = P.comp g q ∧
      ∀ ⦃D⦄ (u : Hom D A) (v : Hom D B),
        P.comp f u = P.comp g v →
        ∃ w, P.comp p w = u ∧ P.comp q w = v := by
  obtain ⟨C, i, hi, h⟩ := kernel (P.copair f (-g))
  refine ⟨C, P.comp (P.fst A B) i, P.comp (P.snd A B) i, ?_, ?_⟩
  · rw [Preadd.copair, P.add_comp, P.comp_assoc, P.comp_assoc, P.neg_comp,
      ← sub_eq_add_neg, sub_eq_zero] at hi
    exact hi
  · intro D u v huv
    have hzero : P.comp (P.copair f (-g)) (P.pair u v) = 0 := by
      rw [P.copair_pair, P.neg_comp, huv, add_neg_cancel]
    obtain ⟨w, hw⟩ := h _ hzero
    exact ⟨w, by rw [P.comp_assoc, hw, P.fst_pair], by rw [P.comp_assoc, hw, P.snd_pair]⟩

variable {G : Sheet} (L : Livery G) {A B C : L.Obj}

structure Hom (A B : L.Obj) where
  arr : G.Arr
  adm : L.Adm A B arr

namespace Hom
variable {L}

theorem ext {f g : L.Hom A B} (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

theorem on (f : L.Hom A B) : f.arr :ₒ L.η A ⟶ L.η B := L.on f.adm
@[simp] theorem src (f : L.Hom A B) : f.arr.src = L.η A := f.on.src
@[simp] theorem tgt (f : L.Hom A B) : f.arr.tgt = L.η B := f.on.tgt
theorem par (f g : L.Hom A B) : f.arr.Par g.arr := f.on.par g.on

instance : Zero (L.Hom A B) := ⟨⟨_, L.zero ..⟩⟩
instance : Add (L.Hom A B) := ⟨fun f g => ⟨_, L.add f.adm g.adm⟩⟩
instance : Neg (L.Hom A B) := ⟨fun f => ⟨_, L.neg f.adm⟩⟩

theorem arr_zero : (0 : L.Hom A B).arr = (L.η A).zero (L.η B) := rfl
theorem arr_add (f g : L.Hom A B) : (f + g).arr = f.arr + g.arr := rfl
theorem arr_neg (f : L.Hom A B) : (-f).arr = -f.arr := rfl

instance : AddCommGroup (L.Hom A B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext (Arr.add_assoc_of (f.par g) (g.par h))
  add_comm f g := ext (Arr.add_comm_of (f.par g))
  add_zero f := ext (Arr.add_zero_arr f.arr _ _)
  zero_add f := ext ((Arr.add_comm_of (par 0 f)).trans (Arr.add_zero_arr f.arr _ _))
  neg_add_cancel f := by
    apply ext
    rw [arr_add, Arr.add_comm_of (par (-f) f), arr_neg, Arr.add_neg_arr, src, tgt, arr_zero]

end Hom

def preadd : Preadd L.Obj L.Hom where
  id A := ⟨_, L.id A⟩
  comp g f := ⟨_, L.comp g.adm f.adm⟩
  plus := L.plus
  inl A B := ⟨_, L.inl A B⟩
  inr A B := ⟨_, L.inr A B⟩
  fst A B := ⟨_, L.fst A B⟩
  snd A B := ⟨_, L.snd A B⟩
  id_comp f := Hom.ext (Arr.id_comp f.tgt)
  comp_id f := Hom.ext (Arr.comp_id f.src)
  comp_assoc _ _ _ := rfl
  comp_add h f g := Hom.ext (Arr.comp_add h.arr (f.par g))
  add_comp f g h := Hom.ext (Arr.add_comp (f.par g) h.arr)
  fst_inl A B := Hom.ext (Ob.fst_inl (L.η A) (L.η B))
  fst_inr A B := Hom.ext (Ob.fst_inr (L.η A) (L.η B))
  snd_inl A B := Hom.ext (Ob.snd_inl (L.η A) (L.η B))
  snd_inr A B := Hom.ext (Ob.snd_inr (L.η A) (L.η B))
  biprod A B := Hom.ext ((Arr.inl_fst_add_inr_snd (L.η A) (L.η B)).trans
    (congrArg Ob.id (L.eta_plus A B).symm))

theorem arr_comp (f : L.Hom B C) (g : L.Hom A B) :
    (L.preadd.comp f g).arr = f.arr ⊚ g.arr := rfl

theorem comp_zero (f : L.Hom B C) (g : L.Hom A B) :
    L.preadd.comp f g = 0 ↔ g.arr.im ≤ f.arr.ker := by
  rw [← Arr.comp_eq_zero_iff (g.tgt.trans f.src.symm), g.src, f.tgt]
  exact ⟨fun h => congrArg Hom.arr h, fun h => Hom.ext h⟩

theorem weak_kernel (f : L.Hom A B) :
    ∃ (K : L.Obj) (i : L.Hom K A), L.preadd.comp f i = 0 ∧
      ∀ ⦃D⦄ (u : L.Hom D A), L.preadd.comp f u = 0 → ∃ w, L.preadd.comp i w = u := by
  obtain ⟨K, k, t, m, e⟩ := L.kernel f.adm
  refine ⟨K, ⟨k, L.adm t⟩, (L.comp_zero ..).mpr e.eq.le, ?_⟩
  intro D u hu
  have on := L.on (L.adm t)
  obtain ⟨w, hw, he⟩ := (Arr.exists_comp_eq_iff m (u.tgt.trans on.tgt.symm)).mpr
    (((L.comp_zero ..).mp hu).trans e.eq.ge)
  rw [u.src, on.src] at hw
  exact ⟨⟨w, L.drop_mono t m hw (he.symm ▸ u.adm)⟩, Hom.ext he⟩

def topo : L.preadd.Pretopology where
  Cover {A B} e := L.Tight A B e.arr ∧ e.arr.Epi
  has_zero := by
    obtain ⟨A, h⟩ := L.has_zero
    refine ⟨A, Hom.ext ?_⟩
    change (L.η A).id = (L.η A).zero (L.η A)
    rw [Arr.eq_zero_iff_im (show (L.η A).id :ₒ L.η A ⟶ L.η A from ⟨rfl,rfl⟩), Ob.im_id, h]
  cancel e f he h := by
    have h' := h.trans (L.preadd.zero_comp e _).symm
    exact Hom.ext (he.2.cancel (by simp) (by simp) (congrArg Hom.arr h'))
  descend e h he kill := by
    obtain ⟨K, k, t, _, ex⟩ := L.kernel e.adm
    have le : e.arr.ker ≤ h.arr.ker := ex.eq.ge.trans
      ((L.comp_zero ..).mp (kill ⟨k, L.adm t⟩ ((L.comp_zero ..).mpr ex.eq.le)))
    obtain ⟨w, hw, eq⟩ := (Arr.exists_eq_comp_iff he.2 (h.src.trans e.src.symm)).mpr le
    rw [e.tgt, h.tgt] at hw
    exact ⟨⟨w, L.drop_epi he.1 he.2 hw (eq.symm ▸ h.adm)⟩, Hom.ext eq⟩
  base_change e f he := by
    obtain ⟨D, p, q, t, ep, a, eq⟩ := L.base_change he.1 he.2 f.adm
    exact ⟨D, ⟨p, L.adm t⟩, ⟨q, a⟩, ⟨t, ep⟩, Hom.ext eq⟩
  factor f := by
    obtain ⟨C, e, m, t, ep, a, mono, eq⟩ := L.factor f.adm
    refine ⟨C, ⟨e, L.adm t⟩, ⟨m, a⟩, ⟨t, ep⟩, ?_, Hom.ext eq⟩
    intro D g h
    apply Hom.ext
    rw [Hom.arr_zero, Arr.eq_zero_iff_im g.on]
    exact bot_unique (((L.comp_zero ..).mp h).trans mono.ker.le)
  weak_pullback := weak_pullback L.preadd (fun _ _ f => L.weak_kernel f)

/-! ## Pull generic structure onto the representing Sheet -/

variable {L} {S : Sheet} (F : L.topo.Rep S)

def label : S.Ob ≃ L.Obj := (Equiv.ofBijective F.obj F.obj_bij).symm

theorem label_obj (A) : label F (F.obj A) = A := (label F).apply_symm_apply A
theorem obj_label (X) : F.obj (label F X) = X := (label F).symm_apply_apply X

/-- Generic arrow of a Sheet arrow. -/
def generic (f : S.Arr) : G.Arr :=
  (F.full f ⟨(obj_label F f.src).symm, (obj_label F f.tgt).symm⟩).choose.arr

theorem generic_arr (u : L.Hom A B) : generic F (F.arr u) = u.arr := by
  have aux {A' B'} (v : L.Hom A' B') (h : F.arr v = F.arr u) : v.arr = u.arr := by
    have ea : A' = A := F.obj_bij.1 (by rw [← (F.arr_on v).src, h, (F.arr_on u).src])
    have eb : B' = B := F.obj_bij.1 (by rw [← (F.arr_on v).tgt, h, (F.arr_on u).tgt])
    subst A' B'
    exact congrArg Hom.arr (F.faithful h)
  exact aux _ (F.full _ ⟨(obj_label F _).symm, (obj_label F _).symm⟩).choose_spec

theorem from_any (f : S.Arr) : ∃ A B, ∃ u : L.Hom A B, F.arr u = f :=
  ⟨_, _, F.full f ⟨(obj_label F f.src).symm, (obj_label F f.tgt).symm⟩⟩

theorem from_par {f g : S.Arr} (h : f.Par g) :
    ∃ A B, ∃ u v : L.Hom A B, F.arr u = f ∧ F.arr v = g := by
  obtain ⟨A,B,v,rfl⟩ := from_any F g
  obtain ⟨u,rfl⟩ := F.full f ⟨h.1.trans (F.arr_on v).src, h.2.trans (F.arr_on v).tgt⟩
  exact ⟨_, _, u, v, rfl, rfl⟩

theorem adm_generic (f : S.Arr) :
    L.Adm (label F f.src) (label F f.tgt) (generic F f) := by
  obtain ⟨_,_,u,rfl⟩ := from_any F f
  rw [(F.arr_on u).src, (F.arr_on u).tgt, label_obj, label_obj, generic_arr]
  exact u.adm

def map : S.Map G where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := L.η (label F X)
  arr := generic F
  src_arr f := (L.on (adm_generic F f)).src
  tgt_arr f := (L.on (adm_generic F f)).tgt
  arr_id' X _ := by
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    rw [← F.arr_id, generic_arr, label_obj]
    rfl
  arr_add' f g h _ _ := by
    obtain ⟨_, _, u, v, rfl, rfl⟩ := from_par F h
    rw [← F.arr_add, generic_arr, generic_arr, generic_arr]
    rfl
  arr_comp' g f h _ _ _ := by
    obtain ⟨_,_,u,rfl⟩ := from_any F f
    obtain ⟨v,hv⟩ := F.full g
      ⟨h.symm.trans (F.arr_on u).tgt, (obj_label F g.tgt).symm⟩
    rw [← hv, ← F.arr_comp, generic_arr, generic_arr, generic_arr, arr_comp]

theorem faithful : (map F).Faithful := by
  constructor
  intro f g p _ _ h
  change generic F f = generic F g at h
  obtain ⟨_, _, u, v, rfl, rfl⟩ := from_par F p
  rw [generic_arr, generic_arr] at h
  rw [Hom.ext h]

def model : L.Model (map F) where
  label := label F
  plus X Y := by
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.obj_plus, label_obj, label_obj, label_obj]
    rfl
  eta _ := rfl
  fst X Y := by
    change generic F _ = (L.η (label F X)).fst (L.η (label F Y))
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.arr_fst, generic_arr, label_obj, label_obj]
    rfl
  snd X Y := by
    change generic F _ = (L.η (label F X)).snd (L.η (label F Y))
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.arr_snd, generic_arr, label_obj, label_obj]
    rfl
  adm := adm_generic F
  lift {X Y g} h :=
    let u : L.Hom (label F X) (label F Y) := ⟨g,h⟩
    ⟨F.arr u, by simpa only [obj_label] using F.arr_on u, generic_arr F u⟩
  epi {f} := by
    obtain ⟨_,_,u,rfl⟩ := from_any F f
    have he : (map F).arr (F.arr u) = u.arr := generic_arr F u
    rw [(F.arr_on u).src, (F.arr_on u).tgt, label_obj, label_obj, he]
    exact fun h e => F.epi u ⟨h,e⟩

public theorem exists_model (L : Livery G) :
    ∃ (S : Sheet) (_ : S.Reg) (Q : S.Map G), Q.Total ∧ Q.Faithful ∧ Nonempty (L.Model Q) := by
  obtain ⟨S,⟨r⟩,⟨F⟩⟩ := L.topo.exists_rep
  exact ⟨S, r, map F, ⟨fun _ => trivial⟩, faithful F, ⟨model F⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Envelope.Livery
