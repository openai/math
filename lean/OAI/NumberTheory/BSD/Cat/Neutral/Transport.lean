module

public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
public import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Nary

/-!
# Induced transport on neutrals

Neutrality is closed under limits by the slope law criterion.
We get exact transport with length converging, compatible with the
coherent and generic transports via the forgetful functors.

No claim of lifting all objects/cuts to families of *neutral*
objects/cuts, even when the underlying arithmetic transport is a limit.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC}

theorem tendsto_law_of_neutral {W : ∀ i, (A i).Bundle}
    (h : ∀ᶠ i in (u : Filter ι), (W i).Neutral)
    {r : ℝ} (k : Tendsto (fun i => (W i).rank) u (𝓝 r)) :
    Tendsto (fun i => (W i).law) u (𝓝 ((1 : Law).amp r)) :=
  ((Law.continuous_amp.tendsto (1,r)).comp (tendsto_const_nhds.prodMk_nhds k)).congr'
    (h.mono fun _ hw => (Bundle.neutral_iff_law.mp hw).symm)

theorem UI.of_neutral {W : ∀ i, (A i).Bundle}
    (h : ∀ᶠ i in (u : Filter ι), (W i).Neutral)
    {r : ℝ} (k : Tendsto (fun i => (W i).rank) u (𝓝 r)) : UI u W :=
  (tendsto_law_of_neutral h k).law_ui

namespace Transport

variable {B : AC} [∀ i, (A i).Tensor] [B.Tensor] (P : Transport u A B)

theorem Link.neutral {P : Transport u A B} {W : ∀ i, (A i).Bundle} {w : B.Bundle} (l : P.Link W w)
    (h : ∀ᶠ i in (u : Filter ι), (W i).Neutral) : w.Neutral :=
  Bundle.neutral_iff_law.mpr
    (tendsto_nhds_unique l.tendsto_law (tendsto_law_of_neutral h l.tendsto_rank))

variable {X Y : ∀ i, (A i).N.Obj} {x y : B.N.Obj}

@[implicit_reducible] def nAdm : Stage.Admission (fun i => (A i).N) where
  adm X := P.G.adm (fun i => (A i).nG.obj (X i))
  adm_prod := P.G.adm_prod
  adm_zero h := P.G.adm_zero h
  adm_iso h e := P.G.adm_iso h (fun i => (A i).nG.mapIso (e i))

theorem ui_nAdm (h : P.nAdm.adm X) : UI u (fun i => (A i).nb (X i)) := by
  have k := P.limit.tendsto_vol (P.G.root h)
  simp only [Pi.one_apply, one_mul] at k
  exact UI.of_neutral (Eventually.of_forall fun i => (A i).nb_neutral (X i)) k

@[implicit_reducible] def nObj (h : P.nAdm.adm X) : B.N.Obj :=
  (P.bundle (P.ui_nAdm h)).nobj <|
    (P.root (P.ui_nAdm h)).neutral (Eventually.of_forall fun i => (A i).nb_neutral (X i))

def nObjLink (h : P.nAdm.adm X) :
    P.Link (fun i => (A i).nb (X i)) (B.nb (P.nObj h)) :=
  P.root (P.ui_nAdm h)

def nBMap (h : P.nAdm.adm X) (k : P.nAdm.adm Y) (f : ∀ i, X i ⟶ₒ Y i) :
    B.nb (P.nObj h) ⟶ᵦ B.nb (P.nObj k) where
  obj := P.C.map (P.adm_ui (P.ui_nAdm h)) (P.adm_ui (P.ui_nAdm k))
    (fun i => (A i).nC.map (f i))
  fiber := P.G.map h k (fun i => (A i).nG.map (f i))
  comm := ((P.nObjLink h).comm.relHom (P.nObjLink k).comm
    (P.C.root_rel_map _ _ (fun i => (A i).nC.map (f i)))
    (fun i => ((A i).nbMap (f i)).comm)).mpr (P.G.root_rel_map h k _)

/-- Induced transport on neutrals. Admission is generic admission;
on objects agrees with both underlying transports definitionally.
Similarly for maps on the generic side. -/
@[implicit_reducible] def N : Stage.Transport (fun i => (A i).N) B.N where
  toAdmission := P.nAdm
  obj := P.nObj
  map h k f := B.ofNbMap _ _ (P.nBMap h k f)
  map_id h := B.nG.injective_map (P.G.map_id h)
  map_add h k f g := B.nG.injective_map <|
    P.G.map_add h k (fun i => (A i).nG.map (f i)) (fun i => (A i).nG.map (g i))
  map_comp h k d g f := B.nG.injective_map <|
    P.G.map_comp h k d (fun i => (A i).nG.map (g i)) (fun i => (A i).nG.map (f i))

theorem admN (h : ∃ r, ∀ᶠ i in (u : Filter ι), (X i).vol ≤ r) : P.N.adm X :=
  P.admG h

theorem ui_N (h : P.N.adm X) : UI u (fun i => (A i).nb (X i)) := P.ui_nAdm h

@[implicit_reducible] def nSqG :
    Stage.Transport.Square (fun i => i) (fun i => (A i).nG) B.nG P.N P.G where
  adm h := h
  app _ := .refl _
  naturality _ _ _ := rfl

@[implicit_reducible] def nSqC :
    Stage.Transport.Square (fun i => i) (fun i => (A i).nC) B.nC P.N P.C where
  adm h := P.adm_ui (P.ui_N h)
  app _ := .refl _
  naturality h k f := B.nC_map_ofNbMap (P.nBMap h k f)

instance : P.N.Exact where
  adm_sub h U := P.G.adm_sub h (fun i => (A i).clearCut (U i))
  adm_quot h U := P.G.adm_quot h (fun i => (A i).clearCut (U i))
  map_exact h k d f g hs := B.clearCut_injective <|
    P.G.map_exact h k d
      (fun i => (A i).nG.map (f i))
      (fun i => (A i).nG.map (g i))
      (fun i => congrArg (A i).clearCut (hs i))

/-- From neutral link to bundle link. -/
@[implicit_reducible] def nbLink (l : P.N.Link X x) :
    P.Link (fun i => (A i).nb (X i)) (B.nb x) :=
  (P.nObjLink l.adm).relink (B.nbIso l.iso)

theorem limitN : P.N.Limit u :=
  ⟨P.limit.scale_pos, fun l => P.limit.tendsto_vol (P.nbLink l).fiber⟩

theorem compat_nbLink_obj (l : P.N.Link X x) :
    P.nSqC.Compat (fun i => (A i).nC.root (X i)) (B.nC.root x) l (P.nbLink l).obj := by
  constructor
  change _ ∘ₒ P.C.map _ _ (fun i => ((A i).nC.obj (X i)).id) ∘ₒ _ = _
  rw [P.C.map_id]
  rfl

theorem compat_nbLink_fiber (l : P.N.Link X x) :
    P.nSqG.Compat (fun i => (A i).nG.root (X i)) (B.nG.root x) l (P.nbLink l).fiber := by
  constructor
  change _ ∘ₒ P.G.map _ _ (fun i => ((A i).nG.obj (X i)).id) ∘ₒ _ = _
  rw [P.G.map_id]
  rfl

theorem clearCut_link_cut (l : P.N.Link X x) (U : ∀ i, (X i).Cut) :
    B.clearCut (l.cut U) = (P.nbLink l).fiber.cut (fun i => (A i).clearCut (U i)) := rfl

theorem nbLink_relHom {l : P.N.Link X x} {m : P.N.Link Y y}
    {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y} (h : l.relHom m f g) :
    (P.nbLink l).relHom (P.nbLink m) (fun i => (A i).nbMap (f i)) (B.nbMap g) :=
  ((P.compat_nbLink_obj l).relHom (P.compat_nbLink_obj m) h
    (fun i => (A i).nC.root_rel_map (f i))).mp (B.nC.root_rel_map g)

theorem nbLink_map (l : P.N.Link X x) (m : P.N.Link Y y) (f : ∀ i, X i ⟶ₒ Y i) :
    (P.nbLink l).map (P.nbLink m) (fun i => (A i).nbMap (f i)) =
      B.nbMap (l.map m f) :=
  (P.nbLink_relHom (l.rel_map m f)).eq

theorem nbLink_relHom_iff {l : P.N.Link X x} {m : P.N.Link Y y}
    {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y} :
    (P.nbLink l).relHom (P.nbLink m) (fun i => (A i).nbMap (f i)) (B.nbMap g) ↔
      l.relHom m f g := by
  rw [Link.relHom_iff, P.nbLink_map]
  exact B.nbMap_injective.eq_iff

variable {P}

/-- From bundle link to neutral link. -/
@[implicit_reducible] def Link.N (X : ∀ i, (A i).N.Obj) (x : B.N.Obj)
    (l : P.Link (fun i => (A i).nb (X i)) (B.nb x)) : P.N.Link X x where
  adm := l.fiber.adm
  iso := B.ofNbIso _ _ l.iso

@[simp] theorem N_nbLink (l : P.N.Link X x) :
    (P.nbLink l).N X x = l := rfl

@[simp] theorem nbLink_N (l : P.Link (fun i => (A i).nb (X i)) (B.nb x)) :
    P.nbLink (l.N X x) = l :=
  Link.ext_fiber rfl

theorem nbLink_injective :
    Function.Injective (P.nbLink (X := X) (x := x)) :=
  Function.LeftInverse.injective (g := Link.N X x) N_nbLink

theorem Link.clearCut_N_cut (l : P.Link (fun i => (A i).nb (X i)) (B.nb x))
    (U : ∀ i, (X i).Cut) :
    B.clearCut ((l.N X x).cut U) = l.fiber.cut (fun i => (A i).clearCut (U i)) := by
  rw [P.clearCut_link_cut, nbLink_N]

theorem Link.N_relHom_iff (l : P.Link (fun i => (A i).nb (X i)) (B.nb x))
    (m : P.Link (fun i => (A i).nb (Y i)) (B.nb y))
    {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y} :
    (l.N X x).relHom (m.N Y y) f g ↔ l.relHom m (fun i => (A i).nbMap (f i)) (B.nbMap g) := by
  rw [← P.nbLink_relHom_iff, nbLink_N, nbLink_N]

section

variable {W : ∀ i, (A i).Bundle} {w : B.Bundle} (l : P.Link W w)
variable {U : ∀ i, (W i).Cut}

theorem Link.clear (h : ∀ᶠ i in (u : Filter ι), (W i).Clear (U i)) :
    w.Clear (l.fiber.cut U) := by
  obtain ⟨hg,hp⟩ := l.upper U 0 (fun _ hs => h.mono fun _ hi => ⟨hi.good,
      hi.price_zero.ge.trans' hs.le⟩)
  apply (l.neutral (h.mono fun _ hi => hi.neutral)).clear_iff_nonneg.mpr
  rw [hg.deg_eq]
  exact_mod_cast hp

theorem Link.recover_of_clear (h : ∀ i, (W i).Clear (U i)) : l.Recover U := by
  have k := l.clear (Eventually.of_forall h)
  refine ⟨fun i => (h i).good, rfl, k.good, ?_⟩
  rw [k.price_zero]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).price_zero.symm)

end

/-! ## Tensor transport -/

variable (P) [∀ i, (A i).Ntensor] [B.Ntensor]

@[implicit_reducible] def nTens (l : P.N.Link X x) (m : P.N.Link Y y) :
    P.N.Link (fun i => X i ⊗ₒ Y i) (x ⊗ₒ y) :=
  ((P.nbLink l).tens (P.nbLink m)).N _ _

@[implicit_reducible] def nUnit :
    P.N.Link (fun i => (A i).N.unit) B.N.unit :=
  P.unit.N _ _

omit [∀ i, (A i).Ntensor] [B.Ntensor] in
theorem nbLink_fiber_relHom_iff {l : P.N.Link X x} {m : P.N.Link Y y}
    {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y} :
    (P.nbLink l).fiber.relHom (P.nbLink m).fiber
        (fun i => (A i).nG.map (f i)) (B.nG.map g) ↔ l.relHom m f g :=
  (Link.relHom_iff_fiber ..).symm.trans (P.nbLink_relHom_iff (f := f) (g := g))

instance : P.N.Monoidal where
  tens := P.nTens
  unit := P.nUnit
  rel_tens h k := P.nbLink_fiber_relHom_iff.mp <|
    (P.nbLink_fiber_relHom_iff.mpr h).tens (P.nbLink_fiber_relHom_iff.mpr k)
  rel_assoc l m n := P.nbLink_fiber_relHom_iff.mp <|
    ((P.nbLink l).fiber.rel_assoc (P.nbLink m).fiber (P.nbLink n).fiber).hom
  rel_braid l m := P.nbLink_fiber_relHom_iff.mp <|
    ((P.nbLink l).fiber.rel_braid (P.nbLink m).fiber).hom
  rel_unitLeft l := P.nbLink_fiber_relHom_iff.mp (P.nbLink l).fiber.rel_unitLeft.hom
  rel_unitRight l := P.nbLink_fiber_relHom_iff.mp (P.nbLink l).fiber.rel_unitRight.hom

theorem nbLink_tens (l : P.N.Link X x) (m : P.N.Link Y y) :
    P.nbLink (l.tens m) = (P.nbLink l).tens (P.nbLink m) :=
  Link.ext_fiber rfl

theorem nbLink_unit : P.nbLink P.N.unitLink = P.unit :=
  Link.ext_fiber rfl

private theorem monoidal_of_root
    {C : ι → Stage} {D : ι → Stage} {C' D' : Stage}
    {L : ∀ i, AddFun (C i) (D i)} {R : AddFun C' D'}
    {T : Stage.Transport C C'} {G : Stage.Transport D D'}
    {σ : Stage.Transport.Square (fun i => i) L R T G}
    [∀ i, (C i).Tensor] [∀ i, (D i).Tensor] [C'.Tensor] [D'.Tensor]
    [∀ i, (L i).Monoidal] [R.Monoidal] [T.Monoidal] [G.Monoidal]
    (boost : ∀ {X x}, T.Link X x →
      G.Link (fun i => (L i).obj (X i)) (R.obj x))
    (good : ∀ {X x} (t : T.Link X x),
      σ.Compat (fun i => (L i).root (X i)) (R.root x) t (boost t))
    (ht : ∀ {X x X' x'} (t : T.Link X x) (t' : T.Link X' x'),
      σ.Compat (fun i => ((L i).root (X i)).tens ((L i).root (X' i)))
        ((R.root x).tens (R.root x')) (t.tens t') ((boost t).tens (boost t')))
    (hu : σ.Compat (fun i => (L i).unitLink) R.unitLink T.unitLink G.unitLink) :
    σ.IsMonoidal where
  unit := hu
  tens {X X' x x' Y Y' y y' l r t b l' r' t' b'} h k := by
    have hb := ((good t).relHom h t.rel_id
      (fun i => (((L i).root (X i)).rel_change (l i)).hom)).mp
      ((R.root x).rel_change r).hom
    have hb' := ((good t').relHom k t'.rel_id
      (fun i => (((L i).root (X' i)).rel_change (l' i)).hom)).mp
      ((R.root x').rel_change r').hom
    exact (ht t t').of_surjective (t.rel_id.tens t'.rel_id) (hb.tens hb')
      (fun i => (((L i).root (X i)).rel_change (l i)).hom.tens
        (((L i).root (X' i)).rel_change (l' i)).hom)
      (((R.root x).rel_change r).hom.tens ((R.root x').rel_change r').hom)
      (((R.root x).change r).tens ((R.root x').change r')).surjective

theorem monoidal_nSqG : P.nSqG.IsMonoidal := by
  refine monoidal_of_root (fun t => (P.nbLink t).fiber) P.compat_nbLink_fiber ?_
    (P.compat_nbLink_fiber P.N.unitLink)
  intro X x X' x' t t'
  simp only [nG_root_tens]
  exact P.compat_nbLink_fiber (t.tens t')

theorem monoidal_nSqC : P.nSqC.IsMonoidal := by
  refine monoidal_of_root (fun t => (P.nbLink t).obj) P.compat_nbLink_obj ?_ ?_
  · intro X x X' x' t t'
    simp only [nC_root_tens]
    have h := P.compat_nbLink_obj (t.tens t')
    rw [P.nbLink_tens] at h
    exact h
  · have h := P.compat_nbLink_obj P.N.unitLink
    rw [P.nbLink_unit] at h
    exact h

theorem nbLink_pack_fiber {n : ℕ} {X : Fin n → ∀ i, (A i).N.Obj} {x : Fin n → B.N.Obj}
    (l : ∀ a, P.N.Link (X a) (x a)) :
    (P.nbLink (.pack l)).fiber = .pack (fun a => (P.nbLink (l a)).fiber) := by
  have h := P.monoidal_nSqG.pack (fun a => P.compat_nbLink_fiber (l a))
  simp only [nG_root_pack] at h
  exact (P.compat_nbLink_fiber _).bottom_unique h

theorem nbLink_tensor_fiber {α : Type*} [Finite α] {X : α → ∀ i, (A i).N.Obj}
    {x : α → B.N.Obj} (l : ∀ a, P.N.Link (X a) (x a)) :
    (P.nbLink (.tensor l)).fiber = .tensor (fun a => (P.nbLink (l a)).fiber) :=
  P.nbLink_pack_fiber _

theorem nbLink_pack_obj {n : ℕ} {X : Fin n → ∀ i, (A i).N.Obj} {x : Fin n → B.N.Obj}
    (l : ∀ a, P.N.Link (X a) (x a)) :
    (P.nbLink (.pack l)).obj = .pack (fun a => (P.nbLink (l a)).obj) := by
  have h := P.monoidal_nSqC.pack (fun a => P.compat_nbLink_obj (l a))
  simp only [nC_root_pack] at h
  exact (P.compat_nbLink_obj _).bottom_unique h

theorem nbLink_tensor_obj {α : Type*} [Finite α] {X : α → ∀ i, (A i).N.Obj}
    {x : α → B.N.Obj} (l : ∀ a, P.N.Link (X a) (x a)) :
    (P.nbLink (.tensor l)).obj = .tensor (fun a => (P.nbLink (l a)).obj) :=
  P.nbLink_pack_obj _

end Transport
end OAI.NumberTheory.BSD.AC
