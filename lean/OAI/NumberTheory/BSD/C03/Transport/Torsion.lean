module

public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C03.Transport.Resolution

/-!
# Exactness properties of coherent transport

Exactness on monomorphisms and on arrows whose kernels form
a controlled family. Passage of links to cokernels.

Importantly, the restriction `P.T` on admissible torsion families has
complete exactness properties and works with all subquotients.
Like `P.C` it operates on objects in C itself, to minimize crossings.
Cut distance here uses degree, not the Stage volume.
`P.up` takes T-links to C-links, `P.down` for the reverse direction.

-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

variable {X Y Z : ∀ i, (A i).C.Obj} {x y z : B.C.Obj}

theorem adm_range (hx : P.C.adm X) (hy : P.C.adm Y) (f : ∀ i, X i ⟶ₒ Y i) :
    P.C.adm (fun i => (f i).range.sub) :=
  P.admC.mpr ((P.admC.mp hx).range P.stable (P.admC.mp hy) f)

theorem adm_of_rexact (hx : P.C.adm X) (hy : P.C.adm Y)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i) (h : ∀ i, (f i).RExact (g i)) :
    P.C.adm Z :=
  P.admC.mpr ((P.admC.mp hx).of_rexact P.stable (P.admC.mp hy) f g h)

theorem map_injective (l : P.C.Link X x) (m : P.C.Link Y y)
    {f : ∀ i, X i ⟶ₒ Y i} (h : ∀ i, Injective (f i)) : Injective (l.map m f) :=
  (P.short l m (P.C.root (P.adm_of_rexact l.adm m.adm f _ (fun i => (f i).rexact_range)))
    f (fun i => (f i).range.proj) (fun i => ⟨h i, (f i).rexact_range⟩)).injective

theorem map_surjective (l : P.C.Link X x) (m : P.C.Link Y y)
    (f : ∀ i, X i ⟶ₒ Y i) (h : ∀ i, Surjective (f i))
    (hk : P.C.adm (fun i => (f i).ker.sub)) :
    Surjective (l.map m f) :=
  (P.short (P.C.root hk) l m (fun i => (f i).ker.incl) f
    (fun i => ⟨(f i).ker.incl_injective, (f i).ker.range_incl, h i⟩)).surjective

theorem map_lexact (l : P.C.Link X x) (m : P.C.Link Y y) (n : P.C.Link Z z)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i) (h : ∀ i, (f i).LExact (g i)) :
    (l.map m f).LExact (m.map n g) := by
  let k := P.C.root (P.adm_range m.adm n.adm g)
  have hs := P.short l m k f (fun i => (g i).toRange) (fun i =>
    ⟨(h i).injective, (h i).exact.range.trans (g i).ker_toRange.symm, (g i).toRange_surjective⟩)
  refine ⟨hs.injective, ?_⟩
  have e := m.map_comp k n (fun i => (g i).range.incl) (fun i => (g i).toRange)
  change m.map n g = _ at e
  rw [e, Hom.Exact, Hom.ker_comp,
    Hom.ker_eq_bot.mpr (P.map_injective k n (fun i => (g i).range.incl_injective)),
    Hom.comap_bot, hs.exact.range]

theorem map_exact (l : P.C.Link X x) (m : P.C.Link Y y) (n : P.C.Link Z z)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i) (h : ∀ i, (f i).Exact (g i))
    (hk : P.C.adm (fun i => (f i).ker.sub)) :
    (l.map m f).Exact (m.map n g) := by
  let k := P.C.root (P.adm_range l.adm m.adm f)
  have hs := P.map_surjective l k (fun i => (f i).toRange) (fun i => (f i).toRange_surjective)
    (by simpa only [Hom.ker_toRange] using hk)
  have he := P.map_lexact k m n (fun i => (f i).range.incl) g
    (fun i => ⟨(f i).range.incl_injective, (f i).range.range_incl.trans (h i)⟩)
  have e := l.map_comp k m (fun i => (f i).range.incl) (fun i => (f i).toRange)
  change l.map m f = _ at e
  rw [e, Hom.Exact, Hom.range_comp, Hom.range_eq_top.mpr hs, Hom.map_top, he.exact.range]

theorem map_rexact (l : P.C.Link X x) (m : P.C.Link Y y) (n : P.C.Link Z z)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i) (h : ∀ i, (f i).RExact (g i))
    (hk : P.C.adm (fun i => (f i).ker.sub)) :
    (l.map m f).RExact (m.map n g) := by
  refine ⟨P.map_exact l m n f g (fun i => (h i).exact) hk,
    P.map_surjective m n g (fun i => (h i).surjective) ?_⟩
  have e : (fun i => (g i).ker.sub) = (fun i => (f i).range.sub) :=
    funext (fun i => congrArg Cut.sub (h i).exact.range.symm)
  rw [e]
  exact P.adm_range l.adm m.adm f

private theorem exists_coker_iso {D : Stage} {a b c c' : D.Obj}
    {f : a ⟶ₒ b} {g : b ⟶ₒ c} {g' : b ⟶ₒ c'}
    (h : f.RExact g) (h' : f.RExact g') :
    ∃ e : c ≅ₒ c', e.hom ∘ₒ g = g' := by
  refine ⟨(g.quotIso h.surjective h.exact.range.symm).symm.trans
    (g'.quotIso h'.surjective h'.exact.range.symm), Hom.ext (fun x => ?_)⟩
  rw [Hom.comp_apply, Iso.trans_hom, Hom.comp_apply,
    ← g.quotIso_proj h.surjective h.exact.range.symm x]
  change (g'.quotIso _ _) ((g.quotIso _ _).symm ((g.quotIso _ _) _)) = _
  rw [Iso.symm_apply_apply, Hom.quotIso_proj]

/-- Extend links through a compatible presentation by a cokernel. -/
theorem exists_link_coker (l : P.C.Link X x) (m : P.C.Link Y y)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i) (g' : y ⟶ₒ z)
    (h : ∀ i, (f i).Short (g i)) (h' : (l.map m f).RExact g') :
    ∃ n : P.C.Link Z z, m.relHom n g g' := by
  obtain ⟨_, ⟨n⟩⟩ := P.C.has (P.adm_of_rexact l.adm m.adm f g (fun i => (h i).rexact))
  obtain ⟨e,he⟩ := exists_coker_iso (P.short l m n f g h).rexact h'
  refine ⟨n.relink e, ?_⟩
  rw [← he]
  exact (n.rel_relink e).hom.comp (m.rel_map n g)

theorem tendsto_vol (l : P.C.Link X x) :
    Tendsto (fun i => (X i).vol) u (𝓝 x.vol) := by
  let l' : P.G.Link (fun i => (A i).η.obj (X i)) (B.η.obj x) :=
    ⟨P.square.adm l.adm, (P.square.app l.adm).symm.trans (B.η.mapIso l.iso)⟩
  simpa only [Pi.one_apply, one_mul, vol_η] using P.limit.tendsto_vol l'

private theorem len_zero {D : Stage} {X : D.Obj} (h : X.vol = 0) (U : X.Cut) : len U = 0 :=
  le_antisymm (U.len_le_vol.trans_eq h) U.len_nonneg

/-- Restriction to controlled torsion families. Unlike coherent transport,
this has exactness in the sense of the Stage API. This operates in C throughout. -/
def T : Stage.Transport (fun i => (A i).C) B.C where
  adm X := P.C.adm X ∧ ∀ i, (X i).vol = 0
  adm_prod h k := ⟨P.C.adm_prod h.1 k.1, fun i => by rw [vol_prod, h.2, k.2, add_zero]⟩
  adm_zero {X} h := ⟨P.C.adm_zero h, fun i =>
    ((Hom.rk_of_injective (f := (0 : X i ⟶ₒ X i)) (fun _ _ _ => Subsingleton.elim _ _)).symm.trans
      Hom.rk_zero)⟩
  adm_iso h e := ⟨P.C.adm_iso h.1 e, fun i => (e i).vol_eq.symm.trans (h.2 i)⟩
  obj h := P.C.obj h.1
  map h k := P.C.map h.1 k.1
  map_id h := P.C.map_id h.1
  map_add h k := P.C.map_add h.1 k.1
  map_comp h k d := P.C.map_comp h.1 k.1 d.1

theorem T_adm : P.T.adm X ↔ P.C.adm X ∧ ∀ i, (X i).vol = 0 := Iff.rfl

def up (l : P.T.Link X x) : P.C.Link X x := ⟨l.adm.1, l.iso⟩

def down (l : P.C.Link X x) (h : ∀ i, (X i).vol = 0) : P.T.Link X x :=
  ⟨⟨l.adm,h⟩, l.iso⟩

theorem up_map (l : P.T.Link X x) (m : P.T.Link Y y) (f : ∀ i, X i ⟶ₒ Y i) :
    (P.up l).map (P.up m) f = l.map m f := rfl

theorem up_relHom {l : P.T.Link X x} {m : P.T.Link Y y}
    {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y} :
    (P.up l).relHom (P.up m) f g ↔ l.relHom m f g := Iff.rfl

theorem T_vol (l : P.T.Link X x) : x.vol = 0 :=
  tendsto_nhds_unique (P.tendsto_vol (P.up l))
    (tendsto_const_nhds.congr (fun i => (l.adm.2 i).symm))

private theorem adm_sub_aux (h : P.T.adm X) (U : ∀ i, (X i).Cut) :
    P.T.adm (fun i => (U i).sub) :=
  ⟨P.admC.mpr (Controlled.torsion_sub P.stable (P.admC.mp h.1) U
      (fun i => len_zero (h.2 i) (U i))),
    fun i => (U i).vol_sub.trans (len_zero (h.2 i) (U i))⟩

instance : P.T.Exact where
  adm_sub := P.adm_sub_aux
  adm_quot h U := by
    refine ⟨P.admC.mpr ((P.admC.mp h.1).quot P.stable U (P.admC.mp (P.adm_sub_aux h U).1)),
      fun i => ?_⟩
    rw [Cut.vol_quot, len_zero (h.2 i), h.2, sub_self]
  map_exact h k d f g he := by
    rw [← P.T.root_map, ← P.T.root_map]
    exact P.map_exact (P.up (P.T.root h)) (P.up (P.T.root k)) (P.up (P.T.root d))
      f g he (P.adm_sub_aux h _).1

section Metric

variable (l : P.T.Link X x)

theorem tendsto_dlen (U : ∀ i, (X i).Cut) :
    Tendsto (fun i => (A i).dlen (U i)) u (𝓝 (B.dlen (l.cut U))) :=
  P.tendsto_degree (P.up (l.sub (l.rel_cut U)))

theorem tendsto_ddist (U V : ∀ i, (X i).Cut) :
    Tendsto (fun i => (A i).ddist (U i) (V i)) u (𝓝 (B.ddist (l.cut U) (l.cut V))) := by
  rw [ddist, ← l.cut_sup, ← l.cut_inf]
  exact (P.tendsto_dlen l _).sub (P.tendsto_dlen l _)

omit [B.Tensor] in
private theorem dlen_inj {X : B.C.Obj} (ht : X.vol = 0)
    {U V : X.Cut} (h : U ≤ V) (he : B.dlen U = B.dlen V) : U = V :=
  B.eq_of_dlen h ((len_zero ht U).trans (len_zero ht V).symm) he.ge

theorem T_cut_eq (U V : ∀ i, (X i).Cut) :
    l.cut U = l.cut V ↔ Tendsto (fun i => (A i).ddist (U i) (V i)) u (𝓝 0) := by
  constructor
  · intro h
    simpa only [h, ddist, sup_idem, inf_idem, sub_self] using P.tendsto_ddist l U V
  · intro h
    exact inf_eq_sup.mp (dlen_inj (P.T_vol l) (inf_le_left.trans le_sup_left)
      (sub_eq_zero.mp (tendsto_nhds_unique (P.tendsto_ddist l U V) h)).symm)

theorem T_cut_le (U V : ∀ i, (X i).Cut) :
    l.cut U ≤ l.cut V ↔
    Tendsto (fun i => (A i).dlen (U i) - (A i).dlen (U i ⊓ V i)) u (𝓝 0) := by
  have h := (P.tendsto_dlen l U).sub (P.tendsto_dlen l (fun i => U i ⊓ V i))
  rw [l.cut_inf] at h
  constructor
  · intro he
    rwa [inf_eq_left.mpr he, sub_self] at h
  · intro he
    exact inf_eq_left.mp (dlen_inj (P.T_vol l) inf_le_left
      (sub_eq_zero.mp (tendsto_nhds_unique h he)).symm)

theorem T_cut_mono {U V : ∀ i, (X i).Cut} (h : ∀ᶠ i in (u : Filter ι), U i ≤ V i) :
    l.cut U ≤ l.cut V := by
  refine (P.T_cut_le l U V).mpr (tendsto_const_nhds.congr' ?_)
  exact h.mono fun i hi => by simp only [inf_eq_left.mpr hi, sub_self]

theorem T_cut_congr {U V : ∀ i, (X i).Cut} (h : ∀ᶠ i in (u : Filter ι), U i = V i) :
    l.cut U = l.cut V :=
  le_antisymm (P.T_cut_mono l (h.mono (fun _ => le_of_eq)))
    (P.T_cut_mono l (h.mono (fun _ => ge_of_eq)))

end Metric

theorem up_prod (l : P.T.Link X x) (m : P.T.Link Y y) :
    P.up (l.prod m) = (P.up l).prod (P.up m) :=
  Stage.Transport.Link.eq_prod _ _ (P.up_relHom.mpr (l.rel_fst m)) (P.up_relHom.mpr (l.rel_snd m))

theorem up_pi {κ : Type} [Finite κ] {Z : κ → ∀ i, (A i).C.Obj} {z : κ → B.C.Obj}
    (l : ∀ j, P.T.Link (Z j) (z j)) :
    P.up (.pi l) = .pi (fun j => P.up (l j)) :=
  Stage.Transport.Link.eq_pi _ (fun j => P.up_relHom.mpr (Stage.Transport.Link.rel_eval l j))

/-- Tensor a T-link by a coherent link, as a T-link. -/
def tensTC (l : P.T.Link X x) (m : P.C.Link Y y) :
    P.T.Link (fun i => X i ⊗ₒ Y i) (x ⊗ₒ y) :=
  P.down ((P.up l).tens m) (fun i => by rw [TensorVol.vol_tens, l.adm.2, zero_mul])

/-- Tensor a coherent link by a T-link, as a T-link. -/
def tensCT (l : P.C.Link X x) (m : P.T.Link Y y) :
    P.T.Link (fun i => X i ⊗ₒ Y i) (x ⊗ₒ y) :=
  P.down (l.tens (P.up m)) (fun i => by rw [TensorVol.vol_tens, m.adm.2, mul_zero])

/-- Tensor of T-links. -/
def tensT (l : P.T.Link X x) (m : P.T.Link Y y) :
    P.T.Link (fun i => X i ⊗ₒ Y i) (x ⊗ₒ y) :=
  P.tensTC l (P.up m)

variable {X' Y' : ∀ i, (A i).C.Obj} {x' y' : B.C.Obj}
variable {f : ∀ i, X i ⟶ₒ X' i} {a : x ⟶ₒ x'} {g : ∀ i, Y i ⟶ₒ Y' i} {b : y ⟶ₒ y'}

theorem rel_tensTC {l : P.T.Link X x} {l' : P.T.Link X' x'}
    {m : P.C.Link Y y} {m' : P.C.Link Y' y'}
    (h : l.relHom l' f a) (k : m.relHom m' g b) :
    (P.tensTC l m).relHom (P.tensTC l' m') (fun i => f i ⊗ₕ g i) (a ⊗ₕ b) :=
  (P.up_relHom.mpr h).tens k

theorem rel_tensCT {l : P.C.Link X x} {l' : P.C.Link X' x'}
    {m : P.T.Link Y y} {m' : P.T.Link Y' y'}
    (h : l.relHom l' f a) (k : m.relHom m' g b) :
    (P.tensCT l m).relHom (P.tensCT l' m') (fun i => f i ⊗ₕ g i) (a ⊗ₕ b) :=
  h.tens (P.up_relHom.mpr k)

theorem rel_tensT {l : P.T.Link X x} {l' : P.T.Link X' x'}
    {m : P.T.Link Y y} {m' : P.T.Link Y' y'}
    (h : l.relHom l' f a) (k : m.relHom m' g b) :
    (P.tensT l m).relHom (P.tensT l' m') (fun i => f i ⊗ₕ g i) (a ⊗ₕ b) :=
  (P.up_relHom.mpr h).tens (P.up_relHom.mpr k)

end Transport
end OAI.NumberTheory.BSD.AC
