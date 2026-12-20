module
public import OAI.NumberTheory.BSD.C03.Transport.Proto
import OAI.NumberTheory.BSD.C03.Transport.Enhance.Probe
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C03.Transport.Prices

/-!
# Completing coherent transport (Proto.enhance)

A frame preserves short exact sequences using subquotients of presentations.
We then explain a general lemma for extending operation coherences from
passing pairs to the coherent transport. This gives the fiber square, and also
gives tensor compatibility. To ensure that the transport even behaves
monoidally on quotients, we use control of torsion subobjects (not just
of quotient presentations).
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC.Transport.Proto

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
  [∀ i, (A i).Tensor] [B.Tensor] (P : Proto u A B)

namespace Frame

variable {P} [P.Priced] (F : P.Frame)
variable {X Y Z : ∀ i, (A i).C.Obj} {x y z : B.C.Obj}

theorem controlled (l : F.C.Link X x) : Controlled u X :=
  F.adm.mp l.adm

theorem cover (l : F.C.Link X x) :
    ∃ (a : P.Plate) (p : ∀ i, a.src i ⟶ₒ X i) (q : a.dst ⟶ₒ x),
      (F.link a).relHom l p q ∧ Surjective q := by
  obtain ⟨s⟩ := P.has_pres (F.controlled l)
  exact ⟨s.d, s.proj, _, (F.link s.d).rel_map l s.proj, (F.pres_rexact l s).surjective⟩

theorem pres_short (l : F.C.Link X x) (s : P.Pres X) :
    (s.k.map s.d s.inc).Short ((F.link s.d).map l s.proj) :=
  ⟨s.map_injective, F.pres_rexact l s⟩

theorem free {X : ∀ i, (A i).Bundle} (h : UI u X) {x}
    (l : F.C.Link (fun i => (X i).obj) x) : TF x :=
  (P.plate h).lim.free.iso ((F.link (P.plate h)).change l)

theorem tendsto_degree (l : F.C.Link X x) :
    Tendsto (fun i => (A i).degree (X i)) u (𝓝 (B.degree x)) := by
  obtain ⟨s⟩ := P.has_pres (F.controlled l)
  have e (i : ι) : (A i).degree (X i) = (s.d.fin i).mass - (s.k.fin i).mass :=
    eq_sub_of_add_eq' ((A i).degree_short (s.short i))
  have d : B.degree x = s.d.lim.mass - s.k.lim.mass :=
    eq_sub_of_add_eq' (B.degree_short (F.pres_short l s))
  rw [d, funext e]
  exact s.d.mass.sub s.k.mass

-- Subquotients for two composable monos
private theorem flag {C : Stage} {k m d x y z : C.Obj}
    {a : k ⟶ₒ m} {b : m ⟶ₒ d} {c : k ⟶ₒ d}
    {p : m ⟶ₒ x} {q : d ⟶ₒ y} {r : d ⟶ₒ z} {f : x ⟶ₒ y} {g : y ⟶ₒ z}
    (hx : a.Short p) (hy : c.Short q) (hz : b.Short r)
    (e : b ∘ₒ a = c) (h : f ∘ₒ p = q ∘ₒ b) (h' : g ∘ₒ q = r) :
    f.Short g := by
  subst c r
  refine ⟨?_, ?_, ?_⟩
  · intro u v he
    obtain ⟨w,hw⟩ := hx.surjective (u-v)
    have : q (b w) = 0 := by
      rw [← Hom.comp_apply, ← h, Hom.comp_apply, hw, map_sub, he, sub_self]
    obtain ⟨t,ht⟩ := hy.exact.exists_eq this
    rw [← show a t = w from hz.injective ht, hx.exact.apply_eq_zero] at hw
    exact sub_eq_zero.mp hw.symm
  · rw [← Hom.exact_comp_right hx.surjective, h]
    have h1 : Sq b (q ∘ₒ b) m.id q := ⟨rfl⟩
    have h2 : Sq (g ∘ₒ q) g q z.id := ⟨rfl⟩
    exact h1.exact_of_left h2 hz.exact surjective_id hy.surjective injective_id
  · intro t
    obtain ⟨w,hw⟩ := hz.surjective t
    exact ⟨q w,hw⟩

private theorem short_cut (U : ∀ i, (Y i).Cut)
    (l : F.C.Link (fun i => (U i).sub) x) (m : F.C.Link Y y)
    (n : F.C.Link (fun i => (U i).quot) z)
    {f : x ⟶ₒ y} {g : y ⟶ₒ z}
    (hf : l.relHom m (fun i => (U i).incl) f)
    (hg : m.relHom n (fun i => (U i).proj) g) : f.Short g := by
  obtain ⟨s⟩ := P.has_pres (F.controlled m)
  let a := P.plate (s.res.ui_mid U P.stable (F.controlled l))
  let sub : P.Pres (fun i => (U i).sub) :=
    ⟨s.k,a, fun i => (s.res.midInc U i).obj, _, s.res.mid_short U⟩
  let quo : P.Pres (fun i => (U i).quot) :=
    ⟨a,s.d, fun i => (s.res.midIncl U i).obj, _, s.res.mid_short_quot U⟩
  refine flag (F.pres_short l sub) (F.pres_short m s) (F.pres_short n quo) ?_ ?_ ?_
  · exact (s.k.map_comp a s.d quo.inc sub.inc).symm
  · exact (hf.comp ((F.link a).rel_map l sub.proj)).unique
      (((F.link s.d).rel_map m s.proj).comp (F.rel a s.d quo.inc))
  · exact (hg.comp ((F.link s.d).rel_map m s.proj)).eq.symm

theorem short (l : F.C.Link X x) (m : F.C.Link Y y) (n : F.C.Link Z z)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (h : ∀ i, (f i).Short (g i)) : (l.map m f).Short (m.map n g) := by
  let U := fun i => (f i).range
  let e := fun i => (f i).subIso (h i).injective rfl
  let p := fun i => (h i).rexact.iso
  apply F.short_cut U (l.move e (.refl _)) m (n.pre p)
  · exact (l.rel_move e (.refl _)).hom.of_comp_surjective surjective_id (l.rel_map m f)
  · exact (n.rel_pre p).hom.of_comp_injective injective_id (m.rel_map n g)

theorem rexact_of_torsion_ker
    (l : F.C.Link X x) (m : F.C.Link Y y) (n : F.C.Link Z z)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (h : ∀ i, (f i).RExact (g i)) (hk : ∀ i, len (f i).ker = 0) :
    (l.map m f).RExact (m.map n g) := by
  obtain ⟨_,⟨p⟩⟩ := F.C.has (F.adm.mpr ((F.controlled l).range P.stable (F.controlled m) f))
  obtain ⟨_,⟨k⟩⟩ := F.C.has (F.adm.mpr
    ((F.controlled l).torsion_sub P.stable (fun i => (f i).ker) hk))
  let incl := fun i => (f i).range.incl
  let proj := fun i => (f i).toRange
  have hp := F.short k l p (fun i => (f i).ker.incl) proj fun i =>
    ⟨(f i).ker.incl_injective, (f i).ker.range_incl.trans (f i).ker_toRange.symm,
      (f i).toRange_surjective⟩
  have hq := F.short p m n incl g fun i =>
    ⟨(f i).range.incl_injective, (f i).range.range_incl.trans (h i).exact.range, (h i).surjective⟩
  have : l.map m f = p.map m incl ∘ₒ l.map p proj := l.map_comp p m incl proj
  rw [this]
  exact hq.rexact.precomp hp.surjective

/-! ## Extending operation coherence

Given an operation (family of additive functors) with a presumed
limiting operation, we want links expressing that the operation passes,
naturally in controlled families. On plates these links and naturality
are given. Extending is possible if the rows presenting controlled objects
go over to right exact rows along both routes.
-/

variable {D : ι → Stage} {D' : Stage}

/-- Input data for the extension lemma (also need R right exact). -/
structure Unary (T : Stage.Transport D D') (L : ∀ i, AddFun (A i).C (D i)) (R : AddFun B.C D') where
  plate (a : P.Plate) : T.Link (fun i => (L i).obj (a.src i)) (R.obj a.dst)
  natural {a b : P.Plate} {f : ∀ i, a.src i ⟶ₒ b.src i} {g} :
    (F.link a).relHom (F.link b) f g →
    (plate a).relHom (plate b) (fun i => (L i).map (f i)) (R.map g)
  adm {X : _} (s : P.Pres X) : T.adm (fun i => (L i).obj (X i))
  rexact {X : _} (s : P.Pres X) {w : D'.Obj} (m : T.Link (fun i => (L i).obj (X i)) w) :
    ((plate s.k).map (plate s.d) (fun i => (L i).map (s.inc i))).RExact
      ((plate s.d).map m (fun i => (L i).map (s.proj i)))

namespace Unary

variable {F} {T : Stage.Transport D D'} {L : ∀ i, AddFun (A i).C (D i)}
  {R : AddFun B.C D'} [R.RExact] (S : F.Unary T L R)

private theorem has_for_pres (l : F.C.Link X x) (s : P.Pres X) :
    ∃ m : T.Link (fun i => (L i).obj (X i)) (R.obj x),
      (S.plate s.d).relHom m (fun i => (L i).map (s.proj i))
        (R.map ((F.link s.d).map l s.proj)) := by
  obtain ⟨w,⟨n⟩⟩ := T.has (S.adm s)
  have h := S.rexact s n
  rw [(S.natural (F.rel s.k s.d s.inc)).eq] at h
  have g := R.map_rexact (F.pres_rexact l s)
  refine ⟨n.relink (h.compareIso g), ?_⟩
  exact ((n.rel_relink (h.compareIso g)).hom.comp
    ((S.plate s.d).rel_map n _)).eq.trans (h.compareIso_comp g)

theorem has (l : F.C.Link X x) :
    ∃ m : T.Link (fun i => (L i).obj (X i)) (R.obj x),
      ∀ {a : P.Plate} {f g}, (F.link a).relHom l f g →
        (S.plate a).relHom m (fun i => (L i).map (f i)) (R.map g) := by
  obtain ⟨s⟩ := P.has_pres (F.controlled l)
  obtain ⟨m,hm⟩ := S.has_for_pres l s
  refine ⟨m, fun {a f g} h => ?_⟩
  obtain ⟨b,p,q,hp,e⟩ := s.refine_plate a f
  apply (S.natural (F.rel b a p)).of_comp_surjective (R.map_surjective hp)
  have he := (h.comp (F.rel b a p)).congr_eq
    (((F.link s.d).rel_map l s.proj).comp (F.rel b s.d q)) e
  rw [← R.map_comp, he, R.map_comp]
  exact (hm.comp (S.natural (F.rel b s.d q))).congr fun i => by
    rw [← AddFun.map_comp, ← AddFun.map_comp, e]

def link (l : F.C.Link X x) :
    T.Link (fun i => (L i).obj (X i)) (R.obj x) :=
  (S.has l).choose

theorem rel_of_plate {a : P.Plate} {l : F.C.Link X x}
    {f : ∀ i, a.src i ⟶ₒ X i} {g} (h : (F.link a).relHom l f g) :
    (S.plate a).relHom (S.link l) (fun i => (L i).map (f i)) (R.map g) :=
  (S.has l).choose_spec h

theorem relHom {l : F.C.Link X x} {m : F.C.Link Y y}
    {f : ∀ i, X i ⟶ₒ Y i} {g} (h : l.relHom m f g) :
    (S.link l).relHom (S.link m) (fun i => (L i).map (f i)) (R.map g) := by
  obtain ⟨a,p,q,r,hq⟩ := F.cover l
  apply (S.rel_of_plate r).of_comp_surjective (R.map_surjective hq)
  simp only [← AddFun.map_comp]
  exact S.rel_of_plate (h.comp r)

theorem link_plate (a : P.Plate) : S.link (F.link a) = S.plate a := by
  symm
  apply Stage.Transport.Link.eq_of_rel_id
  simpa only [AddFun.map_id] using S.rel_of_plate (F.link a).rel_id

@[implicit_reducible]
def square : Stage.Transport.Square (fun i => i) L R F.C T where
  adm h := (S.link (F.C.root h)).adm
  app h := (S.link (F.C.root h)).iso.symm
  naturality h k f := by
    apply Sq.w
    apply Sq.vinv
    exact ⟨(S.relHom (F.C.root_rel_map h k f)).comm⟩

theorem compat (l : F.C.Link X x) {W : ∀ i, (D i).Obj} {w : D'.Obj}
    (a : ∀ i, (L i).Link (X i) (W i)) (b : R.Link x w)
    (m : T.Link W w)
    (h : (S.link l).relHom m (fun i => (a i).iso.hom) b.iso.hom) :
    S.square.Compat a b l m := by
  have r : (S.link (F.C.root l.adm)).relHom (S.link l)
      (fun i => ((L i).obj (X i)).id) (R.map l.iso.hom) :=
    (S.relHom l.root_rel.hom).congr (fun i => (L i).map_id _)
  exact ⟨(h.comp r).eq⟩

end Unary

/-! ## Generic fiber square -/

theorem plate_rel_iff (a b : P.Plate) {f : ∀ i, a.src i ⟶ₒ b.src i} {g : a.dst ⟶ₒ b.dst} :
    (F.link a).relHom (F.link b) f g ↔
      a.fiber.relHom b.fiber (fun i => (a.fin i).gen (b.fin i) (f i)) (a.lim.gen b.lim g) := by
  constructor
  · intro h
    rw [h.unique (F.rel a b f)]
    exact a.rel_map b f
  · intro h
    rw [a.lim.gen_injective _ (h.unique (a.rel_map b f))]
    exact F.rel a b f

omit [P.Priced] in
def fiberPlate (a : P.Plate) :
    P.G.Link (fun i => (A i).η.obj (a.src i)) (B.η.obj a.dst) :=
  a.fiber.move (fun i => (a.fin i).link.iso.symm) a.lim.link.iso.symm

omit [P.Priced] in
theorem relFiberPlate (a : P.Plate) :
    (fiberPlate a).relIso a.fiber (fun i => (a.fin i).link.iso) a.lim.link.iso := by
  simpa only [Iso.symm_symm, fiberPlate] using
    (a.fiber.rel_move (fun i => (a.fin i).link.iso.symm) a.lim.link.iso.symm).symm

def fiberUnary : F.Unary P.G (fun i => (A i).η) B.η where
  plate := fiberPlate
  natural {a b f g} h := by
    apply (relFiberPlate b).hom.of_comp_injective b.lim.link.iso.injective
    rw [(a.lim.link.rel_map b.lim.link g).comm]
    exact (((F.plate_rel_iff a b).mp h).comp (relFiberPlate a).hom).congr fun i =>
      ((a.fin i).link.rel_map (b.fin i).link (f i)).comm.symm
  adm s :=
    P.G.adm_iso
      (P.G.adm_quot (fiberPlate s.d).adm (fun i => ((A i).η.map (s.inc i)).range))
      (fun i => ((A i).η.map_rexact (s.short i).rexact).iso)
  rexact s _ m :=
    (((fiberPlate s.k).rel_map _ _).short ((fiberPlate s.d).rel_map m _)
      (fun i => (A i).η.map_short (s.short i))).rexact

def square : Stage.Transport.Square (fun i => i) (fun i => (A i).η) B.η F.C P.G :=
  F.fiberUnary.square

theorem compat (a : P.Plate) :
    F.square.Compat (fun i => (a.fin i).link) a.lim.link (F.link a) a.fiber := by
  apply F.fiberUnary.compat
  rw [F.fiberUnary.link_plate]
  exact (relFiberPlate a).hom

/-- We can cover a compatible square by a Plate square. The data exhibit
arrows of squares, epic in the target generic category. -/
theorem cover_compat {V : ∀ i, (A i).G.Obj} {v : B.G.Obj}
    {f : ∀ i, (A i).η.Link (X i) (V i)} {g : B.η.Link x v}
    {l : F.C.Link X x} {m : P.G.Link V v} (h : F.square.Compat f g l m) :
    ∃ (a : P.Plate) (p : ∀ i, a.src i ⟶ₒ X i) (q : a.dst ⟶ₒ x)
      (r : ∀ i, (a.fin i).fiber ⟶ₒ V i) (s : a.lim.fiber ⟶ₒ v),
      (F.link a).relHom l p q ∧ a.fiber.relHom m r s ∧
      (∀ i, (a.fin i).link.relHom (f i) (p i) (r i)) ∧
      a.lim.link.relHom g q s ∧ Surjective s := by
  obtain ⟨a,p,q,hp,hq⟩ := F.cover l
  have ha := a.lim.link.rel_map g q
  have hb (i : ι) := (a.fin i).link.rel_map (f i) (p i)
  refine ⟨a,p,q,_,_,hp, ((F.compat a).relHom h hp hb).mp ha, hb, ha, ?_⟩
  exact g.iso.surjective.comp ((B.η.map_surjective hq).comp a.lim.link.iso.symm.surjective)

theorem compat_bundle (a : P.Plate) (z : B.Bundle)
    {l : F.C.Link a.src z.obj}
    {m : P.G.Link (fun i => (a.fin i).fiber) z.fiber}
    (h : F.square.Compat (fun i => (a.fin i).link) z.link l m) :
    ∃ e : a.lim ≅ᵦ z, ∀ U, e.fiber.hom.map (a.fiber.cut U) = m.cut U := by
  let e := a.lim.ofIso z ((F.link a).change l)
  have he : a.fiber.relIso m (fun i => .refl _) e.fiber :=
    ((F.compat a).relIso h ((F.link a).rel_change l) (fun i => (a.fin i).link.rel_refl)).mp e.comm
  refine ⟨e, fun U => (he.hom.map (a.fiber.rel_cut U)).congr_eq (m.rel_cut U) ?_⟩
  exact fun i => Hom.id_map _

/-! ## Tensor operation

Extend one slot while the other is held fixed at a plate. The resulting
links are natural also in the plate variable by covering. Then extend
in this second variable to arbitrary controlled objects.

For `Unary` input we need right exactness through transport. Tensoring a
presentation (even against non-flat) gives a right exact row with kernel on
left of volume zero by volume scaling. Thus that remaining kernel object is
controlled too and right exactness passes. -/

private theorem small_ker {C : Stage} {x y z : C.Obj}
    (L : AddFun C C) [L.RExact]
    (h : ∃ c : ℝ, ∀ t, (L.obj t).vol = c * t.vol)
    {f : x ⟶ₒ y} {g : y ⟶ₒ z} (hs : f.Short g) :
    len (L.map f).ker = 0 := by
  obtain ⟨c,hc⟩ := h
  have hr := L.map_rexact hs.rexact
  rw [Hom.len_ker_eq_sub, Hom.rk_eq, hr.exact.range, Hom.len_ker_eq_sub,
    Hom.rk_of_surjective hr.surjective, hc, hc, hc, hs.vol, mul_add, add_sub_cancel_right, sub_self]

@[implicit_reducible]
def scaledUnary (L : ∀ i, AddFun (A i).C (A i).C) [∀ i, (L i).RExact]
    (R : AddFun B.C B.C)
    (vol : ∀ i, ∃ c : ℝ, ∀ t, ((L i).obj t).vol = c * t.vol)
    (t : ∀ a : P.Plate, F.C.Link (fun i => (L i).obj (a.src i)) (R.obj a.dst))
    (nat : ∀ {a b : P.Plate} {f : ∀ i, a.src i ⟶ₒ b.src i} {g},
      (F.link a).relHom (F.link b) f g →
      (t a).relHom (t b) (fun i => (L i).map (f i)) (R.map g)) :
    F.Unary F.C L R where
  plate := t
  natural := nat
  adm s :=
    F.adm.mpr <| Controlled.of_rexact P.stable (F.controlled (t s.k)) (F.controlled (t s.d))
      (fun i => (L i).map (s.inc i)) (fun i => (L i).map (s.proj i))
      (fun i => (L i).map_rexact (s.short i).rexact)
  rexact s _ m :=
    F.rexact_of_torsion_ker _ _ m _ _
      (fun i => (L i).map_rexact (s.short i).rexact)
      (fun i => small_ker (L i) (vol i) (s.short i))

theorem of_bundle_rel (a b : P.Plate)
    (f : ∀ i, a.fin i ⟶ᵦ b.fin i) (g : a.lim ⟶ᵦ b.lim)
    (h : a.fiber.relHom b.fiber (fun i => (f i).fiber) g.fiber) :
    (F.link a).relHom (F.link b) (fun i => (f i).obj) g.obj := by
  rw [F.plate_rel_iff]
  simpa only [Bundle.Hom.gen_obj]

theorem plate_tens {a b a' b' : P.Plate}
    {f : ∀ i, a.src i ⟶ₒ a'.src i} {g : ∀ i, b.src i ⟶ₒ b'.src i}
    {f' : a.dst ⟶ₒ a'.dst} {g' : b.dst ⟶ₒ b'.dst}
    (hf : (F.link a).relHom (F.link a') f f')
    (hg : (F.link b).relHom (F.link b') g g') :
    (F.link (a.tens b)).relHom (F.link (a'.tens b')) (fun i => f i ⊗ₕ g i) (f' ⊗ₕ g') :=
  F.of_bundle_rel (a.tens b) (a'.tens b')
    (fun i => (a.fin i).ofObj (a'.fin i) (f i) ⊗ₕᵦ (b.fin i).ofObj (b'.fin i) (g i))
    (a.lim.ofObj a'.lim f' ⊗ₕᵦ b.lim.ofObj b'.lim g')
    (((F.plate_rel_iff _ _).mp hf).tens ((F.plate_rel_iff _ _).mp hg))

def left (a : P.Plate) :
    F.Unary F.C (fun i => (a.src i).tensLeft) a.dst.tensLeft :=
  F.scaledUnary _ _
    (fun i => ⟨_, fun t => TensorVol.vol_tens (a.src i) t⟩)
    (fun b => F.link (a.tens b))
    (fun h => F.plate_tens (F.link a).rel_id h)

-- If the source in the second variable is a plate we already
-- get the joint relation (compose two slots separately). For
-- naturality on a plate arrow in the first variable, cover
-- the second variable and cancel.
theorem left_plate_joint {a a' b : P.Plate} {l : F.C.Link Y y}
    {f : ∀ i, a.src i ⟶ₒ a'.src i} {g : ∀ i, b.src i ⟶ₒ Y i}
    {f' : a.dst ⟶ₒ a'.dst} {g' : b.dst ⟶ₒ y}
    (hf : (F.link a).relHom (F.link a') f f') (hg : (F.link b).relHom l g g') :
    (F.link (a.tens b)).relHom ((F.left a').link l) (fun i => f i ⊗ₕ g i) (f' ⊗ₕ g') := by
  rw [Hom.tens_fg f' g']
  exact (((F.left a').rel_of_plate hg).comp (F.plate_tens hf (F.link b).rel_id)).congr
    fun i => (Hom.tens_fg (f i) (g i)).symm

theorem left_natural (l : F.C.Link Y y) {a a' : P.Plate}
    {f : ∀ i, a.src i ⟶ₒ a'.src i} {f' : a.dst ⟶ₒ a'.dst}
    (hf : (F.link a).relHom (F.link a') f f') :
    ((F.left a).link l).relHom ((F.left a').link l) (fun i => f i ⊗ₕ (Y i).id) (f' ⊗ₕ y.id) := by
  obtain ⟨b,p,q,hp,hq⟩ := F.cover l
  apply (F.left_plate_joint (F.link a).rel_id hp).of_comp_surjective
    (Hom.id_tens_surjective hq _)
  rw [← Hom.tens_gf]
  exact (F.left_plate_joint hf hp).congr fun i => Hom.tens_gf _ _

def right (m : F.C.Link Y y) :
    F.Unary F.C (fun i => (Y i).tensRight) y.tensRight :=
  F.scaledUnary _ _
    (fun i => ⟨_, fun t => (TensorVol.vol_tens t (Y i)).trans (mul_comm _ _)⟩)
    (fun a => (F.left a).link m)
    (fun h => F.left_natural m h)

def tens (l : F.C.Link X x) (m : F.C.Link Y y) :
    F.C.Link (fun i => X i ⊗ₒ Y i) (x ⊗ₒ y) :=
  (F.right m).link l

theorem probe_tens {a b : P.Plate} {l : F.C.Link X x} {m : F.C.Link Y y}
    {f : ∀ i, a.src i ⟶ₒ X i} {g : ∀ i, b.src i ⟶ₒ Y i}
    {f' : a.dst ⟶ₒ x} {g' : b.dst ⟶ₒ y}
    (hf : (F.link a).relHom l f f') (hg : (F.link b).relHom m g g') :
    (F.link (a.tens b)).relHom (F.tens l m) (fun i => f i ⊗ₕ g i) (f' ⊗ₕ g') := by
  rw [Hom.tens_gf f' g']
  exact (((F.right m).rel_of_plate hf).comp ((F.left a).rel_of_plate hg)).congr
    fun i => (Hom.tens_gf (f i) (g i)).symm

theorem rel_tens {X' Y' : ∀ i, (A i).C.Obj} {x' y' : B.C.Obj}
    {l : F.C.Link X x} {l' : F.C.Link X' x'} {m : F.C.Link Y y} {m' : F.C.Link Y' y'}
    {f : ∀ i, X i ⟶ₒ X' i} {g : ∀ i, Y i ⟶ₒ Y' i}
    {f' : x ⟶ₒ x'} {g' : y ⟶ₒ y'}
    (hf : l.relHom l' f f') (hg : m.relHom m' g g') :
    (F.tens l m).relHom (F.tens l' m') (fun i => f i ⊗ₕ g i) (f' ⊗ₕ g') := by
  obtain ⟨_,_,_,ha,sa⟩ := F.cover l
  obtain ⟨_,_,_,hb,sb⟩ := F.cover m
  apply (F.probe_tens ha hb).of_comp_surjective (Hom.tens_surjective sa sb)
  simp only [Hom.tens_comp_tens]
  exact F.probe_tens (hf.comp ha) (hg.comp hb)

/-! ## Coherence: descend all constraints -/

theorem relation_square {a b : P.Plate} {l : F.C.Link X x} {m : F.C.Link Y y}
    {p : ∀ i, a.src i ⟶ₒ X i} {q : ∀ i, b.src i ⟶ₒ Y i}
    {p' : a.dst ⟶ₒ x} {q' : b.dst ⟶ₒ y}
    (hp : (F.link a).relHom l p p') (hq : (F.link b).relHom m q q') (sp : Surjective p')
    (e : ∀ i, a.fin i ≅ᵦ b.fin i) (d : a.lim ≅ᵦ b.lim)
    (h : a.fiber.relIso b.fiber (fun i => (e i).fiber) d.fiber)
    {f : ∀ i, X i ≅ₒ Y i} {g : x ≅ₒ y}
    (w : ∀ i, Sq (e i).obj.hom (f i).hom (p i) (q i))
    (v : Sq d.obj.hom g.hom p' q') :
    l.relIso m f g := by
  apply hp.of_comp_surjective sp
  rw [v.w]
  exact (hq.comp (F.of_bundle_rel a b (fun i => (e i).hom) d.hom h.hom)).congr
    fun i => (w i).w.symm

@[implicit_reducible]
def monoidal : F.C.Monoidal where
  tens := F.tens
  unit := F.link P.onePlate
  rel_tens := F.rel_tens
  rel_assoc l m n := by
    obtain ⟨a,_,_,ha,sa⟩ := F.cover l
    obtain ⟨b,_,_,hb,sb⟩ := F.cover m
    obtain ⟨c,_,_,hc,sc⟩ := F.cover n
    exact F.relation_square
      (F.probe_tens (F.probe_tens ha hb) hc)
      (F.probe_tens ha (F.probe_tens hb hc))
      (Hom.tens_surjective (Hom.tens_surjective sa sb) sc)
      (fun i => (a.fin i).assoc (b.fin i) (c.fin i)) (a.lim.assoc b.lim c.lim)
      (a.fiber.rel_assoc b.fiber c.fiber)
      (fun _ => assoc_sq ..) (assoc_sq ..)
  rel_braid l m := by
    obtain ⟨a,_,_,ha,sa⟩ := F.cover l
    obtain ⟨b,_,_,hb,sb⟩ := F.cover m
    exact F.relation_square
      (F.probe_tens ha hb)
      (F.probe_tens hb ha)
      (Hom.tens_surjective sa sb)
      (fun i => (a.fin i).braid (b.fin i)) (a.lim.braid b.lim)
      (a.fiber.rel_braid b.fiber)
      (fun _ => braid_sq ..) (braid_sq ..)
  rel_unitLeft l := by
    obtain ⟨a,_,_,ha,sa⟩ := F.cover l
    exact F.relation_square
      (F.probe_tens (F.link P.onePlate).rel_id ha)
      ha (Hom.id_tens_surjective sa _)
      (fun i => (a.fin i).unitLeft) a.lim.unitLeft
      a.fiber.rel_unitLeft
      (fun _ => unitLeft_sq ..) (unitLeft_sq ..)
  rel_unitRight l := by
    obtain ⟨a,_,_,ha,sa⟩ := F.cover l
    exact F.relation_square
      (F.probe_tens ha (F.link P.onePlate).rel_id)
      ha (Hom.tens_id_surjective sa _)
      (fun i => (a.fin i).unitRight) a.lim.unitRight
      a.fiber.rel_unitRight
      (fun _ => unitRight_sq ..) (unitRight_sq ..)

theorem monoidalSquare :
    letI := F.monoidal
    F.square.IsMonoidal := by
  let := F.monoidal
  constructor
  · exact F.compat P.onePlate
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h'
    obtain ⟨a,_,_,_,_,ha,ka,la,ma,sa⟩ := F.cover_compat h
    obtain ⟨b,_,_,_,_,hb,kb,lb,mb,sb⟩ := F.cover_compat h'
    exact (F.compat (a.tens b)).of_surjective
      (F.probe_tens ha hb)
      (ka.tens kb)
      (fun i => (la i).tens (lb i))
      (ma.tens mb)
      (Hom.tens_surjective sa sb)

/-! ## Packaging -/

theorem prices {X : ∀ i, (A i).Bundle} (hui : UI u X) (x : B.Bundle)
    (l : F.C.Link (fun i => (X i).obj) x.obj)
    (m : P.G.Link (fun i => (X i).fiber) x.fiber)
    (h : F.square.Compat (fun i => (X i).link) x.link l m) :
    Prices u X x m.cut := by
  obtain ⟨e,he⟩ := F.compat_bundle (P.plate hui) x h
  have hlam : LawLim u X x m.cut := (P.penalized (P.plate hui).pass).iso e he
  exact hlam.prices (P.limit.rankCompat m)

@[implicit_reducible]
def extData : Extended P.toGeneric where
  C := F.C
  monoidalC := F.monoidal
  square := F.square
  monoidalSquare := F.monoidalSquare
  admC := F.adm
  short := F.short
  tendsto_degree := F.tendsto_degree
  free := F.free
  prices := F.prices

def enhancement : P.Enhancement where
  data := F.extData
  obj h := F.link ⟨_,_,_,h⟩
  comm h := F.compat ⟨_,_,_,h⟩

end Frame

/-- Construct coherent transport, with monoidal compatibility, from the
passing data for bundles only. -/
public theorem enhance : Nonempty P.Enhancement := by
  let : P.Priced := {
    prices := fun a => (P.penalized a.pass).prices (P.limit.rankCompat a.fiber)
    mass := fun a => by
      simpa only [Bundle.d_D, Bundle.price_top] using (P.penalized a.pass).top
  }
  obtain ⟨F⟩ := P.has_frame
  exact ⟨F.enhancement⟩

end OAI.NumberTheory.BSD.AC.Transport.Proto
