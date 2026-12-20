module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Cut
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bridge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bounds
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec

import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.Access
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.MonodromyTheory
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WitnessPerm
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WitnessAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Upgrade
import OAI.NumberTheory.Transcendence.Deep.Kummer.Extension
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine

/-!
# Concentrating the cells

Using transitive permutation dévissage:

* On affine coasts (ambient curve affine), compact cochains have
  cohomology concentrated in degree one.
* Cutting any coast, the fiber has cohomology concentrated in degree
  two, by ordinary cohomology on the open sets and injectivity on
  first cohomology.
* So for a coast admitting a cut, there are two compact cohomology
  groups and two cells presenting them.
-/
noncomputable section

open OAI.NumberTheory.Transcendence Cx _root_.AlgebraicGeometry CategoryTheory Limits Function
open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open La Sel

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

private lemma ff : EtaleRealization.FF (k p) := by
  intro x
  obtain ⟨n,hn,e⟩ := returns_k p x
  refine ⟨p^n, one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt hn.ne', ?_⟩
  rw [← iterate_frobenius]
  exact e


variable {U V : Scheme.{0}} {A : AbSh.{1,0} (EtSite U)}

-- Applying finite monodromy to any signal.
private lemma reduce [IsAffine U] [ConnectedSpace U] (X : Signal (EtSite U)) (P)
    (test : ∀ {V : Scheme.{0}} {g : V ⟶ U} [IsFinite g] [Etale g] [ConnectedSpace V]
      {B} (_ : Witness g B (ZMod ℓ)), Band P (X.obj B))
    {j : ℕ} (h : LisseMod (ℓ^j) A) : Band P (X.obj A) := by
  obtain ⟨x,_⟩ := OverPoint.center_surjective (Classical.arbitrary U)
  refine devissage (EtSite.preconnected U) x (fun B => Band P (X.obj B)) ?_ ?_ ?_ h
  · intro G _ _ m Y _ _ _ _
    obtain ⟨V,g,_,_,_,⟨w⟩⟩ := m.witness_perm Y ℓ
    exact test w
  · intro B C D f g ses
    exact Band.mid (X.ses ses).les.mid
  · intro B C i r e c
    refine c.reflect (f := fun t => (X.map i).H t) (fun t => ?_)
    apply LeftInverse.injective (g := (X.map r).H t)
    intro y
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, ← X.comp, e, X.id, Hom.id_H]
    rfl

section ordinary

variable [EtaleRealization.Finiteness] [EtaleRealization.AffineVanishing]

private lemma affine (ne : ℓ ≠ p) [IsAffine V] (b : V ⟶ Sp (k p))
    (dim : SmoothOfRelativeDimension 1 b) :
    Band (fun i => i = 0 ∨ i = 1) (Et.cochain (ZMod ℓ) V) := by
  have nz : (ℓ : k p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p,
      Nat.prime_dvd_prime_iff_eq (Fact.out) (Fact.out)]
    exact ne.symm
  have : Smooth b := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp dim).1
  suffices Band (fun i => i = 0 ∨ i = 1) (Et.cochain (ZMod (ℓ^1)) V) by
    rw [pow_one] at this
    exact this
  have : IsSFT b := {}
  refine ⟨(EtaleRealization.Finiteness.smooth b nz).finite 1, fun i hi => ?_⟩
  rcases lt_or_ge i 0 with neg|pos
  · exact EtaleRealization.neg _ neg
  · exact EtaleRealization.AffineVanishing.van ff b 1 nz 1 (by omega)

variable (C : Coast (k p) U)

omit [EtaleRealization.Finiteness] [EtaleRealization.AffineVanishing] in
private lemma cover_dim (g : V ⟶ U) [Etale g] :
    SmoothOfRelativeDimension 1 (g ≫ C.base) :=
  have := C.base_dim
  smoothOfRelativeDimension_comp 0 1 _ _

include C
private lemma cover_affine (ne : ℓ ≠ p) (g : V ⟶ U) [IsFinite g] [Etale g] :
    Band (fun i => i = 0 ∨ i = 1) (Et.cochain (ZMod ℓ) V) :=
  have := C.affU
  have := isAffine_of_isAffineHom g
  affine ne (g ≫ C.base) (cover_dim C g)

private lemma ordinary [BridgeTheory] (ne : ℓ ≠ p)
    {j : ℕ} (h : LisseMod (ℓ^j) A) :
    Band (fun i => i = 0 ∨ i = 1) ((Signal.ordinary _).obj A) :=
  have := C.affU
  have := C.connected
  reduce _ _ (fun {_ g} _ _ _ {_} w =>
    (cover_affine C ne g).reflect (f := fun i => w.shapiro i)
      (fun i => (w.shapiro i).injective)) h

end ordinary

private lemma inject_zero (R : Type) [AddCommGroup R]
    (f : V ⟶ U) [Nonempty V] [ConnectedSpace U] :
    Injective ((Et.pull R f).H 0) := by
  intro a b h
  obtain ⟨a,rfl⟩ := (Et.bijective_constClass U R).2 a
  obtain ⟨b,rfl⟩ := (Et.bijective_constClass U R).2 b
  rw [Et.pull_constClass, Et.pull_constClass,
    ← Et.lcEquiv_const, ← Et.lcEquiv_const] at h
  exact congrArg _ (DFunLike.congr_fun ((Et.lcEquiv V _).injective h)
    (Classical.arbitrary V))

section compact

variable {C : Coast (k p) U} {g : V ⟶ U} (M : C.Model g)

private lemma diff_inj (R : Type) [AddCommGroup R]
    [Etale g] [ConnectedSpace V] :
    Injective ((M.bank R).diff.H 0) := by
  have : IsDominant (M.i ≫ M.f) := by
    rw [M.pb.w]
    exact ⟨(g ≫ C.j).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsDominant.of_comp M.i M.f
  have := surjective_of_isDominant_of_isClosed_range M.f M.f.isClosedMap.isClosed_range
  have : Nonempty (M.XD false) :=
    (pullback.snd M.f (C.disk false)).surjective.nonempty
  have := M.connected
  refine Injective.of_comp (f := (pi.π _ false).H 0) ?_
  rw [← AddMonoidHom.coe_comp, ← Hom.comp_H]
  exact inject_zero R (M.xd false)

variable [EtaleRealization.Finiteness] [EtaleRealization.AffineVanishing]

private lemma affine_bank (ne : ℓ ≠ p) [Etale g] [ConnectedSpace V] (aff : IsAffine C.P) :
    Band (· = 1) (M.bank (ZMod ℓ)).C := by
  have := M.affine aff
  have b : Band (fun i => i = 0 ∨ i = 1) (M.bank (ZMod ℓ)).U :=
    affine ne M.base M.dim
  refine Band.on_fiber b.finite (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · have : ∀ v, Finite (((M.bank (ZMod ℓ)).L v).H i) := fun v => M.XD_finite _ v _
    exact Finite.of_injective _ (pi.HEquiv _ _).injective
  · obtain rfl|h := eq_or_ne i 0
    · exact diff_inj M _
    have := b.zero i (by omega)
    exact injective_of_subsingleton _
  · have := M.allL_vanish (ZMod ℓ) (show i ≠ 0 by omega)
    exact fun _ => ⟨0,Subsingleton.elim ..⟩

public lemma Coast.concentrate [BridgeTheory] (C : Coast (k p) U)
    (ne : ℓ ≠ p) (aff : IsAffine C.P) {j : ℕ} (h : LisseMod (ℓ^j) A) :
    Band (· = 1) (C.signal.obj A) := by
  have := C.affU
  have := C.connected
  refine reduce _ _ ?_ h
  intro V g _ _ _ B w
  obtain ⟨M⟩ := C.model g
  exact (affine_bank M ne aff).reflect (f := fun i => M.bridge w i)
    (fun i => (M.bridge w i).injective)

end compact

section cut

private lemma swap {A : Bank} {B : Bank} (f : A.Hom B) (q : ∀ v, (f.L v).Qiso)
    {P : ℤ → Prop} (b : Band P (fiber f.U)) : Band P (fiber f.C) := by
  have ac : (fiber f.allL).Acyclic := fiber.acyclic_iff.mpr (pi.qiso_map q)
  let m := fiber.map _ _ f.square.symm
  have bm : Band P (fiber m) := b.reflect (f := fun i => (fiber.π m).H i)
    (fun i => inj_of_exact_zero ((fiber.les m).left (sub_add_cancel i 1)) (ac _))
  exact bm.reflect (f := fun i => (fiber.swap f.square).H i)
    (fun i => (fiber.qiso_swap f.square i).1)

private lemma shapiro_cut
    {X : Cx} {Y : Cx} (f : X ⟶ₖ Y)
    {X' : Cx} {Y' : Cx} (g : X' ⟶ₖ Y')
    (e : ∀ i, X.H i ≃+ X'.H i) (e' : ∀ i, Y.H i ≃+ Y'.H i)
    (h : ∀ i x, e' i (f.H i x) = g.H i (e i x))
    (a : Band (fun i => i = 0 ∨ i = 1) X') (b : Band (fun i => i = 0 ∨ i = 1) Y')
    (low : Bijective (g.H 0)) (inj : Injective (g.H 1)) :
    Band (· = 2) (fiber f) := by
  refine Band.on_fiber (a.reflect (f := fun i => e i) (fun i => (e i).injective)).finite
    (b.reflect (f := fun i => e' i) (fun i => (e' i).injective)).finite
    (fun i hi => ?_) (fun i hi => ?_)
  · have gi : Injective (g.H i) := by
      by_cases n : i = 0 ∨ i = 1
      · rcases n with rfl|rfl; exact low.1; exact inj
      have := a.zero i n
      exact injective_of_subsingleton _
    intro x y z
    apply (e i).injective
    apply gi
    rw [← h, ← h, z]
  · have gi : Function.Surjective (g.H i) := by
      obtain rfl|n := eq_or_ne i 0
      · exact low.2
      have := b.zero i (by omega)
      exact fun _ => ⟨0,Subsingleton.elim ..⟩
    intro y
    obtain ⟨x,hx⟩ := gi (e' i y)
    obtain ⟨x,rfl⟩ := (e i).surjective x
    exact ⟨x,(e' i).injective ((h i x).trans hx)⟩

namespace Coast.Cut
variable {C : Coast (k p) U} (K : C.Cut)

private lemma rim (A : AbSh.{1,0} (EtSite U)) (v) :
    ((K.res A).bank.L v).Qiso := by
  have h := (K.res A).pull_L (pack_pulling _ _) (pack_pulling _ _)
    (K.site.isPull_pullAbArrow A) v
  exact Geom.Compare.id.arrow (((K.res A).L v).single 0) rfl (pull_single h _)

variable [BridgeTheory] [EtaleRealization.Finiteness] [EtaleRealization.AffineVanishing] [EtLocalBC.{0}]

private lemma perm (ne : ℓ ≠ p)
    {g : V ⟶ U} [IsFinite g] [Etale g] [ConnectedSpace V]
    (w : Witness g A (ZMod ℓ)) : Band (· = 2) (K.edge.fib.obj A) := by
  have := C.affU
  have := C.connected
  have : Smooth C.base :=
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp C.base_dim).1
  have := C.base.isIntegral_of_smooth
  have := (g ≫ C.base).isIntegral_of_smooth
  have : IsDominant g := ⟨g.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have := surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range

  let r := pullback.fst g K.u
  have := (pullback.snd g K.u).surjective.nonempty
  have : IsDominant r := ⟨r.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have := r.isOpenEmbedding.irreducibleSpace

  obtain ⟨w',align⟩ := w.exists_pull (IsPullback.of_hasPullback g K.u)
    (K.res A).U rfl (K.site.isPull_pullAbArrow A)
  apply swap (K.res A).bank (K.rim A)

  refine shapiro_cut _ (Et.pull (ZMod ℓ) r) w.shapiro w'.shapiro ?_
    (cover_affine C ne g) (cover_affine K.small ne (pullback.snd g K.u)) ?_ ?_
  · intro i x
    refine (w.shapiro_naturality w' (K.res A).U r _ align i x).trans ?_
    rw [Et.post_id,Hom.id_H]; rfl
  · refine ⟨inject_zero _ r, fun x => ?_⟩
    obtain ⟨x,rfl⟩ := (Et.bijective_constClass _ _).2 x
    exact ⟨_,Et.pull_constClass r x⟩
  · exact (Et.connectedTubes_of_regular r
      (fun x => ((g ≫ C.base).smoothAt x).isRegularLocalRing)).injective

public lemma concentrate (ne : ℓ ≠ p) {j : ℕ} (h : LisseMod (ℓ^j) A) :
    Band (· = 2) (K.edge.fib.obj A) :=
  have := C.affU
  have := C.connected
  reduce _ _ (fun w => K.perm ne w) h

include K in
private lemma compact_of_cut (ne : ℓ ≠ p) {j : ℕ} (h : LisseMod (ℓ^j) A) :
    Band (fun i => i = 1 ∨ i = 2) (C.pack A).C :=
  Band.origin (f := K.edge.app A)
    ((K.concentrate ne h).mono (fun _ => Or.inr))
    ((K.small.concentrate ne K.aff (h.pull K.site)).mono (fun _ => Or.inl))

end Coast.Cut
end cut

public instance [BridgeTheory] [EtaleRealization.Finiteness] [EtaleRealization.AffineVanishing] [EtLocalBC.{0}] :
    BoundsTheory where
  bounds {p ℓ} _ _ ne := by
    obtain ⟨K,_⟩ := line_cut (φk p).toRingHom
    exact {
      finite := fun _ {_} h => (ordinary (Sea.C p) ne h).finite
      zero := fun _ {_} h i a b => (ordinary (Sea.C p) ne h).zero i (by omega)
      compact_finite := fun _ {_} h => (K.compact_of_cut ne h).finite
      compact_zero := fun _ {_} h i a b => (K.compact_of_cut ne h).zero i (by omega)
      right := by
        intro A B D h _ _ f g e
        have h' : LisseMod (ℓ^1) A := by rwa [pow_one]
        exact surj_of_exact_zero
          (((Sea.C p).signal.ses e).les.right (show (2:ℤ) + 1 = 3 from rfl))
          ((K.compact_of_cut ne h').zero 3 (by decide))
    }

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
