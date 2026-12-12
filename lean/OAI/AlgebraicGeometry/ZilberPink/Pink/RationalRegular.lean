module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdjointQuotient
import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.SemisimpleLocus

/-!
# On a nonempty Zariski open in a connected reductive group,
centralizers are tori. Uses Groups.Torus.Conjugate (general
elements), OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.SS (dense semisimple sweep).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

open OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

variable {G : QGrp}

abbrev den (x : G) : Subgroup (GL G.n ℂ) :=
  G.sub ⊓ Subgroup.centralizer {x.val}

lemma den_open (hc : G.Conn) (hr : Reductive G) :
    ∃ u : Set G, ZOpen u ∧ u.Nonempty ∧ ∀ x ∈ u, IsTorus (den x) := by
  obtain ⟨T,hT⟩ := exists_isMaxTorus G.sub
  let bad := {p : GL G.n ℂ × GL G.n ℂ | Commute p.1 p.2 ∧ p.2 ∈ G.sub ∧ p.2 ∉ T}
  have hb : ZConstructible bad :=
    ((regular_fst.mul regular_snd).zClosed_eq (regular_snd.mul regular_fst)).zConstructible.inter
      ((G.closed.zConstructible.inter hT.closed.zConstructible.compl).preimage regular_snd)
  let good := SetLike.coe T ∩ (Prod.fst '' bad)ᶜ
  have gd : SetLike.coe T ⊆ zClosure good := by
    intro t ht
    apply (@mem_closure_iff _ (zariski _) _ _).mpr
    intro u hu htu
    have : ZOpen u := hu
    obtain ⟨s, hs, h⟩ := hT.toIsTorus.exists_general (one_mem _)
      (this.preimage regular_subtype_val) ⟨⟨t,ht⟩,htu⟩
    rw [one_mul] at h
    refine ⟨s.val, hs, s.property, ?_⟩
    rintro ⟨⟨p,q⟩,⟨c,hq,n⟩,e⟩
    cases show p = s.val from e
    apply n
    change q ∈ T
    rw [← hT.self_centralizing G.closed hc hr]
    exact ⟨hq, h.centralizes c⟩
  have sd : SetLike.coe G.sub ⊆ zClosure (sweep G.sub good) :=
    ((denseSS_connected G.closed hr hc).sweep_torus G.closed hc hT).ge.trans
      (zClosure_sweep_mono gd)
  have sg : ZConstructible (sweep G.sub good) :=
    constructible_sweep G.closed
      (hT.closed.zConstructible.inter (hb.image regular_fst).compl)
  obtain ⟨u, hu, hw, hd⟩ := sg.exists_relative_dense_open
    (sweep_subset fun _ hx => hT.le hx.1) sd
  refine ⟨_, hu.preimage regular_subtype_val, ?_, ?_⟩
  · obtain ⟨x,hx,h⟩ := (@closure_nonempty_iff _ (zariski _) _).mp ⟨_,hd (one_mem _)⟩
    exact ⟨⟨x,hx⟩,h⟩
  intro x hx
  obtain ⟨g,hg,t,⟨ht,ht'⟩,e⟩ := hw ⟨x.property,hx⟩
  let a := MulAut.conj g
  change _ = a t at e
  suffices den x = T.map a.toMonoidHom by
    rw [this]
    exact hT.toIsTorus.map' _ (regular_mulAut_conj g)
  apply le_antisymm
  · rintro y ⟨hy,c⟩
    refine ⟨a.symm y,?_, a.apply_symm_apply y⟩
    by_contra n
    apply ht'
    refine ⟨(t,a.symm y), ⟨?_, G.sub.mul_mem (G.sub.mul_mem (G.sub.inv_mem hg) hy) hg, n⟩, rfl⟩
    have comm : Commute (a t) y := e ▸ (c x.val rfl)
    simpa using comm.map a.symm
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨G.sub.mul_mem (G.sub.mul_mem hg (hT.le hy)) (G.sub.inv_mem hg), ?_⟩
    rintro _ rfl
    rw [e]
    exact ((hT.toIsTorus.commute ht hy).map a).eq

abbrev denQ {x : G} (hx : x ∈ G.pts ℚ) : G.QSub where
  sub := den x
  le := inf_le_left
  closed := G.closed.inf (zClosed_centralizer _)
  rational := G.rational.inf (DefinedOver.centralizer
    (definedOver_singleton_iff.mpr (mem_subpoints.mp hx)))

lemma denQ_mem {x : G} (hx : x ∈ G.pts ℚ) (y : G) :
    y ∈ (denQ hx).inside ↔ Commute x y := by
  constructor
  · intro h
    exact Subtype.ext (h.2 _ rfl)
  · intro h
    refine ⟨y.property, ?_⟩
    rintro _ rfl
    exact congrArg Subtype.val h.eq

lemma denQ_core {x : G} (hx : x ∈ G.pts ℚ) : G.core ≤ denQ hx := by
  intro y hy
  rw [G.core_inside] at hy
  exact (denQ_mem hx y).mpr (Subgroup.mem_center_iff.mp hy x)
