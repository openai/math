module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PrimeDomainData
public import OAI.AlgebraicGeometry.ZilberPink.Pink.QuotientMap
public import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNeat
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ArithmeticStabilizer
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ArithmeticDensity

/-!
# Both arrows of the full-graph Hecke correspondence
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG PurePeriod Topology

attribute [local instance 100] LieRing.ofAssociativeRing

lemma lit_proper {a : PureDomain} {U V : PeriodQuotient a} {g : a.G} {f : U.X → V.X}
    (c : Continuous f) (e : ∀ y, f (U.p y) = V.p (g • y))
    (v : VLe V.Γ (U.Γ.comap (MulAut.conj g⁻¹).toMonoidHom)) :
    IsProperMap f := by
  let T (k : V.Γ) (x) := U.p ((g⁻¹ * k.val⁻¹) • x)
  have fin : (range T).Finite := by
    generalize hn : (U.Γ.comap (MulAut.conj g⁻¹).toMonoidHom) = N at v
    have := v.finite
    apply finite_range_factors (fun k : V.Γ => (k : V.Γ ⧸ N.subgroupOf V.Γ)) (toFinite _)
    intro k j h
    have m : (MulAut.conj g⁻¹) (j.val⁻¹ * k.val) ∈ U.Γ :=
      hn.symm.le (show j⁻¹ * k ∈ N.subgroupOf V.Γ from QuotientGroup.eq.mp h.symm)
    funext x
    exact (U.fiber _ _).mpr ⟨_,m,by simp [mul_smul]⟩
  have cont (k) : Continuous (T k) := U.cover.continuous.comp
    (continuous_iff_continuousAt.mpr fun _ => (a.hol _ _).continuousAt)
  have w (y x) : f y = V.p x ↔ ∃ k, T k x = y := by
    constructor
    · obtain ⟨z,rfl⟩ := U.surj y
      rw [e,V.fiber]
      rintro ⟨k,hk,rfl⟩
      exact ⟨⟨k,hk⟩,by simp [T,mul_smul]⟩
    · rintro ⟨k,rfl⟩
      unfold T; rw [e,V.fiber]
      exact ⟨_,k.property,by simp [mul_smul]⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨c,fun Z z => ?_,fun y => ?_⟩
  · apply (V.cover.isOpenMap.isQuotientMap V.cover.continuous V.surj).isClosed_preimage.mp
    have eq : V.p ⁻¹' (f '' Z) = ⋃ t ∈ range T, t ⁻¹' Z := by
      ext x
      simp only [mem_preimage,mem_image,mem_iUnion,w]
      constructor
      · rintro ⟨_,hx,k,rfl⟩; exact ⟨_,⟨k,rfl⟩,hx⟩
      · rintro ⟨_,⟨k,rfl⟩,hx⟩; exact ⟨_,hx,k,rfl⟩
    rw [eq]
    exact fin.isClosed_biUnion (by rintro _ ⟨k,rfl⟩; exact z.preimage (cont k))
  · obtain ⟨x,rfl⟩ := V.surj y
    exact ((fin.image (· x)).subset (fun y hy => by
      obtain ⟨k,rfl⟩ := (w y x).mp hy; exact ⟨_,⟨k,rfl⟩,rfl⟩)).isCompact

namespace PointedDomain

variable {m : PointedDomain}

lemma deck_vle (K L : m.Level) : VLe (m.deck K) (m.deck L) :=
  (m.commensurable K L).vle.comap m.moves.subtype

lemma deck_vle_conj (K L : m.Level) {g} (r : g ∈ m.rats) :
    VLe (m.deck K) ((m.deck L).comap (MulAut.conj g).toMonoidHom) :=
  (deck_vle K L).trans
    (((QGrp.inner (g := g.val) r).vle_arithmetic (m.arithmetic L)).comap m.moves.subtype)

lemma deck_vle_conj' (K L : m.Level) {g} (r : g ∈ m.rats) :
    VLe (m.deck K) ((m.deck L).map (MulAut.conj g).toMonoidHom) :=
  (deck_vle_conj K L (inv_mem r)).trans_le fun k hk => ⟨_,hk,by simp [mul_assoc]⟩

namespace PureDomainData
variable [DomainLaws] (l : m.PureDomainData) (s : System)

lemma arrow {K L} (a : m.IntegralNeat K) (b : m.IntegralNeat L) {g} (r : g ∈ m.rats)
    (f : m.Hom m) (fg : ∀ x, f.φ x = g.val * x * g.val⁻¹)
    (fa : ∀ x, f.onDom x = g • x)
    (c : ∀ k ∈ K.val, f.φ.af k ∈ L.val) :
    Nonempty ((l.venue s a).Arrow (l.venue s b) g) := by
  obtain ⟨h,m⟩ := f.level K L c
  obtain ⟨u,hu,e⟩ := m s
  simp_rw [fa] at e
  refine ⟨⟨fun k hk => ?_,u,hu,?_,e⟩⟩
  · specialize h k.val hk
    rw [fg] at h
    exact h
  · exact lit_proper (U := l.venue s a) (V := l.venue s b) hu.continuous e
      (deck_vle_conj L K (inv_mem r))

lemma both {L} (b : m.IntegralNeat L) {g} (r : g ∈ m.rats) :
    ∃ K, ∃ a : m.IntegralNeat K,
      Nonempty ((l.venue s a).Arrow (l.venue s b) 1) ∧
      Nonempty ((l.venue s a).Arrow (l.venue s b) g) ∧
      ∀ k, k ∈ m.deck K ↔ k ∈ m.deck L ∧ g * k * g⁻¹ ∈ m.deck L := by
  let f := Hom.shift g.property r
  let K := L.cut f.φ L
  have a : m.IntegralNeat K := b.mono inf_le_left
  obtain ⟨fst⟩ := l.arrow s a b (one_mem _) (Hom.id m)
    (fun x => by change x = 1 * x * 1⁻¹; simp) (fun x => (one_smul _ _).symm)
    (fun k hk => by change m.P.id.af _ ∈ _; rw [QGrp.id_af]; exact hk.1)
  obtain ⟨snd⟩ := l.arrow s a b r f (fun _ => rfl) (fun x => Hom.shift_act ..)
    (fun _ hk => hk.2)
  refine ⟨K,a,⟨fst⟩,⟨snd⟩,fun k => ⟨fun h => ⟨Gamma_mono inf_le_left h, snd.conj k h⟩, ?_⟩⟩

  rintro ⟨h,hg⟩
  obtain ⟨-,rk,h⟩ := (mem_Gamma (K := L) k.val).mp h
  obtain ⟨- ,_,hg⟩ := (mem_Gamma (K := L) (f.φ k.val)).mp hg
  refine (mem_Gamma (K := K) k.val).mpr ⟨k.property,rk,h,?_⟩
  change f.φ.af (m.P.diag ⟨k.val,rk⟩) ∈ L.val
  rw [QGrp.Hom.af_diag]; exact hg

lemma bright_of_glow (p : m.Prime) {K} (a : m.IntegralNeat K)
    (h : SeparatingForms l.stage (m.deck K)) : HasHeckeForms (l.venue s a) where
  span := by
    change Submodule.span ℂ (m.movesMat '' SetLike.coe (m.deck K)) = ⊤
    refine top_unique (p.span.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨g,rfl⟩
    have r : VRegular m.P.mat := vRegular_matrix.mpr regular_subtype_val.units_val
    have hg : g ∈ zClosure (SetLike.coe (m.Gamma K)) := by rw [l.mono]; trivial
    refine zClosure_minimal ?_ (r.zClosed_mem (Submodule.span ℂ
      (m.movesMat '' SetLike.coe (m.deck K)))) hg
    exact fun x hx => Submodule.subset_span ⟨⟨x,m.Gamma_moves K hx⟩,hx,rfl⟩
  glow := h
  hecke _ r := by
    obtain ⟨_,b,⟨fst⟩,⟨snd⟩,-⟩ := l.both s a r
    exact ⟨⟨_,fst,snd⟩⟩

end PureDomainData
end PointedDomain

theorem light_of_glow
    (h : ∀ [DomainLaws] {m : PointedDomain} (_ : m.Prime) (l : m.PureDomainData)
      (s : System) {K} (a : m.IntegralNeat K), SeparatingForms l.stage (l.venue s a).Γ) :
    PureDomainLaws where
  get {inst m} p := by
    obtain ⟨l⟩ := p.lightsOn
    refine ⟨l,fun s K a => ⟨l.bright_of_glow s p a (h p l s a),fun _ r => ?_⟩⟩
    obtain ⟨L,b,⟨fst⟩,⟨snd⟩,eq⟩ := l.both s a r
    exact ⟨⟨_,fst,snd⟩, l.bright_of_glow s p b (h p l s b),eq,
      PointedDomain.deck_vle K L,PointedDomain.deck_vle_conj' K L r⟩
