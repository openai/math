module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.FRepExact
import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.DiscreteModules
import Mathlib.GroupTheory.Sylow


open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.FRep

noncomputable section

variable {G : Type} [Group G] (H : Subgroup G)


private def cocycle (g : G) (x : G ⧸ H) : H :=
  ⟨x.out⁻¹ * (g * (g⁻¹ • x).out), by
    apply QuotientGroup.eq.mp
    have out (x : G ⧸ H) : (x.out : G ⧸ H) = x := Quotient.out_eq x
    change (x.out : G ⧸ H) = g • ((g⁻¹ • x).out : G ⧸ H)
    rw [out,out,smul_inv_smul]⟩

private lemma cocycle_mul (g k : G) (x : G ⧸ H) :
    cocycle H (g*k) x = cocycle H g x * cocycle H k (g⁻¹ • x) :=
  Subtype.ext (by simp [cocycle, mul_smul, mul_assoc])

variable [Finite G]

private abbrev induce (M : FRep H) : FRep G where
  V := G ⧸ H → M
  act g :=
    { toFun := fun u x => M.act (cocycle H g x) (u (g⁻¹ • x))
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  one u := funext fun x => by
    have e : cocycle H 1 x = 1 := Subtype.ext (by simp [cocycle])
    simp [e,one]
  mul g k u := funext fun x => by
    simp [cocycle_mul,mul,mul_smul]


private def mapInd {M N : FRep H} (f : M.Hom N) : (induce H M).Hom (induce H N) :=
  .mk { toFun := Pi.map fun _ => f.hom
        map_zero' := funext fun _ => map_zero _
        map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
    fun _ _ => funext fun _ => f.comm _ _

private lemma ses_ind {M N P : FRep H} {f : M.Hom N} {g : N.Hom P}
    (h : SES f g) : SES (mapInd H f) (mapInd H g) where
  inj := Function.Injective.piMap (fun _ => h.inj)
  exact u := by
    constructor
    · intro e
      choose v hv using fun x => (h.exact (u x)).mp (congrFun e x)
      exact ⟨v, funext hv⟩
    · rintro ⟨v,rfl⟩
      exact funext fun x => (h.exact _).mpr ⟨v x,rfl⟩
  surj := Function.Surjective.piMap (fun _ => h.surj)

private abbrev res (A : FRep G) : FRep H where
  V := A
  act h := A.act h
  one := A.one
  mul h k := A.mul h k

private def inInd (A : FRep G) : A.Hom (induce H (res H A)) :=
  .mk (.pi fun x => A.act (x.out⁻¹)) fun g a => funext fun x => by
    change A.act (x.out⁻¹) (A.act g a) =
      A.act (x.out⁻¹ * (g * (g⁻¹ • x).out)) (A.act ((g⁻¹ • x).out⁻¹) a)
    simp [← mul, mul_assoc]


private def outInd [Fintype (G ⧸ H)] (A : FRep G) : (induce H (res H A)).Hom A :=
  .mk { toFun := fun u => ∑ x, A.act x.out (u x)
        map_zero' := Finset.sum_eq_zero fun _ _ => map_zero _
        map_add' := fun u v => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => map_add _ (u x) (v x) }
    fun g u => by
      change ∑ x : G ⧸ H, A.act x.out
        (A.act (x.out⁻¹ * (g * (g⁻¹ • x).out)) (u (g⁻¹ • x))) =
        A.act g (∑ x : G ⧸ H, A.act x.out (u x))
      rw [map_sum]
      apply Fintype.sum_equiv (MulAction.toPerm g⁻¹)
      intro x
      rw [← A.mul, mul_inv_cancel_left, A.mul]
      rfl

variable {ℓ : ℕ} [Fact ℓ.Prime]

omit [Fact ℓ.Prime] in
private lemma retract (A : FRep G) (h : PoitouTate.Primary ℓ A)
    (hc : ℓ.Coprime (Nat.card (G ⧸ H))) :
    ∃ p : (induce H (res H A)).Hom A, p.comp (inInd H A) = .id A := by
  obtain ⟨i,hi⟩ := h.invert hc
  let := Fintype.ofFinite (G ⧸ H)
  use i • outInd H A
  ext a
  change i • (∑ x : G ⧸ H, A.act x.out (A.act x.out⁻¹ a)) = a
  simpa [Nat.card_eq_fintype_card, ← mul, one] using hi a


omit [Finite G] in
private lemma invariant (pg : IsPGroup ℓ G) (A : FRep G)
    [Nontrivial A] (h : PoitouTate.Primary ℓ A) :
    ∃ f : (triv G ℓ).Hom A, Function.Injective f.hom := by
  -- PT invariant vector lemma, in the discrete topology
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : DiscreteTopology A := ⟨rfl⟩
  let q : PoitouTate.Factor G G :=
    ⟨.id _, Function.surjective_id, by simp [nhds_discrete]⟩
  let ρ : PoitouTate.Action G A :=
    ⟨A.act, A.one, A.mul, continuous_of_discreteTopology⟩
  let μ : PoitouTate.Action G (ZMod ℓ) :=
    ⟨fun _ => .id _, fun _ => rfl, fun _ _ _ => rfl, continuous_snd⟩
  have le : q.π.ker ≤ ⊥ := fun _ e => e
  have t : q.Has ρ := le.trans bot_le
  have b : q.Has μ := le.trans bot_le
  obtain ⟨f,hf⟩ := t.inject h pg b
  exact ⟨.mk f.toAddMonoidHom f.comm, hf⟩


public theorem devissage (P : FRep G → Prop)
    (permute : ∀ (X : Type) [MulAction G X] [Finite X] [Nonempty X] [MulAction.IsPretransitive G X],
      P (perm G X ℓ))
    (extension : ∀ {A B C : FRep G} {f : A.Hom B} {g : B.Hom C},
      SES f g → P A → P C → P B)
    (split : ∀ {A B : FRep G} (i : A.Hom B) (p : B.Hom A),
      p.comp i = .id A → P B → P A)
    (A : FRep G) {n : ℕ} (kill : Kill (ℓ^n) A) :
    P A := by
  let S : Sylow ℓ G := Classical.arbitrary _
  let H : Subgroup G := S
  have cop : ℓ.Coprime (Nat.card (G ⧸ H)) :=
    (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr S.not_dvd_index
  have primary : PoitouTate.Primary ℓ A := ⟨n, kill⟩
  obtain ⟨p,hp⟩ := retract H A primary cop
  apply split _ p hp
  have base : P (induce H (triv H ℓ)) := permute (G ⧸ H)
  suffices ∀ (B : FRep H), PoitouTate.Primary ℓ B → P (induce H B) from this _ primary
  intro B
  induction B using (measure fun B : FRep H => Nat.card B).wf.induction with
  | h B ih =>
    intro hB
    cases subsingleton_or_nontrivial B
    · exact split 0 0 (Hom.ext (AddMonoidHom.ext fun _ => Subsingleton.elim _ _)) base
    obtain ⟨f,hf⟩ := invariant (G := H) S.2 B hB

    obtain ⟨C,g,h⟩ := f.exists_ses_right hf
    obtain ⟨k,hk⟩ := hB
    exact extension (ses_ind H h) base
      (ih C h.card_lt ⟨k, Kill.of_surjective hk h.surj⟩)

end

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.FRep
