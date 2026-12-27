module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Shuffle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Rich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Mail

/-!
# Simultaneous divisibility on the arena
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law BSDSpec.P8.Law

variable {F : Type} [Field F] [NumberField F]
variable {ι : Type} [Finite ι] [Nonempty ι]
variable (J : AV ℚ) (A : ι → AV ℚ)
local notation "B" => J.bc (algebraMap ℚ F)
variable (y : ∀ j, (A j).pts ℚ)

/-- Independence law, once Contest and the point identification are supplied. -/
@[expose] def Stage (F : Type) [Field F] [NumberField F] (p : Nat.Primes) : Prop :=
  (∀ j, Contest (A j) p (Modn.mk _ (y j))) →
    ∀ w : ι → Nat.Primes → Prop,
      (∀ q ∈ arena J.spec F p, ∀ j,
        q ∈ eligible (A j).spec p ∧ (w j q ↔ Minimal (A j).spec p q)) →
      ∀ s : Set ι, HasConditionalDensity (arena J.spec F p) {q | ∀ j, w j q ↔ j ∈ s}
        ((1 - (p.val : ℝ)⁻¹) ^ s.ncard * (p.val : ℝ)⁻¹ ^ (sᶜ).ncard)


variable {p : Nat.Primes} {i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F}

private lemma full [IsGalois ℚ F] (odd : Odd p.val) (r : Rich J i p) :
    Represents (Arena J i p) (arena J.spec F p) ∧ Surjective ((B).translation p.val) := by
  obtain ⟨T⟩ := transport i (A := J) («B» := B) (CategoryTheory.Iso.refl _) p
  let d := r.big
  have reach (L : Count.Sp d.pairing) :=
    r.reach L.val ((d.full L.val).mp L.prop)
  obtain ⟨σ,hσ,s⟩ := reach ⟨LinearEquiv.neg _,fun x y => by simp⟩
  have ne : (-1 : ZMod p.val) ≠ 1 := by
    intro e
    exact two_ne odd (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact e)
  have neg (x) : J.ρₙ p.val (GalAbs.restrict i σ) x = (-1 : ZMod p.val) • x := by
    rw [s,neg_smul,one_smul]; rfl
  constructor
  · refine represented J i p ⟨_,⟨hσ,σ,rfl⟩, ?_⟩
    let D := J.invSpace p.val (J.ρₙ p.val (GalAbs.restrict i σ))
    have z (x : D) : x = 0 := by
      refine Subtype.ext ?_
      by_contra nz
      refine ne (smul_left_injective _ nz ?_)
      dsimp only
      rw [one_smul,← neg]
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp x.prop)
    have : Subsingleton D := ⟨fun x y => (z x).trans (z y).symm⟩
    rw [_root_.Set.mem_ofPred,fixedCount_eq,Nat.card_unique]
    exact ⟨le_rfl,p.prop.one_lt.le⟩
  have ss : SS (B) p := by
    refine ss_of_transitive _ _ ?_
    rw [T.iso.surjective.forall]
    intro x
    rw [T.iso.surjective.forall]
    intro y hx hy
    obtain ⟨L,e⟩ := Count.Engine.transitive d.alt d.perfect
      (show x ≠ 0 from fun e => hx (by rw [e, map_zero]))
      (show y ≠ 0 from fun e => hy (by rw [e, map_zero]))
    obtain ⟨a,-,ha⟩ := reach L
    exact ⟨a,by rw [← T.equivariance,ha,e]⟩
  have m : Small (B) p := by
    intro u hu
    let v := T.iso.symm.toLinearMap ∘ₗ u ∘ₗ T.iso.toLinearMap
    have vu (x) : T.iso (v x) = u (T.iso x) := T.iso.apply_symm_apply _
    obtain ⟨c,hc⟩ := Count.Engine.centralizer d.alt d.perfect v fun L x => by
      obtain ⟨a,-,ha⟩ := reach L
      apply T.iso.injective
      rw [← ha,T.equivariance,vu,vu,T.equivariance,hu]
    refine ⟨c, T.iso.surjective.forall.mpr fun x => ?_⟩
    rw [← vu,hc,map_smul]
  exact fun w => Thread.mem ss (fun x h => (B).translation_joint p.val σ _ ((T.scalar σ _).mp neg)
    ne x (fun a => h _ ⟨a,rfl⟩)) w (m.thread w)

lemma stage (e : ∀ j, ((A j).bc (algebraMap ℚ F)).toGS ≅ (B).toGS) [IsGalois ℚ F]
    (odd : Odd p.val) (rich : Rich J i p)
    (b : Module.Basis ι (ZMod p.val) ((B).ShortMW p.val))
    (hb : ∀ j, b j = Modn.mk p.val (embed (A := A j) («B» := B) (e j) (y j))) :
    Stage J A y F p := by
  obtain ⟨rep,sur⟩ := full J odd rich
  obtain ⟨T⟩ := transport i (A := J) («B» := B) (CategoryTheory.Iso.refl _) p
  let U (j) := (transport i (A := A j) («B» := B) (e j) p).some
  intro C w test
  let r := GalAbs.restrict i
  let H := ((B).ρₙ p.val).ker.map r.toMonoidHom
  have ker (j) : H ≤ ((A j).ρₙ p.val).ker := by
    rintro _ ⟨a,ha,rfl⟩
    exact ((U j).ker a).mpr ha
  refine independent C rep (fun _ h => h.1.1) test ?_ ker ?_ ?_
  · rintro _ ⟨a,ha,rfl⟩ f
    obtain ⟨j⟩ := ‹Nonempty ι›
    have hs := (mem_split ..).mp (ker_split
      (short_nontrivial p _ (C j).dim) (C j).ground.perfect ⟨_, ((U j).ker a).mpr ha⟩)
    have he : J.ρₙ p.val (r a) = 1 := (T.ker a).mpr ha
    have hm : r a ∈ (GalAbs.restrict i).range := ⟨a,rfl⟩
    change cycMod ℚ p.val (r a) = 1 at hs
    change r a * f ∈ _ ↔ _
    simp only [Arena,mem_inter_iff,SetLike.mem_coe,_root_.Set.mem_ofPred,mem_split,
      Subgroup.mul_mem_cancel_left _ hm, fixedCount_eq,map_mul,he,hs,one_mul]
  · intro v
    obtain ⟨a,ea⟩ := sur (b.constr (ZMod p.val) (fun j => (U j).iso (v j)))
    refine ⟨r a, ⟨a,a.prop,rfl⟩, fun j => ⟨((U j).ker a).mpr a.prop, ?_⟩⟩
    apply (U j).iso.injective
    refine ((U j).commute a _ a.prop _).trans ?_
    change (B).translation p.val a _ = _
    rw [ea, ← hb, Module.Basis.constr_basis]
  · rintro f ⟨⟨_,⟨g,rfl⟩⟩,h⟩
    rw [_root_.Set.mem_ofPred, fixedCount_eq, Module.natCard_eq_pow_finrank (K := ZMod p.val),
      Nat.card_eq_fintype_card,ZMod.card] at h
    have d := (pow_right_strictMono₀ p.prop.one_lt).le_iff_le.mp (h.2.trans_eq (pow_one _).symm)
    refine ⟨_,d,fun j => ?_⟩
    rw [AV.finrank_coin]
    exact ((U j).dim g).trans (T.dim g).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
