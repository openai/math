module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Double

/-!
# Large order in Tate–Shafarevich

Adaptation of Clark–Sharif. A focus place gives an obstruction
over **every** extension that makes the torsor everywhere
locally trivial. Then engineer such an extension of small degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open CategoryTheory Common CRep
open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

variable (A : AV K) (p : Nat.Primes) (t : ℕ)

structure Witness where
  v : FPlace K
  fair : Fair A p v
  y : (stage A p t).H1
  dial : Dial (p.val ^ t) (loc (pl v) _ y)
  bad : ∀ u : FPlace K, ¬ Fair A p u → loc (pl u) _ y = 0
  arch : ∀ u : IPlace K, loc (.infinite u) _ y = 0
  plain : Plain (here (pl v) (stage A p (t+t)))
  muted : ∀ τ, Muted A (stage A p (t+t)) (obs A p (t+t)) (v.loc τ)

lemma witness (hd : 0 < A.dim) : Nonempty (Witness A p t) := by
  have : Nontrivial (Fin (2 * A.dim)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨e⟩ := free_stage A p t
  have h := frequently_focus (M := stage A p t) e ((((eventually_muted A p (t+t)).and
    (eventually_rho (stage A p (t+t)))).and (eventually_rho (muRep K (p.val ^ t)))).and
      (eventually_rho (stage A p t)))
  obtain ⟨v,⟨hv,hf⟩,hg⟩ := (h.and_eventually (eventually_fair A p)).exists
  have hm : Plain (here (pl v) (stage A p t)) := fun σ => (hv σ).2
  have hμ : Plain (here (pl v) (muRep K (p.val ^ t))) := fun σ => (hv σ).1.2
  have hμ' := hμ.of_surj (muRep.along _ (pl v).prolong) (muRep.map_bijective _ _).2
  obtain ⟨x,hx⟩ := exists_dial (M := here (pl v) (stage A p t)) e hm hμ'
    (by rw [Nat.cast_pow,norm_pow,hg.norm,one_pow])
  have hs : {u | ¬ Fair A p u}.Finite := eventually_fair A p
  obtain ⟨y,rfl,hy⟩ := hf x _ ((hs.image pl).union (Set.finite_range Place.infinite))
  obtain ⟨d⟩ := hx
  refine ⟨⟨v,hg,y,d,?_,?_,fun σ => (hv σ).1.1.2,fun σ => (hv σ).1.1.1⟩⟩
  · exact fun u hu => hy _ (.inl ⟨u,hu,rfl⟩) (by intro h; cases h; contradiction)
  · exact fun u => hy _ (.inr ⟨u,rfl⟩) (by simp)

variable {A p t}

namespace Witness

variable (w : Witness A p t)

/-- The torsor class. -/
def torsor := obs A p t w.y

lemma killed : p.val ^ t • w.torsor = 0 :=
  (A.kummerMod_ctors_exact ..).mpr ⟨w.y,rfl⟩

lemma local_period : addOrderOf (A.galLocH1 (pl w.v) w.torsor) = p.val ^ t := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul,w.killed,map_zero]
  · set d := addOrderOf (A.galLocH1 (pl w.v) w.torsor)
    apply w.dial.ramified
    rw [← map_nsmul]
    exact (w.fair.local_iff ..).mp (by rw [map_nsmul,map_nsmul]; exact addOrderOf_nsmul_eq_zero _)

lemma period : addOrderOf w.torsor = p.val ^ t := by
  apply Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr w.killed)
  rw [← w.local_period]
  exact addOrderOf_map_dvd _ _

lemma obstruction (hloc : ∀ u : FPlace L, u.below K = w.v →
      (A.bc (algebraMap K L)).galLocH1 (pl u) (A.galResH1 i w.torsor) = 0)
    (d : ℕ) (h : d • A.galResH1 i w.torsor = 0) :
    (p.val ^ t) ^ 2 ∣ d * Module.finrank K L := by
  unfold torsor at hloc h
  simp only [← obs_pulled] at hloc h
  obtain ⟨z,hz,htr,he⟩ := double i A p t _ ((map_nsmul ..).trans h)
  refine degree_trap i w.v (includeDouble A.galPts p t)
    (fun _ _ e => by have h := congrArg Subtype.val e; exact Subtype.ext h) w.plain w.y w.dial d z ?_
    (he.trans (map_nsmul ..)) (loc_vanish A p (t+t) w.v w.muted _ htr)
  intro u hu
  have hf : Fair A p (u.below K) := hu.symm ▸ w.fair
  exact ⟨(hf.over_iff i ..).mp (hloc u hu),
    (hf.over_iff i ..).mp (by rw [hz,map_zero])⟩

lemma index_lower (h : A.galResH1 i w.torsor = 0) :
    (p.val ^ t) ^ 2 ∣ Module.finrank K L := by
  rw [← one_mul (Module.finrank K L)]
  exact w.obstruction i (by intros; rw [h,map_zero]) 1 (by rw [one_smul,h])

lemma split :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E),
      Module.finrank K E ≤ (p.val ^ t) ^ (2 * A.dim) ∧ A.galResH1 i w.torsor = 0 := by
  obtain ⟨E,_,_,_,i,h,hz⟩ := short w.y
  rw [card_stage] at h
  refine ⟨E,_,inferInstance,_,i,h,?_⟩
  rw [torsor,← obs_pulled,hz,map_zero]

lemma sha
    (hr : ∀ u : FPlace L, Fair A p (u.below K) → ¬ Clear (u.below K) w.y →
      p.val ^ t ∣ ramBelow K u) :
    A.galResH1 i w.torsor ∈ (A.bc (algebraMap K L)).sha := by
  rw [GS.mem_sha_iff, torsor, ← obs_pulled]
  intro u
  have ez (h : loc (u.below K) _ w.y = 0) :
      loc u _ (pull i _ w.y) = 0 := by
    apply (h1Congr (angle i (w := u) rfl _)).injective
    rw [map_zero]
    change bend i _ _ _ = _
    rw [bend_pull,h,map_zero]
  cases u with
  | infinite u => exact over_zero i _ _ (ez (w.arch (u.below K)))
  | finite u =>
    let v := u.below K
    by_cases hf : Fair A p v
    · apply (hf.over_iff i ..).mpr
      have h : (pl u).below K = pl v := rfl
      let := (pl u).completionAlg h
      rw [clear_iff i u h, bend_pull]
      by_cases hc : Clear v w.y
      · exact UR.pull (localLift h) hc
      exact Mild.drown (localLift h) p t hf.norm (hf.mild t)
        (fun x => Subtype.ext x.2) (hr u hf hc) _
    · exact over_zero i _ _ (ez (w.bad v hf))

lemma cross :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Places E) (_ : Algebra K E)
      (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E),
      Module.finrank K E = p.val ^ t ∧
      A.galResH1 i w.torsor ∈ (A.bc (algebraMap K E)).sha ∧
      addOrderOf (A.galResH1 i w.torsor) = p.val ^ t := by
  have hs : {u | ¬ Clear u w.y}.Finite := eventually_clear A p t w.y
  obtain ⟨E,_,_,_,_,i,hdeg,hr⟩ := sink (p.val ^ t) _
    (hs.inter_of_left {u | Fair A p u}) (by
      intro v hv
      have hf : Fair A p v := hv.2
      rw [Nat.cast_pow,norm_pow,hf.norm,one_pow])
  have hx := w.sha i (fun u hf hc => hr u ⟨hc,hf⟩)
  have he := w.obstruction i (fun u _ => (GS.mem_sha_iff ..).mp hx _)
  have hk : p.val ^ t • A.galResH1 i w.torsor = 0 := by rw [← map_nsmul,w.killed,map_zero]
  have hd := he _ hk
  rw [sq,mul_dvd_mul_iff_left (NeZero.ne _)] at hd
  have e := hdeg.antisymm (Nat.le_of_dvd Module.finrank_pos hd)
  refine ⟨E,_,inferInstance,inferInstance,_,i,e,hx,
    Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk) ?_⟩
  have hd := he _ (addOrderOf_nsmul_eq_zero _)
  rwa [sq,e,mul_dvd_mul_iff_right (NeZero.ne _)] at hd

end Witness

/-- Large order in Sha by field extension.
Cf. Clark–Sharif (elliptic case). -/
theorem large (A : AV K) (hd : 0 < A.dim) (p : Nat.Primes) (t : ℕ) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Places E) (_ : Algebra K E),
      Module.finrank K E = p.val ^ t ∧
      ∃ x : (A.bc (algebraMap K E)).Sha, addOrderOf x = p.val ^ t := by
  obtain ⟨w⟩ := witness A p t hd
  obtain ⟨E,_,_,_,_,i,e,hx,ho⟩ := w.cross
  refine ⟨E,_,inferInstance,inferInstance,_,e,⟨_,hx⟩,?_⟩
  rw [← AddSubgroup.addOrderOf_coe]
  exact ho

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
