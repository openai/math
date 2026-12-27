module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Family

/-!
# The spectral trace ring carries a lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


open Common Function

variable {p : Primes} (X : Start p) (S Q : Finset Primes) (c : (q : Primes) → Mode p q)

section

variable {T : Type} [CommRing T] [Algebra ℤ_[p] T] [TopologicalSpace T]

/-- A trace ring and global lift for the given spectra. -/
structure TraceModel (Z : Finset (GRep Gℚ (Cp p))) (k : Residue p T)
    (ρ : GRep Gℚ T) : Prop extends Lift k X.r ρ where
  residue : k.Local
  cc : ρ qbarConj = signMat _
  traces : Algebra.adjoin ℤ_[p] (Set.range ρ.tr) = ⊤
  unram : ∀ q ∉ S ∪ Q, ρ.UnramAt q
  allows : ∀ q ∈ S, q ≠ p → (c q).Allows (ρ.loc q)
  sees : ∀ σ ∈ Z, ∃ g : T →ₐ[ℤ_[p]] Cp p, ∀ x, g (ρ.tr x) = σ.tr x

end

namespace Image

variable (Z : Finset (GRep Gℚ (Cp p)))

abbrev Ambient := ZMod p × (Z → Cp p)

def trace (g : Gℚ) : Ambient Z := (X.r.tr g, fun σ => σ.val.tr g)

abbrev T := Algebra.adjoin ℤ_[p] (Set.range (trace X Z))


abbrev k : Residue p (T X Z) := (AlgHom.fst ..).comp (T X Z).val

abbrev atA (σ : Z) : Ambient Z →ₐ[ℤ_[p]] Cp p :=
  (Pi.evalAlgHom _ _ σ).comp (AlgHom.snd ..)

abbrev eval (σ : Z) : T X Z →ₐ[ℤ_[p]] Cp p := (atA Z σ).comp (T X Z).val

variable {X Z S Q c}
    (ne : Z.Nonempty) (h : ∀ σ : Z, Point X S Q c σ)

include h

lemma red (σ : Z) (x : T X Z) : Reduces (eval X Z σ x) (k X Z x) := by
  obtain ⟨x,hx⟩ := x
  change Reduces (x.2 σ) x.1
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact (h σ).lift.red_tr _
  | algebraMap z => exact Reduces.zcp _
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

include ne

lemma sep (x y : T X Z) (e : ∀ σ, eval X Z σ x = eval X Z σ y) : x = y := by
  obtain ⟨σ⟩ : Nonempty ↥Z := ne.to_subtype
  exact Subtype.ext (Prod.ext ((red h σ x).unique ((e σ).symm ▸ red h σ y)) (funext e))


lemma finite : Module.Finite ℤ_[p] (T X Z) := by
  let O (σ : Z) := Algebra.adjoin ℤ_[p] (Set.range σ.val.tr)
  have (σ : Z) : Module.Finite ℤ_[p] (O σ) := (h σ).finite
  have le (σ : Z) : T X Z ≤ (O σ).comap (atA Z σ) := by
    rw [T, Algebra.adjoin_le_iff]
    rintro _ ⟨g,rfl⟩
    exact Algebra.subset_adjoin (s := Set.range σ.val.tr) ⟨g,rfl⟩
  let f (σ : Z) := (eval X Z σ).codRestrict (O σ) (fun x => le σ x.prop)
  exact Module.Finite.of_injective (LinearMap.pi fun σ => (f σ).toLinearMap)
    (fun x y e => sep ne h x y (fun σ => congrArg Subtype.val (congrFun e σ)))


open Filter Topology

omit ne in
lemma nil (x : T X Z) (hx : k X Z x = 0) : Tendsto (x ^ ·) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => k X Z (x^n)) atTop (𝓝 0) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [map_pow,hx,zero_pow hn.ne']
  have b : Tendsto (fun n : ℕ => fun σ => eval X Z σ (x^n)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun σ => ?_
    simp only [map_pow]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa [hx] using (red h σ x).norm_lt)
  exact tendsto_subtype_rng.mpr (a.prodMk_nhds b)

omit h ne in
private lemma top : IsTopologicalRing (T X Z) :=
  (T X Z).toSubring.instIsTopologicalRing

attribute [local instance] top

lemma local_k : (k X Z).Local := by
  have _ := finite ne h
  have _ := coeff_compact p (T X Z)
  intro x hx
  let y : T X Z := ((k X Z x)⁻¹).val
  have he := nil h (1 - x*y) (by
    rw [map_sub,map_one,map_mul,show k X Z y = (k X Z x)⁻¹ from
      (map_natCast ..).trans (ZMod.natCast_zmod_val _),mul_inv_cancel₀ hx,sub_self])
  have r : IsClosed (Set.range (x * ·)) :=
    (isCompact_range (continuous_const.mul continuous_id')).isClosed
  have : 1-0 ∈ Set.range (x * ·) := by
    apply r.mem_of_tendsto (he.const_sub 1)
    refine Eventually.of_forall (fun n => ?_)
    have hd : x ∣ 1 - (1-x*y)^n := (dvd_mul_right x y).trans (by
      simpa using sub_dvd_pow_sub_pow (1 : T X Z) (1-x*y) n)
    obtain ⟨z,hz⟩ := hd
    exact ⟨z,hz.symm⟩
  obtain ⟨z,hz⟩ := this
  exact isUnit_iff_exists_inv.mpr ⟨z,hz.trans (sub_zero _)⟩


omit ne in
private lemma model {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]
    (k : Residue p R) (hk : k.Local)
    (v : Z → (Mat (Cp p))ˣ) (ev : Z → R →ₐ[ℤ_[p]] Cp p)
    (s : ∀ x y, (∀ σ, ev σ x = ev σ y) → x = y)
    (ρ : GRep Gℚ R)
    (cc : ρ qbarConj = signMat _)
    (red : Along ρ X.r k)
    (m : ∀ σ : Z, Along ρ (frame σ.val (v σ)) (ev σ))
    (tr : Algebra.adjoin ℤ_[p] (Set.range ρ.tr) = ⊤) :
    TraceModel X S Q c Z k ρ := by
  have cy g : (ρ g).det = algebraMap ℤ_[p] R (cyc ℚ p g) := s _ _ (fun σ => by
    rw [AlgHom.map_det,m σ g,frame_apply,conjugate_det, (h σ).lift.cyclo,AlgHom.commutes])
  refine ⟨⟨cy,red⟩,hk,cc,tr,?_,?_,?_⟩
  · intro q hq g hg
    ext i j
    apply s
    intro σ
    suffices (ev σ).mapMatrix (ρ.loc q g) = (ev σ).mapMatrix 1 from
      congrArg (fun z : Mat _ => z i j) this
    rw [(m σ).loc q g,map_one,GRep.loc_apply,frame_apply]
    rw [Finset.mem_union,not_or] at hq
    have hz : σ.val (loc q g) = 1 := (h σ).unram q hq.1 hq.2 g hg
    rw [hz,map_one]
  · intro q hq hne
    refine allows_of_family (fun x y e => s x y (fun σ => e (frame (σ.val.loc q) (v σ))
      (ev σ) ?_ (allows_frame _ ((h σ).allows q hq hne))))
    exact fun g => (m σ).loc q g
  · exact fun σ hσ => ⟨_,fun g => ((m ⟨σ,hσ⟩).tr g).trans (frame_tr ..)⟩

omit h ne in
private lemma restrict {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]
    (r : GRep Gℚ R)
    (cc : r qbarConj = signMat _)
    (A : Subalgebra ℤ_[p] R)
    (ha : Algebra.adjoin ℤ_[p] (Set.range r.tr) = A)
    (k : Residue p R) (red : Along r X.r k)
    (hk : Residue.Local (k.comp A.val))
    (u : Gℚ) (hu : X.r u 0 1 ≠ 0) (hu' : r u 0 1 ∈ A) :
    ∃ ρ : GRep Gℚ A, Along ρ r A.val ∧
      ρ qbarConj = signMat _ ∧ Algebra.adjoin ℤ_[p] (Set.range ρ.tr) = ⊤ := by
  have t g : r.tr g ∈ A := by rw [← ha]; exact Algebra.subset_adjoin ⟨_,rfl⟩
  let ρ := sub r A (entries X r A k red cc t u hu hu' hk)
  have m : Along ρ r A.val := fun _ => rfl
  refine ⟨ρ,m, ?_,?_⟩
  · have e : A.val.mapMatrix (ρ qbarConj) = A.val.mapMatrix (signMat _) := by
      rw [m,cc]
      exact (signMat_map A.val.toRingHom).symm
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun z : Mat _ => z i j) e)
  let D := Algebra.adjoin ℤ_[p] (Set.range ρ.tr)
  have le : A ≤ D.map A.val := by
    apply ha.ge.trans
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨g,rfl⟩
    exact ⟨_,Algebra.subset_adjoin ⟨g,rfl⟩,m.tr g⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,e⟩ := le x.property
  exact (show y = x from Subtype.ext e) ▸ hy

private lemma restrict_here (u : Gℚ) (hu : X.r u 0 1 ≠ 0)
    (v : Z → (Mat (Cp p))ˣ) (r : GRep Gℚ (Ambient Z))
    (rf : Along r X.r (AlgHom.fst ℤ_[p] _ _))
    (rs : ∀ σ : Z, Along r (frame σ.val (v σ)) (atA Z σ))
    (cc : r qbarConj = signMat _)
    (ru : r u 0 1 ∈ T X Z) :
    ∃ ρ, TraceModel X S Q c Z (k X Z) ρ := by
  have ha : Algebra.adjoin ℤ_[p] (Set.range r.tr) = T X Z := by
    have e : r.tr = trace X Z := funext fun g => Prod.ext (rf.tr g)
      (funext fun σ => ((rs σ).tr g).trans (frame_tr ..))
    rw [e]
  obtain ⟨ρ,m,cc',tr⟩ := restrict r cc _ ha _ rf (local_k ne h) u hu ru
  exact ⟨ρ,model h (k X Z) (local_k ne h) v (eval X Z) (sep ne h) ρ cc'
    (m.trans rf) (fun σ => m.trans (rs σ)) tr⟩

omit h ne in
private lemma pack {R S' : Type} [CommRing R] [TopologicalSpace R] [CommRing S'] [TopologicalSpace S']
    [Algebra ℤ_[p] R] [Algebra ℤ_[p] S'] {ι : Type}
    (r : GRep Gℚ R) (s : ι → GRep Gℚ S')
    (cc : r qbarConj = signMat _) (cs : ∀ i, s i qbarConj = signMat _)
    (u : Gℚ) (a : ℕ) (b : r u 0 1 = a) (bs : ∀ i, s i u 0 1 = a) :
    ∃ t : GRep Gℚ (R × (ι → S')), Along t r (AlgHom.fst ℤ_[p] _ _) ∧
      (∀ i, Along t (s i) ((Pi.evalAlgHom ℤ_[p] _ i).comp (AlgHom.snd ..))) ∧
      t qbarConj = signMat _ ∧ t u 0 1 = a := by
  refine ⟨product r (family s), fun _ => rfl, fun _ _ => rfl, ?_,Prod.ext b (funext bs)⟩
  apply Matrix.ext
  intro i j
  change (_,fun k => s k qbarConj i j) = _
  simp_rw [cc,cs]
  fin_cases i <;> fin_cases j <;> rfl

lemma existence : ∃ ρ, TraceModel X S Q c Z (k X Z) ρ := by
  obtain ⟨u,hu⟩ := X.upper
  choose v cc b using fun σ => normalize X _ (h σ).lift u hu
  obtain ⟨r,rf,rs,cr,br⟩ := pack (p:=p) X.r (fun σ : Z => frame σ.val (v σ))
    X.conj cc u _ (ZMod.natCast_zmod_val _).symm b
  exact restrict_here ne h u hu v r rf rs cr
    (by rw [br]; exact (T X Z).natCast_mem _)

lemma use_model {P : Prop}
    (cont : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]
      [IsTopologicalRing R] [T2Space R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R]
      (k : Residue p R) (ρ : GRep Gℚ R),
      TraceModel X S Q c Z k ρ → P) : P := by
  have _ := finite ne h
  obtain ⟨ρ,m⟩ := existence ne h
  exact cont _ _ m

end Image

variable {X S Q c} {σ : GRep Gℚ ℤ_[p]}

lemma Point.of_restore (h : X.Restore σ) (hu : ∀ q ∉ S, σ.UnramAt q)
    (hc : ∀ q ∈ S, q ≠ p → (c q).Allows (σ.loc q)) :
    Point X S Q c (σ.extend (Cp p)) where
  lift := h.lift
  finite := by
    have e : Algebra.adjoin ℤ_[p] (Set.range (σ.extend (Cp p)).tr) = ⊥ := by
      rw [eq_bot_iff,Algebra.adjoin_le_iff]
      rintro _ ⟨g,rfl⟩
      rw [GRep.extend_tr]
      exact Subalgebra.algebraMap_mem ..
    rw [e]
    infer_instance
  unram q hq _ := (hu q hq).extend _
  allows q hq hne :=
    Along.allows (f := Algebra.ofId ..) (fun _ => rfl) (hc q hq hne)


lemma TraceModel.specialize {T : Type} [CommRing T] [TopologicalSpace T] [Algebra ℤ_[p] T]
    {k : Residue p T} {ρ : GRep Gℚ T} {Z : Finset (GRep Gℚ (Cp p))}
    (m : TraceModel X S Q c Z k ρ) (h : σ.extend (Cp p) ∈ Z) :
    ∃ ev : T →ₐ[ℤ_[p]] ℤ_[p], ∀ g, ev (ρ.tr g) = σ.tr g := by
  let i := Algebra.ofId ℤ_[p] (Cp p)
  have hi : Injective i := (AddMonoidHomClass.isometry_of_norm i (norm_zcp p)).injective
  let e := AlgEquiv.ofInjective _ hi
  obtain ⟨f,hf⟩ := m.sees _ h
  simp only [GRep.extend_tr] at hf
  have le : ⊤ ≤ i.range.comap f := by
    rw [← m.traces,Algebra.adjoin_le_iff]
    rintro _ ⟨g,rfl⟩
    exact ⟨_,(hf g).symm⟩
  refine ⟨e.symm.toAlgHom.comp (f.codRestrict i.range (fun _ => le trivial)),fun g =>
    e.symm_apply_eq.mpr (Subtype.ext (hf g))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
