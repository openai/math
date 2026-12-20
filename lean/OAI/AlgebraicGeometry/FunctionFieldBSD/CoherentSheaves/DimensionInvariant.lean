module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.ResidueSky
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import Mathlib.Order.KrullDimension
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Devissage
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme

/-!
# Dimension filtration for additive invariants of coherent sheaves

Let `e` be an additive invariant and assume it vanishes on support
dimension < n. On support dimension ≤ n, we show `e` is determined
by lengths at points of dimension n. We give a direct proof using
morphisms into residue skyscrapers.
-/

noncomputable section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M N P : X.Mod}

@[expose] public def length (M : X.Mod) (x : X) : ℕ∞ :=
  Module.length (X.𝒪 x) (M x)

public lemma length_zero_iff (M : X.Mod) (x : X) :
    M.length x = 0 ↔ Subsingleton (M x) := Module.length_eq_zero_iff

public lemma ShortExact.length_eq {u : M.Hom N} {v : N.Hom P}
    (h : ShortExact u v) (x : X) :
    N.length x = M.length x + P.length x :=
  Module.length_eq_add_of_exact (u x) (v x) (h.inj x) (h.surj x) (h.exact x)

/-- Support dimension < n. -/
@[expose] public def DimLT (M : X.Mod) (n : ℕ) : Prop :=
  ∀ x : X, n ≤ Order.height x → Subsingleton (M x)

variable {n : ℕ}

public lemma dimLT_of_krullDim (hd : Order.krullDim X ≤ n) (M : X.Mod) :
    M.DimLT (n+1) := fun x hx => by
  have h : (↑(↑(n+1) : ℕ∞) : WithBot ℕ∞) ≤ n :=
    (WithBot.coe_le_coe.mpr hx).trans ((Order.height_le_krullDim x).trans hd)
  norm_cast at h
  omega

open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass TopologicalSpace

private lemma maximal_supp (hd : M.DimLT (n+1)) {x : X} (hx : n ≤ Order.height x)
    (hx' : x ∈ supp M) : Maximal (· ∈ supp M) x := by
  refine ⟨hx', fun y hy h => ?_⟩
  by_contra hn
  have := hd y (by rw [Nat.cast_add, Nat.cast_one]
                   exact (add_le_add_left hx 1).trans (Order.height_add_one_le (lt_of_le_not_ge h hn)))
  exact not_nontrivial_iff_subsingleton.mpr this hy

public lemma DimLT.length_ne_top [IsLocallyNoetherian X] (hd : M.DimLT (n+1)) (hm : M.FP)
    {x : X} (hx : n ≤ Order.height x) : M.length x ≠ ⊤ := by
  cases subsingleton_or_nontrivial (M x) with
  | inl h => rw [(M.length_zero_iff x).mpr h]; exact ENat.zero_ne_top
  | inr h => exact len_generic hm (maximal_supp hd hx h)

public lemma DimLT.finite [NoetherianSpace X] (hd : M.DimLT (n+1)) (hm : M.FP) :
    {x : X | Order.height x = n ∧ M.length x ≠ 0}.Finite := by
  obtain ⟨S, fin, cl, ir, e⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (supp_closed hm)
  have := fin.to_subtype
  apply (Set.finite_range (fun t : S => (ir t t.property).genericPoint)).subset
  rintro x ⟨hx, hx'⟩
  have hxM : x ∈ supp M :=
    not_subsingleton_iff_nontrivial.mp (mt (M.length_zero_iff x).mpr hx')
  obtain ⟨t, ht, hit⟩ := e ▸ hxM
  have g := (ir t ht).isGenericPoint_genericPoint (cl t ht)
  have le := (maximal_supp hd hx.ge hxM).2 (by rw [e]; exact ⟨t, ht, g.mem⟩) (g.specializes hit)
  exact ⟨⟨t, ht⟩, ((g.specializes hit).antisymm le).eq⟩

variable {A : Type*} [AddCommGroup A]

/-- Additive on coherent sheaves. -/
@[expose] public def CoherentAdditive (e : X.Mod → A) : Prop :=
  ∀ {M N P : X.Mod} {u : M.Hom N} {v : N.Hom P}, ShortExact u v →
    M.FP → N.FP → P.FP → e N = e M + e P

/-- Additive and vanishes on lower-dimensional support. -/
public structure DimInvariant (e : X.Mod → A) (n : ℕ) : Prop where
  additive : CoherentAdditive e
  zero : ∀ {M : X.Mod}, M.FP → M.DimLT n → e M = 0

public lemma CoherentAdditive.zero {e : X.Mod → A} (he : CoherentAdditive e)
    (hm : M.FP) (h : ∀ x, Subsingleton (M x)) : e M = 0 := by
  let u := Hom.id M
  have se : ShortExact u u :=
    ⟨fun _ => Function.injective_id,
      fun x m => ⟨fun _ => ⟨m, rfl⟩, fun _ => (h x).elim ..⟩,
      fun _ => Function.surjective_id⟩
  exact (add_eq_left.mp (he se hm hm hm).symm)

public lemma CoherentAdditive.dimInvariant_zero {e : X.Mod → A} (he : CoherentAdditive e) :
    DimInvariant e 0 where
  additive := he
  zero hm hd := he.zero hm (fun x => hd x (by simp))

private lemma range_sequence (u : M.Hom N) :
    ShortExact u.ker.subtype (SES.toRange u) :=
  ⟨(SES.range u).inj, (SES.range u).exact, (SES.range u).surj⟩

public lemma FP.range [IsLocallyNoetherian X] (u : M.Hom N)
    (hm : M.FP) (hn : N.QC) : u.range.mod.FP :=
  .of_surj_qc _ (range_sequence u).surj hm (.range u hm.qc hn)

namespace DimInvariant

variable {e : X.Mod → A}

public lemma congr_of_bijective [IsLocallyNoetherian X]
    (he : DimInvariant e n) (u : M.Hom N)
    (hm : M.FP) (hn : N.FP)
    (h : ∀ x, n ≤ Order.height x → Function.Bijective (u x)) :
    e M = e N := by
  have kr := FP.ker u hm hn.qc
  have im := FP.range u hm hn.qc
  have co := FP.coker u hm.qc hn
  rw [he.additive (range_sequence u) kr hm im,
    he.additive u.range.shortExact im hn co, he.zero kr ?_, he.zero co ?_, zero_add, add_zero]
  all_goals intro x hx
  · refine subsingleton_of_forall_eq 0 fun m => ?_
    obtain ⟨m, rfl⟩ := u.range.mkQ_surjective x m
    exact (Submodule.Quotient.mk_eq_zero (u.range x)).mpr ((h x hx).2 m)
  · constructor
    rintro ⟨m, hm⟩ ⟨p, hp⟩
    exact Subtype.ext ((h x hx).1 (hm.trans hp.symm))

private lemma congr_images [IsLocallyNoetherian X]
    (he : DimInvariant e n) (u : M.Hom P) (v : N.Hom P)
    (hm : M.FP) (hn : N.FP) (hp : P.QC)
    (hu : ∀ x, n ≤ Order.height x → Function.Surjective (u x))
    (hv : ∀ x, n ≤ Order.height x → Function.Surjective (v x)) :
    e u.range.mod = e v.range.mod := by
  -- Both images coherent inside P; intersect them.
  let c := v.range.mkQ.comp u.range.subtype
  have h1 := FP.range u hm hp
  have h2 := FP.range v hn hp
  have h12 := FP.ker c h1 (.coker v hn.qc hp)
  let i := c.ker.subtype
  have hi x hx : Function.Bijective (i x) :=
    ⟨Subtype.val_injective, fun m =>
      ⟨⟨m, (Submodule.Quotient.mk_eq_zero (v.range x)).mpr (hv x hx _)⟩, rfl⟩⟩
  let j := (u.range.subtype.comp i).codRestrict v.range fun x m =>
    (Submodule.Quotient.mk_eq_zero (v.range x)).mp m.2
  refine (he.congr_of_bijective i h12 h1 hi).symm.trans (he.congr_of_bijective j h12 h2 ?_)
  intro x hx
  constructor
  · exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (v.range.subtype x) h))
  · rintro ⟨m, hm⟩
    obtain ⟨t, ht⟩ := (hi x hx).2 ⟨m, hu x hx m⟩
    exact ⟨t, Subtype.ext (congrArg (u.range.subtype x) ht)⟩

private lemma away {x y : X} (hx : Order.height x = n)
    (hy : n ≤ Order.height y) (ne : y ≠ x) :
    Subsingleton (X.residueSky x y) := by
  apply Scheme.residueSky_subsingleton
  intro le
  have lt : y < x := lt_of_le_not_ge le (fun h => ne (((show y ⤳ x from h).antisymm le).eq))
  have bad : (n : ℕ∞) + 1 ≤ n :=
    (add_le_add_left hy 1).trans ((Order.height_add_one_le lt).trans_eq hx)
  simp [ENat.add_one_le_iff] at bad

private lemma away_surj {x : X} (hx : Order.height x = n)
    (u : M.Hom (X.residueSky x)) (hu : Function.Surjective (u x))
    (y : X) (hy : n ≤ Order.height y) : Function.Surjective (u y) := by
  by_cases h : y = x
  · exact h.symm ▸ hu
  · exact fun m => ⟨0, (away hx hy h).elim _ _⟩

/-- On sheaves supported in dimension ≤ n, the invariant is a linear
functional of the top cycle. Sum over any finite set covering all
height-n points where the sheaf has nonzero stalk. -/
public theorem weights [IsLocallyNoetherian X] (he : DimInvariant e n) :
    ∃ w : X → A, ∀ {M : X.Mod}, M.FP → M.DimLT (n+1) →
      ∀ (s : Finset X), (∀ x ∈ s, Order.height x = n) →
        (∀ x, Order.height x = n → M.length x ≠ 0 → x ∈ s) →
        e M = ∑ x ∈ s, (M.length x).toNat • w x := by
  classical
  have sf := X.𝒪.vb_self.fp
  have a (x : X) : Nontrivial (X.𝒪.self x) :=
    inferInstanceAs (Nontrivial (X.presheaf.stalk x))
  choose v hv using fun x : X => Scheme.surject_residueSky x sf
  let w (x : X) := e (v x).range.mod
  refine ⟨w, ?_⟩
  intro M hm hd s hs cov
  induction k : ∑ x ∈ s, (M.length x).toNat using Nat.strong_induction_on generalizing M with
  | h m ih =>
    by_cases hz : M.DimLT n
    · rw [he.zero hm hz]
      exact (Finset.sum_eq_zero fun x hx => by
        rw [(M.length_zero_iff _).mpr (hz x (hs _ hx).ge)]
        simp).symm
    unfold DimLT at hz
    push Not at hz
    obtain ⟨x, hx, hx'⟩ := hz
    have hx'' : M.length x ≠ 0 := mt (M.length_zero_iff x).mp (not_subsingleton_iff_nontrivial.mpr hx')
    have ex : Order.height x = n := le_antisymm (le_of_not_gt fun h =>
      hx'' ((M.length_zero_iff x).mpr (hd x (by simpa [ENat.add_one_le_iff] using h)))) hx
    obtain ⟨u, hu⟩ := Scheme.surject_residueSky x hm
    have qc := Scheme.residueSky_qc x
    let K := u.ker.mod
    have kf := FP.ker u hm qc
    have kd : K.DimLT (n+1) := by
      intro y hy
      exact ⟨fun _ _ => Subtype.ext ((hd y hy).elim _ _)⟩
    have kc y (hy : Order.height y = n) (ny : K.length y ≠ 0) : y ∈ s := by
      apply cov y hy
      rw [(range_sequence u).length_eq y]
      exact mt (fun h => (add_eq_zero.mp h).1) ny
    have add y (hy : y ∈ s) :
        (M.length y).toNat = (K.length y).toNat + if y = x then 1 else 0 := by
      have ht := hs y hy
      let l := LinearEquiv.ofBijective (u.range.subtype y)
        ⟨Subtype.val_injective, fun z =>
          ⟨⟨z, away_surj ex u hu y ht.ge z⟩, rfl⟩⟩
      have el : u.range.mod.length y = (X.residueSky x).length y := l.length_eq
      rw [(range_sequence u).length_eq y, el]
      by_cases h : y = x
      · subst y
        rw [show (X.residueSky x).length x = 1 from Scheme.residueSky_length x,
          ENat.toNat_add (kd.length_ne_top kf hx) (by simp)]
        simp [K]
      · rw [(length_zero_iff _ _).mpr (away ex ht.ge h), ite_eq_right h, add_zero, add_zero]
    have xs := cov x ex hx''
    have lt : ∑ y ∈ s, (K.length y).toNat < m := by
      rw [← k, Finset.sum_congr rfl add, Finset.sum_add_distrib]
      simp [xs]
    have ee : e u.range.mod = w x :=
      he.congr_images u (v x) hm sf qc
        (away_surj ex u hu) (away_surj ex _ (hv x))
    rw [he.additive (range_sequence u) kf hm (.range u hm qc),
      ee, ih _ lt kf kd kc rfl]
    symm
    simp +contextual only [add, add_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_add_distrib]
    simp [xs, K]

/-- The invariant scales if top lengths scale. -/
public theorem eq_smul [AlgebraicGeometry.IsNoetherian X]
    (he : DimInvariant e n)
    (hm : M.FP) (hn : N.FP) (md : M.DimLT (n+1)) (nd : N.DimLT (n+1))
    (r : ℕ)
    (h : ∀ x, Order.height x = n → M.length x = r * N.length x) :
    e M = r • e N := by
  obtain ⟨_, hw⟩ := he.weights
  let s := (nd.finite hn).toFinset
  have hs (x) (hx : x ∈ s) : Order.height x = n := (Set.Finite.mem_toFinset _ |>.mp hx).1
  have cov x (hx : Order.height x = n) (hy : N.length x ≠ 0) : x ∈ s :=
    (Set.Finite.mem_toFinset _).mpr ⟨hx, hy⟩
  have cov' x hx (hy : M.length x ≠ 0) : x ∈ s :=
    cov x hx fun hn' => hy (by rw [h x hx, hn', mul_zero])
  rw [hw hm md s hs cov', hw hn nd s hs cov, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [h x (hs x hx),
    ENat.toNat_mul, ENat.toNat_natCast, mul_smul]

public theorem congr_length [AlgebraicGeometry.IsNoetherian X]
    (he : DimInvariant e n)
    (hm : M.FP) (hn : N.FP) (md : M.DimLT (n+1)) (nd : N.DimLT (n+1))
    (h : ∀ x, Order.height x = n → M.length x = N.length x) :
    e M = e N := by
  simpa using he.eq_smul hm hn md nd 1 (fun x hx => by simp [h x hx])

end DimInvariant

end OAI.NumberTheory.Transcendence.ModSh
