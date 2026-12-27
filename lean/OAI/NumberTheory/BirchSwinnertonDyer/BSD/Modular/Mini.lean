module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start

/-!
# Finite-height coefficient rings

For synthetic output of patching. Also scalars on torsion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

variable (p : Nat.Primes) (n : ℕ)

/-- ℤ_p modulo p^n. -/
abbrev Mini := ℤ_[p] ⧸ Ideal.span {(p.val : ℤ_[p]) ^ n}

namespace Mini

theorem onto : Function.Surjective (algebraMap ℤ_[p] (Mini p n)) :=
  Ideal.Quotient.mk_surjective

variable {p n}

theorem eq_zero (a : ℤ_[p]) :
    algebraMap ℤ_[p] (Mini p n) a = 0 ↔ (p.val : ℤ_[p])^n ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem pow_eq_zero : (p.val : Mini p n)^n = 0 := by
  have := (eq_zero (n := n) ((p.val : ℤ_[p])^n)).mpr dvd_rfl
  simpa only [map_pow, map_natCast] using this

instance : DiscreteTopology (Mini p n) := by
  apply discreteTopology_of_isOpen_singleton_zero
  change IsOpen {a : ℤ_[p] | algebraMap ℤ_[p] (Mini p n) a = 0}
  have he : {a : ℤ_[p] | algebraMap ℤ_[p] (Mini p n) a = 0} =
      Metric.closedBall 0 ((p.val : ℝ)^(-(n : ℤ))) := by
    ext a
    rw [_root_.Set.mem_ofPred, eq_zero, Metric.mem_closedBall, dist_zero_right,
      PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  rw [he]
  apply IsUltrametricDist.isOpen_closedBall
  exact zpow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)

instance : Finite (Mini p n) := finite_of_compact_of_discrete

/-- Reduction to residue field. -/
def res (hn : 0 < n) : Mini p n →ₐ[ℤ_[p]] ZMod p :=
  Ideal.Quotient.liftₐ _ (Algebra.ofId _ _) <| by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    change algebraMap _ _ _ = 0
    rw [red_eq_zero, PadicInt.norm_lt_one_iff_dvd]
    exact (dvd_pow_self _ hn.ne').trans ha

theorem isUnit_iff (hn : 0 < n) (x : Mini p n) :
    IsUnit x ↔ res hn x ≠ 0 := by
  refine ⟨fun h => (h.map (res hn)).ne_zero, ?_⟩
  obtain ⟨a, rfl⟩ := onto _ _ x
  rw [AlgHom.commutes, Ne, red_eq_zero, not_lt]
  intro h
  apply IsUnit.map
  exact PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) h)

theorem exists_natCast (a : Mini p n) : ∃ k : ℕ, (k : Mini p n) = a := by
  have h := ((onto p n).denseRange.comp PadicInt.denseRange_natCast
    (continuous_algebraMap _ _)) a
  rw [(isClosed_discrete _).closure_eq] at h
  obtain ⟨k,hk⟩ := h
  refine ⟨k, ?_⟩
  simpa [Function.comp] using hk

variable {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

/-- Multiplication by an element of Mini on pⁿ-torsion. -/
def Act (a : Mini p n) (x y : V) : Prop :=
  ∀ z, algebraMap ℤ_[p] (Mini p n) z = a → z • x = y

namespace Act

variable {a b : Mini p n} {x y z : V}

theorem of_map (hx : p.val^n • x = 0) (u : ℤ_[p]) :
    Act (algebraMap ℤ_[p] (Mini p n) u) x (u • x) := by
  intro v hv
  rw [← sub_eq_zero, ← map_sub, eq_zero] at hv
  obtain ⟨t,ht⟩ := hv
  rw [← sub_eq_zero, ← sub_smul, ht, mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    hx, smul_zero]

theorem rng (hx : p.val^n • x = 0) (a : Mini p n) : ∃ y, Act a x y := by
  obtain ⟨u,rfl⟩ := onto _ _ a
  exact ⟨_, of_map hx u⟩

theorem kill (h : Act a x y) : p.val^n • x = 0 := by
  obtain ⟨u, hu⟩ := onto _ _ a
  have := h (u + (p.val : ℤ_[p])^n) (by
    rw [map_add, hu, map_pow, map_natCast, pow_eq_zero, add_zero])
  rwa [add_smul, h _ hu, add_eq_left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this

theorem of_eq (h : Act a x y) {b : Mini p n} {z : V}
    (u : ℤ_[p]) (hu : algebraMap ℤ_[p] (Mini p n) u = b)
    (he : u • x = z) : Act b x z := by
  rw [← hu, ← he]
  exact of_map h.kill _

theorem kill_out (h : Act a x y) : p.val^n • y = 0 := by
  obtain ⟨u, hu⟩ := onto _ _ a
  rw [← h _ hu, smul_comm, h.kill, smul_zero]

theorem unique (h : Act a x y) (h' : Act a x z) : y = z := by
  obtain ⟨u, hu⟩ := onto _ _ a
  rw [← h _ hu, ← h' _ hu]

theorem nsmul (k : ℕ) (h : Act (k : Mini p n) x y) : k • x = y := by
  simpa only [Nat.cast_smul_eq_nsmul] using h k (by rw [map_natCast])

theorem faithful (h : Act a x 0) (hx : addOrderOf x = p.val ^ n) : a = 0 := by
  obtain ⟨k,rfl⟩ := exists_natCast a
  have hd : p.val ^ n ∣ k := hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h.nsmul _)
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.cast_mul, Nat.cast_pow, pow_eq_zero, zero_mul]

theorem add (h : Act a x y) (h' : Act b x z) : Act (a+b) x (y+z) := by
  obtain ⟨u,rfl⟩ := onto _ _ a
  obtain ⟨v,rfl⟩ := onto _ _ b
  exact h.of_eq (u+v) (map_add ..) (by rw [add_smul, h _ rfl, h' _ rfl])

theorem sub (h : Act a x y) (h' : Act b x z) : Act (a-b) x (y-z) := by
  obtain ⟨u,rfl⟩ := onto _ _ a
  obtain ⟨v,rfl⟩ := onto _ _ b
  exact h.of_eq (u-v) (map_sub ..) (by rw [sub_smul, h _ rfl, h' _ rfl])

theorem mul (h : Act a y z) (h' : Act b x y) : Act (a*b) x z := by
  obtain ⟨u,rfl⟩ := onto _ _ a
  obtain ⟨v,rfl⟩ := onto _ _ b
  exact h'.of_eq (u*v) (map_mul ..) (by rw [mul_smul, h' _ rfl, h _ rfl])

theorem map (h : Act a x y)
    {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] (f : V →+ W) :
    Act a (f x) (f y) := by
  have hx : p.val^n • f x = 0 := by rw [← map_nsmul, h.kill, map_zero]
  obtain ⟨k,rfl⟩ := exists_natCast a
  simpa only [map_natCast, Nat.cast_smul_eq_nsmul, ← map_nsmul, h.nsmul _] using
    of_map hx (k : ℤ_[p])

theorem map_smul (hn : p.val^n • x = 0)
    {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] (f : V →+ W) (z : ℤ_[p]) :
    f (z • x) = z • f x :=
  ((of_map hn z).map f z rfl).symm

end Act
end Mini

variable {p n}

namespace Start

/-- Normalized lift to finite height. -/
structure MiniLift (X : Start p) (ρ : GRep Gℚ (Mini p n)) : Prop where
  pos : 0 < n
  cyclo : ρ.Cyclo p
  conj : ρ qbarConj = signMat _
  red (g : Gℚ) (i j : Fin 2) : Mini.res pos (ρ g i j) = X.r g i j

theorem Restore.miniLift {X : Start p} {ρ : GRep Gℚ ℤ_[p]}
    (h : X.Restore ρ) (hn : 0 < n) : X.MiniLift (ρ.extend (Mini p n)) where
  pos := hn
  cyclo := h.cyclo.extend _
  conj := by rw [GRep.extend_apply, h.conj, signMat_map]
  red g i j := by rw [GRep.extend_entry, AlgHom.commutes, ← h.red, GRep.extend_entry]

end Start

namespace Mini

/-- Simultaneous trace eigen-condition at finite height/finite order.
Use `t` for the commuting trace operators (here written generically). -/
def Eigen {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    (t : Gℚ → AddMonoid.End V) (ρ : GRep Gℚ (Mini p n)) (x : V) : Prop :=
  ∀ g, Act (ρ.tr g) x (t g x)

/-- Local matching for a finite-height lift: isomorphic to
the local target after truncating the latter. -/
def Fits (ρ : GRep Gℚ (Mini p n)) {q : Nat.Primes} (y : GRep (Gq q) ℤ_[p]) : Prop :=
  ∃ u : (Mat (Mini p n))ˣ, ∀ g, ρ (loc q g) * u.val = u.val * y.extend (Mini p n) g

variable {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

theorem eigen_extend_iff {t : Gℚ → AddMonoid.End V}
    {ρ : GRep Gℚ ℤ_[p]} {x : V} :
    Eigen t (ρ.extend (Mini p n)) x ↔
    p.val^n • x = 0 ∧ ∀ g, t g x = ρ.tr g • x := by
  constructor
  · intro h
    exact ⟨(h 1).kill, fun g => (h g _ (GRep.extend_tr ..).symm).symm⟩
  · rintro ⟨hx,e⟩ g
    rw [GRep.extend_tr, e]
    exact Act.of_map hx _

theorem Eigen.map {t : Gℚ → AddMonoid.End V}
    {ρ : GRep Gℚ (Mini p n)} {x : V} (h : Eigen t ρ x)
    (f : AddMonoid.End V) (hf : ∀ g, f (t g x) = t g (f x)) :
    Eigen t ρ (f x) := by
  intro g
  rw [← hf]
  exact (h g).map f

end Mini

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
