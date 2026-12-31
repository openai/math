module

public import OAI.ArithmeticGeometry.Langlands.FF.Core

/-!
# Annulus ring maps
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open Filter Topology

namespace Region

variable {I J K : Region} {c d : ℝ}

lemma Fits.pos (h : Fits c I J) : 0 < c := by
  obtain ⟨s, hs⟩ := J.nonempty
  exact pos_of_mul_pos_right (I.pos (h.1 s hs)) (J.pos hs).le

lemma Fits.trans (h : Fits c I J) (k : Fits d J K) : Fits (d * c) I K :=
  ⟨fun s hs => mul_assoc s d c ▸ h.1 _ (k.1 s hs), h.2 ∘ k.2⟩

lemma Fits.mono_left (h : Fits c I J) (k : I ≤ K) : Fits c K J :=
  ⟨fun s hs => k.1 (h.1 s hs), k.2 ∘ h.2⟩

lemma Fits.mono_right (h : Fits c I J) (k : K ≤ J) : Fits c I K :=
  ⟨fun s hs => h.1 s (k.1 hs), h.2 ∘ k.2⟩

lemma fits_circle {a : ℝ} {ha : 0 < a} (h : a * c ∈ I) : Fits c I (circle a ha) :=
  ⟨by simpa only [mem_circle, forall_eq] using h, False.elim⟩

lemma fits_unit (h : c ∈ I) : Fits c I unit := fits_circle (by simpa using h)

end Region

lemma p_pos (p : ℕ) [Fact p.Prime] : 0 < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

lemma fits_allPlus_zpow (p : ℕ) [Fact p.Prime] (n : ℤ) (I : Region) :
    Region.Fits ((p : ℝ) ^ n) .allPlus I :=
  Region.fits_allPlus (zpow_pos (p_pos p) n)

namespace B

open NumberTheory.Langlands

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I J K : Region}

lemma dense_teich : Dense (Submodule.span ℚ_[p]
    (teich p I '' {x : R | I.plus → ‖x‖ ≤ 1}) : Set (B p R I)) :=
  (Theory.obj p R I).dense_teich

/-- Induction from Teichmüller lifts. -/
lemma induction_on {P : B p R I → Prop} (x : B p R I)
    (closed : IsClosed {x | P x})
    (teich : ∀ a, (I.plus → ‖a‖ ≤ 1) → P (teich p I a))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (a : ℚ_[p]) x, P x → P (a • x)) : P x := by
  refine closure_minimal ?_ closed (dense_teich x)
  intro y hy
  refine Submodule.span_induction (p := fun z _ => P z)
    ?_ ?_ (fun x y _ _ => add x y) (fun a x _ => smul a x) hy
  · rintro _ ⟨a, ha, rfl⟩
    exact teich a ha
  · simpa using smul 0 _ (teich 0 (by simp))

lemma algHom_ext {A : Type*} [Semiring A] [Algebra ℚ_[p] A] [TopologicalSpace A] [T2Space A]
    {f g : B p R I →ₐ[ℚ_[p]] A}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, (I.plus → ‖a‖ ≤ 1) → f (teich p I a) = g (teich p I a)) :
    f = g := by
  refine AlgHom.ext fun x => ?_
  exact induction_on (P := fun x => f x = g x) x (isClosed_eq hf hg) h
    (fun _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun _ _ hx => by rw [map_smul, map_smul, hx])

variable {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
  [IsUltrametricDist S] [CharP S p] [PerfectRing S p]
variable {T : Type} [NormedCommRing T] [NormOneClass T] [NormPowClass T]
  [IsUltrametricDist T] [CharP T p] [PerfectRing T p]

section Transport

variable {c d : ℝ} {f : R →+* S} {g : S →+* T}
  {hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c} {hg : ∀ y, ‖g y‖ ≤ ‖y‖ ^ d}
  {h : Region.Fits c I J} {k : Region.Fits d J K}

@[fun_prop]
lemma continuous_transport : Continuous (transport p c f hf h) :=
  (Theory.functorial ..).continuous_map

lemma transport_teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    transport p c f hf h (teich p I x) = teich p J (f x) :=
  (Theory.functorial ..).map_teich x hx

lemma gauss_transport_le {s : ℝ} (hs : s ∈ J) (x : B p R I) :
    gauss s (transport p c f hf h x) ≤ gauss (s * c) x :=
  (Theory.functorial ..).gauss_map_le hs x

lemma gauss_transport (iso : ∀ x, ‖f x‖ = ‖x‖ ^ c) {s : ℝ} (hs : s ∈ J) (x : B p R I) :
    gauss s (transport p c f hf h x) = gauss (s * c) x :=
  (Theory.functorial ..).gauss_map_eq iso hs x

lemma transport_injective (iso : ∀ x, ‖f x‖ = ‖x‖ ^ c) :
    Function.Injective (transport p c f hf h) := by
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
  obtain ⟨s, hs⟩ := J.nonempty
  by_contra hne
  have : 0 < gauss (s * c) x := (Theory.obj ..).gauss_pos _ _ hne
  rw [← gauss_transport (hf := hf) (h := h) iso hs, hx] at this
  exact this.ne' ((Theory.obj ..).gauss_zero _)

lemma transport_transport {e : ℝ} {f' : R →+* T}
    {hf' : ∀ x, ‖f' x‖ ≤ ‖x‖ ^ e} {l : Region.Fits e I K}
    (eq : ∀ a, g (f a) = f' a) (x : B p R I) :
    transport p d g hg k (transport p c f hf h x) = transport p e f' hf' l x := by
  change ((transport p d g hg k).comp (transport p c f hf h)) x = _
  refine DFunLike.congr_fun (algHom_ext
    (by rw [AlgHom.coe_comp]; exact continuous_transport.comp continuous_transport)
    continuous_transport ?_) x
  intro a ha
  rw [AlgHom.comp_apply, transport_teich a ha, transport_teich _ _, transport_teich a ha, eq]
  intro hj
  exact (hf _).trans (Real.rpow_le_one (norm_nonneg _) (ha (h.2 hj)) h.pos.le)

lemma transport_eq_id {f : R →+* R} {hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c}
    {h : Region.Fits c I I} (eq : ∀ a, f a = a) (x : B p R I) :
    transport p c f hf h x = x := by
  change _ = AlgHom.id ℚ_[p] _ x
  refine DFunLike.congr_fun (algHom_ext continuous_transport continuous_id ?_) x
  intro a ha
  rw [transport_teich a ha, eq, AlgHom.id_apply]

end Transport

section Res

variable {h : J ≤ I}

@[fun_prop]
lemma continuous_res : Continuous (res p R h) := continuous_transport

lemma res_teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    res p R h (teich p I x) = teich p J x :=
  transport_teich x hx

lemma gauss_res {s : ℝ} (hs : s ∈ J) (x : B p R I) :
    gauss s (res p R h x) = gauss s x := by
  unfold res; rw [gauss_transport (by simp) hs, mul_one]

lemma res_injective (h : J ≤ I) : Function.Injective (res p R h) :=
  transport_injective (by simp)

@[simp] lemma res_res {k : K ≤ J} (x : B p R I) :
    res p R k (res p R h x) = res p R (k.trans h) x :=
  transport_transport (fun _ => rfl) _

@[simp] lemma res_self (x : B p R I) : res p R le_rfl x = x :=
  transport_eq_id (fun _ => rfl) _

end Res

section Phi

variable {m n : ℤ} {h : Region.Fits ((p : ℝ) ^ n) I J}

@[fun_prop]
lemma continuous_phi : Continuous (phi p R n h) := continuous_transport

lemma phi_teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    phi p R n h (teich p I x) = teich p J ((frobeniusEquiv R p ^ n) x) :=
  transport_teich x hx

lemma gauss_phi {s : ℝ} (hs : s ∈ J) (x : B p R I) :
    gauss s (phi p R n h x) = gauss (s * (p : ℝ) ^ n) x :=
  gauss_transport (norm_frobenius p n) hs _

lemma phi_injective : Function.Injective (phi p R n h) :=
  transport_injective (norm_frobenius p n)

lemma res_phi {k : K ≤ J} (x : B p R I) :
    res p R k (phi p R n h x) = phi p R n (h.mono_right k) x :=
  transport_transport (fun _ => rfl) _

lemma phi_res {k : I ≤ K} (x : B p R K) :
    phi p R n h (res p R k x) = phi p R n (h.mono_left k) x :=
  transport_transport (fun _ => rfl) _

lemma phi_zero {h : Region.Fits ((p : ℝ) ^ (0 : ℤ)) I I} (x : B p R I) :
    phi p R 0 h x = x :=
  transport_eq_id (by simp) _

lemma phi_phi {k : Region.Fits ((p : ℝ) ^ m) J K} (x : B p R I) :
    phi p R m k (phi p R n h x) = phi p R (m + n)
      (by rw [zpow_add₀ (p_pos p).ne']; exact h.trans k) x :=
  transport_transport (by simp [zpow_add]) _

variable (p R) in
/-- Frobenius on the plus ring (full interval). -/
def frob : B p R .allPlus ≃ₐ[ℚ_[p]] B p R .allPlus :=
  AlgEquiv.ofAlgHom
    (phi p R 1 (fits_allPlus_zpow ..))
    (phi p R (-1) (fits_allPlus_zpow ..))
    (by exact AlgHom.ext fun x => (phi_phi x).trans (phi_zero x))
    (by exact AlgHom.ext fun x => (phi_phi x).trans (phi_zero x))

lemma frob_apply (x : B p R .allPlus) :
    frob p R x = phi p R 1 (fits_allPlus_zpow ..) x := rfl

@[fun_prop] lemma continuous_frob : Continuous (frob p R) := continuous_phi

end Phi

section Map

variable {f : R →+* S} {hf : ∀ x, ‖f x‖ ≤ ‖x‖}

@[fun_prop]
lemma continuous_map : Continuous (map p I f hf) := continuous_transport

lemma map_teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    map p I f hf (teich p I x) = teich p I (f x) :=
  transport_teich x hx

lemma gauss_map_le {s : ℝ} (hs : s ∈ I) (x : B p R I) :
    gauss s (map p I f hf x) ≤ gauss s x :=
  (gauss_transport_le hs x).trans_eq (by rw [mul_one])

lemma gauss_map (iso : ∀ x, ‖f x‖ = ‖x‖) {s : ℝ} (hs : s ∈ I) (x : B p R I) :
    gauss s (map p I f hf x) = gauss s x := by
  unfold map; rw [gauss_transport (by simp [iso]) hs, mul_one]

lemma map_injective (iso : ∀ x, ‖f x‖ = ‖x‖) :
    Function.Injective (map p I f hf) :=
  transport_injective (by simp [iso])

lemma map_eq_id {f : R →+* R} {hf : ∀ x, ‖f x‖ ≤ ‖x‖}
    (eq : ∀ a, f a = a) (x : B p R I) :
    map p I f hf x = x :=
  transport_eq_id eq x

lemma map_map {g : S →+* T} {hg : ∀ y, ‖g y‖ ≤ ‖y‖} (x : B p R I) :
    map p I g hg (map p I f hf x) =
      map p I (g.comp f) (fun _ => (hg _).trans (hf _)) x :=
  transport_transport (fun _ => rfl) x

lemma map_res {h : J ≤ I} (x : B p R I) :
    map p J f hf (res p R h x) = res p S h (map p I f hf x) := by
  trans transport p 1 f (by simpa using hf) (Region.fits_one.mpr h) x
  · exact transport_transport (fun _ => rfl) x
  · exact (transport_transport (fun _ => rfl) x).symm

lemma map_phi {n : ℤ} {h : Region.Fits ((p : ℝ) ^ n) I J} (x : B p R I) :
    map p J f hf (phi p R n h x) = phi p S n h (map p I f hf x) := by
  trans transport p _ (f.comp (frobeniusEquiv R p ^ n).toRingHom)
    (fun _ => (hf _).trans (norm_frobenius ..).le) h x
  · exact transport_transport (fun _ => rfl) x
  · symm
    refine transport_transport (fun a => ?_) x
    change (frobeniusEquiv S p ^ n) (f a) = f ((frobeniusEquiv R p ^ n) a)
    clear h
    induction n using Int.induction_on with
    | zero => simp
    | succ _ ih =>
      rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one, RingAut.mul_apply, RingAut.mul_apply,
        ih, frobeniusEquiv_def, frobeniusEquiv_def, map_pow]
    | pred _ ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        RingAut.mul_apply, RingAut.mul_apply, ih]
      exact (RingHom.map_frobeniusEquiv_symm ..).symm

end Map
end B
end OAI.ArithmeticGeometry.Langlands.FF
