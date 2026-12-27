module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LangPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# The cyclic resolution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local

open Function Finset

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
  (n : ℕ) (σ : AddMonoid.End M)

lemma mul_ev (f g : AddMonoid.End M) (x : M) : (f * g) x = f (g x) := rfl

/-- Trace and difference. `d ... false` = trace. -/
def d : Bool → AddMonoid.End M
| false => ∑ i ∈ range n, σ ^ i
| true => σ - 1

lemma tr_apply (x : M) : d n σ false x = ∑ i ∈ range n, (σ ^ i) x :=
  AddMonoidHom.finsetSum_apply _ _ _

lemma dif_apply (x : M) : d n σ true x = σ x - x := rfl

lemma dd (b : Bool) : (d n σ b) * (d n σ !b) = σ ^ n - 1 := by
  cases b
  · exact geom_sum_mul σ n
  · exact mul_geom_sum σ n

lemma dd_apply (b : Bool) (x : M) :
    d n σ b (d n σ (!b) x) = (σ ^ n) x - x :=
  DFunLike.congr_fun (dd ..) _

lemma dd_zero (h : σ ^ n = 1) (b : Bool) (x : M) :
    d n σ (!b) (d n σ b x) = 0 := by
  simpa [h] using dd_apply n σ (!b) x

section
variable {σ} {τ : AddMonoid.End N}
  (f : M →+ N) (hf : ∀ x, f (σ x) = τ (f x))

include hf

lemma map_it (i : ℕ) (x : M) : f ((σ ^ i) x) = (τ ^ i) (f x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_ev, hf, ih, pow_succ', mul_ev]

lemma map_d (b : Bool) (x : M) : f (d n σ b x) = d n τ b (f x) := by
  cases b
  · simp only [tr_apply, map_sum, map_it f hf]
  · rw [dif_apply, map_sub, hf, dif_apply]

end

def Resolves : Prop :=
  ∀ (b : Bool) (x : M), d n σ (!b) x = 0 → ∃ y, d n σ b y = x

lemma Resolves.of_iso {n σ} {τ : AddMonoid.End N}
    (f : M →+ N) (hf : ∀ x, f (σ x) = τ (f x)) (hb : Bijective f)
    (h : Resolves n σ) : Resolves n τ := by
  intro b x hx
  obtain ⟨z, rfl⟩ := hb.2 x
  obtain ⟨y, hy⟩ := h b z (hb.1 (by rw [map_d n f hf, hx, map_zero]))
  exact ⟨_, (map_d n f hf b y).symm.trans (congrArg f hy)⟩

lemma Resolves.trace {n σ} (h : Resolves (M := M) n σ) (x : M) (hx : σ x = x) :
    ∃ y, d n σ false y = x :=
  h _ x (sub_eq_zero.mpr hx)

/-- If traces are surjective onto invariants, both cyclic cohomology
groups vanish in the finite case. -/
lemma resolves_of_finite [Finite M] (hσ : σ ^ n = 1)
    (h : ∀ x : M, σ x = x → ∃ y, d n σ false y = x) : Resolves n σ := by
  let a := d n σ false
  let b := d n σ true
  have e : a.range = b.ker := le_antisymm
    (by rintro _ ⟨x, rfl⟩; exact dd_zero n σ hσ false x)
    (fun x hx => h x (sub_eq_zero.mp hx))
  have ee : b.range = a.ker := by
    refine AddSubgroup.eq_of_le_of_card_ge
      (by rintro _ ⟨x, rfl⟩; exact dd_zero n σ hσ true x) ?_
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := b.ker))
    rw [mul_comm _ (Nat.card b.range), ← AddSubgroup.index_ker, AddSubgroup.index_mul_card,
      ← e, ← AddSubgroup.index_ker, AddSubgroup.index_mul_card]
  intro c x hx
  cases c
  · change x ∈ a.range; rw [e]; exact hx
  · change x ∈ b.range; rw [ee]; exact hx

lemma it_fixed (i : ℕ) (x : M) (hx : σ x = x) : (σ ^ i) x = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_ev, ih, hx]

lemma tr_step (i : ℕ) (x : M) : σ (d i σ false x) = d (i + 1) σ false x - x := by
  rw [tr_apply, tr_apply, sum_range_succ', pow_zero, AddMonoid.End.one_apply,
    add_sub_cancel_right, map_sum]
  simp only [pow_succ', mul_ev]

lemma resolves_of_partition (e : ℕ → AddMonoid.End M)
    (he : ∀ i x, σ (e i x) = e (i + 1) (σ x)) (hc : e n = e 0)
    (hs : ∀ x, ∑ i ∈ range n, e i x = x) : Resolves n σ := by
  intro b x hx
  cases b
  · have hf : σ x = x := sub_eq_zero.mp hx
    have eq (i : ℕ) : (σ ^ i) (e 0 x) = e i x := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_ev, ih, he, hf]
    exact ⟨e 0 x, by simp only [tr_apply, eq, hs]⟩
  · change d n σ false x = 0 at hx
    have shift (f : ℕ → M) (hf : f n = f 0) :
        ∑ i ∈ range n, f (i + 1) = ∑ i ∈ range n, f i := by
      apply add_right_cancel (b := f 0)
      rw [← sum_range_succ', sum_range_succ, hf]
    have hs₁ := shift (fun i => e i x) (by rw [hc])
    have hs₂ := shift (fun i => e i (d i σ false x)) (by simp [hx, tr_apply (n:=0)])
    refine ⟨- ∑ i ∈ range n, e i (d i σ false x), ?_⟩
    simp only [dif_apply, map_neg, map_sum, he, tr_step, map_sub, sum_sub_distrib, hs₁, hs₂, hs]
    abel

/-- Lift through an exact kernel by diagram chase. -/
lemma lift_d {P : Type} [AddCommGroup P]
    {τ : AddMonoid.End N} {φ : AddMonoid.End P}
    (u : N →+ M) (v : M →+ P) (hu : ∀ x, u (τ x) = σ (u x)) (hv : ∀ x, v (σ x) = φ (v x))
    (hi : Injective u) (he : ∀ x, v x = 0 ↔ ∃ y, u y = x) (hs : Surjective v)
    (hc : σ ^ n = 1) (h : Resolves n τ)
    (b : Bool) (x : M) (hx : d n σ (!b) x = 0) (y : P) (hy : d n φ b y = v x) :
    ∃ z, d n σ b z = x ∧ v z = y := by
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨a, ha⟩ := (he (x - d n σ b z)).mp (by rw [map_sub, map_d n v hv, hy, sub_self])
  obtain ⟨w, hw⟩ := h b a (hi (by rw [map_d n u hu, ha, map_sub, hx, dd_zero n σ hc, sub_self,
    map_zero]))
  exact ⟨_, by rw [map_add (x := u w) (y := z), ← map_d n u hu, hw, ha, sub_add_cancel],
    by rw [map_add, (he _).mpr ⟨w, rfl⟩, zero_add]⟩
end

open BSD.Common

/-- Endomorphism induced by a ring homomorphism. -/
abbrev action {R S : Type} [CommRing R] [CommRing S] (G : GS R)
    {f : R →+* S} (σ : S →+* S) (h : σ.comp f = f) : AddMonoid.End (G.pt f) := G.map σ h

lemma action_pow {R S : Type} [CommRing R] [CommRing S] (G : GS R)
    {f : R →+* S} (σ : S →+* S) (h : σ.comp f = f) (n : ℕ) :
    ∃ h', action G σ h ^ n = action G (σ ^ n) h' := by
  induction n with
  | zero => exact ⟨rfl, AddMonoidHom.ext fun x => (G.map_id x).symm⟩
  | succ n ih =>
    obtain ⟨h', e⟩ := ih
    rw [pow_succ', pow_succ', e]
    exact ⟨by change (σ.comp _).comp f = f; rw [RingHom.comp_assoc, h', h],
      AddMonoidHom.ext fun x => G.map_map _ h' _ h x⟩

lemma action_period {R S : Type} [CommRing R] [CommRing S] (G : GS R)
    {f : R →+* S} (σ : S →+* S) (h : σ.comp f = f) {n : ℕ} (hs : σ ^ n = 1) :
    action G σ h ^ n = 1 := by
  have E := action_pow G σ h n
  rw [hs] at E
  exact E.choose_spec.trans (AddMonoidHom.ext fun x => G.map_id x)

abbrev fr {k K : Type} [Field k] [Finite k] [Field K] (G : GS k)
    (f : k →+* K) : AddMonoid.End (G.pt f) := G.frob.app f

section
variable {k K : Type} [Field k] [Field K] [Finite k]

lemma qfrob_it (f : k →+* K) (i : ℕ) (x : K) :
    (qfrob f ^ i) x = x ^ (Nat.card k ^ i) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ i ih =>
    rw [pow_succ', pow_succ, pow_mul]
    change qfrob f _ = _
    rw [ih, qfrob_apply]

variable [Finite K] (G : GS k) (f : k →+* K)
  {n : ℕ} (hc : Nat.card K = Nat.card k ^ n)

include hc

lemma qfrob_period : qfrob f ^ n = 1 := by
  let := Fintype.ofFinite K
  exact RingHom.ext fun x => by
    rw [qfrob_it, ← hc, Nat.card_eq_fintype_card, FiniteField.pow_card]; rfl

lemma frob_period : fr G f ^ n = 1 :=
  action_period G _ _ (qfrob_period f hc)

variable [G.IsSmooth] [G.FiniteType]

lemma trace_smooth_connected [G.GeomConnected] (x : G.pt f) (hx : fr G f x = x) :
    ∃ y, d n (fr G f) false y = x := by
  -- Lang on the base change.
  let g := algebraMap K (AlgebraicClosure K)
  let V := G.bc f
  let φ := fr G (g.comp f)
  have := V.separated_field
  have ep : φ ^ n = fr V g := by
    have q : qfrob (g.comp f) ^ n = qfrob g := RingHom.ext fun x => by
      rw [qfrob_it, qfrob_apply, hc]
    have hh := action_pow G _ (qfrob_comp (g.comp f)) n
    rw [q] at hh
    exact hh.choose_spec
  let u : G.pt f →+ G.pt (g.comp f) := G.map g rfl
  have hu z : u (fr G f z) = φ (u z) := (G.frob.naturality g rfl z).symm
  obtain ⟨p, hp⟩ := V.surjective_lang g (u x)
  let z := d n φ true p
  have hz : d n φ false z = u x := (dd_apply n φ false p).trans (by rw [ep]; exact hp)
  have fixed' : (φ ^ n) z = z := by
    rw [← sub_eq_zero, ← dd_apply _ _ true, Bool.not_true, hz, dif_apply, ← hu, hx, sub_self]
  have fixed : fr V g z = z := ep ▸ fixed'
  obtain ⟨y, hy⟩ := (V.frob_fixed_iff _ _).mp fixed
  have hi : Injective u :=
    G.map_injective_ff (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) _
  have e : u y = z := hy
  refine ⟨y, hi ?_⟩
  calc
    _ = _ := map_d n u hu false y
    _ = _ := (congrArg (d n φ false) e).trans hz

lemma trace_neutral (z : G.neutral.pts k) :
    ∃ y, d n (fr G f) false y = G.map f rfl (G.neutralι.onPts k z) := by
  have e := (G.neutral.frob_fixed_iff f _).mpr ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := trace_smooth_connected G.neutral f hc _ e
  have hu x : G.neutralι.app f (fr G.neutral f x) = fr G f (G.neutralι.app f x) :=
    G.neutralι.naturality _ (qfrob_comp _) x
  exact ⟨_, by rw [← map_d n _ hu false y, hy]; exact G.neutralι.naturality f rfl z⟩

lemma resolves_residue (h : Surjective (G.neutralι.onPts k)) : Resolves n (fr G f) := by
  apply resolves_of_finite _ _ (frob_period G f hc)
  intro x hx
  obtain ⟨z, rfl⟩ := (G.frob_fixed_iff _ _).mp hx
  obtain ⟨y, rfl⟩ := h z
  exact trace_neutral G f hc y

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local
