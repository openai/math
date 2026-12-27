module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Voyage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Label

/-!
# Marking at a center

* Minimal dimension in a marked problem: the dual marked problem then has
  no solutions locally at the center, so in the dual flat problem only
  pure witnesses at B can survive. Their price is a product of determinants.
* Excess dimension yields a nontrivial dual cocycle (given absence of
  pure witnesses, also at `p`).
* Marking stationary primes at a center. Produces clarity of pure
  witnesses; persists on generizing the center after adding auxiliaries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

/-! ## Minimum -/

section

open Nat (Primes)
open Function

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A k : Type} [CommRing R] [CommRing A] [Field k]
variable {S B B' : Finset Tape} {ρ : RepMat G ι R}

/-- No pure witness. -/
def Clear (ρ : RepMat G ι R) (q : Tape) : Prop :=
  ∀ (v : ι → R), Spur ρ 0 q v → v = 0

/-- A square test for pure witnesses with prescribed determinant. -/
def Receipt (ρ : RepMat G ι R) (q : Tape) (a : R) : Prop :=
  ∃ M : Matrix ι ι R, M.det = a ∧
    ∀ {N : Type} [AddCommGroup N] [Module R N] (v : ι → N),
      Spur ρ 0 q v → act M v = 0

/-- Covering the pure witness determinants. -/
def Covers (ρ : RepMat G ι R) (B : Finset Tape) (d : R) : Prop :=
  ∃ a : B → R, (∀ q : B, Receipt ρ q (a q)) ∧ (∏ q, a q) ∣ d

variable {q : Tape}

theorem Spur.fixed {N : Type} [AddCommGroup N] [Module R N] {v : ι → N}
    (hv : Spur ρ 0 q v) {g : G} (hg : DecAt q g) : act (ρ g) v = v :=
  sub_eq_zero.mp (hv g hg).symm

theorem Receipt.local_test (ρ : RepMat G ι R) {g : G} (hg : DecAt q g) :
    Receipt ρ q (1 - ρ g).det :=
  ⟨_, rfl, fun v hv => by rw [sub_act, one_act, hv.fixed hg, sub_self]⟩

theorem Receipt.clear {σ : RepMat G ι k} {a : k} (h : Receipt σ q a) (ha : a ≠ 0) :
    Clear σ q := by
  rintro v hv
  obtain ⟨M, rfl, hm⟩ := h
  exact Matrix.eq_zero_of_mulVec_eq_zero ha (hm v hv)

/-- Forgetting the extra marks lands in a dual problem assumed zero; all
that remains is pure witnesses. -/
private theorem pure_witness {N : Type} [AddCommGroup N] [Module R N]
    (e : B ⊆ B')
    (h : ∀ x : Marks B ι → N, (markQ p S ρ B).Good x → x = 0)
    {z : Marks B' ι → N} (hz : (markQ p S ρ B').Good z) :
    path z = 0 ∧ (∀ q : B', q.val ∈ B → token z q = 0) := by
  have hz' := h (marks (path z) (fun q => token z ⟨q, e q.2⟩))
    ⟨hz.1, fun q => hz.2 ⟨q, e q.2⟩⟩
  exact ⟨congrArg path hz', fun q hq => congrFun (congrArg token hz') ⟨q, hq⟩⟩

section

variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
variable {D : Screen R (G × ι)} {E : Screen R (Marks B ι)}

private theorem cover_volume (h : Tour p S ρ) (b : Qualified p S B)
    (e : Marked S ρ B E) (d : Flat S ρ D)
    (f : R →+* A) (hvol : (E.map f).volume = ⊤)
    {c : A} (hc : Covers (pushM f (twin p ρ)) B c) :
    c ∈ (D.map f).volume := by
  obtain ⟨a, ha, hc⟩ := hc
  choose M hdet hm using ha
  obtain ⟨E', he', ef⟩ := e.dual h b
  obtain ⟨D', hd', df⟩ := d.dual h
  rw [E.volume_map, ← ef, ← E'.fitt_map] at hvol
  rw [D.volume_map, ← df, ← D'.fitt_map]
  have sub : opposite p S B ⊆ opposite p S ∅ := by
    intro q hq; simp only [mem_opposite] at hq ⊢
    exact ⟨hq.1, hq.2.1, Finset.notMem_empty _⟩
  let emb (q : B) : opposite p S ∅ := ⟨q, mem_opposite.mpr
    ⟨b.sub q.2, ne_of_mem_of_not_mem q.2 b.notMem, Finset.notMem_empty _⟩⟩
  apply Ideal.mem_of_dvd _ hc
  simp_rw [← hdet, ← Matrix.det_blockDiagonal]
  apply Screen.det_mem_fitt _ _ (fun (i, q) => .inr (emb q, i))
  intro N _ _ z hz
  let := Module.compHom N f
  have hz := (hd' z).mp hz
  obtain ⟨hp, h0⟩ := pure_witness (N := N) (ρ := twin p ρ) (S := S) sub
    (fun x hx => ((E'.map f).fitt_top.mp hvol x ((he' x).mpr hx))) hz
  constructor
  · apply funext
    rintro ⟨i, q⟩
    rw [act_block]
    have hx := hz.2 (emb q)
    rw [hp] at hx
    exact congrFun (hm q (token z (emb q)) hx) i
  · intro hx
    apply marks_ext hp
    funext q
    by_cases hq : q.val ∈ B
    · exact funext fun i => congrFun hx (i, ⟨q, hq⟩)
    · obtain ⟨u, v, -⟩ := mem_opposite.mp q.2
      exact h0 q (mem_opposite.mpr ⟨u, v, hq⟩)

/-- If at a point the dimension with marks is minimal, and pure
witnesses at the marks can be covered by a determinant c, then c
suffices for Plücker divisibility at that point. -/
theorem Flat.minimum (d : Flat S ρ D) (h : Tour p S ρ)
    (b : Qualified p S B) (e : Marked S ρ B E)
    (π : R →+* k) (he : (E.map π).dim ≤ Fintype.card ι)
    {c : R}
    (hc : ∀ (A : Type) [CommRing A] (f : R →+* A),
      (∀ r, π r ≠ 0 → IsUnit (f r)) → Covers (pushM f (twin p ρ)) B (f c))
    {L : Type} [Fintype L] (l : Fintype.card L = Fintype.card ι)
    {z : L → G × ι → R} (hz : ∀ i, D.Accepts (z i)) :
    Pay (till π) (c • wedge z) D.psi := by
  let A := Localization (till π)
  let f := algebraMap R A
  have units r (hr : π r ≠ 0) : IsUnit (f r) :=
    IsLocalization.map_units A (⟨_, hr⟩ : till π)
  have hn : ¬ E.volume ≤ RingHom.ker π := by
    rw [← Ideal.map_eq_bot_iff_le_ker, ← Screen.volume_map,
      ((E.map π).volume_dim (e.size.map π)).mpr
        (le_antisymm he ((E.map π).le_dim (e.size.map π)))]
    exact top_ne_bot
  obtain ⟨r, hr, hp⟩ := Set.not_subset.mp hn
  have vol : (E.map f).volume = ⊤ := by
    rw [Screen.volume_map]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr) (units r hp)
  have pay := cover_volume h b e d f vol (hc A f units)
  rw [Screen.volume_map, IsLocalization.algebraMap_mem_map_algebraMap_iff (till π)] at pay
  obtain ⟨m, hm, hmc⟩ := pay
  obtain ⟨a, ha⟩ := D.pays_volume hz (l.symm ▸ d.size) hmc
  exact ⟨m, hm, a, fun u => (mul_assoc ..).symm.trans (ha u)⟩

end

/-! ## Excess dimension -/

def Screen.sight (F : Screen R (Marks B ι)) (g : G) :
    F.space R →ₗ[R] (ι → R) where
  toFun x := path x.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure ClearAt (p : Primes) [Algebra ℤ_[p] R] (S : Finset Tape)
    (ρ : RepMat G ι R) (B : Finset Tape) (π : R →+* k) : Prop where
  primal : ∀ q ∈ B, Clear (pushM π ρ) q
  dual : ∀ q ∈ S, q ∉ B → Clear (pushM π (twin p ρ)) q

/-- Dual cocycle not cohomologically zero; strict off B. -/
def Scout (p : Primes) [Algebra ℤ_[p] R] (S : Finset Tape)
    (ρ : RepMat G ι R) (B : Finset Tape) (π : R →+* k) (β : G → ι → k) : Prop :=
  letI := Module.compHom k π
  North p S (twin p ρ) β ∧ (∀ v, β ≠ post (twin p ρ) v) ∧
    ∀ q ∈ opposite p S B, ∃ v, Spur (twin p ρ) β q v

variable {E : Screen R (Marks B ι)} (e : Marked S ρ B E) {π : R →+* k}
include e

theorem Marked.sight (x : (E.map π).space k) :
    letI := Module.compHom k π
    Primal S ρ (fun g => (E.map π).sight g x) := by
  let := Module.compHom k π
  exact ((e.accepts x.val).mp x.property).1

variable [Algebra ℤ_[p] R]

theorem Marked.sight_zero (hc : ClearAt p S ρ B π)
    (x : (E.map π).space k) (hx : ∀ g, (E.map π).sight g x = 0) : x = 0 := by
  let := Module.compHom k π
  have hp : path x.val = 0 := funext hx
  exact Subtype.ext (marks_ext hp (funext fun q =>
    hc.primal q q.2 _ (spur_compHom π _ _ |>.mp (hp ▸ ((e.accepts x.val).mp x.2).2 q))))

variable [TopologicalSpace R] [Tight R]

theorem Marked.excess (h : Tour p S ρ) (b : Qualified p S B)
    (hc : ClearAt p S ρ B π) (he : Fintype.card ι < (E.map π).dim) :
    ∃ β, Scout p S ρ B π β := by
  obtain ⟨F, d, ef⟩ := e.dual h b
  have : 0 < (F.map π).dim := by
    rw [Nat.pos_iff_ne_zero, Ne, ← Screen.fitt_dim, Screen.fitt_map,
      ef, ← E.volume_map, Screen.volume_dim _ (e.size.map π)]
    exact ne_of_gt he
  obtain ⟨x, hx, nx⟩ := (F.map π).dim_pos.mp this
  let := Module.compHom k π
  obtain ⟨hn, ht⟩ := (d x).mp hx
  refine ⟨path x, hn, ?_, fun q hq => ⟨_, ht ⟨q, hq⟩⟩⟩
  intro v hv
  have h0 : v = 0 :=
    hc.dual _ h.valid.mem b.notMem v fun g hg =>
      (hn.north g hg).symm.trans (congrFun hv g)
  have hp : path x = 0 := by rw [hv, h0]; ext; simp [post]
  apply nx
  refine marks_ext hp (funext fun q => ?_)
  obtain ⟨hq, -, hq'⟩ := mem_opposite.mp q.2
  exact hc.dual q hq hq' _ ((spur_compHom π _ _).mp (hp ▸ ht q))

end

/-! ## Choosing the marks -/

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S B : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}
    {P : Primes → Polynomial ℤ_[p]}
    {m n : Finset Tape} {k K : Type} [Field k] [Field K]
    {π : Board p m →+* k} {ψ : Board p n →+* K}

def fee (P : Primes → Polynomial ℤ_[p]) (τ : Branch p)
    (m : Finset Tape) (q : Primes) : Board p m :=
  (P q).eval₂ (algebraMap _ _) (coat τ m (frob (tape q)))

def reverseFee (P : Primes → Polynomial ℤ_[p]) (τ : Branch p)
    (m : Finset Tape) (q : Primes) : Board p m :=
  (P q).eval₂ (algebraMap _ _) (coat τ m (frob (tape q))⁻¹)

/-- At the marked primes, primal has an invertible Euler polynomial value.
At the unmarked stationary primes, similarly for dual (or use full
Frobenius test, also allowed in characteristic p). -/
structure MapMarks (S : Finset Primes) (ρ : RepMat Γ ι ℤ_[p])
    (P : Primes → Polynomial ℤ_[p]) (τ : Branch p)
    (π : Board p m →+* k) (B : Finset Primes) : Prop where
  sub : B ⊆ S.erase p
  primal : ∀ q ∈ B, π p.val ≠ 0 ∧ π (reverseFee P τ m q) ≠ 0
  dual : ∀ q ∈ S.erase p, q ∉ B →
    π (cost ρ τ m (tape q)) ≠ 0 ∨ (π p.val ≠ 0 ∧ π (fee P τ m q) ≠ 0)

theorem MapMarks.qual (h : MapMarks S ρ P τ π B) (l : Finset Tape) :
    Qualified p (arena S l) (grid B) where
  sub :=
    (Finset.image_subset_image (h.sub.trans (Finset.erase_subset _ _))).trans (grid_sub_arena ..)
  notMem hp := (Finset.mem_erase.mp (h.sub (tape_mem_grid.mp hp))).1 rfl

/-- Persistence under generization, including vertical to horizontal.
The mark uses a p-unit test or a full Frobenius test; the latter can
always persist without needing to analyze inertia invariants on the
vertical fiber. -/
theorem MapMarks.persist (h : MapMarks S ρ P τ π B) (e : m ⊆ n)
    (le : RingHom.ker ψ ≤ RingHom.ker (π.comp (dropTo p e))) :
    MapMarks S ρ P τ ψ B := by
  have ok (r : Board p n) (hr : π (dropTo p e r) ≠ 0) : ψ r ≠ 0 :=
    fun he => hr (le he)
  refine ⟨h.sub, fun q hq => ?_, fun q hq hn => ?_⟩
  · obtain ⟨hp, hd⟩ := h.primal q hq
    exact ⟨ok _ (by rwa [map_natCast]), ok _ (by simpa [reverseFee])⟩
  · rcases h.dual q hq hn with hd | ⟨hp, hd⟩
    · exact .inl (ok _ (by simpa))
    · exact .inr ⟨ok _ (by rwa [map_natCast]), ok _ (by simpa [fee])⟩

theorem MapMarks.vertical
    (h : ∀ q ∈ S.erase p, π (cost ρ τ m (tape q)) ≠ 0) :
    MapMarks S ρ P τ π ∅ :=
  ⟨Finset.empty_subset _, by simp, fun q hq _ => .inl (h q hq)⟩

variable (frame : Frame S ρ P (sign τ))
include frame

theorem MapMarks.horizontal (hp : (p.val : k) ≠ 0) (π : Board p m →+* k) :
    ∃ B, MapMarks S ρ P τ π B := by
  classical
  have hp' : π p.val ≠ 0 := by rwa [map_natCast]
  refine ⟨(S.erase p).filter (fun q => π (fee P τ m q) = 0), Finset.filter_subset _ _, ?_, ?_⟩
  · intro q hq
    obtain ⟨hq, hf⟩ := Finset.mem_filter.mp hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    rw [fee, Polynomial.hom_eval₂] at hf
    rw [reverseFee, Polynomial.hom_eval₂]
    refine ⟨hp', (frame.bright q hq hne).separate _ hp _ _ ?_ hf⟩
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  · exact fun q hq hn => .inr ⟨hp', fun hf => hn (Finset.mem_filter.mpr ⟨hq, hf⟩)⟩

variable (mob : Mobile p m)
include mob

section
variable {A : Type} [CommRing A]
variable (f : Board p m →+* A) (hp : IsUnit (f p.val)) (q : Primes) (hq : q ∈ S.erase p)
include hp hq

private theorem dual_receipt :
    Receipt (pushM f (aft ρ τ m)) (tape q) (f (fee P τ m q)) := by
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
  rw [fee, Polynomial.hom_eval₂]
  rw [map_natCast] at hp
  obtain ⟨D, hd, ht⟩ := (frame.bright q hq hne).dual.test (f.comp (algebraMap _ _)) hp
    (f (coat τ m (frob (tape q))))
  refine ⟨D, hd, ?_⟩
  intro N _ _ v hv
  apply ht
  · intro g hg
    have e := hv.fixed (Inertia.still hg).decAt
    rw [pushM_apply, mob.aft_static ρ τ hne (Inertia.still hg), blur_still] at e
    exact e
  · have e := hv.fixed (DecAt.frob (tape q)).inv
    rw [pushM_apply, aft_apply, inv_inv, map_inv blur, frob_tape, blur_still] at e
    refine (congrArg (act · v) ?_).trans e
    ext; exact (map_mul f _ _).symm

private theorem primal_receipt :
    Receipt (pushM f (sail ρ τ m)) (tape q) (f (reverseFee P τ m q)) := by
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
  rw [reverseFee, Polynomial.hom_eval₂]
  rw [map_natCast] at hp
  obtain ⟨D, hd, ht⟩ := (frame.bright q hq hne).label.test (f.comp (algebraMap _ _)) hp
    (f (coat τ m (frob (tape q))⁻¹))
  refine ⟨D, hd, ?_⟩
  intro N _ _ v hv
  apply ht
  · intro g hg
    have e := hv.fixed (Inertia.still hg).decAt
    rw [pushM_apply, mob.sail_static ρ τ hne (Inertia.still hg), blur_still] at e
    exact e
  · have e := hv.fixed (DecAt.frob (tape q)).inv
    rw [pushM_apply, sail_apply, map_inv blur, frob_tape, blur_still] at e
    refine (congrArg (act · v) ?_).trans e
    ext; exact (map_mul f _ _).symm

end

variable (marks_ok : MapMarks S ρ P τ π B)
include marks_ok

theorem MapMarks.clear
    (local_test : ∀ q ∈ insert (tape p) m, ∃ g, DecAt q g ∧
      π (1 - aft ρ τ m g).det ≠ 0) :
    ClearAt p (arena S m) (sail ρ τ m) (grid B) π := by
  have test {q g} (hg : DecAt q g) (hd : π (1 - aft ρ τ m g).det ≠ 0) :
      Clear (pushM π (aft ρ τ m)) q := by
    rw [RingHom.map_det, map_sub, map_one] at hd
    exact (Receipt.local_test _ hg).clear hd
  have mov q (hq : q ∈ insert (tape p) m) : Clear (pushM π (aft ρ τ m)) q := by
    obtain ⟨g, hg, hd⟩ := local_test q hq
    exact test hg hd
  constructor
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_grid.mp hq
    obtain ⟨hp, hd⟩ := marks_ok.primal r hr
    exact (primal_receipt frame mob π (Ne.isUnit hp) r (marks_ok.sub hr)).clear hd
  · intro q hq hn
    rcases mem_arena.mp hq with hq | hq
    · obtain ⟨r, hr, rfl⟩ := mem_grid.mp hq
      by_cases he : r = p
      · exact mov _ (by simp [he])
      have hr := Finset.mem_erase.mpr ⟨he, hr⟩
      rcases marks_ok.dual r hr (mt tape_mem_grid.mpr hn) with hd | ⟨hp, hd⟩
      · exact test (DecAt.frob _).inv hd
      exact (dual_receipt frame mob π (Ne.isUnit hp) r hr).clear hd
    exact mov _ (Finset.mem_insert_of_mem hq)

theorem MapMarks.covers (A : Type) [CommRing A] (f : Board p m →+* A)
    (units : ∀ r, π r ≠ 0 → IsUnit (f r)) :
    Covers (pushM f (aft ρ τ m)) (grid B) (f (due S P τ m)) := by
  let a (q : Tape) := f (fee P τ m (q 0))
  refine ⟨fun q => a q, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨r, hr, rfl⟩ := mem_grid.mp hq
    exact dual_receipt frame mob f (units _ (marks_ok.primal r hr).1) r (marks_ok.sub hr)
  · rw [Finset.prod_coe_sort, grid, Finset.prod_image tape_injective.injOn, due_eq, map_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ marks_ok.sub

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
