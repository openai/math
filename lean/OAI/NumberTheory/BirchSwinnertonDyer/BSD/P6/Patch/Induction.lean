module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Guard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tour.Reciprocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Kummer

/-!
# Induction

* Wing: enlargement by two main and additional remote auxiliaries.
  Compare kernel spaces at center, where the representation itself
  is unchanged. Reciprocity with a dual cocycle.
* In a `Boost`, drop in dimension through the center. Verify the
  plane hypotheses from wing and kick properties.
* Induct on dimension. Obtain the target for guarded patches,
  then for one-tape patches, and with a latch even the empty patch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

/-! ## Wing -/

section

open Nat (Primes)
open Function

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A k : Type} [CommRing R] [CommRing A] [Field k]
variable {S S' B : Finset Tape} {ρ : RepMat G ι R}

/-- Mark coordinates of main inertia. -/
def tCoords (p : Primes) (x : Bool → Tape) (i : Bool) (j : ι) : Marks B ι :=
  .inl (tau p (x i), j)

/-- Mark coordinates of main Frobenius. -/
def fCoords (x : Bool → Tape) (i : Bool) (j : ι) : Marks B ι :=
  .inl (frob (x i), j)

variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]

/-- The tame relation on an arbitrary marked screen. -/
theorem Marked.relation {E : Screen R (Marks B ι)} (e : Marked S ρ B E) (h : Tour p S ρ)
    {q : Tape} (hq : Returning p q) {a b : R}
    (ha : ρ (frob q) = (1 + a) • (1 : Matrix ι ι R))
    (hb : ρ (tau p q) = (1 + b) • (1 : Matrix ι ι R))
    (π : R →+* A) (v : Marks B ι → A) (hv : (E.map π).Accepts v) :
    (π a) • path v (tau p q) = (π b) • path v (frob q) := by
  let := Module.compHom A π
  have z := ((e.accepts v).mp hv).1
  have ft := z.toTrail.ft h.light hq (.frob _) (tau_inertia p q)
  simp only [ha, hb, add_smul, one_smul, add_sub_cancel_left, smul_act, one_act] at ft
  exact ft

/-- Enlargement by two main auxiliaries x and any number of
remote auxiliaries controlled at the center π. -/
structure Wing (p : Primes) (S S' : Finset Tape) (ρ : RepMat G ι R)
    (π : R →+* k) (x : Bool → Tape) : Prop where
  old : Tour p S ρ
  valid : Valid p S'
  fresh : Fresh S x
  sub : enlarge S x ⊆ S'
  ret : ∀ q ∈ S', q ∉ S → Returning p q
  split : ∀ i, ρ (frob (x i)) = 1
  remote : ∀ q ∈ S', q ∉ enlarge S x → π (1 - ρ (frob q)).det ≠ 0

namespace Wing

variable {π : R →+* k} {x : Bool → Tape} (h : Wing p S S' ρ π x)
include h

section
omit [Algebra ℤ_[p] R]

theorem le : S ⊆ S' := (sub_enlarge S x).trans h.sub

theorem mem (i) : x i ∈ S' := h.sub (enlarge_mem ..)

theorem away (i) : Away (x i) S := h.valid.away (h.mem i) h.le (h.fresh.new i)

theorem returning (i) : Returning p (x i) := h.ret _ (h.mem i) (h.fresh.new i)

end

/-- No ramification at remote auxiliaries. So for reciprocity we
can simply remove those auxiliaries. -/
theorem nearer (z : G → ι → k) :
    letI := Module.compHom k π
    Primal S' ρ z → Primal (enlarge S x) ρ z := by
  let := Module.compHom k π
  intro hz
  refine ⟨⟨hz.toTrail, hz.quiet.reduce ?_⟩, hz.arch⟩
  intro q hq hn g hg
  have ha : Away q S := (h.valid.away hq h.sub hn).mono (sub_enlarge ..)
  have ft := hz.toTrail.ft h.old.light (h.ret q hq ha.notMem) (.frob q) hg
  rw [h.old.quiet q ha g hg, sub_self, zero_act] at ft
  have hr := h.remote q hq hn
  rw [RingHom.map_det] at hr
  apply Matrix.eq_zero_of_mulVec_eq_zero hr
  change act (1 - ρ (frob q)) _ = _
  rw [← neg_sub, neg_act, ft, neg_zero]

theorem smaller (z : G → ι → k) :
    letI := Module.compHom k π
    Primal S' ρ z → (∀ i, z (tau p (x i)) = 0) → Primal S ρ z := by
  let := Module.compHom k π
  intro hz hx
  refine ⟨⟨hz.toTrail, (h.nearer z hz).quiet.reduce ?_⟩, hz.arch⟩
  intro q hq hn g hg
  obtain ⟨i, rfl⟩ := (mem_enlarge.mp hq).resolve_left hn
  exact hz.toTrail.zero_of_tau h.old.light (h.returning i).moving (hx i) hg

variable {E E' : Screen R (Marks B ι)}
    (e : Marked S ρ B E) (e' : Marked S' ρ B E')
include e e'

/-- Enlarged solutions constrained by zero main inertia give
exactly the original solutions over k. -/
theorem accepts (z : Marks B ι → k) :
    ((E'.map π).mute (uncurry (tCoords p x))).Accepts z ↔
    (E.map π).Accepts z := by
  let := Module.compHom k π
  rw [Screen.accepts_mute, ← E'.accepts_compHom, ← E.accepts_compHom, e.accepts, e'.accepts]
  constructor
  · rintro ⟨⟨hz, ht⟩, h0⟩
    exact ⟨h.smaller _ hz (fun i => funext fun j => congrFun h0 (i, j)), ht⟩
  · rintro ⟨hz, ht⟩
    exact ⟨⟨hz.mono h.le, ht⟩, funext fun ij =>
      congrFun (hz.quiet _ (h.away ij.1) _ (tau_inertia p (x ij.1))) ij.2⟩

theorem space :
    ((E'.map π).mute (uncurry (tCoords p x))).space k = (E.map π).space k :=
  Submodule.ext (h.accepts e e')

theorem dim :
    ((E'.map π).mute (uncurry (tCoords p x))).dim = (E.map π).dim := by
  rw [Screen.dim, Screen.dim, h.space e e']

end Wing

/-- The two main reciprocity functionals vanish simultaneously
on enlarged primal solutions at center. -/
theorem Wing.reciprocity {π : R →+* k} {x : Bool → Tape} (w : Wing p S S' ρ π x)
    {β : G → ι → k} (b : Scout p S ρ B π β)
    {E : Screen R (Marks B ι)} (e : Marked S' ρ B E)
    (z : Marks B ι → k) (hz : (E.map π).Accepts z) :
    β (frob (x false)) ⬝ᵥ (z ∘ tCoords p x false) = 0 ↔
    β (frob (x true)) ⬝ᵥ (z ∘ tCoords p x true) = 0 := by
  let := π.toAlgebra
  obtain ⟨hx, ht⟩ := (e.accepts z).mp hz
  have sub := sub_enlarge S x
  have tour := w.old.mono (w.valid.subset w.sub (sub w.old.valid.mem)) sub
  refine tour.reciprocity (w.nearer _ hx) (b.1.mono sub) ?_ ?_
  · intro q hq hp hl hr
    rcases mem_enlarge.mp hq with hq | ⟨i, rfl⟩
    · by_cases hb : q ∈ B
      · exact .inl ⟨_, ht ⟨q, hb⟩⟩
      exact .inr (b.2.2 q (mem_opposite.mpr ⟨hq, hp, hb⟩))
    · cases i <;> contradiction
  · intro q hq
    obtain ⟨i, rfl⟩ : ∃ i, x i = q := hq.elim (fun h => ⟨_, h.symm⟩) (fun h => ⟨_, h.symm⟩)
    exact ⟨enlarge_mem .., w.returning i, w.old.quiet _ (w.away i),
      w.split i, b.1.quiet _ (w.away i)⟩

end

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}
    {P : Primes → Polynomial ℤ_[p]}
    {m : Finset Tape} {k : Type} [Field k]
    {π : Board p m →+* k}

/-! ## Boost -/

namespace Boost

variable {K : Type} [Field K] {B : Finset Tape}
    {E : Screen (Board p m) (Marks B ι)}
    {β : G → ι → k} {y x : Bool → Tape}
    (h : Boost ρ τ π (E.map π).sight β y x)
    (fr : Frame S ρ P (sign τ))
include h fr

local notation "l" => enlarge (enlarge m y) x
local notation "totalSub" => Finset.Subset.trans (sub_enlarge m y) (sub_enlarge _ x)

/-- The two-step enlargement over the center. -/
theorem wing : Wing p (arena S m) (arena S l) (sail ρ τ m) π x where
  old := fr.sail (h.mobile.subset totalSub)
  valid := h.mobile.valid fr.mem
  fresh := ⟨h.main.inj, fun i =>
    (h.mobile.away_arena totalSub (enlarge_mem _ _ i)
      (fun hx => h.main.new i (sub_enlarge _ _ hx)) S).notMem⟩
  sub := by
    intro q hq
    rcases mem_enlarge.mp hq with hq | ⟨i, rfl⟩
    · exact arena_mono S totalSub hq
    exact mem_arena.mpr (.inr (enlarge_mem ..))
  ret q hq hn := h.mobile.ret ((mem_arena.mp hq).resolve_left (fun hq =>
    hn (mem_arena.mpr (.inl hq))))
  split := h.main_one
  remote q hq hn := by
    have : ∃ i, y i = q := by
      simp only [mem_arena, mem_enlarge] at hq hn
      tauto
    obtain ⟨i, rfl⟩ := this
    exact h.remote_test i

open MvPowerSeries

/-- Drop in dimension at every principal point through the center. -/
theorem drop (b : Scout p (arena S m) (sail ρ τ m) B π β)
    (e : Marked (arena S m) (sail ρ τ m) B E)
    {E' : Screen (Board p l) (Marks B ι)}
    (e' : Marked (arena S l) (sail ρ τ l) B E')
    (ψ : Board p l →+* K) (hp : (RingHom.ker ψ).IsPrincipal)
    (le : RingHom.ker ψ ≤ RingHom.ker (π.comp (dropTo p totalSub))) :
    (E'.map ψ).dim < (E.map π).dim := by
  let c := π.comp (dropTo p totalSub)
  have w := h.wing fr
  have e₀ := e'.map (dropTo_surjective p totalSub)
  rw [dropTo_sail] at e₀
  -- Lift old solutions (zero inertia).
  have lift (v : (E.map π).space k) :
      (E'.map c).Accepts v.val ∧ ∀ i, v.val ∘ tCoords p x i = 0 := by
    obtain ⟨hv, ht⟩ := (Screen.accepts_mute ..).mp ((w.accepts e e₀ v.val).mpr v.2)
    exact ⟨hv, fun i => funext fun j => congrFun ht (i, j)⟩
  choose f hf hmod using h.kick
  let Xv (i) : l := ⟨x i, enlarge_mem ..⟩
  let Yv (i) : l := ⟨y i, sub_enlarge _ _ (enlarge_mem ..)⟩
  suffices Plane E' c Xv Yv f (fCoords x) (tCoords p x) (fun i => β (frob (x i))) from
    (this.drop ψ hp le).trans_eq (w.dim e e₀)
  have xv i : X (Xv i) = key p l (x i) := (key_eq p (Xv i).2).symm
  have yv i : X (Yv i) = key p l (y i) := (key_eq p (Yv i).2).symm
  constructor
  · refine Sum.elim_injective.mpr
      ⟨fun _ _ hij => h.main.inj (congrArg Subtype.val hij),
       fun _ _ hij => h.remote.inj (congrArg Subtype.val hij), ?_⟩
    intro i j hij
    have : x i = y j := congrArg Subtype.val hij
    exact h.main.new i (this.symm ▸ enlarge_mem ..)
  · intro i
    rw [xv, RingHom.comp_apply, dropTo_key, key_zero, map_zero]
    exact fun hx => h.main.new i (sub_enlarge _ _ hx)
  · intro i
    rw [yv, RingHom.comp_apply, dropTo_key, key_zero p (h.remote.new i), map_zero]
  · simp_rw [xv, yv]
    exact hmod
  · intro F _ φ z hz i
    rw [xv]
    exact e'.relation (fr.sail h.mobile) (w.returning i) (hf i)
      (h.mobile.sail_tau _ _ (enlarge_mem ..)) φ z hz
  · exact fun z hz => w.reciprocity b e₀ z hz
  · intro i a
    obtain ⟨v, hv⟩ := h.full.onto i a
    exact ⟨v.val, (lift v).1, (lift v).2, hv⟩
  · intro a
    obtain ⟨v, hv⟩ := h.full.joint a
    exact ⟨v.val, (lift v).1, (lift v).2, congrFun hv⟩

end Boost

/-! ## Induction -/

namespace Voyage

variable {B : Finset Primes} {L : Type} [Fintype L] (v : Voyage S ρ τ P L)

/-- Descent step at a center, adding a pair of tapes. -/
private theorem pair (π : Board p m →+* k) {x : Bool → Tape}
    (hm : Mobile p (enlarge m x)) (hc : ∀ i, cost ρ τ m (x i) ≠ 0)
    (up : v.Target (till (π.comp (dropTo p (sub_enlarge m x))))) :
    v.Target (till π) := by
  refine v.descend_center π hm (sub_enlarge ..) ?_ up
  intro q hq
  obtain ⟨hq, hn⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨i, rfl⟩ := (mem_enlarge.mp hq).resolve_left hn
  exact hc i

private theorem char_transfer {K : Type} [Field K] {ψ : Board p m →+* K}
    (le : RingHom.ker ψ ≤ RingHom.ker π) (h : (p.val : K) = 0) :
    (p.val : k) = 0 := by
  rw [← map_natCast π]
  exact le (RingHom.mem_ker.mpr (by rwa [map_natCast]))

/-- Target at a marked principal point of any guarded patch,
by induction on the dimension of the marked problem at that point. -/
private theorem principal (hm : Mobile p m) (hg : Guarded p m)
    (hp : (RingHom.ker π).IsPrincipal)
    (hv : (p.val : k) = 0 → Vertical ρ (sign τ))
    (mark : MapMarks S ρ P τ π B)
    {E : Screen (Board p m) (Marks (grid B) ι)}
    (e : Marked (arena S m) (sail ρ τ m) (grid B) E)
    {n : ℕ} (bound : (E.map π).dim < n) :
    v.Target (till π) := by
  induction n generalizing m k with
  | zero => exact (Nat.not_lt_zero _ bound).elim
  | succ n ih =>
    have tour := v.frame.sail hm
    rcases le_or_gt (E.map π).dim (Fintype.card ι) with small | excess
    · -- Minimal dimension; done directly at this center.
      intro D d
      exact d.minimum tour (mark.qual _) e π small (mark.covers v.frame hm)
        v.size (fun i => (d.accepts _).mpr (v.primal hm i))
    -- Launch with nonzero dual cocycle.
    have hc := mark.clear v.frame hm (fun _ hq => hg.test hm hp hq ρ τ)
    obtain ⟨β, b⟩ := e.excess tour (mark.qual _) hc excess
    have launch : Launch S ρ τ π (E.map π).sight β :=
      letI := Module.compHom k π
      ⟨e.sight, b.1.toPeace, excess, e.sight_zero hc, b.2.1⟩
    obtain ⟨y, x, h⟩ := launch.advance v.frame hv hm hg hp
    -- Two-step enlargement. Suffices at the same center upstairs,
    -- then at each principal generization.
    have ystep := sub_enlarge m y
    have xstep := sub_enlarge (enlarge m y) x
    apply v.pair _ (h.mobile.subset xstep) h.cost_y
    apply v.pair _ h.mobile h.cost_x
    rw [RingHom.comp_assoc, show (dropTo p ystep).comp (dropTo p xstep) =
      dropTo p (ystep.trans xstep) from RingHom.ext (dropTo_dropTo p xstep ystep)]
    apply v.center
    intro K _ ψ hp' le
    have mark' := mark.persist _ le
    obtain ⟨E', e'⟩ := (v.frame.sail h.mobile).exists_marked (mark'.qual _)
    have drop := h.drop v.frame b e e' ψ hp' le
    exact ih h.mobile h.guarded hp' (fun h => hv (char_transfer le h)) mark' e'
      (drop.trans_le (Nat.le_of_lt_succ bound))

/-- Result for guarded patches. -/
theorem guarded (hm : Mobile p m) (hg : Guarded p m)
    (π : Board p m →+* k) (hv : (p.val : k) = 0 → Vertical ρ (sign τ)) :
    v.Target (till π) := by
  apply v.center
  intro K _ ψ hp le
  obtain ⟨B, mark⟩ : ∃ B, MapMarks S ρ P τ ψ B := by
    by_cases hk : (p.val : K) = 0
    · exact ⟨∅, .vertical (fun _ hq =>
        vertical_cost_ne hp hk _ _ (Finset.mem_erase.mp hq).1)⟩
    exact MapMarks.horizontal v.frame hk ψ
  obtain ⟨E, e⟩ := (v.frame.sail hm).exists_marked (mark.qual _)
  exact v.principal hm hg hp (fun h => hv (char_transfer le h)) mark e (Nat.lt_succ_self _)

theorem returning (w : Tape) (hw : Returning p w)
    (π : Board p {w} →+* k) (hv : (p.val : k) = 0 → Vertical ρ (sign τ)) :
    v.Target (till π) := by
  obtain ⟨q, -, hm, hg, hd⟩ := returning_second hw
  refine v.descend_center π hm (Finset.subset_insert ..) ?_ (v.guarded hm hg _ hv)
  intro r hr
  obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hr
  obtain rfl := (Finset.mem_insert.mp hr).resolve_right hn
  exact hd.cost_ne (hm.ret hr) _ _

theorem empty (latch : Latch ρ) (π : Board p ∅ →+* k)
    (hv : (p.val : k) = 0 → Vertical ρ (sign τ)) : v.Target (till π) := by
  obtain ⟨w, hw, hc⟩ := latch.first τ
  exact v.descend_center π (Mobile.singleton hw) (Finset.empty_subset _)
    (by simpa) (v.returning w hw _ hv)

end Voyage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
