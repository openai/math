module
import OAI.NumberTheory.BSD.C02.Chime.Convex
public import OAI.NumberTheory.BSD.C02.LA.BellEnergy

/-!
# Controlled permutation energies

For origin target this is simply a slot reindex using the label
available at zero. For staff, use record absorption along a segment.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil.Ent
open scoped Classical RankCircuits

namespace Silk

variable {S K A : Type} [Nonempty A]

lemma Holds.read_site [Zero K] {x : Silk S (A → K)} {s : S} (h : x.Holds s) :
    ∃ f : x.loc.Leg s → A, ∀ i a, x.val i a ≠ 0 → f (x.loc.coord s i) = a := by
  have ex (b : x.loc.Leg s) :
      ∃ z, ∀ i a, x.loc.coord s i = b → x.val i a ≠ 0 → z = a := by
    by_cases hv : ∃ i a, x.loc.coord s i = b ∧ x.val i a ≠ 0
    · obtain ⟨i,a,hi,ha⟩ := hv
      exact ⟨a, fun j c hj hc => h ((x.loc.coord_eq_iff ..).mp (hi.trans hj.symm)) ha hc⟩
    · exact ⟨Classical.ofNonempty, fun i a hi ha => (hv ⟨i,a,hi,ha⟩).elim⟩
  choose f hf using ex
  exact ⟨f, fun i a => hf _ i a rfl⟩

lemma Holds.record_control [MonoidWithZero K] {x : Silk S (A → K)} {s : S}
    (h : x.Holds s) (U : Slot) (f : A → (U ≃ U)) :
    ((x.kron (record K U s)).reindex (Gate.ctrlProd f)).Splice
      (x.kron (record K U s)) := by
  obtain ⟨g,hg⟩ := h.read_site
  refine ⟨Gate.ctrlProd (fun i => f (g (x.loc.coord s i))), ?_, ?_, fun _ => rfl⟩
  · rintro u ⟨i,j⟩ ⟨a,b⟩ h
    refine ⟨h.1, fun e => ?_⟩
    subst u
    change f (g (x.loc.coord s i)) j = f (g (x.loc.coord s a)) b
    rw [show x.loc.coord s i = x.loc.coord s a from (x.loc.coord_eq_iff ..).mpr h.1,
      show j = b from h.2 rfl]
  · rintro ⟨i,j⟩
    funext ⟨a,b⟩
    change x.val i a * (if j = (f a).symm b then 1 else 0) =
      x.val i a * (if f (g (x.loc.coord s i)) j = b then 1 else 0)
    by_cases ha : x.val i a = 0
    · simp [ha]
    rw [hg i a ha]
    simp only [(f a).eq_symm_apply]

end Silk

namespace Note
variable {p : Nat.Primes} {M : Scale} {U V : Reg M.ent} {D : ℝ}

lemma Funded.emits_origin {x : Note p (letter U)} (hx : x.Funded M D) (f : Value U V) :
    x.Emits f (origin p (letter V)) :=
  (hx.prod (funded_origin ..)).self.splice (fun _ _ _ => .refl _) (fun n d t =>
    ((hx.fits.holds n d t).record_control (letter V n)
      (fun a => Equiv.addRight (f n a))).symm)

end Note

namespace Bell
variable {p : Nat.Primes} {A B : Type} [Finite A] [Finite B]

/-- Conditional relabeling of a record is free if the control label is
already available there. -/
lemma relabel_record (f : A → (B ≃ B)) (s : Site) (x : Bell p (A × B → RankCircuits.Cp p))
    (hx : x.Absorbs (record p Prod.fst s)) :
    x * record p (Prod.snd ∘ (Gate.ctrlProd f).symm) s =
      x * record p Prod.snd s := by
  rw [← hx.eq (one_le_record p _ _), mul_assoc, mul_assoc,
    ← record_pair, ← record_pair]
  apply congrArg (x * ·)
  refine record_congr p s (fun a b => ?_)
  change (Gate.ctrlProd f).symm a = (Gate.ctrlProd f).symm b ↔ a = b
  exact (Gate.ctrlProd f).symm.injective.eq_iff

lemma relabel_two (f : A → (B ≃ B)) (s t : Site) (x : Bell p (A × B → RankCircuits.Cp p))
    (hs : x.Absorbs (record p Prod.fst s)) (ht : x.Absorbs (record p Prod.fst t)) :
    x * (record p (Prod.snd ∘ (Gate.ctrlProd f).symm) s *
      record p (Prod.snd ∘ (Gate.ctrlProd f).symm) t) =
      x * (record p Prod.snd s * record p Prod.snd t) := by
  rw [← mul_assoc, ← mul_assoc, relabel_record f s _ hs,
    relabel_record f t _ (ht.mul_right _)]


lemma bell_staff_ctrl_of (p : Nat.Primes) (U V : Slot) (f : U → (V ≃ V))
    (a b : ℝ)
    (h : (record p (@Prod.fst U V) 0 * record p Prod.fst (loc (vert a))).Absorbs
      (record p Prod.fst (loc (vert b)))) :
    let xy := (Silk.staff (RankCircuits.Cp p) U a).kron (Silk.staff _ V b)
    Silk.bell p (fun _ => xy.reindex (Gate.ctrlProd f)) = Silk.bell p (fun _ => xy) := by
  dsimp only
  rw [Silk.bell_reindex, Silk.bell_kron, map_mul, pull_pull, pull_pull,
    show Prod.fst ∘ (Gate.ctrlProd f).symm = Prod.fst from rfl,
    Silk.bell_staff, Silk.bell_staff]
  simp only [map_mul, pull_record, pull_cash, Function.id_comp]
  rw [← mul_assoc _ (_ * _) (cash _), relabel_two, mul_assoc]
  exacts [(stock_record ..).absorbs.mul_right _ |>.mul_right _, h.mul_right _]


lemma exists_mid_vert {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, Mid t 0 (loc (vert a)) (loc (vert b)) := by
  have ha := hb.trans h
  rcases ha.eq_or_lt with h'|h'
  · have : b = 0 := (h.trans h'.ge).antisymm hb
    subst a b
    exact ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simpa using mid_self (u := 0) 0⟩
  refine ⟨b/a, ⟨div_nonneg hb ha, (div_le_one h').mpr h⟩, ?_⟩
  rw [show (0:Site) = loc (vert 0) by simp]
  constructor
  · rw [rho_loc, rho_loc, vert.dist_map, vert.dist_map,
      Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb),
      abs_of_nonpos (sub_nonpos.mpr ha)]
    field_simp
    ring
  · rw [rho_loc, rho_loc, vert.dist_map, vert.dist_map,
      Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr ha)]
    field_simp
    ring

end Bell

namespace Note

lemma staff_tilt (p : Nat.Primes) (A B : Row ℕ+) (f : ∀ n, A n → (B n ≃ B n))
    {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    ((staff p A a).prod (staff p B b)).Tilt (fun n => Gate.ctrlProd (f n)) := by
  refine .of_forall fun n d => Bell.bell_staff_ctrl_of p (A n) (B n) (f n) _ _ ?_
  obtain ⟨t,ht,hmid⟩ := Bell.exists_mid_vert
    (show 0 ≤ (n:ℝ) * b / d by positivity)
    (show (n:ℝ) * b / d ≤ n * a / d by gcongr)
  exact Bell.record_between _ _ hmid ht
end Note
end OAI.NumberTheory.BSD.C02
