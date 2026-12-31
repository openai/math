module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Axle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Friends

/-!
# Energy of a front

Transport unary speed to the chosen axis, independent of cap order.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function DC
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {p : ℕ} [Fact p.Prime]
variable {F : Fabric R D} {S T : List (ℝ →+o D)} {e e' : ℝ →+o D}
variable {C C' : Set D} {d d' : D} {a : ℝ}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0

/-- The chosen axis may be taken first, regular over the other windows. -/
def Front (F : Fabric R D) (e : ℝ →+o D) (S : List (ℝ →+o D)) (C : Set D) : Prop :=
  ∃ T, S.Perm (e::T) ∧ ∀ t, 0 ≤ t → F.RadReg e (panes T C t)

/-- Uniform torsion at a finite stage. -/
def Dusty (F : Fabric R D) (n : ℕ) : Prop :=
  ∀ S C d, (n : End (F.cap S C d)) = 0

omit [Fact p.Prime] in
lemma Dusty.pow {m : ℕ} (h : Dusty F (p^m)) :
    (p : End (F.cap S C d)) ^ m = 0 := by
  simpa only [Nat.cast_pow] using h S C d

omit [IsOrderedAddMonoid D] in
lemma more (F : Fabric R D) (mem : S ⊆ T) :
    F.CapTo S C d T C d :=
  ⟨le_rfl, fun t ht => ⟨_,ht,F.to_res (fun _ h => mem_panes.mpr <| by
    rcases mem_panes.mp h with h|⟨e,u,v⟩

    · exact .inl h
    · exact .inr ⟨e,mem u,v⟩) d⟩⟩

namespace Front

lemma unary (h : F.RadReg e C) : Front F e [e] C :=
  ⟨[],.refl _, fun _ _ => h⟩

lemma seen (hf : Front F e S C) : F.CapSeen e S C d := by
  obtain ⟨_,perm,-⟩ := hf
  exact F.capSeen_of_mem (perm.mem_iff.mpr (by simp))

variable (hf : Front F e S C)
variable {l : Lit p F e} (speed : l.Speed) {m : ℕ} (dust : Dusty F (p^m)) {f : Light p}

include speed dust

lemma inject (ne : ∀ x, Light.red f x ≠ 0) : Injective (l.capAct (d := d) hf.seen f).f := by
  obtain ⟨T,perm,reg⟩ := id hf
  have j := more (C := C) (d := d) F perm.subset
  have se : F.CapSeen e (e::T) C d := F.capSeen_of_mem (by simp)
  intro x y h
  apply (j.map_bij (more F perm.symm.subset)).1
  apply speed.red_injective reg se ne dust.pow
  rw [← l.cap_nat hf.seen, ← l.cap_nat hf.seen, h]

lemma mono (ne : ∀ x, Light.red f x ≠ 0) : Injective (Γ (l.capAct (d := d) hf.seen f)) :=
  fun _ _ h => Subtype.ext (hf.inject speed dust ne (congrArg Subtype.val h))

lemma image (ne : ∀ x, Light.red f x ≠ 0) (U : Sector p)
    (ha : 0 ≤ a) (q : ∀ x ∈ U, (m:ℝ) * (x.h * tv (Light.red f x)) ≤ a)
    {v} (hv : (F.capRes S (Set.subset_insert (e a) C) d).f (v : (F.cap S C d).cycles 0) = 0) :
    Γ (l.capAct hf.seen U.ind) v ∈ LinearMap.range (Γ (l.capAct hf.seen f)) := by
  apply Lit.Speed.cycle_lift _ (hf.inject speed dust ne)
  obtain ⟨T,perm,reg⟩ := id hf
  have j := more (C := C) (d := d) F perm.subset
  have se : F.CapSeen e (e::T) C d := F.capSeen_of_mem (by simp)
  have bij := j.map_bij (more F perm.symm.subset)
  unfold Fabric.capRes at hv
  obtain ⟨y,eq⟩ := speed.red_image reg se ne dust.pow U ha q (j.map.f v) (by
    rw [Fabric.capRes, j.diamond _ (F.capResTo _ (Set.subset_insert (e a) _) _) (more F perm.subset),
      hv, map_zero])
  obtain ⟨z,rfl⟩ := bij.2 y
  refine ⟨z,bij.1 ?_⟩
  rw [Hom.cycles_val,l.cap_nat _ se,l.cap_nat _ se,eq]

lemma fast (fast : Light.Fast f a) {v : (F.cap S C d).cycles 0}
    (hv : (F.capRes S (Set.subset_insert (e (m*a)) C) d).f v = 0) :
    v ∈ LinearMap.range (Γ (l.capAct hf.seen f)) := by
  have h := hf.image speed dust fast.ne ⊤ (mul_nonneg (Nat.cast_nonneg m) fast.nonneg)
    (fun _ _ => mul_le_mul_of_nonneg_left (fast.le _) (Nat.cast_nonneg m)) hv
  rw [Sector.ind_top,map_one] at h
  exact h

end Front

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
