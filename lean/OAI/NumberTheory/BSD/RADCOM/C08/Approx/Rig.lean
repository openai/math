module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Plan
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Shadow

/-!
# Row-insertion predictor: layout and action on readouts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set

variable {R : Type*} [Ring R]

section
variable {M : Type*} [Fintype M] {p : M → R}

def weighted (p : M → R) (n : M → ℕ) := ∑ i, (n i : R) * p i

lemma Pick.act {U : Cut R} {i} (h : Pick U p i) (n : M → ℕ) {v} (hv : v ∈ U) :
    weighted p n * v = ↑(n i) * v := by
  rw [weighted,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [mul_assoc,h.fix hv]
  · intro k _ hne
    rw [mul_assoc,h.kill hne hv,mul_zero]
  · exact fun he ↦ (he (Finset.mem_univ i)).elim

variable [Lab R]

lemma on_weighted {s} (hp : ∀ i, On s (p i)) (n : M → ℕ) : On s (weighted p n) :=
  Lab.on_sum fun i _ ↦ (Lab.on_natCast ..).mul (hp i)

lemma Corner.fix (A : Corner R) : A.cut.Fixed A.p := fun _ h ↦ (mem_im_idem A.idem).mp h

lemma Corner.act {U : Cut R} {i} (A : Corner R) (hu : U ≤ A.cut) (h : Pick U p i)
    (n : M → ℕ) {v} (hv : v ∈ U) :
    A.p * weighted p n * v = ↑(n i) * v := by
  rw [mul_assoc,h.act n hv,cross (Nat.cast_commute _ _).symm,A.fix (hu hv)]

end

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable [Lab R]
variable {E : Input t R} {G : Web I t.d}


namespace Input

def digit (E : Input t R) (q : K → Fin g.n) (x y : ℕ) :=
  weighted (E.p x y) fun l ↦ (q (E.k l)).val

lemma digit_on (E : Input t R) {s} {x y} (hx : x ∈ s) (hy : y ∈ s) (q) :
    On s (E.digit q x y) := on_weighted (E.on hx hy) _

lemma ren_digit (E : Input t R) (q x y) (σ : Equiv.Perm ℕ) :
    ren σ (E.digit q x y) = E.digit q (σ x) (σ y) := by
  simp [digit, weighted, E.rename]
end Input

variable [LinearOrder I] [Fintype I] {W : Arena E G} {η : ℝ}

def Plan.zone (P : Plan W η) : Set ℕ := {P.x,P.z}

structure Rig (P : Plan W η) where
  B : Corner R
  s : I → ℕ
  nice : Nice W P.good B s
  apart : Disjoint P.A.zone B.zone
  away : Away B.zone P.x P.z
  c : Pin → ℕ
  inj : Function.Injective c
  fresh : Disjoint (P.zone ∪ (P.A.zone ∪ B.zone)) (range c)

lemma Plan.rig (P : Plan W η) : Nonempty (Rig P) := by
  obtain ⟨σ,_,d,_⟩ := Colors.copies (s := P.zone) (by simp [zone]) P.A.fin P.away.disj Unit
  let B := P.A.move (σ ())
  have hd : Disjoint (P.zone ∪ P.A.zone) B.zone := d ()
  have ha : Away B.zone P.x P.z :=
    ⟨disjoint_left.mp hd (.inl (.inl rfl)), disjoint_left.mp hd (.inl (.inr rfl)), P.away.ne⟩
  obtain ⟨c,inj,f⟩ := Colors.fresh ((show P.zone.Finite by simp [zone]).union
    (P.A.fin.union B.fin)) Pin
  refine ⟨⟨B, _, P.nice.move (σ ()), hd.mono_left subset_union_right, ha, c, inj, ?_⟩⟩
  exact disjoint_right.mpr (by rintro _ ⟨i,rfl⟩; exact f i)

namespace Rig

variable {P : Plan W η} (H : Rig P)

def wing := H.B.zone ∪ range H.c
def pin (a : Pin) := if a = .x then P.x else H.c a
def y := H.c .y

lemma wing_fin : H.wing.Finite := H.B.fin.union (finite_range _)
lemma wing_apart : Disjoint P.A.zone H.wing :=
  disjoint_union_right.mpr ⟨H.apart,
    H.fresh.mono_left (subset_union_left.trans subset_union_right)⟩

lemma free : Disjoint (P.A.zone ∪ H.wing) P.zone := by
  rw [disjoint_union_left,wing,disjoint_union_left]
  exact ⟨P.away.disj.symm, H.away.disj.symm, (H.fresh.mono_left subset_union_left).symm⟩

lemma ym : H.y ∈ H.wing := .inr (mem_range_self _)
lemma yout : H.y ∉ H.B.zone :=
  fun h ↦ disjoint_left.mp H.fresh (.inr (.inr h)) (mem_range_self _)

def sq : Square W P.good where
  A := P.A.join H.B H.apart
  s := P.s
  s' := H.s
  n₁ := P.nice.join H.apart
  n₂ := H.nice.join_right H.apart
  pin := H.pin
  inj := by
    have hx a : H.c a ≠ P.x := fun he ↦
      disjoint_left.mp H.fresh (.inl (.inl he)) (mem_range_self a)
    intro a b
    unfold pin
    split <;> split
    · next ha hb => exact fun _ ↦ ha.trans hb.symm
    · exact fun h ↦ (hx b h.symm).elim
    · exact fun h ↦ (hx a h).elim
    · exact fun h ↦ H.inj h
  away a := by
    change H.pin a ∉ P.A.zone ∪ H.B.zone
    unfold pin
    split
    · exact fun h ↦ h.elim P.away.left H.away.left
    · exact fun h ↦ disjoint_left.mp H.fresh (.inr h) (mem_range_self _)

lemma sq_away : Away H.sq.A.zone P.x P.z :=
  ⟨fun h ↦ Or.elim h P.away.left H.away.left,
    fun h ↦ Or.elim h P.away.right H.away.right, P.away.ne⟩

lemma sep (i j) : H.sq.s i ≠ H.sq.s' j := by
  change P.s i ≠ H.s j
  exact fun he ↦ disjoint_left.mp H.apart (P.nice.mem i) (he.symm ▸ H.nice.mem j)

lemma cut_eq : H.sq.A.cut = P.A.cut ⊓ H.B.cut := Corner.cut_join H.apart

open Tag

variable (D : Rule g L I)

/-- An uncorrected digit, maps into A by post-projecting. -/
def model := P.A.p * E.digit D.q (P.s D.j) H.y

lemma model_on : On (P.A.zone ∪ H.wing) (H.model D) :=
  (P.A.on.mono subset_union_left).mul (E.digit_on (.inl (P.nice.mem _)) (.inr H.ym) D.q)

lemma preserve : Cut.map (H.model D) H.sq.A.cut ≤ H.sq.A.cut := by
  rw [H.cut_eq]
  have loc : On H.B.zoneᶜ (H.model D) := by
    have sub := subset_compl_iff_disjoint_right.mpr H.apart
    exact (P.A.on.mono sub).mul (E.digit_on (sub (P.nice.mem _)) H.yout _)
  refine Cut.map_inf_le ?_ (H.B.loc.preserved loc disjoint_compl_left)
  exact (Cut.map_le_im ..).trans (im_le.mpr (mul_mem_im P.A.p _))

lemma model_act {i l v} (hv : v ∈ H.sq.joint i D.j l) :
    H.model D * v = ↑(D.q (E.k (l (link .y)))).val * v :=
  P.A.act ((H.sq.sub i D.j l).trans (by rw [H.cut_eq]; exact inf_le_left))
    (H.sq.pick i D.j l (link .y)) (fun a ↦ (D.q (E.k a)).val) hv

/-- Extract four auxiliary measurements for prediction. -/
def aux (i) :=
  let p := H.sq.p i D.j
  both (p (link .r)) (both (p (side .u)) (both (p (link .s)) (p (side .v))))

lemma aux_on (i v) : On (H.wing ∪ P.zone) (H.aux D i v) := by
  have hp a : H.sq.pin a ∈ H.wing ∪ P.zone := by
    change H.pin a ∈ _
    unfold pin
    split
    · exact .inr (.inl rfl)
    · exact .inl (.inr (mem_range_self _))
  have hs i : H.s i ∈ H.wing ∪ P.zone := .inl (.inl (H.nice.mem i))
  exact (E.on (hs i) (hp .r) _).mul
    ((E.on (hp .x) (hp .r) _).mul
      ((E.on (hs D.j) (hp .s) _).mul (E.on (hp .y) (hp .s) _)))

/-- Insert before the row; auxiliary information only. -/
def ins (i : I) : Sel L t.d → R
  | .inl a => H.B.p * weighted (H.aux D i)
      fun (r,u,s,v) ↦ (D.guess i (a,r,u) s v).val
  | .inr _ => 0

lemma ins_on (i k) : On (H.wing ∪ P.zone) (H.ins D i k) := by
  cases k
  · exact (H.B.on.mono (fun _ h ↦ .inl (.inl h))).mul (on_weighted (H.aux_on D i) _)
  · exact Lab.on_zero _

lemma ins_fix (i k) : H.B.p * H.ins D i k = H.ins D i k := by
  cases k
  · exact tail H.B.idem _
  · exact mul_zero _

lemma ins_act {i l w} (hw : w ∈ H.sq.joint i D.j l) (a) :
    H.ins D i (.inl a) * w =
      ↑(D.guess i (a,l (link .r),l (side .u)) (l (link .s)) (l (side .v))).val * w :=
  let p := H.sq.pick i D.j l
  H.B.act ((H.sq.sub i D.j l).trans (by rw [H.cut_eq]; exact inf_le_right))
    ((p (link .r)).both ((p (side .u)).both ((p (link .s)).both (p (side .v)))))
    (fun (r,u,s,v) ↦ (D.guess i (a,r,u) s v).val) hw

def diff (i k) := W.row P.s P.x P.z i k * (H.ins D i k - H.model D)

lemma ordinary {i l w} (hw : w ∈ H.sq.joint i D.j l) (a)
    (h : a = l (link .x) → ¬ D.error E.k i (obs₁ l) (obs₂ l)) :
    H.diff D i (.inl a) * w = 0 := by
  rw [diff,mul_assoc, sub_mul, H.ins_act D hw, H.model_act D hw]
  rcases eq_or_ne a (l (link .x)) with rfl|hne
  · have eq := not_ne_iff.mp (h rfl)
    simp only [obs₁,obs₂] at eq
    rw [eq,sub_self,mul_zero]
  have hk : W.row P.s P.x P.z i (.inl a) * w = 0 :=
    (H.sq.pick ..).kill hne hw
  rw [mul_sub, cross (Nat.cast_commute _ _).symm, hk,
    cross (Nat.cast_commute _ _).symm, hk, mul_zero,mul_zero, sub_self]

lemma penalty {i} (hi : P.good i) (c) :
    out (H.diff D i (.inr c)) H.sq.A.cut ≤ t.ξ * mass H.sq.A.cut := by
  have h0 : Cut.map (0 : R) H.sq.A.cut ≤ H.sq.A.cut :=
    (Cut.map_le_im ..).trans (im_le.mpr (Cut.zero_mem _))
  rw [diff, out.mul]
  refine (out.mono _ (Cut.map_sub_le h0 (H.preserve D))).trans ?_
  exact (H.sq.n₁.pen hi H.sq_away c).trans (mul_le_mul_of_nonneg_right t.floor
    H.sq.A.mass_pos.le)

end Rig
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
